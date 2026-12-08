/*
 * w5e_mono_unstable_v2.c — 96-vCPU OpenMP Mono-Unstable Convex Polyhedron Engine (v2)
 * Features:
 *  - Exact minimax loss targeting min_{i != u*} m_i > delta and U = 1
 *  - Hybrid threads: C_s mirror-symmetric (z <-> -z) AND unconstrained 3D
 *  - Global affine-stretch & shear moves (preserves convexity while tuning angles!)
 *  - Elite cloning + fine-scale coordinate polish
 * Compile: gcc -O3 -march=native -fopenmp w5e_mono_unstable_v2.c -lm -o w5e_mono_unstable_v2
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>

#define MAXV 64
#define MAXT 256

typedef struct { double x, y, z; } Vec3;

static inline Vec3 vsub(Vec3 a, Vec3 b) { return (Vec3){a.x-b.x, a.y-b.y, a.z-b.z}; }
static inline Vec3 vscale(Vec3 a, double s) { return (Vec3){a.x*s, a.y*s, a.z*s}; }
static inline double vdot(Vec3 a, Vec3 b) { return a.x*b.x + a.y*b.y + a.z*b.z; }
static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return (Vec3){a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x};
}
static inline double vnorm(Vec3 a) { return sqrt(vdot(a, a)); }
static inline Vec3 vunit(Vec3 a) {
    double n = vnorm(a);
    if (n < 1e-15) return (Vec3){0, 0, 0};
    return vscale(a, 1.0 / n);
}

typedef struct { int v[3]; Vec3 n; double d; int active; } Tri;

typedef struct {
    int n_hull_v;
    int U;
    int u_star;
    double min_other_m;
    double star_m;
    double loss;
    double vol;
    int worst_v;
    int n_bad;
    int bad_list[MAXV];
    int in_hull[MAXV];
    double m_val[MAXV];
    Vec3 G;
} EvalRes;

static inline uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    *s = x;
    return x * 0x2545F4914F6CDD1DULL;
}
static inline double randu(uint64_t *s) {
    return (xorshift64(s) >> 11) * (1.0 / 9007199254740992.0);
}
static inline double randn(uint64_t *s) {
    double u1 = randu(s) + 1e-15;
    double u2 = randu(s);
    return sqrt(-2.0 * log(u1)) * cos(6.2831853071795864769 * u2);
}

static int eval_mono_unstable(const Vec3 *pts, int n, double delta, EvalRes *out) {
    if (n < 4 || n > MAXV) return 0;

    int i0 = 0, i1 = 0;
    for (int i = 1; i < n; i++) {
        if (pts[i].x < pts[i0].x) i0 = i;
        if (pts[i].x > pts[i1].x) i1 = i;
    }
    if (i0 == i1) return 0;
    Vec3 d01 = vsub(pts[i1], pts[i0]);
    double best = -1.0;
    int i2 = -1;
    for (int i = 0; i < n; i++) {
        if (i == i0 || i == i1) continue;
        double a = vnorm(vcross(d01, vsub(pts[i], pts[i0])));
        if (a > best) { best = a; i2 = i; }
    }
    if (i2 < 0 || best < 1e-10) return 0;
    Vec3 n012 = vunit(vcross(d01, vsub(pts[i2], pts[i0])));
    best = -1.0;
    int i3 = -1;
    for (int i = 0; i < n; i++) {
        if (i == i0 || i == i1 || i == i2) continue;
        double h = fabs(vdot(vsub(pts[i], pts[i0]), n012));
        if (h > best) { best = h; i3 = i; }
    }
    if (i3 < 0 || best < 1e-10) return 0;
    if (vdot(vsub(pts[i3], pts[i0]), n012) > 0) {
        int tmp = i1; i1 = i2; i2 = tmp;
    }

    Tri tris[MAXT];
    int nt = 0;
    int init_t[4][3] = {{i0,i1,i2},{i0,i3,i1},{i1,i3,i2},{i2,i3,i0}};
    for (int k = 0; k < 4; k++) {
        Tri *t = &tris[nt++];
        t->v[0] = init_t[k][0]; t->v[1] = init_t[k][1]; t->v[2] = init_t[k][2];
        t->n = vunit(vcross(vsub(pts[t->v[1]], pts[t->v[0]]), vsub(pts[t->v[2]], pts[t->v[0]])));
        t->d = vdot(t->n, pts[t->v[0]]);
        t->active = 1;
    }

    int vis[MAXT];
    int edge_u[MAXT * 3], edge_v[MAXT * 3];
    for (int p = 0; p < n; p++) {
        if (p == i0 || p == i1 || p == i2 || p == i3) continue;
        int nvis = 0;
        for (int t = 0; t < nt; t++) {
            if (!tris[t].active) { vis[t] = 0; continue; }
            if (vdot(tris[t].n, pts[p]) - tris[t].d > 1e-10) { vis[t] = 1; nvis++; }
            else vis[t] = 0;
        }
        if (nvis == 0) continue;
        int nhe = 0;
        for (int t = 0; t < nt; t++) {
            if (!vis[t]) continue;
            for (int e = 0; e < 3; e++) {
                int u = tris[t].v[e], v = tris[t].v[(e + 1) % 3];
                int shared_vis = 0;
                for (int t2 = 0; t2 < nt; t2++) {
                    if (!vis[t2] || t2 == t) continue;
                    if ((tris[t2].v[0] == v && tris[t2].v[1] == u) ||
                        (tris[t2].v[1] == v && tris[t2].v[2] == u) ||
                        (tris[t2].v[2] == v && tris[t2].v[0] == u)) {
                        shared_vis = 1; break;
                    }
                }
                if (!shared_vis) { edge_u[nhe] = u; edge_v[nhe] = v; nhe++; }
            }
        }
        for (int t = 0; t < nt; t++) if (vis[t]) tris[t].active = 0;
        if (nt + nhe >= MAXT) {
            int w = 0;
            for (int t = 0; t < nt; t++) if (tris[t].active) tris[w++] = tris[t];
            nt = w;
            if (nt + nhe >= MAXT) return 0;
        }
        for (int e = 0; e < nhe; e++) {
            Tri *t = &tris[nt++];
            t->v[0] = edge_u[e]; t->v[1] = edge_v[e]; t->v[2] = p;
            Vec3 cr = vcross(vsub(pts[t->v[1]], pts[t->v[0]]), vsub(pts[t->v[2]], pts[t->v[0]]));
            double cn = vnorm(cr);
            if (cn < 1e-13) { nt--; continue; }
            t->n = vscale(cr, 1.0 / cn);
            t->d = vdot(t->n, pts[t->v[0]]);
            t->active = 1;
        }
    }

    int na = 0;
    for (int t = 0; t < nt; t++) if (tris[t].active) tris[na++] = tris[t];
    if (na < 4) return 0;

    Vec3 o = pts[i0];
    double V6 = 0.0, Gx = 0.0, Gy = 0.0, Gz = 0.0;
    memset(out->in_hull, 0, sizeof(int) * n);
    for (int t = 0; t < na; t++) {
        int a = tris[t].v[0], b = tris[t].v[1], c = tris[t].v[2];
        out->in_hull[a] = 1; out->in_hull[b] = 1; out->in_hull[c] = 1;
        Vec3 va = vsub(pts[a], o), vb = vsub(pts[b], o), vc = vsub(pts[c], o);
        double vol6 = vdot(va, vcross(vb, vc));
        V6 += vol6;
        Gx += vol6 * (va.x + vb.x + vc.x);
        Gy += vol6 * (va.y + vb.y + vc.y);
        Gz += vol6 * (va.z + vb.z + vc.z);
    }
    if (V6 < 1e-9) return 0;
    Vec3 G = (Vec3){o.x + Gx / (4.0 * V6), o.y + Gy / (4.0 * V6), o.z + Gz / (4.0 * V6)};
    out->G = G;
    out->vol = V6 / 6.0;

    uint64_t adj[MAXV];
    memset(adj, 0, sizeof(uint64_t) * n);
    for (int t1 = 0; t1 < na; t1++) {
        for (int e = 0; e < 3; e++) {
            int u = tris[t1].v[e], v = tris[t1].v[(e + 1) % 3];
            int is_true_edge = 1;
            for (int t2 = 0; t2 < na; t2++) {
                if (t2 == t1) continue;
                if ((tris[t2].v[0] == v && tris[t2].v[1] == u) ||
                    (tris[t2].v[1] == v && tris[t2].v[2] == u) ||
                    (tris[t2].v[2] == v && tris[t2].v[0] == u)) {
                    if (vdot(tris[t1].n, tris[t2].n) > 1.0 - 1e-7) {
                        is_true_edge = 0;
                    }
                    break;
                }
            }
            if (is_true_edge) {
                adj[u] |= (1ULL << v);
                adj[v] |= (1ULL << u);
            }
        }
    }

    int nhv = 0;
    int U = 0;
    int u_star = -1;
    double max_r2 = -1.0;
    for (int i = 0; i < n; i++) {
        if (!out->in_hull[i]) continue;
        nhv++;
        Vec3 vg = vsub(pts[i], G);
        double r2 = vdot(vg, vg);
        if (r2 > max_r2) { max_r2 = r2; u_star = i; }
        double r = sqrt(r2);
        if (r < 1e-12) return 0;
        double best_m = -2.0;
        uint64_t mask = adj[i];
        while (mask) {
            int j = __builtin_ctzll(mask);
            mask &= mask - 1;
            Vec3 evec = vsub(pts[j], pts[i]);
            double en = vnorm(evec);
            if (en < 1e-12) continue;
            double m = vdot(evec, vg) / (en * r);
            if (m > best_m) best_m = m;
        }
        out->m_val[i] = best_m;
        if (best_m <= 0.0) U++;
    }
    if (nhv < 4 || u_star < 0) return 0;

    /* Minimax loss heavily focused on pushing worst non-star vertex strictly above 0 */
    double min_other = 2.0;
    int worst_v = -1;
    int n_bad = 0;
    double neg_sum = 0.0;
    for (int i = 0; i < n; i++) {
        if (!out->in_hull[i] || i == u_star) continue;
        double m = out->m_val[i];
        if (m < min_other) { min_other = m; worst_v = i; }
        if (m < delta) {
            double d = delta - m;
            neg_sum += d;
            if (m <= 0.0) {
                neg_sum += 4.0 * (-m);
                out->bad_list[n_bad++] = i;
            }
        }
    }
    double star_m = out->m_val[u_star];
    double loss = 8.0 * fmax(0.0, delta - min_other) + 1.5 * neg_sum + 0.08 * (U - 1);
    if (star_m > -delta) loss += 4.0 * (star_m + delta);

    out->n_hull_v = nhv;
    out->U = U;
    out->u_star = u_star;
    out->min_other_m = min_other;
    out->star_m = star_m;
    out->loss = loss;
    out->worst_v = worst_v;
    out->n_bad = n_bad;
    return 1;
}

/* C_s mirror symmetry layout across z=0:
 * vertices 0..(n_plane-1) have z = 0
 * vertices n_plane..(n-1) come in pairs (2k, 2k+1) with (x, y, +z) and (x, y, -z)
 */
static void enforce_cs(Vec3 *pts, int n, int n_plane) {
    for (int i = 0; i < n_plane; i++) pts[i].z = 0.0;
    for (int i = n_plane; i + 1 < n; i += 2) {
        if (pts[i].z < 0.05) pts[i].z = 0.05;
        pts[i + 1].x = pts[i].x;
        pts[i + 1].y = pts[i].y;
        pts[i + 1].z = -pts[i].z;
    }
}

static void init_pts(Vec3 *pts, int n, int use_cs, int n_plane, int mode, uint64_t *rng) {
    if (use_cs) {
        /* Beveled crescent / boat / spiral in (x, y) with mirror z */
        double R = 1.0 + 2.0 * randu(rng);
        double stretch = 1.5 + 3.0 * randu(rng);
        for (int i = 0; i < n_plane; i++) {
            double th = (double)i / fmax(1, n_plane) * 6.283185307179586;
            double r = R * exp(0.4 * randu(rng));
            pts[i] = (Vec3){r * cos(th) * stretch, r * sin(th), 0.0};
        }
        /* Put vertex 0 as a sharp apex */
        pts[0] = (Vec3){(2.5 + 3.0 * randu(rng)) * stretch, 0.2 * randn(rng), 0.0};
        int npairs = (n - n_plane) / 2;
        for (int p = 0; p < npairs; p++) {
            double t = (double)p / fmax(1, npairs);
            double th = (0.3 + 2.5 * t) * 3.141592653589793 / 1.5;
            double r = (0.5 + 1.5 * t) * R;
            double z = 0.3 + 1.5 * randu(rng);
            int idx = n_plane + 2 * p;
            pts[idx] = (Vec3){r * cos(th) * (1.0 + 0.5 * stretch), r * sin(th), z};
            pts[idx + 1] = (Vec3){pts[idx].x, pts[idx].y, -z};
        }
        enforce_cs(pts, n, n_plane);
    } else if (mode == 0) {
        /* 3D logarithmic spiral */
        double alpha = 0.25 + 0.45 * randu(rng);
        double turns = 1.0 + 1.8 * randu(rng);
        double zamp = 0.2 + 0.8 * randu(rng);
        for (int i = 0; i < n; i++) {
            double t = (double)i / (n - 1);
            double th = t * turns * 6.283185307179586;
            double r = exp(alpha * th);
            double z = ((i % 2 == 0) ? 1.0 : -1.0) * zamp * (0.2 + 0.8 * r) + 0.1 * randn(rng);
            pts[i] = (Vec3){r * cos(th), r * sin(th), z};
        }
    } else {
        /* Stretched cloud + long apex */
        double sx = 1.5 + 3.0 * randu(rng);
        double sy = 0.5 + 1.5 * randu(rng);
        for (int i = 0; i < n - 1; i++) {
            pts[i] = (Vec3){sx * randn(rng), sy * randn(rng), randn(rng)};
        }
        pts[n - 1] = (Vec3){sx * (2.5 + 2.5 * randu(rng)), 0.2 * randn(rng), 0.2 * randn(rng)};
    }
}

int main(int argc, char **argv) {
    int V = (argc > 1) ? atoi(argv[1]) : 16;
    int max_iters = (argc > 2) ? atoi(argv[2]) : 250000;
    uint64_t base_seed = (argc > 3) ? strtoull(argv[3], NULL, 10) : 22503ULL;
    const char *out_json = (argc > 4) ? argv[4] : "mono_unstable_best.json";
    double delta = 0.015;

    int found = 0;
    EvalRes global_best;
    global_best.U = 999;
    global_best.loss = 1e30;
    global_best.min_other_m = -2.0;
    Vec3 global_pts[MAXV];

    int nthreads = omp_get_max_threads();
    printf("Searching mono-unstable (v2) V=%d on %d threads (%d iters/thread)...\n", V, nthreads, max_iters);
    fflush(stdout);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        uint64_t rng = base_seed ^ ((uint64_t)(tid + 1) * 0x9E3779B97F4A7C15ULL);
        Vec3 cur[MAXV], prop[MAXV];
        EvalRes cur_e, prop_e;

        int use_cs = (tid % 2 == 0);
        int n_plane = (V % 2 == 0) ? (2 + 2 * ((tid / 2) % 3)) : (1 + 2 * ((tid / 2) % 3));
        if (n_plane >= V - 2) n_plane = (V % 2 == 0) ? 2 : 1;

        int restarts = 10;
        int iters_per_restart = max_iters / restarts;

        for (int rs = 0; rs < restarts; rs++) {
            int ok = 0;
            for (int tries = 0; tries < 50 && !ok; tries++) {
                init_pts(cur, V, use_cs, n_plane, (tid + rs) % 2, &rng);
                ok = eval_mono_unstable(cur, V, delta, &cur_e);
            }
            if (!ok) continue;

            double T0 = 0.08, T1 = 1e-6;
            double step0 = 0.6, step1 = 0.0005;

            for (int it = 0; it < iters_per_restart; it++) {
                if ((it & 4095) == 0 && found) {
                    double bm;
                    #pragma omp atomic read
                    bm = global_best.min_other_m;
                    if (bm > 0.012) break;
                }
                double frac = (double)it / iters_per_restart;
                double T = T0 * pow(T1 / T0, frac);
                double step = step0 * pow(step1 / step0, frac);

                memcpy(prop, cur, sizeof(Vec3) * V);
                int rmode = xorshift64(&rng) % 12;

                if (rmode == 0) {
                    /* Global anisotropic scaling (preserves convexity, changes all angles!) */
                    double sx = exp(0.25 * step * randn(&rng));
                    double sy = exp(0.25 * step * randn(&rng));
                    double sz = exp(0.25 * step * randn(&rng));
                    for (int i = 0; i < V; i++) {
                        prop[i].x *= sx; prop[i].y *= sy; prop[i].z *= sz;
                    }
                } else if (rmode == 1) {
                    /* Global shear in xy */
                    double sh = 0.25 * step * randn(&rng);
                    for (int i = 0; i < V; i++) prop[i].x += sh * prop[i].y;
                } else {
                    int idx;
                    if (rmode < 7 && cur_e.worst_v >= 0) {
                        idx = cur_e.worst_v;
                    } else if (rmode < 9 && cur_e.n_bad > 0) {
                        idx = cur_e.bad_list[xorshift64(&rng) % cur_e.n_bad];
                    } else {
                        idx = xorshift64(&rng) % V;
                    }
                    if (use_cs) {
                        if (idx < n_plane) {
                            prop[idx].x += step * randn(&rng);
                            prop[idx].y += step * randn(&rng);
                            prop[idx].z = 0.0;
                        } else {
                            int base = n_plane + 2 * ((idx - n_plane) / 2);
                            prop[base].x += step * randn(&rng);
                            prop[base].y += step * randn(&rng);
                            prop[base].z += step * randn(&rng);
                            if (prop[base].z < 0.02) prop[base].z = 0.02;
                            prop[base + 1].x = prop[base].x;
                            prop[base + 1].y = prop[base].y;
                            prop[base + 1].z = -prop[base].z;
                        }
                    } else {
                        prop[idx].x += step * randn(&rng);
                        prop[idx].y += step * randn(&rng);
                        prop[idx].z += step * randn(&rng);
                    }
                }

                if (!eval_mono_unstable(prop, V, delta, &prop_e)) continue;
                double dL = prop_e.loss - cur_e.loss;
                if (dL <= 0.0 || randu(&rng) < exp(-dL / T)) {
                    memcpy(cur, prop, sizeof(Vec3) * V);
                    cur_e = prop_e;

                    if (cur_e.U == 1 && cur_e.min_other_m > 0.001 && cur_e.star_m < -0.001) {
                        #pragma omp critical
                        {
                            if (!found || cur_e.n_hull_v < global_best.n_hull_v ||
                                (cur_e.n_hull_v == global_best.n_hull_v && cur_e.min_other_m > global_best.min_other_m)) {
                                found = 1;
                                global_best = cur_e;
                                memcpy(global_pts, cur, sizeof(Vec3) * V);
                                printf("[FOUND!] tid=%d cs=%d V_hull=%d U=%d min_other_m=%.5f star_m=%.5f\n",
                                       tid, use_cs, cur_e.n_hull_v, cur_e.U, cur_e.min_other_m, cur_e.star_m);
                                fflush(stdout);
                            }
                        }
                    } else if (!found && (cur_e.U < global_best.U ||
                              (cur_e.U == global_best.U && cur_e.min_other_m > global_best.min_other_m))) {
                        #pragma omp critical
                        {
                            if (!found && (cur_e.U < global_best.U ||
                                (cur_e.U == global_best.U && cur_e.min_other_m > global_best.min_other_m))) {
                                global_best = cur_e;
                                memcpy(global_pts, cur, sizeof(Vec3) * V);
                            }
                        }
                    }
                }
            }
        }
    }

    printf("DONE V=%d: found=%d V_hull=%d U=%d min_other_m=%.6f star_m=%.6f loss=%.6g\n",
           V, found, global_best.n_hull_v, global_best.U, global_best.min_other_m, global_best.star_m, global_best.loss);
    if (found) {
        FILE *fp = fopen(out_json, "w");
        if (fp) {
            fprintf(fp, "{\n  \"V_target\": %d,\n  \"V_hull\": %d,\n  \"U\": %d,\n  \"min_other_m\": %.8f,\n  \"star_m\": %.8f,\n  \"verts\": [\n",
                    V, global_best.n_hull_v, global_best.U, global_best.min_other_m, global_best.star_m);
            int first = 1;
            for (int i = 0; i < V; i++) {
                if (!global_best.in_hull[i]) continue;
                if (!first) fprintf(fp, ",\n");
                fprintf(fp, "    [%.10f, %.10f, %.10f]", global_pts[i].x, global_pts[i].y, global_pts[i].z);
                first = 0;
            }
            fprintf(fp, "\n  ]\n}\n");
            fclose(fp);
            printf("Wrote %s\n", out_json);
        }
    }
    return 0;
}
