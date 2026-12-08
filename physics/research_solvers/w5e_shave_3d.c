/*
 * w5e_shave_3d.c — 96-vCPU 3D Flat-Lifted Shaving from a Mono-Unstable Polyhedron
 * Starts from fpyr_v15.json (V=15), drops 1 or 2 vertices, lifts 1-2 vertices to +-h,
 * and optimizes full 3D convex hull to hit U = 1 with V = 14 or V = 13!
 * Compile: gcc -O3 -march=native -fopenmp w5e_shave_3d.c -lm -o w5e_shave_3d
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>

#define MAXV 32
#define MAXT 128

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
    return (n < 1e-15) ? (Vec3){0,0,0} : vscale(a, 1.0 / n);
}

typedef struct { int v[3]; Vec3 n; double d; int active; } Tri;

typedef struct {
    int n_hull_v;
    int U;
    int u_star;
    double min_other_m;
    double star_m;
    double loss;
    int in_hull[MAXV];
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

static int eval_3d(const Vec3 *pts, int n, double delta, EvalRes *out) {
    int i0 = 0, i1 = 0;
    for (int i = 1; i < n; i++) {
        if (pts[i].x < pts[i0].x) i0 = i;
        if (pts[i].x > pts[i1].x) i1 = i;
    }
    if (i0 == i1) return 0;
    Vec3 d01 = vsub(pts[i1], pts[i0]);
    double best = -1.0; int i2 = -1;
    for (int i = 0; i < n; i++) {
        if (i == i0 || i == i1) continue;
        double a = vnorm(vcross(d01, vsub(pts[i], pts[i0])));
        if (a > best) { best = a; i2 = i; }
    }
    if (i2 < 0 || best < 1e-13) return 0;
    Vec3 n012 = vunit(vcross(d01, vsub(pts[i2], pts[i0])));
    best = -1.0; int i3 = -1;
    for (int i = 0; i < n; i++) {
        if (i == i0 || i == i1 || i == i2) continue;
        double h = fabs(vdot(vsub(pts[i], pts[i0]), n012));
        if (h > best) { best = h; i3 = i; }
    }
    if (i3 < 0 || best < 1e-13) return 0;
    if (vdot(vsub(pts[i3], pts[i0]), n012) > 0) { int t = i1; i1 = i2; i2 = t; }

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

    int vis[MAXT], edge_u[MAXT*3], edge_v[MAXT*3];
    for (int p = 0; p < n; p++) {
        if (p == i0 || p == i1 || p == i2 || p == i3) continue;
        int nvis = 0;
        for (int t = 0; t < nt; t++) {
            if (!tris[t].active) { vis[t] = 0; continue; }
            if (vdot(tris[t].n, pts[p]) - tris[t].d > 1e-12) { vis[t] = 1; nvis++; }
            else vis[t] = 0;
        }
        if (nvis == 0) continue;
        int nhe = 0;
        for (int t = 0; t < nt; t++) {
            if (!vis[t]) continue;
            for (int e = 0; e < 3; e++) {
                int u = tris[t].v[e], v = tris[t].v[(e+1)%3];
                int shared = 0;
                for (int t2 = 0; t2 < nt; t2++) {
                    if (!vis[t2] || t2 == t) continue;
                    if ((tris[t2].v[0]==v && tris[t2].v[1]==u) ||
                        (tris[t2].v[1]==v && tris[t2].v[2]==u) ||
                        (tris[t2].v[2]==v && tris[t2].v[0]==u)) { shared = 1; break; }
                }
                if (!shared) { edge_u[nhe] = u; edge_v[nhe] = v; nhe++; }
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
            if (cn < 1e-14) { nt--; continue; }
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
        out->in_hull[a] = out->in_hull[b] = out->in_hull[c] = 1;
        Vec3 va = vsub(pts[a], o), vb = vsub(pts[b], o), vc = vsub(pts[c], o);
        double vol6 = vdot(va, vcross(vb, vc));
        V6 += vol6;
        Gx += vol6 * (va.x + vb.x + vc.x);
        Gy += vol6 * (va.y + vb.y + vc.y);
        Gz += vol6 * (va.z + vb.z + vc.z);
    }
    if (V6 < 1e-13) return 0;
    Vec3 G = {o.x + Gx/(4.0*V6), o.y + Gy/(4.0*V6), o.z + Gz/(4.0*V6)};

    uint64_t adj[MAXV];
    memset(adj, 0, sizeof(uint64_t) * n);
    for (int t1 = 0; t1 < na; t1++) {
        for (int e = 0; e < 3; e++) {
            int u = tris[t1].v[e], v = tris[t1].v[(e+1)%3];
            int ok = 1;
            for (int t2 = 0; t2 < na; t2++) {
                if (t2 == t1) continue;
                if ((tris[t2].v[0]==v && tris[t2].v[1]==u) ||
                    (tris[t2].v[1]==v && tris[t2].v[2]==u) ||
                    (tris[t2].v[2]==v && tris[t2].v[0]==u)) {
                    if (vdot(tris[t1].n, tris[t2].n) > 1.0 - 1e-9) ok = 0;
                    break;
                }
            }
            if (ok) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); }
        }
    }

    int nhv = 0, U = 0, u_star = -1;
    double max_r2 = -1.0, m_vals[MAXV];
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
            Vec3 ev = vsub(pts[j], pts[i]);
            double en = vnorm(ev);
            if (en < 1e-12) continue;
            double m = vdot(ev, vg) / (en * r);
            if (m > best_m) best_m = m;
        }
        m_vals[i] = best_m;
        if (best_m <= 0.0) U++;
    }
    if (nhv < n) return 0; /* Keep all n vertices on hull */

    double min_other = 2.0, neg_sum = 0.0;
    for (int i = 0; i < n; i++) {
        if (i == u_star) continue;
        double m = m_vals[i];
        if (m < min_other) min_other = m;
        if (m < delta) {
            double d = delta - m;
            neg_sum += d;
            if (m <= 0.0) neg_sum += 5.0 * (-m);
        }
    }
    double star_m = m_vals[u_star];
    double loss = 15.0 * fmax(0.0, delta - min_other) + 1.5 * neg_sum + 0.05 * (U - 1);
    if (star_m > -delta) loss += 4.0 * (star_m + delta);

    out->n_hull_v = nhv;
    out->U = U;
    out->u_star = u_star;
    out->min_other_m = min_other;
    out->star_m = star_m;
    out->loss = loss;
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s seed15.txt target_V iters out.json\n", argv[0]);
        return 1;
    }
    FILE *f = fopen(argv[1], "r");
    int m_in;
    if (fscanf(f, "%d", &m_in) != 1) return 1;
    int V_in = m_in + 1;
    Vec3 in_pts[MAXV];
    for (int i = 0; i < m_in; i++) {
        if (fscanf(f, "%lf %lf", &in_pts[i].x, &in_pts[i].y) != 2) return 1;
        in_pts[i].z = 0.0;
    }
    if (fscanf(f, "%lf %lf", &in_pts[m_in].x, &in_pts[m_in].y) != 2) return 1;
    in_pts[m_in].z = 0.001;
    fclose(f);

    int V = atoi(argv[2]);
    int max_iters = atoi(argv[3]);
    const char *out_json = argv[4];
    double delta = 0.012;

    int found = 0;
    EvalRes gbest;
    gbest.U = 999; gbest.loss = 1e30; gbest.min_other_m = -2.0;
    Vec3 gpts[MAXV];

    printf("3D Flat-Lifted Shaving V=%d -> V=%d on %d threads (%d iters/thread)...\n",
           V_in, V, omp_get_max_threads(), max_iters);
    fflush(stdout);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        uint64_t rng = 22503ULL ^ ((uint64_t)(tid + 1) * 0x9E3779B97F4A7C15ULL);
        Vec3 cur[MAXV], prop[MAXV];
        EvalRes cur_e, prop_e;

        int restarts = 8;
        int iters_per_rs = max_iters / restarts;

        for (int rs = 0; rs < restarts; rs++) {
            /* Drop (V_in - V) random base vertices and lift 1 or 2 vertices to +-0.001 */
            int drop1 = (tid + rs * 3) % m_in;
            int drop2 = (V <= V_in - 2) ? ((tid * 5 + rs * 7 + 1) % m_in) : -1;
            if (drop2 == drop1) drop2 = (drop2 + 1) % m_in;
            int k = 0;
            for (int i = 0; i < V_in; i++) {
                if (i == drop1 || i == drop2) continue;
                cur[k] = in_pts[i];
                cur[k].x += 0.02 * randn(&rng);
                cur[k].y += 0.02 * randn(&rng);
                if (i < m_in && (tid % 2 == 0) && k == (tid % (V - 1))) {
                    cur[k].z = -0.001; /* Second apex below! */
                }
                k++;
            }
            if (!eval_3d(cur, V, delta, &cur_e)) continue;

            double T0 = 0.03, T1 = 1e-6;
            double step0 = 0.15, step1 = 0.0001;

            for (int it = 0; it < iters_per_rs; it++) {
                double frac = (double)it / iters_per_rs;
                double T = T0 * pow(T1 / T0, frac);
                double step = step0 * pow(step1 / step0, frac);

                memcpy(prop, cur, sizeof(Vec3) * V);
                int idx = xorshift64(&rng) % V;
                prop[idx].x += step * randn(&rng);
                prop[idx].y += step * randn(&rng);
                if (xorshift64(&rng) % 4 == 0) {
                    prop[idx].z += 0.002 * step * randn(&rng);
                }
                if (!eval_3d(prop, V, delta, &prop_e)) continue;
                double dL = prop_e.loss - cur_e.loss;
                if (dL <= 0.0 || randu(&rng) < exp(-dL / T)) {
                    memcpy(cur, prop, sizeof(Vec3) * V);
                    cur_e = prop_e;

                    if (cur_e.U == 1 && cur_e.min_other_m > 0.00002 && cur_e.star_m < -0.001) {
                        #pragma omp critical
                        {
                            if (!found || cur_e.min_other_m > gbest.min_other_m) {
                                found = 1;
                                gbest = cur_e;
                                memcpy(gpts, cur, sizeof(Vec3) * V);
                                printf("[FOUND 3D!!] tid=%d V=%d U=1 min_other_m=%.6f star_m=%.5f\n",
                                       tid, V, cur_e.min_other_m, cur_e.star_m);
                                fflush(stdout);
                            }
                        }
                    } else if (!found && (cur_e.U < gbest.U ||
                              (cur_e.U == gbest.U && cur_e.min_other_m > gbest.min_other_m))) {
                        #pragma omp critical
                        {
                            if (!found && (cur_e.U < gbest.U ||
                                (cur_e.U == gbest.U && cur_e.min_other_m > gbest.min_other_m))) {
                                gbest = cur_e;
                                memcpy(gpts, cur, sizeof(Vec3) * V);
                            }
                        }
                    }
                }
            }
        }
    }

    printf("DONE 3D V=%d: found=%d U=%d min_other_m=%.6f star_m=%.6f\n",
           V, found, gbest.U, gbest.min_other_m, gbest.star_m);
    if (found) {
        FILE *fp = fopen(out_json, "w");
        if (fp) {
            fprintf(fp, "{\n  \"V_target\": %d,\n  \"V_hull\": %d,\n  \"U\": %d,\n  \"min_other_m\": %.8f,\n  \"star_m\": %.8f,\n  \"verts\": [\n",
                    V, V, gbest.U, gbest.min_other_m, gbest.star_m);
            for (int i = 0; i < V; i++) {
                fprintf(fp, "    [%.10f, %.10f, %.10f]%s\n", gpts[i].x, gpts[i].y, gpts[i].z, (i + 1 < V) ? "," : "");
            }
            fprintf(fp, "  ]\n}\n");
            fclose(fp);
        }
    }
    return 0;
}
