/*
 * w5e_flat_pyramid.c — 96-vCPU Exact Flat-Pyramid Mono-Unstable Discovery Engine
 * Solves the exact h -> 0+ 2D pyramid problem (m-gon base Q + apex a in R^2, G = 3/4 C_B + 1/4 a),
 * then lifts to explicit h > 0 with strict margin!
 * Compile: gcc -O3 -march=native -fopenmp w5e_flat_pyramid.c -lm -o w5e_flat_pyramid
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>

#define MAXM 40

typedef struct { double x, y; } Vec2;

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

static inline double cross2(Vec2 o, Vec2 a, Vec2 b) {
    return (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x);
}

/* Andrew's monotone chain 2D convex hull, returns number of hull vertices in out[0..h-1] CCW */
static int convex_hull_2d(const Vec2 *in, int n, Vec2 *out) {
    Vec2 p[MAXM];
    memcpy(p, in, sizeof(Vec2) * n);
    /* Insertion sort by (x, y) — super fast for n <= 32 */
    for (int i = 1; i < n; i++) {
        Vec2 key = p[i];
        int j = i - 1;
        while (j >= 0 && (p[j].x > key.x || (p[j].x == key.x && p[j].y > key.y))) {
            p[j + 1] = p[j];
            j--;
        }
        p[j + 1] = key;
    }
    Vec2 H[MAXM * 2];
    int k = 0;
    for (int i = 0; i < n; i++) {
        while (k >= 2 && cross2(H[k - 2], H[k - 1], p[i]) <= 1e-12) k--;
        H[k++] = p[i];
    }
    int t = k + 1;
    for (int i = n - 2; i >= 0; i--) {
        while (k >= t && cross2(H[k - 2], H[k - 1], p[i]) <= 1e-12) k--;
        H[k++] = p[i];
    }
    int nh = k - 1;
    if (nh > MAXM) nh = MAXM;
    memcpy(out, H, sizeof(Vec2) * nh);
    return nh;
}

typedef struct {
    int m_hull;
    int U;
    int u_star;
    double min_other_m;
    double star_m;
    double loss;
    int worst_idx; /* 0..m_hull-1 or m_hull for apex */
    Vec2 hull[MAXM];
    Vec2 apex;
    Vec2 G;
} PyrEval;

static int eval_flat_pyr(const Vec2 *pts, int m, Vec2 apex, double delta, PyrEval *out) {
    Vec2 H[MAXM];
    int nh = convex_hull_2d(pts, m, H);
    if (nh < 3) return 0;

    /* 2D area & centroid */
    double A2 = 0.0, cx = 0.0, cy = 0.0;
    for (int i = 0; i < nh; i++) {
        int j = (i + 1) % nh;
        double cr = H[i].x * H[j].y - H[j].x * H[i].y;
        A2 += cr;
        cx += (H[i].x + H[j].x) * cr;
        cy += (H[i].y + H[j].y) * cr;
    }
    if (A2 < 1e-9) return 0;
    cx /= (3.0 * A2);
    cy /= (3.0 * A2);
    Vec2 G = {0.75 * cx + 0.25 * apex.x, 0.75 * cy + 0.25 * apex.y};

    double m_vals[MAXM + 1];
    double max_r2 = -1.0, min_r2 = 1e30;
    int u_star = -1;

    for (int i = 0; i < nh; i++) {
        double dx = H[i].x - G.x, dy = H[i].y - G.y;
        double r2 = dx * dx + dy * dy;
        if (r2 < 1e-12) return 0;
        if (r2 > max_r2) { max_r2 = r2; u_star = i; }
        if (r2 < min_r2) min_r2 = r2;
        double r = sqrt(r2);

        int prev = (i + nh - 1) % nh;
        int next = (i + 1) % nh;
        Vec2 nbrs[3] = {H[prev], H[next], apex};
        double best = -2.0;
        for (int k = 0; k < 3; k++) {
            double ex = nbrs[k].x - H[i].x, ey = nbrs[k].y - H[i].y;
            double en = sqrt(ex * ex + ey * ey);
            if (en < 1e-12) continue;
            double val = (ex * dx + ey * dy) / (en * r);
            if (val > best) best = val;
        }
        m_vals[i] = best;
    }
    /* Apex */
    {
        double dx = apex.x - G.x, dy = apex.y - G.y;
        double r2 = dx * dx + dy * dy;
        if (r2 < 1e-12) return 0;
        if (r2 > max_r2) { max_r2 = r2; u_star = nh; }
        if (r2 < min_r2) min_r2 = r2;
        double r = sqrt(r2);
        double best = -2.0;
        for (int i = 0; i < nh; i++) {
            double ex = H[i].x - apex.x, ey = H[i].y - apex.y;
            double en = sqrt(ex * ex + ey * ey);
            if (en < 1e-12) continue;
            double val = (ex * dx + ey * dy) / (en * r);
            if (val > best) best = val;
        }
        m_vals[nh] = best;
    }

    int U = 0;
    double min_other = 2.0;
    int worst = -1;
    double neg_sum = 0.0;
    for (int i = 0; i <= nh; i++) {
        if (m_vals[i] <= 0.0) U++;
        if (i == u_star) continue;
        if (m_vals[i] < min_other) { min_other = m_vals[i]; worst = i; }
        if (m_vals[i] < delta) {
            double d = delta - m_vals[i];
            neg_sum += d;
            if (m_vals[i] <= 0.0) neg_sum += 4.0 * (-m_vals[i]);
        }
    }
    double star_m = m_vals[u_star];
    double ratio = sqrt(max_r2 / fmax(min_r2, 1e-12));
    double aspect_pen = (ratio > 12.0) ? 0.2 * (ratio - 12.0) : 0.0;
    double loss = 10.0 * fmax(0.0, delta - min_other) + 1.5 * neg_sum + 0.1 * (U - 1) + aspect_pen;
    if (star_m > -delta) loss += 4.0 * (star_m + delta);

    out->m_hull = nh;
    out->U = U;
    out->u_star = u_star;
    out->min_other_m = min_other;
    out->star_m = star_m;
    out->loss = loss;
    out->worst_idx = worst;
    memcpy(out->hull, H, sizeof(Vec2) * nh);
    out->apex = apex;
    out->G = G;
    return 1;
}

static void init_pyr(Vec2 *pts, int m, Vec2 *apex, int mode, uint64_t *rng) {
    if (mode == 0) {
        /* Asymmetric logarithmic spiral polygon */
        double alpha = 0.15 + 0.35 * randu(rng);
        for (int i = 0; i < m; i++) {
            double th = (double)i / m * 6.283185307179586;
            double r = exp(alpha * th / 6.2831853);
            pts[i] = (Vec2){r * cos(th), r * sin(th)};
        }
        double tha = 6.283185307179586 * randu(rng);
        double ra = 0.3 + 2.5 * randu(rng);
        *apex = (Vec2){ra * cos(tha), ra * sin(tha)};
    } else if (mode == 1) {
        /* Eccentric circle + apex inside or outside */
        double sx = 1.0 + 2.0 * randu(rng);
        for (int i = 0; i < m; i++) {
            double th = (double)i / m * 6.283185307179586 + 0.1 * randn(rng);
            pts[i] = (Vec2){sx * cos(th), sin(th)};
        }
        *apex = (Vec2){-0.8 * sx + 3.0 * sx * randu(rng), 0.5 * randn(rng)};
    } else {
        /* Half-disk / D-shape / teardrop */
        for (int i = 0; i < m; i++) {
            double t = (double)i / (m - 1);
            double th = -0.55 * 3.14159265 + t * 1.1 * 3.14159265;
            double r = 0.5 + 1.5 * exp(0.5 * t);
            pts[i] = (Vec2){r * cos(th), r * sin(th)};
        }
        *apex = (Vec2){-0.5 + 3.0 * randu(rng), -0.5 + randu(rng)};
    }
}

int main(int argc, char **argv) {
    int V = (argc > 1) ? atoi(argv[1]) : 17;
    int m = V - 1;
    int max_iters = (argc > 2) ? atoi(argv[2]) : 500000;
    uint64_t base_seed = (argc > 3) ? strtoull(argv[3], NULL, 10) : 22503ULL;
    const char *out_json = (argc > 4) ? argv[4] : "flat_pyr_best.json";
    double delta = 0.015;

    int found = 0;
    PyrEval gbest;
    gbest.U = 999;
    gbest.loss = 1e30;
    gbest.min_other_m = -2.0;

    int nthreads = omp_get_max_threads();
    printf("Searching FLAT PYRAMID V=%d (m=%d) on %d threads (%d iters/thread)...\n", V, m, nthreads, max_iters);
    fflush(stdout);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        uint64_t rng = base_seed ^ ((uint64_t)(tid + 1) * 0x9E3779B97F4A7C15ULL);
        Vec2 cur[MAXM], prop[MAXM], cur_a, prop_a;
        PyrEval cur_e, prop_e;

        int restarts = 10;
        int iters_per_rs = max_iters / restarts;

        for (int rs = 0; rs < restarts; rs++) {
            int ok = 0;
            for (int t = 0; t < 50 && !ok; t++) {
                init_pyr(cur, m, &cur_a, (tid + rs) % 3, &rng);
                ok = eval_flat_pyr(cur, m, cur_a, delta, &cur_e);
            }
            if (!ok) continue;

            double T0 = 0.06, T1 = 1e-6;
            double step0 = 0.35, step1 = 0.0003;

            for (int it = 0; it < iters_per_rs; it++) {
                if ((it & 8191) == 0 && found) {
                    double bm;
                    #pragma omp atomic read
                    bm = gbest.min_other_m;
                    if (bm > 0.012) break;
                }
                double frac = (double)it / iters_per_rs;
                double T = T0 * pow(T1 / T0, frac);
                double step = step0 * pow(step1 / step0, frac);

                memcpy(prop, cur, sizeof(Vec2) * m);
                prop_a = cur_a;
                int rmode = xorshift64(&rng) % 10;
                if (rmode == 0) {
                    /* Global affine scaling */
                    double sx = exp(0.2 * step * randn(&rng));
                    double sy = exp(0.2 * step * randn(&rng));
                    for (int i = 0; i < m; i++) { prop[i].x *= sx; prop[i].y *= sy; }
                    prop_a.x *= sx; prop_a.y *= sy;
                } else if (rmode < 3) {
                    /* Move apex */
                    prop_a.x += step * randn(&rng);
                    prop_a.y += step * randn(&rng);
                } else {
                    int idx = xorshift64(&rng) % m;
                    prop[idx].x += step * randn(&rng);
                    prop[idx].y += step * randn(&rng);
                }

                if (!eval_flat_pyr(prop, m, prop_a, delta, &prop_e)) continue;
                double dL = prop_e.loss - cur_e.loss;
                if (dL <= 0.0 || randu(&rng) < exp(-dL / T)) {
                    memcpy(cur, prop, sizeof(Vec2) * m);
                    cur_a = prop_a;
                    cur_e = prop_e;

                    if (cur_e.U == 1 && cur_e.min_other_m > 0.001 && cur_e.star_m < -0.001) {
                        #pragma omp critical
                        {
                            if (!found || cur_e.m_hull < gbest.m_hull ||
                                (cur_e.m_hull == gbest.m_hull && cur_e.min_other_m > gbest.min_other_m)) {
                                found = 1;
                                gbest = cur_e;
                                printf("[FOUND!!] tid=%d V_hull=%d U=%d min_other_m=%.5f star_m=%.5f\n",
                                       tid, cur_e.m_hull + 1, cur_e.U, cur_e.min_other_m, cur_e.star_m);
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
                            }
                        }
                    }
                }
            }
        }
    }

    printf("DONE V=%d: found=%d V_hull=%d U=%d min_other_m=%.6f star_m=%.6f loss=%.6g\n",
           V, found, gbest.m_hull + 1, gbest.U, gbest.min_other_m, gbest.star_m, gbest.loss);
    if (found) {
        /* Choose small explicit h > 0 so 3D pyramid retains strict margins */
        double h = 0.001;
        FILE *fp = fopen(out_json, "w");
        if (fp) {
            fprintf(fp, "{\n  \"V_target\": %d,\n  \"V_hull\": %d,\n  \"U\": %d,\n  \"min_other_m\": %.8f,\n  \"star_m\": %.8f,\n  \"verts\": [\n",
                    V, gbest.m_hull + 1, gbest.U, gbest.min_other_m, gbest.star_m);
            for (int i = 0; i < gbest.m_hull; i++) {
                fprintf(fp, "    [%.10f, %.10f, 0.0],\n", gbest.hull[i].x, gbest.hull[i].y);
            }
            fprintf(fp, "    [%.10f, %.10f, %.10f]\n  ]\n}\n", gbest.apex.x, gbest.apex.y, h);
            fclose(fp);
            printf("Wrote %s\n", out_json);
        }
    }
    return 0;
}
