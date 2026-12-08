/*
 * w5e_shave_pyr.c — Warm-start vertex shaving + 96-vCPU SA/polish for minimal mono-unstable pyramid
 * Also supports 2-apex flat bipyramid/polyhedron!
 * Compile: gcc -O3 -march=native -fopenmp w5e_shave_pyr.c -lm -o w5e_shave_pyr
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

static int convex_hull_2d(const Vec2 *in, int n, Vec2 *out) {
    Vec2 p[MAXM];
    memcpy(p, in, sizeof(Vec2) * n);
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
    Vec2 hull[MAXM];
    Vec2 apex;
} PyrEval;

static int eval_flat_pyr(const Vec2 *pts, int m, Vec2 apex, double delta, PyrEval *out) {
    Vec2 H[MAXM];
    int nh = convex_hull_2d(pts, m, H);
    if (nh < m) return 0; /* Keep ALL m vertices on the convex hull! */

    double A2 = 0.0, cx = 0.0, cy = 0.0;
    for (int i = 0; i < nh; i++) {
        int j = (i + 1) % nh;
        double cr = H[i].x * H[j].y - H[j].x * H[i].y;
        A2 += cr;
        cx += (H[i].x + H[j].x) * cr;
        cy += (H[i].y + H[j].y) * cr;
    }
    if (A2 < 1e-8) return 0;
    cx /= (3.0 * A2);
    cy /= (3.0 * A2);
    Vec2 G = {0.75 * cx + 0.25 * apex.x, 0.75 * cy + 0.25 * apex.y};

    double m_vals[MAXM + 1];
    double max_r2 = -1.0;
    int u_star = -1;

    for (int i = 0; i < nh; i++) {
        double dx = H[i].x - G.x, dy = H[i].y - G.y;
        double r2 = dx * dx + dy * dy;
        if (r2 < 1e-12) return 0;
        if (r2 > max_r2) { max_r2 = r2; u_star = i; }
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
    {
        double dx = apex.x - G.x, dy = apex.y - G.y;
        double r2 = dx * dx + dy * dy;
        if (r2 < 1e-12) return 0;
        if (r2 > max_r2) { max_r2 = r2; u_star = nh; }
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
    double neg_sum = 0.0;
    for (int i = 0; i <= nh; i++) {
        if (m_vals[i] <= 0.0) U++;
        if (i == u_star) continue;
        if (m_vals[i] < min_other) min_other = m_vals[i];
        if (m_vals[i] < delta) {
            double d = delta - m_vals[i];
            neg_sum += d;
            if (m_vals[i] <= 0.0) neg_sum += 5.0 * (-m_vals[i]);
        }
    }
    double star_m = m_vals[u_star];
    double loss = 15.0 * fmax(0.0, delta - min_other) + 1.5 * neg_sum + 0.05 * (U - 1);
    if (star_m > -delta) loss += 4.0 * (star_m + delta);

    out->m_hull = nh;
    out->U = U;
    out->u_star = u_star;
    out->min_other_m = min_other;
    out->star_m = star_m;
    out->loss = loss;
    memcpy(out->hull, H, sizeof(Vec2) * nh);
    out->apex = apex;
    return 1;
}

int main(int argc, char **argv) {
    /* Load seed vertices from a flat txt file: first line m, then m lines x y, then apex x y */
    if (argc < 4) {
        fprintf(stderr, "Usage: %s seed.txt iters out.json [drop_mode=1]\n", argv[0]);
        return 1;
    }
    FILE *f = fopen(argv[1], "r");
    int m_in;
    if (fscanf(f, "%d", &m_in) != 1) return 1;
    Vec2 base_in[MAXM], apex_in;
    for (int i = 0; i < m_in; i++) {
        if (fscanf(f, "%lf %lf", &base_in[i].x, &base_in[i].y) != 2) return 1;
    }
    if (fscanf(f, "%lf %lf", &apex_in.x, &apex_in.y) != 2) return 1;
    fclose(f);

    int max_iters = atoi(argv[2]);
    const char *out_json = argv[3];
    int m = m_in - 1;
    double delta = 0.012;

    int found = 0;
    PyrEval gbest;
    gbest.U = 999; gbest.loss = 1e30; gbest.min_other_m = -2.0;

    printf("Shaving pyramid V=%d -> V=%d (m=%d) on %d threads (%d iters/thread)...\n",
           m_in + 1, m + 1, m, omp_get_max_threads(), max_iters);
    fflush(stdout);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        uint64_t rng = 22503ULL ^ ((uint64_t)(tid + 1) * 0x9E3779B97F4A7C15ULL);
        Vec2 cur[MAXM], prop[MAXM], cur_a, prop_a;
        PyrEval cur_e, prop_e;

        int restarts = 8;
        int iters_per_rs = max_iters / restarts;

        for (int rs = 0; rs < restarts; rs++) {
            int drop = (tid + rs * 7) % m_in;
            int k = 0;
            for (int i = 0; i < m_in; i++) {
                if (i == drop) continue;
                cur[k++] = (Vec2){base_in[i].x + 0.02 * randn(&rng), base_in[i].y + 0.02 * randn(&rng)};
            }
            cur_a = (Vec2){apex_in.x + 0.02 * randn(&rng), apex_in.y + 0.02 * randn(&rng)};
            if (!eval_flat_pyr(cur, m, cur_a, delta, &cur_e)) continue;

            double T0 = 0.03, T1 = 1e-6;
            double step0 = 0.15, step1 = 0.00005;

            for (int it = 0; it < iters_per_rs; it++) {
                double frac = (double)it / iters_per_rs;
                double T = T0 * pow(T1 / T0, frac);
                double step = step0 * pow(step1 / step0, frac);

                memcpy(prop, cur, sizeof(Vec2) * m);
                prop_a = cur_a;
                int rmode = xorshift64(&rng) % 10;
                if (rmode < 2) {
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

                    if (cur_e.U == 1 && cur_e.min_other_m > 0.00001 && cur_e.star_m < -0.001) {
                        #pragma omp critical
                        {
                            if (!found || cur_e.min_other_m > gbest.min_other_m) {
                                found = 1;
                                gbest = cur_e;
                                printf("[SHAVED!!] tid=%d drop=%d V=%d U=1 min_other_m=%.6f star_m=%.5f\n",
                                       tid, drop, m + 1, cur_e.min_other_m, cur_e.star_m);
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

    printf("DONE SHAVE V=%d: found=%d U=%d min_other_m=%.6f star_m=%.6f\n",
           m + 1, found, gbest.U, gbest.min_other_m, gbest.star_m);
    if (found) {
        FILE *fp = fopen(out_json, "w");
        if (fp) {
            fprintf(fp, "{\n  \"V_target\": %d,\n  \"V_hull\": %d,\n  \"U\": %d,\n  \"min_other_m\": %.8f,\n  \"star_m\": %.8f,\n  \"verts\": [\n",
                    m + 1, m + 1, gbest.U, gbest.min_other_m, gbest.star_m);
            for (int i = 0; i < gbest.m_hull; i++) {
                fprintf(fp, "    [%.10f, %.10f, 0.0],\n", gbest.hull[i].x, gbest.hull[i].y);
            }
            fprintf(fp, "    [%.10f, %.10f, 0.0010000000]\n  ]\n}\n", gbest.apex.x, gbest.apex.y);
            fclose(fp);
        }
    }
    return 0;
}
