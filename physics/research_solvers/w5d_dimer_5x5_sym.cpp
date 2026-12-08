#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Exact 5x5 diagonal dimer transfer matrix with FULL 150-fold symmetry:
//   25 translations (x, y) -> (x+dx, y+dy) mod 5
//   6 S_3 symmetries of the 3 step vectors e0=(0,0), e1=(1,0), e2=(0,1):
//     Wait: the 6 permutations of {e0, e1, e2} act on Z_5^2 by:
//       - (x, y) -> (x, y)            [id]
//       - (x, y) -> (y, x)            [swap e1, e2]
//       - (x, y) -> (-x-y, x)         [cycle e0->e1->e2->e0? Check: (0,0)->(0,0), (1,0)->(-1,1), (0,1)->(-1,0) -> shift by (1,0): (0,0)->(1,0), (1,0)->(0,1), (0,1)->(0,0)!!]
//     YES! Up to a translation by (1,0) or (0,1), the linear maps
//       L_0 = [[1,0],[0,1]], L_1 = [[0,1],[1,0]],
//       L_2 = [[-1,-1],[1,0]], L_3 = [[0,1],[-1,-1]],
//       L_4 = [[1,0],[-1,-1]], L_5 = [[-1,-1],[0,1]]
//     map {e0, e1, e2} to a translate of {e0, e1, e2}, so they are EXACT automorphisms of the bipartite graph!
//     (Because shifting slice t+1 by a constant vector c is just a translation of slice t+1, which is in our translation group!)

static const int LIN[6][4] = {
    { 1,  0,  0,  1},
    { 0,  1,  1,  0},
    {-1, -1,  1,  0},
    { 0,  1, -1, -1},
    { 1,  0, -1, -1},
    {-1, -1,  0,  1}
};

void solve_5x5() {
    double t0 = omp_get_wtime();
    const int L = 5, M = 25;
    const uint32_t all_ones = (1u << M) - 1u;

    // Build all 150 symmetry permutations on 0..24
    vector<array<uint8_t, 25>> syms;
    for (int k = 0; k < 6; k++) {
        for (int dx = 0; dx < 5; dx++) {
            for (int dy = 0; dy < 5; dy++) {
                array<uint8_t, 25> p;
                for (int x = 0; x < 5; x++) {
                    for (int y = 0; y < 5; y++) {
                        int nx = ((LIN[k][0] * x + LIN[k][1] * y + dx) % 5 + 5) % 5;
                        int ny = ((LIN[k][2] * x + LIN[k][3] * y + dy) % 5 + 5) % 5;
                        p[x * 5 + y] = (uint8_t)(nx * 5 + ny);
                    }
                }
                syms.push_back(p);
            }
        }
    }
    // Neighbors of p = x*5 + y
    array<array<uint8_t, 3>, 25> nbrs;
    for (int x = 0; x < 5; x++) {
        for (int y = 0; y < 5; y++) {
            int p = x * 5 + y;
            nbrs[p] = {(uint8_t)p, (uint8_t)(((x + 1) % 5) * 5 + y), (uint8_t)(x * 5 + (y + 1) % 5)};
        }
    }

    // Generate all C(25, 12) = 5,200,300 masks of weight 12
    vector<int32_t> orb1(1 << 25, -1);
    vector<uint32_t> reps1;
    reps1.reserve(36000);

    uint32_t v = (1u << 12) - 1u;
    uint32_t limit = 1u << 25;
    while (v < limit) {
        if (orb1[v] == -1) {
            int32_t oid = (int32_t)reps1.size();
            reps1.push_back(v);
            for (const auto& p : syms) {
                uint32_t nm = 0, tmp = v;
                while (tmp) {
                    int bit = __builtin_ctz(tmp);
                    nm |= (1u << p[bit]);
                    tmp &= tmp - 1;
                }
                orb1[nm] = oid;
            }
        }
        uint32_t t = v | (v - 1);
        v = (t + 1) | (((~t & -~t) - 1) >> (__builtin_ctz(v) + 1));
    }
    int O = (int)reps1.size();
    printf("5x5 (M=25, m1=12): 5,200,300 states -> %d orbits (%.2fs)\n", O, omp_get_wtime() - t0);
    fflush(stdout);

    // Complement orbit lookup: for m2 = 13, orb2[msk] = orb1[all_ones ^ msk]!
    // Build sparse orbit matrices adj1 (m1=12 -> m2=13) and adj2 (m2=13 -> m1=12)
    // Wait: to make DP super fast, use flat sorted vector instead of unordered_map!
    auto build_row = [&](uint32_t msk, bool target_is_m2, vector<pair<int32_t, int32_t>>& out) {
        int elems[16], ne = 0;
        uint32_t tmp = msk;
        while (tmp) {
            elems[ne++] = __builtin_ctz(tmp);
            tmp &= tmp - 1;
        }
        vector<pair<uint32_t, int32_t>> dp, ndp;
        dp.reserve(256);
        ndp.reserve(512);
        dp.push_back({0u, 1});
        for (int i = 0; i < ne; i++) {
            auto [n0, n1, n2] = nbrs[elems[i]];
            uint32_t b0 = 1u << n0, b1 = 1u << n1, b2 = 1u << n2;
            ndp.clear();
            for (auto& [bm, cnt] : dp) {
                if (!(bm & b0)) ndp.push_back({bm | b0, cnt});
                if (!(bm & b1)) ndp.push_back({bm | b1, cnt});
                if (!(bm & b2)) ndp.push_back({bm | b2, cnt});
            }
            sort(ndp.begin(), ndp.end(), [](const auto& a, const auto& b){ return a.first < b.first; });
            dp.clear();
            for (auto& kv : ndp) {
                if (!dp.empty() && dp.back().first == kv.first) dp.back().second += kv.second;
                else dp.push_back(kv);
            }
        }
        // Map each bm to target orbit:
        // If msk has weight 12, bm has weight 12 -> ~bm has weight 13 -> orb2[~bm] = orb1[bm]!!
        // WAIT A SECOND! CHECK THAT!!
        // orb2[all_ones ^ bm] == orb1[all_ones ^ (all_ones ^ bm)] == orb1[bm]!!
        // And if msk has weight 13, bm has weight 13 -> ~bm has weight 12 -> orb1[~bm]!!
        vector<pair<int32_t, int32_t>> acc;
        acc.reserve(dp.size());
        if (target_is_m2) {
            for (auto& [bm, cnt] : dp) acc.push_back({orb1[bm], cnt});
        } else {
            for (auto& [bm, cnt] : dp) acc.push_back({orb1[all_ones ^ bm], cnt});
        }
        sort(acc.begin(), acc.end(), [](const auto& a, const auto& b){ return a.first < b.first; });
        out.clear();
        for (auto& kv : acc) {
            if (!out.empty() && out.back().first == kv.first) out.back().second += kv.second;
            else out.push_back(kv);
        }
    };

    double t1 = omp_get_wtime();
    vector<vector<pair<int32_t, int32_t>>> adj1(O), adj2(O);
    #pragma omp parallel for schedule(dynamic, 32)
    for (int i = 0; i < O; i++) {
        build_row(reps1[i], true, adj1[i]);
        build_row(all_ones ^ reps1[i], false, adj2[i]);
    }
    printf("Built adj1 & adj2 in %.2fs\n", omp_get_wtime() - t1);
    fflush(stdout);

    // Power iteration on adj1 * adj2!
    vector<double> vec(O, 1.0), w(O, 0.0), nv(O, 0.0);
    for (int it = 1; it <= 40; it++) {
        #pragma omp parallel for schedule(static)
        for (int i = 0; i < O; i++) {
            double s = 0.0;
            for (auto& [j, wt] : adj2[i]) s += wt * vec[j];
            w[i] = s;
        }
        double lo = 1e30, hi = 0.0, mx = 0.0;
        #pragma omp parallel for reduction(min:lo) reduction(max:hi,mx) schedule(static)
        for (int i = 0; i < O; i++) {
            double s = 0.0;
            for (auto& [j, wt] : adj1[i]) s += wt * w[j];
            nv[i] = s;
            double r = s / vec[i];
            if (r < lo) lo = r;
            if (r > hi) hi = r;
            if (s > mx) mx = s;
        }
        for (int i = 0; i < O; i++) vec[i] = nv[i] / mx;
        if (it <= 5 || it % 5 == 0 || (hi / lo - 1.0 < 1e-11)) {
            printf("  it=%2d: lo=%.10f, hi=%.10f\n", it, 0.5*log(lo)/M, 0.5*log(hi)/M);
            fflush(stdout);
        }
        if (hi / lo - 1.0 < 1e-11) break;
    }
    printf("Total time: %.2fs\n", omp_get_wtime() - t0);
}

int main() {
    omp_set_num_threads(48);
    solve_5x5();
    return 0;
}
