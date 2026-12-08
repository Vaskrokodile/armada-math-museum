#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Build periodic quotient Q = Z^2 / <v1, v2> where v1=(a,b), v2=(c,d).
// Edges from slice t to slice t+1: p -> p, p + (1,0), p + (0,1) mod Lambda.
struct LatticeQ {
    int M;
    vector<array<int, 3>> nbrs;
    vector<vector<int>> trans; // translation permutations (size M)
};

LatticeQ build_quotient(int a, int b, int c, int d) {
    int det = abs(a * d - b * c);
    // Enumerate points by BFS from (0,0) mod <v1, v2>
    // Solve (x, y) = u*(a,b) + w*(c,d) in Z^2:
    // Use HNF of [[a, b], [c, d]]!
    // Simple: compute row-HNF of 2x2 matrix [[a,b],[c,d]]:
    // [[h00, h01], [0, h11]] with h00*h11 = det, 0 <= h01 < h11.
    // Standard: g = gcd(a, c); actually let's find canonical coset rep directly:
    // Every (x, y) is equivalent to (x', y') with 0 <= y' < h11, 0 <= x' < h00?
    // Let's reduce column 1 (second coord) to 0 in row 0? Easier: reduce col 0 to 0 in row 1!
    int r00 = a, r01 = b, r10 = c, r11 = d;
    while (r10 != 0) {
        int q = r00 / r10;
        int t0 = r00 - q * r10, t1 = r01 - q * r11;
        r00 = r10; r01 = r11;
        r10 = t0;  r11 = t1;
    }
    if (r00 < 0) { r00 = -r00; r01 = -r01; }
    if (r11 < 0) { r11 = -r11; }
    // Reduce r01 mod r11
    int q = (int)floor((double)r01 / r11);
    r01 -= q * r11;
    assert(r00 * r11 == det);

    auto canon = [&](int x, int y) -> int {
        int qx = (int)floor((double)x / r00);
        x -= qx * r00;
        y -= qx * r01;
        int qy = (int)floor((double)y / r11);
        y -= qy * r11;
        return x * r11 + y;
    };

    LatticeQ Q;
    Q.M = det;
    Q.nbrs.resize(det);
    Q.trans.resize(det, vector<int>(det));
    for (int x = 0; x < r00; x++) {
        for (int y = 0; y < r11; y++) {
            int p = x * r11 + y;
            Q.nbrs[p] = {canon(x, y), canon(x + 1, y), canon(x, y + 1)};
            for (int dx = 0; dx < r00; dx++) {
                for (int dy = 0; dy < r11; dy++) {
                    int g = dx * r11 + dy;
                    Q.trans[g][p] = canon(x + dx, y + dy);
                }
            }
        }
    }
    return Q;
}

// Compute spectral radius of the dominant sector (m = M/2) using translation-orbit compression!
void eval_quotient(const string& name, int a, int b, int c, int d) {
    double t0 = omp_get_wtime();
    LatticeQ Q = build_quotient(a, b, c, d);
    int M = Q.M;
    int m1 = M / 2;
    int m2 = M - m1;
    uint32_t all_ones = (1u << M) - 1u;

    // Generate all masks of weight m1 (and m2 if m1 != m2)
    auto gen_masks = [&](int m) {
        vector<uint32_t> masks;
        uint32_t v = (1u << m) - 1u;
        uint32_t limit = 1u << M;
        while (v < limit) {
            masks.push_back(v);
            uint32_t t = v | (v - 1);
            v = (t + 1) | (((~t & -~t) - 1) >> (__builtin_ctz(v) + 1));
        }
        return masks;
    };

    auto masks1 = gen_masks(m1);
    int N1 = (int)masks1.size();

    // Map mask -> orbit id under translations Q.trans
    // Fast lookup via array of size 1<<M
    vector<int> orb1(1 << M, -1);
    vector<uint32_t> reps1;
    vector<int> orb_sz1;
    for (uint32_t msk : masks1) {
        if (orb1[msk] != -1) continue;
        int oid = (int)reps1.size();
        reps1.push_back(msk);
        int sz = 0;
        for (int g = 0; g < M; g++) {
            uint32_t nm = 0;
            uint32_t tmp = msk;
            while (tmp) {
                int bit = __builtin_ctz(tmp);
                nm |= (1u << Q.trans[g][bit]);
                tmp &= tmp - 1;
            }
            if (orb1[nm] == -1) {
                orb1[nm] = oid;
                sz++;
            }
        }
        orb_sz1.push_back(sz);
    }
    int O1 = (int)reps1.size();

    // Build sparse orbit matrix P_orb: for each rep u in reps1, count matchings to each orbit in m1
    // Note: if m1 == m2, 1-step operator is A[oid(u), oid(~v)] = sum_{v in orbit} P(u, v)
    auto apply_P_rep = [&](uint32_t msk, const vector<int>& target_orb, vector<pair<int, int>>& out) {
        int elems[32], ne = 0;
        uint32_t tmp = msk;
        while (tmp) {
            elems[ne++] = __builtin_ctz(tmp);
            tmp &= tmp - 1;
        }
        // DP over elems
        unordered_map<uint32_t, int> dp, ndp;
        dp.reserve(64);
        dp[0] = 1;
        for (int i = 0; i < ne; i++) {
            auto [n0, n1, n2] = Q.nbrs[elems[i]];
            uint32_t b0 = 1u << n0, b1 = 1u << n1, b2 = 1u << n2;
            ndp.clear();
            ndp.reserve(dp.size() * 2 + 4);
            for (auto& [bm, cnt] : dp) {
                if (!(bm & b0)) ndp[bm | b0] += cnt;
                if (b1 != b0 && !(bm & b1)) ndp[bm | b1] += cnt;
                if (b2 != b0 && b2 != b1 && !(bm & b2)) ndp[bm | b2] += cnt;
            }
            dp.swap(ndp);
        }
        unordered_map<int, int> acc;
        for (auto& [bm, cnt] : dp) {
            acc[target_orb[all_ones ^ bm]] += cnt;
        }
        out.assign(acc.begin(), acc.end());
    };

    if (m1 == m2) {
        vector<vector<pair<int, int>>> adj(O1);
        #pragma omp parallel for schedule(dynamic, 16)
        for (int i = 0; i < O1; i++) {
            apply_P_rep(reps1[i], orb1, adj[i]);
        }
        vector<double> v(O1, 1.0), nv(O1, 0.0);
        double hi = 0, lo = 0;
        for (int it = 0; it < 60; it++) {
            lo = 1e30; hi = 0;
            for (int i = 0; i < O1; i++) {
                double s = 0;
                for (auto& [j, w] : adj[i]) s += w * v[j];
                nv[i] = s;
                double r = s / v[i];
                if (r < lo) lo = r;
                if (r > hi) hi = r;
            }
            double mx = *max_element(nv.begin(), nv.end());
            for (int i = 0; i < O1; i++) v[i] = nv[i] / mx;
            if (hi / lo - 1.0 < 1e-11) break;
        }
        double l3 = log(hi) / M;
        printf("%-14s (M=%2d, O=%5d): l3 <= %.8f (%.2fs)\n", name.c_str(), M, O1, l3, omp_get_wtime() - t0);
        fflush(stdout);
    } else {
        // m2 = M - m1: complement of masks1!
        // Notice: orb2[~msk] = orb1[msk]! So reps2[i] = all_ones ^ reps1[i]!
        vector<int> orb2(1 << M, -1);
        vector<uint32_t> reps2(O1);
        for (int i = 0; i < O1; i++) reps2[i] = all_ones ^ reps1[i];
        for (uint32_t msk : masks1) orb2[all_ones ^ msk] = orb1[msk];

        vector<vector<pair<int, int>>> adj1(O1), adj2(O1);
        #pragma omp parallel for schedule(dynamic, 16)
        for (int i = 0; i < O1; i++) {
            apply_P_rep(reps1[i], orb2, adj1[i]);
            apply_P_rep(reps2[i], orb1, adj2[i]);
        }
        vector<double> v(O1, 1.0), w(O1, 0.0), nv(O1, 0.0);
        double hi = 0, lo = 0;
        for (int it = 0; it < 60; it++) {
            for (int i = 0; i < O1; i++) {
                double s = 0;
                for (auto& [j, wt] : adj2[i]) s += wt * v[j];
                w[i] = s;
            }
            lo = 1e30; hi = 0;
            for (int i = 0; i < O1; i++) {
                double s = 0;
                for (auto& [j, wt] : adj1[i]) s += wt * w[j];
                nv[i] = s;
                double r = s / v[i];
                if (r < lo) lo = r;
                if (r > hi) hi = r;
            }
            double mx = *max_element(nv.begin(), nv.end());
            for (int i = 0; i < O1; i++) v[i] = nv[i] / mx;
            if (hi / lo - 1.0 < 1e-11) break;
        }
        double l3 = 0.5 * log(hi) / M;
        printf("%-14s (M=%2d, O=%5d): l3 <= %.8f (%.2fs)\n", name.c_str(), M, O1, l3, omp_get_wtime() - t0);
        fflush(stdout);
    }
}

int main() {
    omp_set_num_threads(32);
    eval_quotient("3x4", 3, 0, 0, 4);
    eval_quotient("Eis(3,1) M=13", 3, 1, -1, 4);
    eval_quotient("4x4", 4, 0, 0, 4);
    eval_quotient("Eis(3,2) M=19", 3, 2, -2, 5);
    eval_quotient("4x5", 4, 0, 0, 5);
    eval_quotient("Eis(4,1) M=21", 4, 1, -1, 5);
    eval_quotient("Twisted M=22", 4, 2, -3, 4);
    eval_quotient("4x6 M=24", 4, 0, 0, 6);
    return 0;
}
