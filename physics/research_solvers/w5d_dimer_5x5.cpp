#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Exact row-by-row strip transfer matrix for L x L diagonal slice of Z^3 dimers!
// Slice t has L rows of L sites. Site (r, c) in slice t connects to:
//   (r, c), (r, (c+1)%L), ((r+1)%L, c) in slice t+1.
// We compute (P V)[A] = sum_B P(A, B) V[B] for all A of weight m1, B of weight m1,
// where A = unmatched sites in slice t, B = matched sites in slice t+1!
// Then the 1-step operator on unmatched sets is:
//   (T_step V)[A] = (P V_comp)[A] where V_comp[B] = V[~B]!
// For L=5 (M=25): m1=12, m2=13. We apply P_{13} then P_{12}!

struct RowStep {
    uint8_t u_r;
    uint8_t c_out;
    uint8_t v_r;
    uint8_t cnt;
};

// Build exact single-row transition table for width L (L <= 5):
// For fixed c_in in 0..(1<<L)-1, list all (u_r, c_out, v_r, cnt) such that
// matching u_r given c_in already occupied in row r produces final row mask v_r and carry c_out to row r+1!
vector<vector<RowStep>> build_row_table(int L) {
    int S = 1 << L;
    vector<vector<RowStep>> tbl(S);
    for (int c_in = 0; c_in < S; c_in++) {
        // Count (u_r, c_out, v_r)
        // Map (u_r, c_out, v_r) -> count
        map<tuple<int,int,int>, int> mp;
        for (int u_r = 0; u_r < S; u_r++) {
            // Enumerate matchings of bits in u_r
            int bits[8], nb = 0;
            for (int c = 0; c < L; c++) if ((u_r >> c) & 1) bits[nb++] = c;
            // Recursive DFS over bits[0..nb-1]
            function<void(int, int, int)> dfs = [&](int idx, int v_mask, int c_out) {
                if (idx == nb) {
                    mp[{u_r, c_out, v_mask}]++;
                    return;
                }
                int c = bits[idx];
                int b0 = 1 << c;
                int b1 = 1 << ((c + 1) % L);
                // Option 1: match to (r, c)
                if (!(v_mask & b0)) dfs(idx + 1, v_mask | b0, c_out);
                // Option 2: match to (r, (c+1)%L)
                if (!(v_mask & b1)) dfs(idx + 1, v_mask | b1, c_out);
                // Option 3: match to (r+1, c) -> sets bit c of c_out
                if (!(c_out & b0)) dfs(idx + 1, v_mask, c_out | b0);
            };
            dfs(0, c_in, 0);
        }
        for (auto& [key, cnt] : mp) {
            auto [u_r, c_out, v_r] = key;
            tbl[c_in].push_back({(uint8_t)u_r, (uint8_t)c_out, (uint8_t)v_r, (uint8_t)cnt});
        }
    }
    return tbl;
}

// Re-index row table by (c_in, c_out) -> list of (u_r, v_r, cnt) for ultra-fast contraction!
// Wait: even better! Contract row by row:
// Start with W0[c0, v0, v1, ..., v_{L-1}] = V[v0, ..., v_{L-1}] (for fixed c0 = carry from row L-1 into row 0!)
// For r = 0 .. L-1:
//   Input tensor has shape (S_cin, S^{L-1}) where the L-1 row dims are (u_0..u_{r-1}, v_{r+1}..v_{L-1}) and we contract (c_in, v_r) -> (c_out, u_r)!
//   Wait: at r = 0: c_in is FIXED = c0! So we contract v_0 -> (u_0, c_1):
//     W1[u_0, c_1, v_1, ..., v_{L-1}] = sum_{v_0} M[c0, u_0, c_1, v_0] * V[v_0, v_1, ..., v_{L-1}]
//   At r = 1 .. L-2: contract (c_r, v_r) -> (u_r, c_{r+1}):
//     W_{r+1}[u_0..u_r, c_{r+1}, v_{r+1}..v_{L-1}] = sum_{c_r, v_r} M[c_r, u_r, c_{r+1}, v_r] * W_r[...]
//   At r = L-1: c_{L} MUST equal c0! Contract (c_{L-1}, v_{L-1}) -> u_{L-1} with c_out == c0:
//     out[u_0..u_{L-1}] += sum_{c_{L-1}, v_{L-1}} M[c_{L-1}, u_{L-1}, c0, v_{L-1}] * W_{L-1}[...]

void run_LxL(int L, int n_iters) {
    double t0 = omp_get_wtime();
    int M = L * L;
    int S = 1 << L;
    size_t N = 1ULL << M;
    uint32_t all_ones = (1u << M) - 1u;

    auto tbl = build_row_table(L);
    // Group tbl for each step:
    // Step 0 (fixed c0): by_c0[c0] = list of (u0, c1, v0, cnt)
    // Middle step: by_mid = list of (c_in, u_r, c_out, v_r, cnt) grouped by (u_r, c_out)
    // Last step (fixed c0): by_last[c0] = list of (c_in, u_last, v_last, cnt)
    struct MidEntry { uint8_t c_in, v_r, cnt; };
    vector<vector<MidEntry>> mid_by_uc(S * S);
    for (int c_in = 0; c_in < S; c_in++) {
        for (auto& st : tbl[c_in]) {
            mid_by_uc[st.u_r * S + st.c_out].push_back({(uint8_t)c_in, st.v_r, st.cnt});
        }
    }
    vector<vector<vector<pair<uint8_t, uint8_t>>>> first_by_c0_uc(S, vector<vector<pair<uint8_t, uint8_t>>>(S * S));
    for (int c0 = 0; c0 < S; c0++) {
        for (auto& st : tbl[c0]) {
            first_by_c0_uc[c0][st.u_r * S + st.c_out].push_back({st.v_r, st.cnt});
        }
    }
    vector<vector<vector<MidEntry>>> last_by_c0_u(S, vector<vector<MidEntry>>(S));
    for (int c_in = 0; c_in < S; c_in++) {
        for (auto& st : tbl[c_in]) {
            last_by_c0_u[st.c_out][st.u_r].push_back({(uint8_t)c_in, st.v_r, st.cnt});
        }
    }

    // Apply P to V (full 2^M vector, only weight m is nonzero):
    // Notice intermediate tensor W has size S * N (for L=5: 32 * 33M = 1B doubles = 8 GB — fits easily in 1 TiB RAM!)
    // Actually we only need 1 thread-local slice per c0, or parallelize over the batch dimension!
    // Even better: for L=5, S*N = 1B floats? No, let's check:
    // At step r, W has L+1 dimensions of size S: (u_0..u_{r-1}, c_r, v_r..v_{L-1}) -> size S^(L+1) = 32^6 = 1B!
    // Wait: we can keep only weight-valid states? No, we have 1 TiB RAM, and with 32 threads we can do
    // 32 values of c0? Wait: 32 threads x 8 GB = 256 GB (still fits in 1 TiB!), OR better:
    // parallelize INSIDE each c0 over the S^(L-1) = 32^4 = 1,048,576 batch elements (uses ONLY 8 GB * 2 = 16 GB RAM!!)!
    size_t batch = N / S; // S^(L-1)
    vector<double> W_a(S * N, 0.0), W_b(S * N, 0.0);

    auto apply_P = [&](const vector<double>& V, vector<double>& out) {
        fill(out.begin(), out.end(), 0.0);
        // Layout of W at step r (1 <= r <= L-1):
        //   prefix p in 0..S^r-1 = (u_0..u_{r-1})
        //   c_r in 0..S-1
        //   suffix q in 0..S^(L-r)-1 = (v_r..v_{L-1})
        // Index = ((p * S + c_r) * S^(L-r)) + q  -> wait: for step r, we contract (c_r, v_r) which are ADJACENT!
        // Look at that index:
        //   p = u_0..u_{r-1}  (size P_sz = S^r)
        //   c_r in 0..S-1
        //   v_r in 0..S-1
        //   q = v_{r+1}..v_{L-1} (size Q_sz = S^(L-r-1))
        // So W[p, c_r, v_r, q] has contiguous inner dim q!
        // And output W_next[p, u_r, c_{r+1}, q] ALSO has contiguous inner dim q!
        // That means EVERY step is a clean inner-vector AXPY over q (perfect SIMD + OpenMP over p)!!
        for (int c0 = 0; c0 < S; c0++) {
            // Step 0: V[v0, q] -> W_a[u0, c1, q] where q has size S^(L-1) = batch
            #pragma omp parallel for schedule(static)
            for (int uc = 0; uc < S * S; uc++) {
                double* dst = &W_a[(size_t)uc * batch];
                auto& lst = first_by_c0_uc[c0][uc];
                if (lst.empty()) {
                    memset(dst, 0, batch * sizeof(double));
                } else {
                    auto [v0, cnt0] = lst[0];
                    const double* src0 = &V[(size_t)v0 * batch];
                    if (cnt0 == 1) memcpy(dst, src0, batch * sizeof(double));
                    else for (size_t q = 0; q < batch; q++) dst[q] = cnt0 * src0[q];
                    for (size_t k = 1; k < lst.size(); k++) {
                        auto [v_k, cnt_k] = lst[k];
                        const double* src = &V[(size_t)v_k * batch];
                        if (cnt_k == 1) {
                            for (size_t q = 0; q < batch; q++) dst[q] += src[q];
                        } else {
                            for (size_t q = 0; q < batch; q++) dst[q] += cnt_k * src[q];
                        }
                    }
                }
            }
            // Middle steps r = 1 .. L-2
            vector<double>* cur = &W_a;
            vector<double>* nxt = &W_b;
            for (int r = 1; r <= L - 2; r++) {
                size_t P_sz = 1ULL << (r * L);
                size_t Q_sz = 1ULL << ((L - 1 - r) * L);
                #pragma omp parallel for schedule(static)
                for (size_t p = 0; p < P_sz; p++) {
                    const double* base_in = &(*cur)[p * S * S * Q_sz];
                    double* base_out = &(*nxt)[p * S * S * Q_sz];
                    for (int uc = 0; uc < S * S; uc++) {
                        double* dst = base_out + (size_t)uc * Q_sz;
                        auto& lst = mid_by_uc[uc];
                        if (lst.empty()) {
                            memset(dst, 0, Q_sz * sizeof(double));
                        } else {
                            auto& e0 = lst[0];
                            const double* src0 = base_in + ((size_t)e0.c_in * S + e0.v_r) * Q_sz;
                            if (e0.cnt == 1) memcpy(dst, src0, Q_sz * sizeof(double));
                            else for (size_t q = 0; q < Q_sz; q++) dst[q] = e0.cnt * src0[q];
                            for (size_t k = 1; k < lst.size(); k++) {
                                auto& ek = lst[k];
                                const double* src = base_in + ((size_t)ek.c_in * S + ek.v_r) * Q_sz;
                                if (ek.cnt == 1) {
                                    for (size_t q = 0; q < Q_sz; q++) dst[q] += src[q];
                                } else {
                                    for (size_t q = 0; q < Q_sz; q++) dst[q] += ek.cnt * src[q];
                                }
                            }
                        }
                    }
                }
                swap(cur, nxt);
            }
            // Last step r = L-1: P_sz = S^(L-1) = batch, Q_sz = 1!
            // cur[p, c_{L-1}, v_{L-1}] -> out[p, u_{L-1}] += ...
            #pragma omp parallel for schedule(static)
            for (size_t p = 0; p < batch; p++) {
                const double* base_in = &(*cur)[p * S * S];
                double* base_out = &out[p * S];
                for (int u_last = 0; u_last < S; u_last++) {
                    double acc = 0.0;
                    for (auto& ek : last_by_c0_u[c0][u_last]) {
                        acc += ek.cnt * base_in[ek.c_in * S + ek.v_r];
                    }
                    base_out[u_last] += acc;
                }
            }
        }
    };

    // Power iteration on sector m1 = M / 2!
    int m1 = M / 2;
    int m2 = M - m1;
    vector<double> V(N, 0.0), V_comp(N, 0.0), NV(N, 0.0);
    #pragma omp parallel for schedule(static)
    for (size_t s = 0; s < N; s++) {
        if (__builtin_popcountll(s) == m1) V[s] = 1.0;
    }

    for (int it = 1; it <= n_iters; it++) {
        double ti = omp_get_wtime();
        if (m1 == m2) {
            #pragma omp parallel for schedule(static)
            for (size_t s = 0; s < N; s++) V_comp[s] = V[all_ones ^ s];
            apply_P(V_comp, NV);
            double lo = 1e30, hi = 0.0, mx = 0.0;
            #pragma omp parallel for reduction(min:lo) reduction(max:hi,mx)
            for (size_t s = 0; s < N; s++) {
                if (__builtin_popcountll(s) == m1) {
                    double r = NV[s] / V[s];
                    if (r < lo) lo = r;
                    if (r > hi) hi = r;
                    if (NV[s] > mx) mx = NV[s];
                }
            }
            #pragma omp parallel for schedule(static)
            for (size_t s = 0; s < N; s++) V[s] = (__builtin_popcountll(s) == m1) ? (NV[s] / mx) : 0.0;
            printf("[%dx%d] it=%2d: lo=%.8f, hi=%.8f (%.2fs)\n", L, L, it, log(lo)/M, log(hi)/M, omp_get_wtime()-ti);
            fflush(stdout);
            if (hi / lo - 1.0 < 1e-10) break;
        } else {
            // 2-step: V (weight m1) -> V_comp (weight m2) -> W (weight m2) -> W_comp (weight m1) -> NV (weight m1)
            #pragma omp parallel for schedule(static)
            for (size_t s = 0; s < N; s++) V_comp[s] = V[all_ones ^ s];
            apply_P(V_comp, NV); // NV has weight m2
            #pragma omp parallel for schedule(static)
            for (size_t s = 0; s < N; s++) V_comp[s] = NV[all_ones ^ s]; // V_comp has weight m1
            apply_P(V_comp, NV); // NV has weight m1
            double lo = 1e30, hi = 0.0, mx = 0.0;
            #pragma omp parallel for reduction(min:lo) reduction(max:hi,mx)
            for (size_t s = 0; s < N; s++) {
                if (__builtin_popcountll(s) == m1) {
                    double r = NV[s] / V[s];
                    if (r < lo) lo = r;
                    if (r > hi) hi = r;
                    if (NV[s] > mx) mx = NV[s];
                }
            }
            #pragma omp parallel for schedule(static)
            for (size_t s = 0; s < N; s++) V[s] = (__builtin_popcountll(s) == m1) ? (NV[s] / mx) : 0.0;
            printf("[%dx%d] it=%2d: lo=%.8f, hi=%.8f (%.2fs)\n", L, L, it, 0.5*log(lo)/M, 0.5*log(hi)/M, omp_get_wtime()-ti);
            fflush(stdout);
            if (hi / lo - 1.0 < 1e-10) break;
        }
    }
    printf("[%dx%d] Total: %.2fs\n", L, L, omp_get_wtime() - t0);
}

int main() {
    omp_set_num_threads(32);
    run_LxL(4, 15);
    run_LxL(5, 10);
    return 0;
}
