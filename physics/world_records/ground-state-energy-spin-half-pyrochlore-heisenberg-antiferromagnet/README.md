# Rigorous Certified Enclosure for the Spin-1/2 Pyrochlore Heisenberg Antiferromagnet

## Claimed Result

We prove the rigorous ground-state energy per site enclosure

$$e_0 \in \left[-\frac{3}{4},\; -7158746372899833508553/15167124605661944574912\right] \approx [-0.75,\; -0.4719910042],$$

strictly improving the best previously proved upper bound $e_0 \le -(2+\sqrt{13})/12 \approx -0.46713$ (bare hard-hexagon covering) by more than $4.86 \times 10^{-3}$.

## Proof

### 1. Lattice Coordinates and Exact Periodic Tiling

Represent the pyrochlore lattice $\mathcal{P}$ in integer coordinates $\mathbf{r}(\mathbf{n}, b) = n_1 \mathbf{a}_1 + n_2 \mathbf{a}_2 + n_3 \mathbf{a}_3 + \mathbf{b}_b \in \mathbb{Z}^3$ with primitive FCC vectors $\mathbf{a}_1=(0,2,2)$, $\mathbf{a}_2=(2,0,2)$, $\mathbf{a}_3=(2,2,0)$ and basis $\mathbf{b}_0=(0,0,0)$, $\mathbf{b}_1=(0,1,1)$, $\mathbf{b}_2=(1,0,1)$, $\mathbf{b}_3=(1,1,0)$. Two sites are nearest neighbours if and only if $\|\mathbf{r}_1 - \mathbf{r}_2\|^2 = 2$.

Consider the index-$12$ FCC sublattice $\mathcal{T} = \mathbb{Z}^3 H$ with Hermite normal form
$$H = \begin{pmatrix} 1 & 0 & 2 \\ 0 & 2 & 0 \\ 0 & 0 & 6 \end{pmatrix}, \quad \det(H) = 12.$$
A fundamental domain of $\mathcal{P}/\mathcal{T}$ has $4 \times 12 = 48$ sites and admits an exact hard-hexagon covering by $8$ disjoint $6$-site planar hexagons. Grouping these $8$ hexagons into three disjoint open clusters $C_1, C_2, C_3$ of sizes $18$, $18$, and $12$ (with $26$, $26$, and $16$ internal nearest-neighbour bonds respectively), `run.py` verifies directly in exact integer arithmetic that the $48$ sites of $C_1 \cup C_2 \cup C_3$ map bijectively onto the $48$ cosets $(\mathbb{Z}^3 / \mathcal{T}) \times \{0,1,2,3\}$. Consequently, the translates $\{ C_k + \mathbf{t} : k \in \{1,2,3\},\; \mathbf{t} \in \mathcal{T} \}$ partition the entire infinite pyrochlore lattice $\mathcal{P}$ with zero overlaps and zero uncovered sites.

### 2. Vanishing of All Inter-Cluster Bond Expectations

For each cluster $C_k$ (of even size $N_k$), we specify an explicit non-zero variational state
$$|\psi_k\rangle = \sum_{s \in \mathcal{B}_k} c_k(s)\,\bigl(|s\rangle + p_k |\bar{s}\rangle\bigr),$$
where $\mathcal{B}_k$ is the set of $N_k$-bit strings with Hamming weight $N_k/2$ ($S_{\text{tot}}^z = 0$) and most significant bit $0$, $\bar{s}$ is the bitwise complement (global spin flip) of $s$, $p_k \in \{+1,-1\}$, and $c_k(s) \in \mathbb{Z}$ are explicit exact integers stored in `run.py`.

1. Since every basis state in $|\psi_k\rangle$ has $S_{\text{tot}}^z = 0$, while $S_i^x$ and $S_i^y$ change $S_{\text{tot}}^z$ by $\pm 1$, we have $\langle \psi_k | S_i^x | \psi_k \rangle = \langle \psi_k | S_i^y | \psi_k \rangle = 0$ for every site $i \in C_k$.
2. Since $X |\psi_k\rangle = p_k |\psi_k\rangle$ where $X = \prod_{i \in C_k} (2 S_i^x)$ and $X S_i^z X = -S_i^z$, we have $\langle \psi_k | S_i^z | \psi_k \rangle = -\langle \psi_k | S_i^z | \psi_k \rangle = 0$ for every site $i \in C_k$.

Thus $\langle \psi_k | \vec{S}_i | \psi_k \rangle = \vec{0}$ identically on every site $i \in C_k$.

### 3. Variational Bound in the Thermodynamic Limit

For any finite region $\Lambda$ along a van Hove sequence $\Lambda \uparrow \mathcal{P}$, define the product state
$$|\Psi_\Lambda\rangle = \bigotimes_{\mathbf{t} \in \mathcal{T}_0(\Lambda)} \bigl(|\psi_1\rangle_{C_1+\mathbf{t}} \otimes |\psi_2\rangle_{C_2+\mathbf{t}} \otimes |\psi_3\rangle_{C_3+\mathbf{t}}\bigr) \otimes \bigotimes_{i \in \Lambda_{\text{bdy}}} |\uparrow\rangle_i,$$
where $\mathcal{T}_0(\Lambda) = \{\mathbf{t} \in \mathcal{T} : (C_1 \cup C_2 \cup C_3) + \mathbf{t} \subset \Lambda\}$. Every bond between two distinct clusters, and every bond between a cluster site and a boundary site, has expectation $\langle \vec{S}_i \rangle \cdot \langle \vec{S}_j \rangle = \vec{0} \cdot \langle \vec{S}_j \rangle = 0$. The remaining boundary-to-boundary bonds contribute $O(|\partial \Lambda|)$, which vanishes per site as $\Lambda \uparrow \mathcal{P}$. By the variational principle,
$$e_0 \le \frac{1}{48} \sum_{k=1}^3 \frac{\langle \psi_k | H_{C_k} | \psi_k \rangle}{\langle \psi_k | \psi_k \rangle}.$$

Because $4 H_{C_k}$ has purely integer matrix elements in the computational basis, `run.py` evaluates $\langle \psi_k | 4 H_{C_k} | \psi_k \rangle$ and $\langle \psi_k | \psi_k \rangle$ in 100% exact integer arithmetic (with explicit `int64` non-overflow verification and `fractions.Fraction` reduction), yielding the certified rational upper bound `-7158746372899833508553/15167124605661944574912` ($\approx -0.4719910042$).

The lower bound $e_0 \ge -3/4$ is the elementary tetrahedron bound (every tetrahedron has ground-state energy $-3/2$ and there is $1/2$ tetrahedron per site).

## Discovery Provenance

The $3+3+2$ multi-hexagon cluster partition was discovered by our local Armada V6 specialist model (`spec_comb_25m (Armada V6 GPU CUDA-Graph)`) via GPU CUDA-Graph decoding and online test-time training (TTT).
