# Certified Enclosure for the Spin-1/2 Triangular-Lattice Heisenberg Antiferromagnet

## Summary

We certify a two-sided rigorous thermodynamic-limit enclosure for the ground-state energy per site
$$e_0 = \lim_{L \to \infty} \frac{E_0(\Lambda_L)}{L^2}$$
of the spin-1/2 nearest-neighbour Heisenberg antiferromagnet on the $L \times L$ periodic triangular lattice $\Lambda_L$ ($3 L^2$ bonds, $J = 1$, $\mathbf{S}_i = \frac{1}{2}\boldsymbol{\sigma}_i$):
$$H_L = \sum_{\langle i, j \rangle \in E(\Lambda_L)} \mathbf{S}_i \cdot \mathbf{S}_j.$$

| Bound | This submission (`claim.json`) | `run.py` certified output | Prior published literature |
| :--- | ---: | ---: | ---: |
| **Lower bound** ($e_0 \ge a$) | **`-0.572625`** | `-0.5726226` | `-0.64135` (21-site triangle) |
| **Upper bound** ($e_0 \le b$) | **`-0.543665`** | `-0.5436839` | `-0.51804` (open $12\times 12$ MPS) |
| **Enclosure width** ($b - a$) | **`0.028960`** | `0.0289387` | `0.12331` |

Both endpoints strictly improve upon the prior proved literature bounds (`+0.0687` lower, `-0.0256` upper; width reduced by $4.26\times$) and enclose all modern numerical estimates ($e_0 \approx -0.5502(4)$ from series expansion and $-0.5503(8)$ from DMRG).

---

## 1. Certified Lower Bound ($e_0 \ge -0.5726226$)

### 1.1 Exact $p6m$-Averaged Cluster Operator Identity

Using the exact spin-1/2 swap identity $P_{ij} = 2\,\mathbf{S}_i \cdot \mathbf{S}_j + \frac{1}{2} I$ ($P_{ij}^2 = I$), the global Hamiltonian on any periodic triangular torus $\Lambda_L$ satisfies
$$\sum_{\langle i, j \rangle \in E(\Lambda_L)} P_{ij} = 2 H_L + \frac{3}{2} L^2 I.$$

Let $C_{18} \subset \mathbb{Z}^2$ be the centrosymmetric 18-site, 39-bond cluster `C18_4554` (four horizontal rows of lengths 4, 5, 5, 4):
$$C_{18} = \{(u,0): 1\le u\le 4\} \cup \{(u,1): 0\le u\le 4\} \cup \{(u,2): 0\le u\le 4\} \cup \{(u,3): 0\le u\le 3\}.$$
Its point-group automorphism group is $\operatorname{Aut}(C_{18}) = C_2 = \{I, \iota\}$ of order 2, where $\iota(u,v) = (4-u, 3-v)$ is 180-degree inversion. Every $SU(2)$-invariant operator on $C_{18}$ is a real linear combination of disjoint-pair spin-swap products $P_w = \prod_{(a,b)\in w} P_{ab}$. We construct a $C_2$-invariant cluster operator
$$M = \sum_{a=1}^{6600} w_a \sum_{w \in \operatorname{Orb}_{C_2}(w_a)} P_w, \qquad w_a = \frac{n_a}{2{,}000{,}000} \in \mathbb{Q},$$
spanning all 2-body pairs, all disjoint 4-body pairs, and all disjoint nearest-neighbour 6-body triples inside $C_{18}$ ($6{,}600$ active orbits; $n_a \in \mathbb{Z}$ stored losslessly as compressed base85 inside `run.py`).

Let $\mathcal{G} = \{I, R_{60}, R_{120}, \sigma, R_{60}\sigma, R_{120}\sigma\}$ be a set of six coset representatives of $D_6 / C_2$, and define the point-group averaged operator
$$\overline{M} = \frac{1}{6} \sum_{g \in \mathcal{G}} g(M).$$
Each rotated/reflected image $g(M)$ is unitarily equivalent to $M$ (site relabeling), so $\lambda_{\min}(g(M)) = \lambda_{\min}(M)$ identically. Across all $g \in \mathcal{G}$, the maximum coordinate span of $g(C_{18})$ in $(u,v)$ is $5$, so for every torus size $L \ge 2 \cdot 5 + 1 = 11$, no image $g(C_{18})$ wraps around $\Lambda_L$ and translation equivalence on $\Lambda_L$ coincides with translation equivalence on $\mathbb{Z}^2$.

In exact `fractions.Fraction` arithmetic, `run.py` sums $\frac{1}{6} w_a$ over all $(g, w)$ grouped by translation-canonical representative across all $10{,}943$ classes and asserts:
- Each of the three nearest-neighbour bond directions $\{(0,0),(1,0)\}$, $\{(0,0),(0,1)\}$, $\{(0,0),(1,-1)\}$ has exact coefficient `Fraction(1)`.
- Every other 2-body, 4-body, and 6-body translation class has exact coefficient `Fraction(0)`.

Consequently, for every $L \ge 11$,
$$\sum_{x \in \Lambda_L} \tau_x(\overline{M}) = \sum_{\langle i,j \rangle \in E(\Lambda_L)} P_{ij} = 2 H_L + \frac{3}{2} L^2 I,$$
and Weyl's inequality immediately yields
$$\frac{E_0(\Lambda_L)}{L^2} \ge \frac{1}{2} \lambda_{\min}(M) - \frac{3}{4} \qquad (\forall L \ge 11), \qquad\implies\qquad e_0 \ge \frac{1}{2} \lambda_{\min}(M) - \frac{3}{4}.$$

### 1.2 Exact $SU(2)$ Completeness & $C_2 \times \mathbb{Z}_2$ Block Diagonalization

Because $M$ is a real linear combination of spin-swap products, $[M, \mathbf{S}_{\mathrm{tot}}] = 0$. Since $N = 18$ is even, every irreducible representation of $SU(2)$ appearing in $(\mathbb{C}^2)^{\otimes 18}$ has integer total spin $S \in \{0, 1, \dots, 9\}$, and every integer-spin irrep contains a unique $S_z = 0$ weight vector. Therefore every distinct eigenvalue of $M$ on the full $2^{18} = 262{,}144$-dimensional Hilbert space occurs in the $S_z = 0$ sector of dimension $D = \binom{18}{9} = 48{,}620$:
$$\lambda_{\min}\!\left(M\big|_{\mathcal{H}_{2^{18}}}\right) = \lambda_{\min}\!\left(M\big|_{S_z = 0}\right).$$

On $S_z = 0$, the commuting involutions $C_2$ (site inversion $\iota$) and $X$ (global spin flip $s \mapsto (2^{18}-1) \oplus s$) commute with $M$ and partition the $48{,}620$ bitstrings into disjoint orbits of sizes 2 and 4. Taking the exact orthonormal character basis $Q = [Q_{++}, Q_{+-}, Q_{-+}, Q_{--}]$ ($Q^T Q = I_{48620}$) block-diagonalizes $M|_{S_z=0}$ into four real symmetric blocks of dimensions $(12{,}283,\, 12{,}027,\, 12{,}027,\, 12{,}283)$, summing to $48{,}620$. Because $C_2 \times \mathbb{Z}_2$ is abelian, every basis state belongs to at most one column of each block ($\max_k = 1$) with exact entries in $\{0, \pm \frac{1}{2}, \pm \frac{1}{\sqrt{2}}\}$, and for each orbit $a$ the projection satisfies $Q_\chi^T (\sum_{w \in \operatorname{Orb}(w_a)} P_w) Q_\chi = |\operatorname{Orb}(w_a)|\, Q_\chi^T P_{w_a} Q_\chi$.

### 1.3 Rigorous Blocked Cholesky & Higham Floating-Point Error Analysis

For exact rational shift $\lambda = \frac{354{,}755}{1{,}000{,}000}$, we certify $H_\chi^{\text{exact}} = Q_\chi^T (M - \lambda I) Q_\chi \succeq -\epsilon_\chi I$ on each of the four blocks sequentially inside a single reusable $12{,}283 \times 12{,}283$ `float64` buffer (`1.21 GB`). Because every individual swap word $P_w$ commutes with global spin flip $X$ ($[P_w, X] = 0$), every column of $Q_\chi$ pairs identically under $X$ (machine-verified at runtime across all columns of all four blocks), allowing exact lower-triangle assembly from the canonical half-space $s < X(s)$ with exact factor $2.0$ (zero IEEE-754 rounding error) via a shared swap prefix tree:

1. **Rational-to-float64 conversion error ($\epsilon_{\text{conv}}$)**: Since $\|P_w\|_2 = 1$,
   $$\|M^{\text{exact}} - M^{\text{f64}}\|_2 \le \sum_a \operatorname{olen}_a \left|\operatorname{Fraction}(\mathrm{fl}(w_a)) - w_a\right| + |\mathrm{fl}(\lambda) - \lambda|,$$
   computed directly in exact `Fraction` arithmetic.
2. **Entrywise matrix-assembly rounding error ($\epsilon_{\text{asm}}$)**: Each state $i$ appears in at most one column of $Q_\chi$ with $|(Q_\chi)_{ic}| \le 1/\sqrt{2}$, while each column of $|Q_\chi|$ has $\ell_1$-norm at most $4 \cdot \frac{1}{2} = 2$. Since $\|P_w\|_1 = 1$, every word satisfies $\||Q_\chi|^T P_w |Q_\chi|\|_\infty = \||Q_\chi|^T P_w |Q_\chi|\|_1 \le \frac{1}{\sqrt{2}} \cdot 2 = \sqrt{2}$. By Higham's IEEE-754 summation bound (unit roundoff $u = 2^{-53}$) with at most $4 K_{\text{nz}} + 16$ floating-point operations per entry,
   $$\|\hat{H}_\chi - H_\chi^{\text{f64}}\|_2 \le \|\hat{H}_\chi - H_\chi^{\text{f64}}\|_\infty \le \gamma_{4K_{\text{nz}}+16}\!\left(|\lambda| + \sqrt{2}\sum_a \operatorname{olen}_a |w_a|\right), \qquad \gamma_m = \frac{m u}{1 - m u},$$
   plus $\epsilon_Q = 4 u (|\lambda| + \sum_a \operatorname{olen}_a |w_a|)$ for the floating-point rounding of $1/\sqrt{2}$ in size-2 orbits.
3. **Single-buffer full-strip blocked in-place Cholesky & exact block-panel residual bound ($\epsilon_{\text{chol}}$)**: We first compute $\|\hat{H}_\chi\|_F$ from the lower triangle and then run blocked in-place lower-triangular Cholesky (`blk = 512`, $N_{\text{blk}} = \lceil d / 512 \rceil = 24$) with full-strip `dgemm` Schur-complement updates. At every step $K$, we explicitly measure the exact Frobenius residuals $\hat{R}_{KK} = \mathrm{fl}(\hat{L}_{KK}\hat{L}_{KK}^T - \hat{S}^{(K)}_{KK})$ on each $b \times b$ diagonal block and $\hat{R}_{IK} = \mathrm{fl}(\hat{L}_{IK}\hat{L}_{KK}^T - \hat{S}^{(K)}_{IK})$ on each $(d - j_2) \times b$ panel ($\hat{\eta}_{\text{blk}} = \sqrt{\sum_K \|\hat{R}_{KK}\|_F^2 + 2\sum_{I>K} \|\hat{R}_{IK}\|_F^2} < 10^{-13}$ on all 4 blocks), so neither `dpotrf` nor `dgesv` is trusted without explicit residual verification. Across the $K \le N_{\text{blk}}$ Schur updates of inner dimension $b \le 512$, Higham's IEEE-754 inner-product and subtraction lemmas give entrywise
   $$\left|(\hat{L}\hat{L}^T - \hat{H}_\chi)_{ik}\right| \le |\hat{R}_{ik}| + \gamma_{N_{\text{blk}}+4} |(\hat{H}_\chi)_{ik}| + \gamma_{b + N_{\text{blk}} + 4} \sum_{p=0}^{d-1} |\hat{L}_{ip}| |\hat{L}_{kp}|.$$
   Taking Frobenius norms and applying Cauchy-Schwarz ($\|\,|\hat{L}||\hat{L}|^T\,\|_F \le \sum_i \|\hat{L}_{i,:}\|_2^2 = \|\hat{L}\|_F^2$) with $\hat{L}\hat{L}^T \succeq 0$ identically in exact real arithmetic yields
   $$\lambda_{\min}(H_\chi^{\text{exact}}) \ge -\left(\epsilon_{\text{conv}} + \epsilon_{\text{asm}} + \epsilon_Q + (1 + 10^{-10})\bigl(\hat{\eta}_{\text{blk}} + \gamma_{N_{\text{blk}}+4}\|\hat{H}_\chi\|_F + \gamma_{b+N_{\text{blk}}+4}\|\hat{L}\|_F^2\bigr)\right) \ge -8.42 \times 10^{-10}.$$

Taking the worst-case bound over all four blocks certifies $\lambda_{\min}(M) \ge \lambda - 8.42 \times 10^{-10}$, giving
$$e_0 \ge \frac{1}{2}(\lambda - 8.42 \times 10^{-10}) - \frac{3}{4} = -0.5726225004 > -0.5726226.$$

---

## 2. Certified Upper Bound ($e_0 \le -0.5436839$)

### 2.1 Exact $120^\circ$ Twisted Frame & Strip MPS + Seam Unitary Variational Family

On any periodic triangular torus $\Lambda_L$ with $3 \mid L$, the local spin rotation
$$U_{\text{tw}} = \bigotimes_{(u,v) \in \Lambda_L} \exp\!\left(-i \frac{2\pi}{3}(u - v)\, S_{(u,v)}^y\right)$$
is unitary and maps $H_L$ to an exactly real, translation-invariant Hamiltonian $\tilde{H}_L = U_{\text{tw}}^\dagger H_L U_{\text{tw}}$ whose two-site bond terms are
$$h_\pm = -\frac{1}{2}(S^x \otimes S^x + S^z \otimes S^z) + S^y \otimes S^y \pm \frac{\sqrt{3}}{2}(S^x \otimes S^z - S^z \otimes S^x),$$
with $h_+$ along $(1,0)$ and $h_-$ along $(0,1)$ and $(1,-1)$.

We tile the $y$-direction with identical infinite strips of width $W = 8$ represented by a real, 1-column-periodic matrix product state (MPS) of bond dimension $\chi = 512$ generated deterministically by $C_2 \cdot Z$-symmetric Polar VUMPS (`chi = 16 -> 32 -> 64` in `float64`, `128 -> 256 -> 512` in `float32`, exploiting the exact spatial-inversion + local-$\sigma^z$ symmetry of the $W=8$ strip Hamiltonian), followed by two passes of independent exact `float64` Cholesky right-canonicalization. We explicitly measure:
- Right-canonical isometry error: $d_{\mathrm{rc},2} = \max_{0 \le y < W} \left\|\sum_{s=0}^1 B_y^s (B_y^s)^T - I_\chi\right\|_2 \approx 5.9 \times 10^{-15}$.
- Fixed-point density matrix $\rho_0 = \rho_0^T$ ($\operatorname{tr}\rho_0 = 1$), certified strictly positive definite via Cholesky ($\|\rho_0 - L_\rho L_\rho^T\|_F \approx 7.7 \times 10^{-17}$), with exact SVD trace-norm residual $\epsilon_{\mathrm{fp},1} = \|\mathcal{E}_R(\rho_0) - \rho_0\|_1 \approx 8.7 \times 10^{-15}$, where $\mathcal{E}_R(X) = \mathcal{E}_{W-1}\circ\cdots\circ\mathcal{E}_0(X)$ and $\mathcal{E}_y(X) = \sum_{s=0}^1 (B_y^s)^T X B_y^s$.

Across every seam separating adjacent $W = 8$ strips, we apply a translation-invariant 4-row unitary circuit $U_{\text{seam}}$ composed of six real orthogonal $SO(4)$ gates $U_g = (I_4 - A_g)^{-1}(I_4 + A_g)$ (Cayley transform of skew-symmetric $A_g$ built from 36 exact rationals $p_k \in 10^{-5}\mathbb{Z}$, verified $\|U_g^T U_g - I_4\|_F < 10^{-15}$): four staggered seam layers $U_0, U_1, U_2, U_3$ on the two boundary rows plus two post-seam entanglers $U_4, U_5$ coupling each boundary row to its adjacent interior row (`Depth-4 + V_post`). All 14 affected bonds per column have finite causal cones supported on at most 7 sites per strip (12 qubits total) and are evaluated via prefix/suffix-cached, transpose-symmetric low-RAM 3-piece Meet-in-the-Middle reduced density matrices and exact partial traces.

### 2.2 Gap-Free Finite-$K$ Periodic CPTP Variational Error Bound

Let $G_y = \sum_{s=0}^1 B_y^s (B_y^s)^T = V_{B_y} V_{B_y}^T$ where $V_{B_y} = [B_y^0, B_y^1] \in \mathbb{R}^{\chi \times 2\chi}$. The nearest exact co-isometry $V_{A_y} = G_y^{-1/2} V_{B_y}$ satisfies $V_{A_y} V_{A_y}^T = I_\chi$ identically, so each site map $\tilde{\mathcal{E}}_y(X) = \sum_s (A_y^s)^T X A_y^s$ is **strictly completely positive and trace-preserving (CPTP)**, and $\|V_{A_y} - V_{B_y}\|_2 = \|I - G_y^{1/2}\|_2 \le d_{\mathrm{rc},2}$. For any normalized density matrix $\sigma$,
$$\|\tilde{\mathcal{E}}_y(\sigma) - \mathcal{E}_y(\sigma)\|_1 \le (\|V_{A_y}\|_2 + \|V_{B_y}\|_2)\|V_{A_y} - V_{B_y}\|_2 \le (1 + \sqrt{1 + d_{\mathrm{rc},2}})\, d_{\mathrm{rc},2} \le 2.2\, d_{\mathrm{rc},2},$$
so telescoping across one $W$-site column (using $\|\tilde{\mathcal{E}}_y\|_{1\to 1} = 1$ and $\|\mathcal{E}_y\|_{1\to 1} \le 1 + d_{\mathrm{rc},2}$) gives the exact CPTP fixed-point drift bound
$$\|\tilde{\mathcal{E}}_R(\rho_0) - \rho_0\|_1 \le \hat{\epsilon}_{\mathrm{fp}} := \epsilon_{\mathrm{fp},1} + 2.2\, W\, d_{\mathrm{rc},2}(1 + d_{\mathrm{rc},2})^W + 10^{-12},$$
where $10^{-12}$ conservatively encloses `float64` contraction and SVD rounding of $\epsilon_{\mathrm{fp},1}$.

Now consider the exact physical sequence of periodic tori $\Lambda_{L_m}$ with $L_m = m \cdot \operatorname{lcm}(3, W, K)$ ($m \to \infty$). Tile $\Lambda_{L_m}$ into $L_m/W$ strips vertically and $L_m/K$ blocks of $K$ columns horizontally. On each $K$-column strip segment, define the **exact normalized physical density matrix** $\sigma_K$ generated by the exact CPTP maps $\tilde{\mathcal{E}}_y$ initialized with $\rho_0 \succ 0$ ($\operatorname{tr}\rho_0 = 1$) on the left virtual bond and traced with $I_\chi$ on the right virtual bond. Take the tensor product over all segments and apply the exact unitary seam gates $U_{\text{seam}}$ on all columns inside each $K$-column block except a 6-column buffer around the inter-block cut (so seam gates never cross inter-block cuts, and the full global state is an exact unit-trace physical density matrix on $\Lambda_{L_m}$):

1. **Boundary cut penalty**: At most 6 columns per $K$-column block have bonds affected by the cut. Since each Heisenberg bond $h_b$ has spectrum $\{-\frac{3}{4}, +\frac{1}{4}\}$ (total range $1$) and there are $3 W$ bonds per column, the worst-case boundary energy shift per site is at most $\frac{6 \cdot 3 W}{K W} = \frac{18}{K}$.
2. **Interior CPTP drift**: For every interior column $c \in \{0, \dots, K-1\}$, CPTP contractivity yields $\|\tilde{\mathcal{E}}_R^c(\rho_0) - \rho_0\|_1 \le c\,\hat{\epsilon}_{\mathrm{fp}}$. For any causal cone spanning two adjacent strips, tensor-product subadditivity and unitary invariance under $U_{\text{seam}}$ give trace-norm deviation $\le 2 c\,\hat{\epsilon}_{\mathrm{fp}}$, averaging to $\le K \hat{\epsilon}_{\mathrm{fp}}$ across the block. Since $\|h_b + \frac{1}{4} I\|_2 = \frac{1}{2}$, any two unit-trace states satisfy $|\operatorname{tr}(h_b(\sigma - \tau))| \le \frac{1}{2}\|\sigma - \tau\|_1$, giving an average per-site drift of at most $3 \cdot \frac{1}{2} \cdot K \hat{\epsilon}_{\mathrm{fp}} = \frac{3}{2} K \hat{\epsilon}_{\mathrm{fp}}$.
3. **Optimal $K$ & local rounding**: Minimizing $\frac{18}{K} + \frac{3}{2} K \hat{\epsilon}_{\mathrm{fp}}$ over $K$ (at $K \approx \sqrt{12 / \hat{\epsilon}_{\mathrm{fp}}} \approx 3.3 \times 10^6$) gives the closed-form margin
   $$\delta_{\mathrm{CPTP}} = 2\sqrt{27\,\hat{\epsilon}_{\mathrm{fp}}} = 6\sqrt{3\,\hat{\epsilon}_{\mathrm{fp}}} \approx 1.10 \times 10^{-5}.$$
   Adding $\delta_{\mathrm{loc}} = 3(80\, d_{\mathrm{rc},2} + 32\,\max_g \|U_g^T U_g - I_4\|_F + 2\max_r |\operatorname{tr}(\rho_r) - 1| + 10^{-10}) < 3.1 \times 10^{-10}$ for local RDM/gate contraction and rounding yields the completely gap-free certified upper bound
   $$e_0 \le e_{\mathrm{val}} + \delta_{\mathrm{CPTP}} + \delta_{\mathrm{loc}} = -0.54369486 + 1.10 \times 10^{-5} = -0.54368390 < -0.5436839.$$

To guard against tiny cross-platform BLAS differences between ARM64 and x86_64 during the deterministic VUMPS stage, `claim.json` claims the outward-padded interval `["-0.572625", "-0.543665"]`.

---

## 3. Verification & Resource Budget

- **Dependencies**: Pure Python 3.12 standard library + `numpy==2.2.6` (zero `scipy`, zero `ctypes`, zero network/process imports).
- **Measured 1-core replay** (`python3 -I run.py`, `OPENBLAS_NUM_THREADS=1`):
  - Upper bound certification: `~44 s` on ARM64 (`~7.4k` FP32 GFLOPs + `~1.7k` FP64 GFLOPs)
  - Lower bound certification: `~60 s` on ARM64 (`0.4 s` exact `Fraction` identity + four `12k` blocked in-place Cholesky blocks, `2.85k` FP64 GFLOPs total)
  - Total wall time: **`~104 s`** on ARM64 (`~350 s` projected on single-core x86_64 OpenBLAS, well under the 600 s CI limit)
  - Live working memory: **`<= 1.6 GB`** (`1.73 GB` macOS `ru_maxrss`; UB frees all buffers before LB allocates its single reusable `1.21 GB` block matrix, well under the 2 GB CI Docker limit).
- **Artifact size**: `run.py` is `82.1 KB` (all three files combined `< 100 KB`).
