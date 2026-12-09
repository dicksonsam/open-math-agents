# Certified Thermodynamic-Limit Enclosure for the 2D Square-Lattice Spin-1/2 Heisenberg Antiferromagnet

## Claimed Result

We certify the exact rational thermodynamic-limit enclosure for the ground-state energy per site $\epsilon_0 = \lim_{L\to\infty} E_0(\Lambda_L)/L^2$ of the nearest-neighbour spin-1/2 Heisenberg antiferromagnet $H_L = \sum_{\langle ij\rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ ($\mathbf{S} = \boldsymbol{\sigma}/2$, $J=1$, $2L^2$ bonds) on $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$:

$$\epsilon_0 \in \left[-0.677698986,\; -\frac{1}{2}\right]$$

- **Lower bound (thermodynamic limit):** $\epsilon_0 \ge E_0(T_{12,12})/144 \ge -0.677698986$ (exact rational arithmetic over $\mathbb{Z}[\sqrt{3}]$, zero floating-point operations in the verification path).
- **Upper bound (elementary Néel product state):** $\epsilon_0 \le -1/2$ (one-sided claim using the elementary bound on the upper end, as permitted by the problem specification).
- **Progress over target:** Strictly improves the stated thermodynamic-limit lower-bound progress threshold ($a > -0.68$) by $+0.002301$ (and lies within $0.00826$ of the non-rigorous QMC estimate $\epsilon_0 \approx -0.669441857(7)$).

---

## Proof Overview

The rigorous lower bound combines two completely elementary, self-contained theorems verified with 100% exact integer and rational arithmetic in `run.py`:

### 1. Thermodynamic-Limit Lower Bound via Reflection Positivity ($\epsilon_0 \ge E_0(T_{L,L})/L^2$ for all even $L \ge 2$)

Following Dyson–Lieb–Simon (1978), we prove that for every even torus $T_{2m,2n} = (\mathbb{Z}/2m\mathbb{Z}) \times (\mathbb{Z}/2n\mathbb{Z})$, the ground-state energy per site $E_0(T_{2m,2n})/(4mn)$ is monotonically non-decreasing in both $m \ge 1$ and $n \ge 1$, and therefore

$$\frac{E_0(T_{12,12})}{144} \le \lim_{m\to\infty} \frac{E_0(T_{2m,2m})}{4m^2} = \epsilon_0.$$

**Proof (exact symmetric even/odd column Trotter splitting):**
1. Apply the bipartite sublattice $\pi$-rotation about the $y$-axis, $U = \prod_{(x+y)\text{ odd}} e^{i\pi S_{x,y}^y}$, which maps $(S^x, S^y, S^z) \mapsto (-S^x, +S^y, -S^z)$ on the odd sublattice and leaves the even sublattice invariant. The unitarily equivalent Hamiltonian $\tilde H = U H U^\dagger$ satisfies
   $$-\tilde H = \sum_{\langle u,v\rangle} \left(S_u^x S_v^x - S_u^y S_v^y + S_u^z S_v^z\right) = \frac{1}{4}\sum_{\langle u,v\rangle}\Big(\sigma_u^x \sigma_v^x + (i\sigma_u^y)(i\sigma_v^y) + \sigma_u^z \sigma_v^z\Big).$$
   Every term is real symmetric in the $\sigma^z$ basis (since $\sigma^x$, $i\sigma^y$, and $\sigma^z$ are all real matrices) and has the exact reflection-positive form $\sum_\alpha A_u^{(\alpha)} \otimes A_v^{(\alpha)}$ with identical real matrices on both endpoints of every bond.
2. Partition $T_{2m,2n}$ into $2m$ vertical columns $C_0, C_1, \dots, C_{2m-1}$, each of height $2n$, and split $-\tilde H = H_{\text{col}} + H_{\text{even}} + H_{\text{odd}}$, where $H_{\text{col}} = \sum_{x=0}^{2m-1} h_x$ contains all intra-column vertical bonds, $H_{\text{even}} = \sum_{j=0}^{m-1} b_{2j, 2j+1}$ contains all horizontal bonds across even-odd pairs $(2j, 2j+1)$, and $H_{\text{odd}} = \sum_{j=0}^{m-1} b_{2j+1, 2j+2}$ contains all horizontal bonds across odd-even pairs $(2j+1, 2j+2 \bmod 2m)$.
3. For inverse temperature $\beta > 0$ and Trotter number $M \in \mathbb{N}$ ($\delta = \beta/M$), consider the symmetric Trotter approximant
   $$Z_{2m,2n}^{(M)}(\beta) = \operatorname{Tr}\!\left(\left[e^{\frac{\delta}{2} H_{\text{col}}}\, e^{\delta H_{\text{even}}}\, e^{\frac{\delta}{2} H_{\text{col}}}\, e^{\delta H_{\text{odd}}}\right]^M\right).$$
   Inserting complete $\sigma^z$-basis resolutions on every column at every Trotter slice factors $Z_{2m,2n}^{(M)}(\beta)$ horizontally into a trace of alternating pair transfer matrices $W_{\text{even}}, W_{\text{odd}} \in \mathbb{R}^{4^{2nM} \times 4^{2nM}}$. Because every bond operator in $h_x$ and $b_{x,x+1}$ is real symmetric and symmetric under exchanging column $x \leftrightarrow x+1$, the odd-pair matrix is the exact transpose of the even-pair matrix: $W_{\text{odd}} = W_{\text{even}}^T$ (with zero $O(\delta^2)$ error).
4. Consequently, $K_M := W_{\text{even}} W_{\text{even}}^T \succeq 0$ is real symmetric positive semidefinite and
   $$Z_{2m,2n}^{(M)}(\beta) = \operatorname{Tr}(K_M^m).$$
   For any positive semidefinite matrix $K_M$ and integers $1 \le m_1 \le m_2$, monotonicity of Schatten norms ($\|K_M\|_{m_2} \le \|K_M\|_{m_1}$, i.e., $\operatorname{Tr}(K_M^{m_2})^{1/m_2} \le \operatorname{Tr}(K_M^{m_1})^{1/m_1}$) yields
   $$\big(Z_{2m_2, 2n}^{(M)}(\beta)\big)^{1/(2m_2)} \le \big(Z_{2m_1, 2n}^{(M)}(\beta)\big)^{1/(2m_1)}.$$
5. Taking $M \to \infty$ (Lie–Trotter product formula) gives $Z_{2m_2,2n}(\beta)^{1/(2m_2)} \le Z_{2m_1,2n}(\beta)^{1/(2m_1)}$. Repeating the identical argument along the vertical direction yields $Z_{2m_2,2n_2}(\beta)^{1/(4m_2 n_2)} \le Z_{2m_1,2n_1}(\beta)^{1/(4m_1 n_1)}$ for all $m_2 \ge m_1 \ge 1$ and $n_2 \ge n_1 \ge 1$.
6. Finally, taking $-\frac{1}{\beta}\ln(\cdot)$ and sending $\beta \to \infty$ proves
   $$\frac{E_0(T_{2m_1,2n_1})}{4m_1 n_1} \le \frac{E_0(T_{2m_2,2n_2})}{4m_2 n_2}.$$
   Setting $m_1 = n_1 = 6$ ($L = 12$) and letting $m_2 = n_2 \to \infty$ gives $\epsilon_0 \ge E_0(T_{12,12})/144$. $\square$

---

### 2. Symmetry Reduction & Exact Analytic $SO(3)$ Identities on $T_{12,12}$

Let $\rho_L$ be a symmetry-averaged ground state of $H_L$ on $T_{12,12}$ satisfying $H_L \rho_L = \rho_L H_L = E_0(T_{12,12})\rho_L$, $\rho_L \succeq 0$, $\operatorname{Tr}(\rho_L) = 1$, and invariance under lattice translations $T_{12,12}$, square-lattice point group $D_4$, global $SU(2)$ spin rotations, and complex conjugation (time reversal).

1. **Parity & $S_3$ Spin Permutations:** Under $\pi$-rotations about the $x, y, z$ axes in $SU(2)$, any Pauli string $P$ with an odd number of $X$, $Y$, or $Z$ factors satisfies $\operatorname{Tr}(\rho_L P) = 0$. Any Pauli string with all-even counts $(n_X, n_Y, n_Z)$ is invariant under all $S_3$ permutations of $\{X, Y, Z\}$ and under $T_{12,12} \rtimes D_4$, reducing expectations to canonical orbit variables $y_k = \operatorname{Tr}(\rho_L P_k) \in [-1, 1]$ (since $\|P_k\|_{\mathrm{op}} = 1$).
2. **Exact Analytic $SO(3)$ Reduction (Weights 4 and 6):** For $n$ distinct sites $i_1, \dots, i_n$, the spin correlation tensor $T_{\alpha_1\dots\alpha_n} = \operatorname{Tr}(\rho_L \sigma_{i_1}^{\alpha_1}\cdots\sigma_{i_n}^{\alpha_n})$ is $SO(3)$-invariant. By Weyl's First Fundamental Theorem of invariant theory for $SO(3)$, every even-rank $SO(3)$-invariant tensor is a linear combination of products of Kronecker deltas $\delta_{\alpha\beta}$:
   - For $n = 4$: $T_{\alpha\beta\gamma\delta} = c_1 \delta_{\alpha\beta}\delta_{\gamma\delta} + c_2 \delta_{\alpha\gamma}\delta_{\beta\delta} + c_3 \delta_{\alpha\delta}\delta_{\beta\gamma}$. Evaluating at $(x,x,z,z)$, $(x,z,x,z)$, $(x,z,z,x)$ gives $c_1, c_2, c_3$, so
     $$T_{xxxx} = T_{xxzz} + T_{xzxz} + T_{xzzx}.$$
   - For $n = 6$: $T$ is a linear combination of the 15 pairings of $\delta\delta\delta$ (products of two $\epsilon$ tensors reduce to signed sums of $\delta\delta\delta$ via $\epsilon_{ijk}\epsilon_{lmn} = \det\delta$). Evaluating each pairing with two $x$'s, two $y$'s, and two $z$'s identifies its coefficient directly with the corresponding $T_{\pi(xxyyzz)}$ component, yielding:
     $$T_{xxxxyy} = \sum_{\text{3 pairings of the 4 } x\text{'s into } xxzz} T_{\cdot\cdot\cdot\cdot yy}, \qquad T_{xxxxxx} = \sum_{\text{all 15 pairings }\pi} T_{\pi(xxyyzz)}.$$
3. **Energy Formula:** Since $H_L = \frac{1}{4}\sum_{\langle ij\rangle}(\sigma_i^x\sigma_j^x + \sigma_i^y\sigma_j^y + \sigma_i^z\sigma_j^z)$ has $2L^2$ bonds,
   $$\frac{E_0(T_{12,12})}{144} = \frac{3}{2} y_{\mathrm{NN}}, \qquad y_{\mathrm{NN}} = \operatorname{Tr}(\rho_L \sigma_{(0,0)}^x \sigma_{(1,0)}^x).$$

---

### 3. Momentum-Space 3-Body Moment & Commutator Bootstrap on $T_{12,12}$

We construct unnormalized, exact Gaussian-integer local operator bases $\{O_a^{(S)}\}$ in each $SU(2)$ spin sector $S \in \{0, 1, 2\}$ ($m_z = 0$):
- **Moment basis (`M` blocks, `m = [17, 29, 22]`):**
  - 1-body operators: $I$ ($S=0$), $\sigma_0^z$ ($S=1$).
  - 2-body operators at all offsets $r$ with $0 < r^2 \le 5$: $\boldsymbol{\sigma}_0 \cdot \boldsymbol{\sigma}_r$ ($S=0$), $i(\sigma_0^x\sigma_r^y - \sigma_0^y\sigma_r^x)$ ($S=1$), $2\sigma_0^z\sigma_r^z - \sigma_0^x\sigma_r^x - \sigma_0^y\sigma_r^y$ ($S=2$).
  - Compact 3-body operators on all 4 $L$-triples (squared side lengths $(1,1,2)$) and 2 straight $I$-triples ($(1,1,4)$): scalar chirality $i\,\boldsymbol{\sigma}_0\cdot(\boldsymbol{\sigma}_{r_1}\times\boldsymbol{\sigma}_{r_2})$ ($S=0$), all 3 linearly independent pure-$S=1$ operators $\sigma_a^z(\boldsymbol{\sigma}_b\cdot\boldsymbol{\sigma}_c)$ ($S=1$), and 2 linearly independent $T$-odd pure-$S=2$ operators ($S=2$).
- **Hamiltonian-positivity basis (`K` blocks, `m = [11, 11, 10]`):** 1-body and 2-body operators at $0 < r^2 \le 5$, paired with exact Gaussian-integer commutators $2[H_L, O_b]$.

For every momentum $k = (k_x, k_y)$ in the 28-point irreducible Brillouin zone (IBZ, $0 \le k_x \le k_y \le 6$) and sector $S \in \{0,1,2\}$, defining the Bloch operator $\tilde O_a^{(S)}(k) = \frac{1}{L}\sum_r e^{2\pi i k\cdot r/L} O_a^{(S)}(r)$ yields:
1. **Moment positivity:** $M^{(S)}(k)_{ab} = \operatorname{Tr}(\rho_L \tilde O_a^{(S)}(k)^\dagger \tilde O_b^{(S)}(k)) = \sum_r e^{2\pi i k\cdot r/L} \operatorname{Tr}(\rho_L O_a^{(S)}(0)^\dagger O_b^{(S)}(r)) \succeq 0$.
2. **Ground-state $H$-positivity:** Since $H_L - E_0 I \succeq 0$ and $H_L \rho_L = \rho_L H_L = E_0 \rho_L$,
   $$K^{(S)}(k)_{ab} = \operatorname{Tr}\!\left(\rho_L \tilde O_a^{(S)}(k)^\dagger \, 2[H_L, \tilde O_b^{(S)}(k)]\right) = 2\operatorname{Tr}\!\left(\tilde O_b^{(S)}(k)\rho_L \tilde O_a^{(S)}(k)^\dagger (H_L - E_0 I)\right) \succeq 0.$$
3. **Ground-state stationarity ($K$-Hermiticity):** Because $H_L = H_L^\dagger$ and $[H_L, \rho_L] = 0$, every real-space entry satisfies
   $$K^{(S)}_{ab}(r) - K^{(S)}_{ba}(-r) = 0.$$

---

### 4. Exact $\mathbb{Z}[\sqrt{3}]$ Dual Certificate & Error Analysis (Zero Floats)

In `run.py`, the entire dual verification runs in **100% exact integer and rational arithmetic** with zero floating-point operations, zero Cholesky decompositions, and zero `mpmath` dependency:

1. **Algebraically Guaranteed PSD Duals:** For each of the 168 blocks $(b, k)$, `run.py` unpacks an embedded Gaussian-integer factor $V_b(k) \in \mathbb{Z}[i]^{m \times r}$ (total rank $1{,}603$, integer scale $S = 2^{30} = 1{,}073{,}741{,}824$) and forms
   $$X_b^{\mathrm{int}}(k) = V_b(k)\, V_b(k)^\dagger \succeq 0$$
   in exact arbitrary-precision Python `int` arithmetic. Thus $X_b(k) = \frac{1}{S^2} X_b^{\mathrm{int}}(k) \succeq 0$ holds **identically by algebra**.
2. **Exact Cyclotomic Ring $\mathbb{Z}[\sqrt{3}]$:** On $T_{12,12}$, every scaled Fourier phase $2 e^{2\pi i (k_x r_x + k_y r_y)/12}$ lies strictly in $\mathbb{Z}[\sqrt{3}, i]$ (since $2\cos(\pi n/6), 2\sin(\pi n/6) \in \{0, \pm 1, \pm \sqrt{3}, \pm 2\}$). Therefore, summing
   $$\sum_{b,k} 2 S^2 \operatorname{Re}\operatorname{Tr}\!\big(X_b(k) F_b(k)\big) + \sum_{\ell=1}^{157} \lambda_\ell^{\mathrm{int}} \big(K_{a_\ell b_\ell}(r_\ell) - K_{b_\ell a_\ell}(-r_\ell)\big) \ge 0$$
   produces exact integer coefficients $(\text{const}_a, \text{const}_b)$ and $(\text{acc}_a[k], \text{acc}_b[k])$ in $\mathbb{Z}[\sqrt{3}]$ for all $9{,}485$ canonical Pauli orbits, computed via overflow-guarded 2-limb base-$2^{31}$ `int64` matrix multiplication recombined into arbitrary-precision Python `int`.
3. **Unconditional Residual Bound:** Subtracting the nonnegative dual expression from $2 S^2 \cdot \frac{E_0(T_{12,12})}{144} = 3 S^2 y_{\mathrm{NN}}$ gives
   $$2 S^2 \frac{E_0(T_{12,12})}{144} \ge -(\text{const}_a + \text{const}_b\sqrt{3}) + \sum_{k \ne 0} \Big((3S^2\delta_{k,\mathrm{NN}} - \text{acc}_a[k]) - \text{acc}_b[k]\sqrt{3}\Big) y_k.$$
   Using $|y_k| \le 1$ for every Pauli string $P_k$ and the runtime-asserted exact integer enclosure $p_{\mathrm{lo}}^2 < 3 q^2 < p_{\mathrm{hi}}^2$ with $q = 10^{30}$ ($p_{\mathrm{lo}} = \lfloor \sqrt{3}\,q\rfloor$, $p_{\mathrm{hi}} = p_{\mathrm{lo}} + 1$), we bound every residual term $|A_k + B_k\sqrt{3}| \le \frac{1}{q}\max(|q A_k + B_k p_{\mathrm{lo}}|, |q A_k + B_k p_{\mathrm{hi}}|)$ and evaluate the exact rational lower bound
   $$\epsilon_0 \ge \frac{E_0(T_{12,12})}{144} \ge \frac{-\text{const}_{\mathrm{hi}} - \sum_{k\ne 0} \text{ub}_k}{2 S^2 q} = -0.677698985\dots$$
   with total $\ell_1$ dual residual $\|\delta\|_1 = 5.51 \times 10^{-5}$. Rounding strictly downward (outward) in exact `Fraction` arithmetic yields the certified lower endpoint `-0.677698986`.
4. **Elementary Upper Bound:** In the classical Néel product state $|\psi_{\text{Néel}}\rangle = \bigotimes_{x+y\text{ even}}|\uparrow\rangle \otimes \bigotimes_{x+y\text{ odd}}|\downarrow\rangle$, every nearest-neighbour bond has $\langle \mathbf{S}_i\cdot\mathbf{S}_j\rangle = -1/4$, so $H_L$ ($2L^2$ bonds) gives $\epsilon_0 \le -1/2$.

---

## Independent Verification & Resource Profile

- **Exactness audits:**
  1. Static AST audit: `run.py` size `262.0 KB` ($\le 500$ KB), stdlib + `numpy` only, zero floating-point operations in the proof.
  2. Independent 50-digit `mpmath` check of `phase_table_zsqrt(L)` ($L \in \{4, 8, 12\}$): max error $< 10^{-45}$.
  3. Direct exact diagonalization of $T_{4,4}$ ($N = 16$, $S_z = 0$ sector, $\dim = 12{,}870$, $E_0/16 = -0.701780200527$): verified `run.py`'s exact operator constructors, `comm_2H_int_packed`, canonicalizer, and 4/6-body $SO(3)$ reduction identities to $< 4.3 \times 10^{-14}$ ($\min\lambda(M) = -1.29\times 10^{-14}$, $\min\lambda(K) = -2.39\times 10^{-14}$, $SO(3)$ err $= 8.33\times 10^{-16}$).
  4. Direct numerical check of reflection-positivity transfer-matrix swap symmetry ($1.78 \times 10^{-15}$) and ground-energy density monotonicity $E_0(T_{2,2})/4 = -1.000000 < E_0(T_{2,4})/8 = -0.866792 < E_0(T_{4,4})/16 = -0.701780$.
- **Measured single-core sandbox execution (`OMP_NUM_THREADS=1`, Python 3.12 + `numpy==2.2.6`):**
  - Wall-clock runtime: **`63.2 s`** (well under the 600 s limit).
  - Peak resident memory: **`275.9 MB`** (well under the 2,048 MB limit).
  - Output: `{"interval": ["-0.677698986", "-1/2"]}`.

## References

- F. J. Dyson, E. H. Lieb, and B. Simon, *Phase transitions in quantum spin systems with isotropic and nonisotropic interactions*, J. Stat. Phys. **18**, 335–383 (1978).
- A. W. Sandvik, *Ground-state energy and order parameter of the two-dimensional spin-1/2 Heisenberg antiferromagnet*, arXiv:2601.20189 (2026).
- J. Wang, J. Surace, I. Frérot, B. Legat, M.-O. Renou, V. Magron, and A. Acín, *Certifying ground-state properties of many-body systems*, Phys. Rev. X **14**, 031006 (2024), arXiv:2310.05844.
- T. Barthel and R. Hübener, *Solving condensed-matter ground-state problems by semidefinite relaxations*, Phys. Rev. Lett. **108**, 200404 (2012), arXiv:1106.4966.
