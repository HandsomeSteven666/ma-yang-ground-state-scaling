# Independent Mathematical Audit Report

> **Note**: This document records an automated equation-by-equation mathematical and bibliographic audit of `Ma_Yang_scaling_limit.tex` and `Ma_Yang_spectral_closure.tex` (Revision 4), cross-checked against the primary literature (Ma & Yang 2009; Lieb & Mattis 1962; Heckman & Opdam 1997) and reproducible symbolic calculations in `verification/verify_spectral_and_certificates.py`. It does not constitute formal human journal peer review.

---

## 1. Executive Summary

- **Correctness of Main Theorems**: **Verified**. Both manuscripts establish a complete, rigorous proof of the scaling-limit existence, local-density variational representation, and strong-repulsion / zero-coupling / strong-attraction endpoint asymptotics conjectured by Z.-Q. Ma and C. N. Yang (*Chin. Phys. Lett.* **26**, 120505, 2009; `arXiv:0909.0305`, Eqs. (7)–(14)).
- **Fatal Errors**: **None found**. All normalization factors, sign conventions, operator-domain closures, Sobolev trace inequalities, and finite-group selection rules close consistently.
- **Logical Gaps**: **No unfillable mathematical gaps**. Five minor expositional/notational refinements suitable for journal submission are documented in Section 3 below.

---

## 2. Module-by-Module Technical Audit

### 2.1 Physical Spectral Closure & Heckman–Opdam Bridge (`Appendix F` & `Section S`)
1. **Contact-Form Normalization & Factor of Two (`F.1`, `F.4`)**:
   - For type-$A_{N-1}$ positive roots $\alpha = e_i - e_j$, $|\alpha| = \sqrt{2}$, and Euclidean surface measure on $\alpha^\perp = \{x_i = x_j\}$ satisfies $d\sigma = \sqrt{2}\,dt\,dx_{\mathrm{rest}}$. By the coarea formula, $|\alpha|^{-1}\int_{\alpha^\perp} |\operatorname{Tr} u|^2\,d\sigma = \int \delta(x_i - x_j)|u(x)|^2\,dx$.
   - In Heckman & Opdam (*Ann. of Math.* **145**, 139–173, 1997, Eq. (1.7)), the sum runs over all roots $R = R_+ \sqcup (-R_+)$, giving $\mathscr{H}_k = -\Delta + 2k\sum_{i<j}\delta(x_i - x_j)$. On the separately antisymmetric sector, same-species collision traces vanish in $H^1(\mathbb{R}^N)$, so $\frac{1}{2}\mathscr{H}_{-a} = T - aD$ holds identically on the form domain.
2. **Closed First-Order Generators & Heat-Semigroup Identification (`F.2`–`F.4`)**:
   - The bounded reflection-step identities $[B_i, B_j] = 0$ and $\sum_{i=1}^N B_i^2 = 0$ (`F.14`) and smooth-approximation commutator cancellation $[D_i^\epsilon, D_j^\epsilon] = [B_i^\epsilon, B_j^\epsilon]$ (`F.17`) are exact.
   - In `F.27`, the chain-rule identity $\sum_i \alpha_i (r_\alpha \partial_i u) = (1 - |\alpha|^2)\sum_i \alpha_i \partial_i(r_\alpha u) = -\sum_i \alpha_i \partial_i(r_\alpha u)$ combines with $-\sum_i (B_i u)\partial_i \bar{h}$ into a pure divergence on $\{\alpha \cdot x < 0\}$ with outward unit normal $\alpha/|\alpha|$, yielding $q_k[v, h] = \langle -\sum_i D_i^2 v, h \rangle$ (`F.28`) and $S_s = e^{-s\mathscr{H}_k}$ (`F.30`).
3. **Chamber Real Analyticity & Spherical Cyclicity (`F.5`–`F.6`)**:
   - The truncated Weyl chamber $C_+ \cap B(0,2)$ is a nonempty bounded open convex set in $\mathbb{R}^N$, hence a Lipschitz domain. Applying a fixed-order Sobolev embedding $H^r(C_+ \cap B(0,2)) \hookrightarrow C(\overline{C_+ \cap B(0,2)})$ ($r > N/2$) to every $\partial^\alpha u$ yields uniform exponential derivative bounds $C_E \max(1, M_E)^{|\alpha|}\|u\|_2$ up to the apex $0$, ruling out any nonspherical invisible physical subspace ($\mathcal{K}_E = 0$).
4. **Center-of-Mass Splitting, Central Intertwining & Fiber Realization (`F.7`–`F.9`)**:
   - Splitting $\mathbb{R}^N = X_0 \oplus \mathbb{R}u_0$ (`F.45`) applies Heckman–Opdam Theorem 1.5 and Remark 3.21 on the essential $(N-1)$-dimensional root space $X_0$ and tensors with the 1D Fourier isometry on $\mathbb{R}u_0$.
   - In `F.49`, the formal transpose factor $(-1)^d$ of $p(D)$ cancels against $p(-\lambda) = (-1)^d p(\lambda)$ from the kernel $\phi(-\lambda, k; x)$.
   - The matrix-coefficient map $v \mapsto f_v(x) = \ell(e^{d_x}v)$ (`F.56`–`F.59`) injects every irreducible physical fiber factor into $E(\lambda)$ onto its unique irreducible submodule $U(\lambda, k)$ (valid including singular parameters).

### 2.2 Finite-Group Projection & Sharp Contact Inequality (`Section S`, `Appendix D`)
- Arranging each string $\lambda_{j,s} = i\nu_j + a(s - \frac{q_j+1}{2})$ in increasing real order gives $\lambda_{j,s} - \lambda_{j,s+1} = -a = k$, so $Q(s_i, k)e^{(\lambda, z)} = e^{(\lambda, z)}$ for all $s_i \in W_q = S_{q_1}\times\cdots\times S_{q_r}$.
- Consequently $U(\lambda, k)|_{S_N}$ is a subquotient (hence a direct summand) of $\operatorname{Ind}_{W_q}^{S_N}\mathbf{1}$, even when cluster momenta $\nu_j$ coincide.
- Projecting onto the $S_n \times S_m$ alternating character kills all blocks with $q_j \ge 3$ and limits size-two singlet blocks to $p \le \min(n, m) = m$, proving $T[\Psi] - aD[\Psi] \ge -\frac{a^2 m}{4}$ and $D[\Psi]^2 \le m T[\Psi]$.

### 2.3 Direct Positive Threshold Certificates (`Appendices C & G`)
- **`(n, 1)` Sector (`G.1`)**: Strict positivity of $h_n = \det[f_{k-1}(x_i - y)]$ follows from the Chebyshev system property of $g_k = f_k/f_0$ via Rolle's theorem, and adjacent-column derivative cancellation gives $(-\frac{1}{2}\Delta - a\sum_i \delta(x_i - y))h_n = -\frac{a^2}{4}h_n$ in $\mathcal{D}'(\Omega_n)$.
- **`(2, 2)` Sector (`G.2`)**: Symbolic verification across all 6 ordering chambers and all 6 unlike-species contact interfaces confirms $(-\frac{1}{2}\Delta - a\sum_{i,j=1}^2 \delta(x_i - y_j))h = -\frac{a^2}{2}h$ in $\mathcal{D}'(\Omega_{2,2})$ with zero trace on $\partial\Omega_{2,2}$.

### 2.4 Thermodynamic Limit, All-Sign Sliding Localization & Coupling Endpoints (`Sections 1–10`, `R`, `A`, `B`, `E`)
- **Elementary Stability & Spin Sector (`Appendices A & B`)**: Neumann impurity cell bracketing combined with the minority fermionic Hardy inequality $T_y \ge \frac{1}{4}\langle \sum_{i<j}(y_i - y_j)^{-2}\rangle$ yields `A.1`–`A.2`. Positivity improvement of $e^{-t H_{n,m}(g)}$ on $\Omega$ and strict positivity of the $g=0$ Vandermonde-Gaussian Slater product identify $E_{N,J}(g) = \inf\operatorname{spec} H_{n,m}(g)$ for $J = (n-m)/2$.
- **Canonical Thermodynamic Limit & Trap Limit (`Sections 3–9`)**: Defining $e_t(r)$ via finite cell mixtures gives the exact finite-size lower bound $B_t(n; L) \ge L e_t(n/L)$. Second-quantized sliding IMS localization with rescaled cell coupling $t_\epsilon = t/q_\epsilon$ recovers $t D[\Psi]$ with equality after translation averaging for both signs of $t$, and closes via the exact scaling identity `9.2`.
- **Repulsive & Attractive Endpoints**: The repulsive limit $f_b(+\infty) = 1/2$ uses discrete occupation third-moment tightness in fixed-length cells before sending cell size to infinity. Combining the sharp lower bound `S.13` with the disjoint-dimer trial state `A` establishes $0 \le f_b(-a) + \frac{a^2}{4}(\frac{1}{2} - b) \le C$ uniformly for $a \ge 1$ and $b \in [0, 1/2]$.

---

## 3. Minor Expositional Refinements Noted During Audit

1. **Shifted Base Cells in Trap Lower Bound (`Ma_Yang_scaling_limit.tex`, Section 8, Eq. 8.2)**: Explicitly note that for each translation shift $s \in [0, \delta N]$, the step profile is defined on the $s$-shifted disjoint base cells $[(s + j\ell)/N, (s + (j+1)\ell)/N)$, on which $|y' - y| \le (1+\epsilon)\delta < a_\epsilon\delta$ holds with the exact displayed constant.
2. **$W$-Saturation of Residual Parameter Space (`Appendix F`, Eq. F.46)**: Note that the domain of $L^2(\cdot, \nu_P)^W$ in Heckman–Opdam Remark 3.21 is the $W$-saturation $W\Lambda$ of the block-ordered subspaces `F.5`, which has the identical image under the $W$-invariant central map `F.53`.
3. **PBW Ordering in Induced Module Restriction (`Section S`, Eq. S.7)**: Refer to the *group-times-polynomial* PBW basis ($\mathbb{H}_k \simeq \mathbb{C}[W]\otimes \mathcal{P}$) when restricting the right-tensor-product module $M_q(\lambda) = \mathbb{H}_k \otimes_{\mathbb{H}_q}\mathbb{C}_\lambda$ to left multiplication by $W$.
4. **Measurable Direct-Integral Field (`Appendix F`, Section F.9)**: One may remark explicitly that $\mathcal{M}_z := e(z)\mathcal{F}_z$ and the scalar operators $e(z)h_a^* h_b e(z) = G_{ab}(z)e(z)$ provide canonical measurable Hilbert-space and inner-product structures on the direct integral `F.6` (and that coincident cluster-momentum hyperplanes have $\mu_q$-measure zero by `F.8` and analyticity of $\nu_L$).
5. **Radial Cutoff in Integration by Parts (`Appendix F`, Eq. F.49)**: Note that multiplying $\phi(-\lambda, k; \cdot) \in H^1_{\mathrm{loc}}(\mathbb{R}^N)$ by an $O(N)$-invariant radial smooth cutoff $\theta(|x|) = 1$ near $\operatorname{supp}(u)$ commutes with every reflection $r_\alpha$ and reduces the pairing directly to the global $L^2$ adjoint identity `F.11`.
