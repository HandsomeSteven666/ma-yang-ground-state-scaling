# Ma–Yang Ground-State Energy Scaling & Physical Spectral Closure

[![Verification Suite](https://img.shields.io/badge/Symbolic_%26_Algebraic_Checks-Passed-brightgreen)](#reproducing-the-verification)
[![Peer Review](https://img.shields.io/badge/Peer_Review-Preprint_%2F_Not_Peer_Reviewed-orange)](#academic-disclosure--学术声明)
[![Field](https://img.shields.io/badge/Mathematical_Physics-Quantum_Many--Body_%7C_Hecke_Algebras-blue)](#overview)

Rigorous proof of the scaling-limit existence, local-density variational formula, sharp two-species contact inequality, and strong-repulsion / strong-attraction coupling endpoints for the one-dimensional harmonically trapped spin-$1/2$ Fermi gas with contact ($\delta$-function) interactions conjectured by **Zhong-Qi Ma and C. N. Yang** ([*Chin. Phys. Lett.* **26**, 120505, 2009](https://doi.org/10.1088/0256-307X/26/12/120505); [`arXiv:0909.0305`](https://arxiv.org/abs/0909.0305)).

> [!IMPORTANT]
> ### Academic Disclosure / 学术声明
> - **Preprint Status（预印本状态）**: The manuscripts in this repository have **not** yet undergone formal journal peer review. Independent mathematical scrutiny, comments, and critiques are welcome.
> - **AI Assistance（AI 辅助）**: ChatGPT assisted with the mathematical derivations in the preprints.
> - **Verification Scope（核验说明）**: Automated symbolic/algebraic checks (`verification/verify_spectral_and_certificates.py`) and an equation-by-equation technical audit (`docs/independent_audit_report.md`) are included for transparency and reproducibility. The separate [Lean 4 development](./lean/README.md) formalizes the original variational ground-state conjectures and both coupling endpoints. It does not certify every statement or proof route in the companion spectral manuscript.

---

## Lean 4 formalization / Lean 4 形式化

The complete source is in [`lean/`](./lean/README.md) ([中文导读](./lean/START_HERE.zh.md)).
Start with [`MaYang.MainTheorem.ma_yang_conjectures`](./lean/MaYang/MainTheorem.lean).
The pinned Lean 4.19.0 build and [axiom audit](./lean/verification/axiom-audit.txt) passed.

## Overview

Consider $N$ spin-$1/2$ fermions on the real line with contact interaction in a harmonic trap:

$$H_{N,g} = \sum_{i=1}^N \left(-\frac{1}{2}\partial_{x_i}^2 + \frac{x_i^2}{2}\right) + g \sum_{1 \le i < j \le N} \delta(x_i - x_j),$$

defined as a selfadjoint operator via its closed quadratic trace form on $H^1(\mathbb{R}^N)$. Let $E_{N,J}(g)$ denote the ground-state energy in the sector of total spin $J$.

### Main Results Established

1. **Existence & Variational Formula for the Ma–Yang Scaling Limit** ([`Ma_Yang_scaling_limit.tex`](./Ma_Yang_scaling_limit.tex), Sections 1–10):
   For every admissible sequence $J_N / N \to b \in [0, 1/2]$ and every fixed $t \in \mathbb{R}$,
   $$\lim_{N \to \infty} \frac{E_{N, J_N}(t\sqrt{N})}{N^2} = f_b(t) = F_t\!\left(\tfrac{1}{2}+b,\, \tfrac{1}{2}-b\right),$$
   where
   $$F_t(p_+, p_-) = \inf_{\substack{r_\sigma \ge 0 \\ \int_{\mathbb{R}} r_\sigma = p_\sigma}} \int_{\mathbb{R}} \left[ e_t(r_+(y), r_-(y)) + \frac{y^2}{2}\bigl(r_+(y) + r_-(y)\bigr) \right] dy,$$
   and $e_t(r_+, r_-)$ is proved to be the canonical homogeneous thermodynamic ground-state energy density. The attractive trap lower bound uses a second-quantized sliding smooth Fock localization with rescaled cell coupling $t_\epsilon = t / q_\epsilon$ that preserves the full contact interaction without discarding cross-cell attraction.

2. **Free, Polarized, and Strong-Repulsion Endpoints** ([`Ma_Yang_scaling_limit.tex`](./Ma_Yang_scaling_limit.tex), Section 10 & Strong-Repulsion Section):
   $$f_b(0) = \frac{1}{4} + b^2, \qquad f_{1/2}(t) = \frac{1}{2}, \qquad \lim_{t \to +\infty} f_b(t) = \frac{1}{2}.$$

3. **Physical Spectral Closure & Sharp Two-Species Contact Inequality** ([`Ma_Yang_spectral_closure.tex`](./Ma_Yang_spectral_closure.tex) & Appendix F):
   Upgrading the $S_N$-invariant positive Fourier–Yang isometry and residual-subspace classification of **Heckman and Opdam** ([*Ann. of Math.* **145**, 139–173, 1997](https://doi.org/10.2307/2951825)) to the full physical Hilbert space $L^2(\mathbb{R}^N)$ via commuting closed Dunkl–Yang generators, chamber real analyticity, spherical cyclicity on bounded energy bands, and finite-group parabolic induction ($\operatorname{Ind}_{W_q}^{S_N}\mathbf{1}$) proves—without assuming nonsymmetric Bethe-ansatz completeness—that for all $n \ge m \ge 0$ and normalized separately antisymmetric $\Psi \in H^1(\mathbb{R}^{n+m})$,
   $$T[\Psi] - a D[\Psi] \ge -\frac{a^2 m}{4} \quad (a \ge 0), \qquad D[\Psi]^2 \le m\, T[\Psi].$$
   Independent positive threshold certificates (`Appendices C & G`) directly verify the same sharp constants in every $(n,1)$ sector and in $(2,2)$.

4. **Strong-Attraction Endpoint with Uniform Bounded Remainder** ([`Ma_Yang_scaling_limit.tex`](./Ma_Yang_scaling_limit.tex), Strong-Attraction Section & Appendix E):
   Combining the sharp finite-system lower bound with a disjoint singlet-dimer variational upper bound yields an absolute constant $C$ independent of $a$ and $b$ such that
   $$0 \le f_b(-a) + \frac{a^2}{4}\left(\frac{1}{2} - b\right) \le C \qquad (a \ge 1,\ 0 \le b \le \tfrac{1}{2}),$$
   and hence $\lim_{a \to \infty} a^{-2} f_b(-a) = -\frac{1}{4}\bigl(\frac{1}{2} - b\bigr)$ uniformly for $b \in [0, 1/2]$.

---

## 中文简介（Chinese Summary）

本仓库包含针对**马中骐–杨振宁猜想**（Ma & Yang, *Chin. Phys. Lett.* **26**, 120505, 2009，式 (7)–(14)）的完整数学证明手稿与配套谱闭合专篇：

- **主论文 [`Ma_Yang_scaling_limit.pdf`](./Ma_Yang_scaling_limit.pdf)**（源码 [`Ma_Yang_scaling_limit.tex`](./Ma_Yang_scaling_limit.tex)）：严格证明了一维谐振子势阱中带 $\delta$ 接触相互作用的自旋-$1/2$ 费米气体在 $g = t\sqrt{N}$ 标度下的基态能量极限 $N^{-2}E_{N,J_N}(t\sqrt{N}) \to f_b(t)$ 的存在性与局部密度变分泛函公式，并完整导出零耦合精确值 $f_b(0)=\frac{1}{4}+b^2$、全极化值 $f_{1/2}(t)=\frac{1}{2}$、强排斥极限 $\lim_{t\to+\infty}f_b(t)=\frac{1}{2}$ 以及带一致有界余项的强吸引渐近估计 $0 \le f_b(-a) + \frac{a^2}{4}(\frac{1}{2}-b) \le C$。
- **配套专篇 [`Ma_Yang_spectral_closure.pdf`](./Ma_Yang_spectral_closure.pdf)**（源码 [`Ma_Yang_spectral_closure.tex`](./Ma_Yang_spectral_closure.tex)）：在不假设非对称 Bethe 拟设完备性的前提下，从 Heckman–Opdam (1997) 的对称空间正谱等距出发，严格建立了全空间物理谱支撑定理（Appendix F），结合有限群诱导表示筛除三体及以上束缚团簇，证明了任意粒子数扇区 $(n,m)$（$n \ge m$）上的尖锐接触不等式 $D[\Psi]^2 \le m T[\Psi]$，并在 Appendix G 中给出了全体 $(n,1)$ 扇区与 $(2,2)$ 扇区完全独立于谱理论的显式正阈值解证明。

---

## Repository Structure

```text
.
├── Ma_Yang_scaling_limit.pdf                     # Full manuscript: scaling limit & both coupling endpoints
├── Ma_Yang_scaling_limit.tex                     # LaTeX source of full manuscript
├── Ma_Yang_spectral_closure.pdf                  # Companion note: physical spectral closure & direct certificates
├── Ma_Yang_spectral_closure.tex                  # LaTeX source of companion note
├── docs/
│   └── independent_audit_report.md               # Equation-by-equation technical audit report
├── verification/
│   └── verify_spectral_and_certificates.py       # Reproducible SymPy/NumPy symbolic & algebraic checks
└── requirements.txt                              # Python dependencies for verification scripts
```

---

## Reproducing the Verification

```bash
pip install -r requirements.txt
python verification/verify_spectral_and_certificates.py
```

---

## Key References

1. Z.-Q. Ma and C. N. Yang, *Ground State Energy for Fermions in a 1D Harmonic Trap with Delta Function Interaction*, Chinese Physics Letters **26** (2009), 120505 (`arXiv:0909.0305`).
2. Y.-H. Wang and Z.-Q. Ma, *Spin-1/2 Fermion Gas in One-Dimensional Harmonic Trap with Attractive Delta Function Interaction*, Chinese Physics Letters **34** (2017), 020501.
3. E. H. Lieb and D. C. Mattis, *Theory of Ferromagnetism and the Ordering of Electronic Energy Levels*, Physical Review **125** (1962), 164–172.
4. G. J. Heckman and E. M. Opdam, *Yang's system of particles and Hecke algebras*, Annals of Mathematics **145** (1997), 139–173; Erratum, **146** (1997), 749–750.
