import MaYang.TrappedScalingLimit
import MaYang.RepulsiveFreeEndpoints
import MaYang.YangSharpContact

/-! # Ma–Yang Conjectures: Final Master Theorems

This file collects the complete, axiom-clean formalization of the **Ma–Yang Conjectures**
(Z.-Q. Ma & C. N. Yang, arXiv:0909.0305) for the original 1D spin-1/2 fermionic harmonic-trap
contact model in oscillator units:
- Complex wavefunctions on `ℝ^N` (`N = n + 2`)
- Kinetic energy `-(1/2) ∑ ∂_i^2`, harmonic trap `(1/2) ∑ x_i^2`, contact `c ∑_{i<j} δ(x_i - x_j)`
- Full fermionic antisymmetry and total spin sector `J = N/2 - M` (`2M ≤ N`),
  with ground-state energy `originalEnergy n M c` and spin fraction `spinFraction n M = J / N`.

All six headline deliverables are exported both individually and bundled in `ma_yang_conjectures`:
1. General scaling limit (`general_trapped_scaling_limit`) for all `t ∈ ℝ`, `b ∈ [0, 1/2]`.
2. Exact free value (`exact_free_value`): `maYangLimit b 0 = 1/4 + b^2`.
3. Exact polarized boundary (`exact_polarized_boundary`): `maYangLimit (1/2) t = 1/2`.
4. Strong-repulsion endpoint (`strong_repulsion_bounds`, `strong_repulsion_limit`):
   `1/2 - 5 / (12 * t) ≤ maYangLimit b t ≤ 1/2` (`t > 0`) and `lim_{t → +∞} maYangLimit b t = 1/2`.
5. Sharp finite-system attractive contact bound (`sharp_finite_attractive_bound`,
   `sharp_finite_attractive_scaled_bound`):
   `-(a^2 / 4) * M ≤ originalEnergy n M (-a)` for all `2M ≤ n + 2`, `a ≥ 0`.
6. Strong-attraction endpoint with uniform bounded remainder (`strong_attraction_bounded_remainder`,
   `strong_attraction_limit`):
   `0 ≤ maYangLimit b (-a) + (a^2 / 4) * (1/2 - b) ≤ C` uniformly for `a ≥ 1`, `b ∈ [0, 1/2]`,
   and `lim_{a → +∞} maYangLimit b (-a) / a^2 = -((1/2 - b) / 4)`. -/

open Filter
open scoped Topology

namespace MaYang.MainTheorem

open PolarizedRepulsiveScaling TrappedVariational TrappedScalingLimit
  RepulsiveFreeEndpoints YangSharpContact

/-- **Part 1 (General Trapped Scaling Limit)**:
For every signed coupling `t ∈ ℝ`, polarization `b ∈ [0, 1/2]`, and every admissible sequence
`(n k, M k)` with `2 * M k ≤ n k + 2`, `n k + 2 → ∞`, and `spinFraction (n k) (M k) → b`:
  `originalEnergy (n k) (M k) (t * √(n k + 2)) / (n k + 2)^2 → maYangLimit b t`. -/
theorem general_trapped_scaling_limit
    (t b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (n M : ℕ → ℕ) (hA : ∀ k, 2 * M k ≤ n k + 2)
    (hN : Tendsto (fun k => ((n k + 2 : ℕ) : ℝ)) atTop atTop)
    (hb : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 b)) :
    Tendsto
      (fun k => originalEnergy (n k) (M k) (t * Real.sqrt (n k + 2 : ℝ)) / ((n k + 2 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (maYangLimit b t)) :=
  tendsto_originalEnergy_scaled t b hb0 hb1 n M hA hN hb

/-- **Part 2 (Exact Free Value)**:
For all `b ∈ [0, 1/2]`, `maYangLimit b 0 = 1/4 + b^2`. -/
theorem exact_free_value {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    maYangLimit b 0 = 1 / 4 + b ^ 2 :=
  maYangLimit_zero hb0 hb1

/-- **Part 3 (Exact Polarized Boundary)**:
For all `t ∈ ℝ`, `maYangLimit (1 / 2) t = 1 / 2`. -/
theorem exact_polarized_boundary (t : ℝ) :
    maYangLimit (1 / 2) t = 1 / 2 :=
  maYangLimit_polarized t

/-- **Part 4a (Uniform Strong-Repulsion Rate Bounds)**:
For all `b ∈ [0, 1/2]` and `t > 0`, `1/2 - 5 / (12 * t) ≤ maYangLimit b t ≤ 1/2`. -/
theorem strong_repulsion_bounds {b t : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (ht : 0 < t) :
    1 / 2 - 5 / (12 * t) ≤ maYangLimit b t ∧ maYangLimit b t ≤ 1 / 2 :=
  maYangLimit_repulsive_bounds hb0 hb1 ht

/-- **Part 4b (Strong-Repulsion Endpoint Limit)**:
For all `b ∈ [0, 1/2]`, `lim_{t → +∞} maYangLimit b t = 1/2`. -/
theorem strong_repulsion_limit {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    Tendsto (fun t => maYangLimit b t) atTop (𝓝 (1 / 2)) :=
  tendsto_maYangLimit_repulsive hb0 hb1

/-- **Part 5a (Sharp Finite-System Attractive Contact Bound)**:
For all `n, M` with `2 * M ≤ n + 2` and all `a ≥ 0`,
  `-(a^2 / 4) * M ≤ originalEnergy n M (-a)`. -/
theorem sharp_finite_attractive_bound (n M : ℕ) (hM : 2 * M ≤ n + 2)
    {a : ℝ} (ha : 0 ≤ a) :
    -(a ^ 2 / 4) * (M : ℝ) ≤ originalEnergy n M (-a) :=
  originalEnergy_attractive_sharp_lower n M hM ha

/-- **Part 5b (Scaled Sharp Finite-System Attractive Bound)**:
For all `n, M` with `2 * M ≤ n + 2` and all `a ≥ 0`,
  `-(a^2 / 4) * (M / (n + 2)) ≤ originalEnergy n M (-a * √(n + 2)) / (n + 2)^2`. -/
theorem sharp_finite_attractive_scaled_bound (n M : ℕ) (hM : 2 * M ≤ n + 2)
    {a : ℝ} (ha : 0 ≤ a) :
    -(a ^ 2 / 4) * ((M : ℝ) / ((n + 2 : ℕ) : ℝ)) ≤
      originalEnergy n M (-a * Real.sqrt (n + 2 : ℝ)) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
  originalEnergy_attractive_scaled_lower n M hM ha

/-- **Part 6a (Strong-Attraction Endpoint with Uniform Bounded Remainder)**:
There exists a universal constant `C ≥ 0` such that for all `a ≥ 1` and `b ∈ [0, 1/2]`,
  `0 ≤ maYangLimit b (-a) + (a^2 / 4) * (1/2 - b) ≤ C`. -/
theorem strong_attraction_bounded_remainder :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 1 ≤ a → ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 →
      0 ≤ maYangLimit b (-a) + (a ^ 2 / 4) * (1 / 2 - b) ∧
      maYangLimit b (-a) + (a ^ 2 / 4) * (1 / 2 - b) ≤ C :=
  maYangLimit_attractive_bounded_remainder

/-- **Part 6b (Strong-Attraction Asymptotic Slope)**:
For all `b ∈ [0, 1/2]`, `lim_{a → +∞} maYangLimit b (-a) / a^2 = -((1/2 - b) / 4)`. -/
theorem strong_attraction_limit {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    Tendsto (fun a : ℝ => maYangLimit b (-a) / a ^ 2) atTop (𝓝 (-((1 / 2 - b) / 4))) :=
  tendsto_maYangLimit_attractive_div_sq hb0 hb1

/-- **Master Theorem (Complete Ma–Yang Conjectures)**:
Bundles all six verified statements on the original harmonic-trap contact Hamiltonian
`originalEnergy n M c` and its exact scaling limit `maYangLimit b t`. -/
theorem ma_yang_conjectures :
    (∀ (t b : ℝ), 0 ≤ b → b ≤ 1 / 2 →
      ∀ (n M : ℕ → ℕ), (∀ k, 2 * M k ≤ n k + 2) →
      Tendsto (fun k => ((n k + 2 : ℕ) : ℝ)) atTop atTop →
      Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 b) →
      Tendsto
        (fun k => originalEnergy (n k) (M k) (t * Real.sqrt (n k + 2 : ℝ)) / ((n k + 2 : ℕ) : ℝ) ^ 2)
        atTop (𝓝 (maYangLimit b t))) ∧
    (∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → maYangLimit b 0 = 1 / 4 + b ^ 2) ∧
    (∀ t : ℝ, maYangLimit (1 / 2) t = 1 / 2) ∧
    (∀ b t : ℝ, 0 ≤ b → b ≤ 1 / 2 → 0 < t →
      1 / 2 - 5 / (12 * t) ≤ maYangLimit b t ∧ maYangLimit b t ≤ 1 / 2) ∧
    (∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → Tendsto (fun t => maYangLimit b t) atTop (𝓝 (1 / 2))) ∧
    (∀ n M : ℕ, 2 * M ≤ n + 2 → ∀ a : ℝ, 0 ≤ a →
      -(a ^ 2 / 4) * (M : ℝ) ≤ originalEnergy n M (-a)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 1 ≤ a → ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 →
      0 ≤ maYangLimit b (-a) + (a ^ 2 / 4) * (1 / 2 - b) ∧
      maYangLimit b (-a) + (a ^ 2 / 4) * (1 / 2 - b) ≤ C) ∧
    (∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 →
      Tendsto (fun a : ℝ => maYangLimit b (-a) / a ^ 2) atTop (𝓝 (-((1 / 2 - b) / 4)))) :=
  ⟨fun t b hb0 hb1 n M hA hN hb => general_trapped_scaling_limit t b hb0 hb1 n M hA hN hb,
   fun _ hb0 hb1 => exact_free_value hb0 hb1,
   fun t => exact_polarized_boundary t,
   fun _ _ hb0 hb1 ht => strong_repulsion_bounds hb0 hb1 ht,
   fun _ hb0 hb1 => strong_repulsion_limit hb0 hb1,
   fun n M hM _ ha => sharp_finite_attractive_bound n M hM ha,
   strong_attraction_bounded_remainder,
   fun _ hb0 hb1 => strong_attraction_limit hb0 hb1⟩

end MaYang.MainTheorem
