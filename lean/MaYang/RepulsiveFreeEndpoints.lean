import MaYang.TrappedScalingLimit
import MaYang.AttractiveDimerUpper
import MaYang.RankShiftGraph

/-! Exact endpoints and regularity of the Ma–Yang limiting function `f_b(t)`:
1. Free value: `f_b(0) = 1/4 + b²` for all `b ∈ [0, 1/2]`.
2. Polarized boundary: `f_{1/2}(t) = 1/2` for all `t ∈ ℝ`.
3. Strong-repulsion endpoint (uniform in `b`):
   `1/2 - 5 / (12 * t) ≤ f_b(t) ≤ 1/2` for all `t > 0`, `b ∈ [0, 1/2]`,
   hence `lim_{t → +∞} f_b(t) = 1/2` uniformly in `b ∈ [0, 1/2]`.
4. Attractive upper remainder (uniform in `b`):
   `∃ C ≥ 0, ∀ a ≥ 1, ∀ b ∈ [0, 1/2], f_b(-a) ≤ -(a² / 4) * (1/2 - b) + C`. -/

open Filter
open scoped Topology

namespace MaYang.RepulsiveFreeEndpoints

open TrappedVariational TrappedScalingLimit AttractiveDimerUpper
  PolarizedRepulsiveScaling RankShiftGraph

/-- Exact free value: `f_b(0) = 1/4 + b²` for every `b ∈ [0, 1/2]`. -/
theorem maYangLimit_zero {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    maYangLimit b 0 = 1 / 4 + b ^ 2 := by
  obtain ⟨n, M, hA, hN, hb⟩ := exists_admissible_sequence hb0 hb1
  have h1 := tendsto_originalEnergy_scaled 0 b hb0 hb1 n M hA hN hb
  have h2 : Tendsto
      (fun k => originalEnergy (n k) (M k) (0 * Real.sqrt (n k + 2 : ℝ)) / ((n k + 2 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (1 / 4 + b ^ 2)) := by
    have heq : ∀ k, originalEnergy (n k) (M k) (0 * Real.sqrt (n k + 2 : ℝ)) / ((n k + 2 : ℕ) : ℝ) ^ 2 =
        1 / 4 + (spinFraction (n k) (M k)) ^ 2 := fun k => by
      rw [zero_mul]
      have h := SlaterModeTrial.normalized_energy_zero (n k) (M k) (hA k)
      have hcast : ((n k : ℝ) + 2) = ((n k + 2 : ℕ) : ℝ) := by push_cast; ring
      rwa [hcast] at h
    simp_rw [heq]
    exact tendsto_const_nhds.add (hb.pow 2)
  exact tendsto_nhds_unique h1 h2

/-- Exact polarized boundary: `f_{1/2}(t) = 1/2` for every `t ∈ ℝ`. -/
theorem maYangLimit_polarized (t : ℝ) : maYangLimit (1 / 2) t = 1 / 2 := by
  unfold maYangLimit
  have h1 : (1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
  have h2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h1, h2, trappedFunctional_axis_left t 1 zero_le_one]
  norm_num

/-- Uniform strong-repulsion rate bound for all `b ∈ [0, 1/2]` and `t > 0`:
`1/2 - 5 / (12 * t) ≤ f_b(t) ≤ 1/2`. -/
theorem maYangLimit_repulsive_bounds {b t : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (ht : 0 < t) :
    1 / 2 - 5 / (12 * t) ≤ maYangLimit b t ∧ maYangLimit b t ≤ 1 / 2 := by
  obtain ⟨n, M, hA, hN, hb⟩ := exists_admissible_sequence hb0 hb1
  have hlim := tendsto_originalEnergy_scaled t b hb0 hb1 n M hA hN hb
  have hcast : ∀ k, ((n k : ℝ) + 2) = ((n k + 2 : ℕ) : ℝ) := fun k => by push_cast; ring
  constructor
  · refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have h := (RankShiftGraph.normalized_bounds (n k) (M k) (hA k) t ht).1
    simpa only [hcast k] using h
  · refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have h := (RankShiftGraph.normalized_bounds (n k) (M k) (hA k) t ht).2
    simpa only [hcast k] using h

/-- Strong-repulsion endpoint: `lim_{t → +∞} f_b(t) = 1/2` (uniformly in `b ∈ [0, 1/2]`). -/
theorem tendsto_maYangLimit_repulsive {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    Tendsto (fun t => maYangLimit b t) atTop (𝓝 (1 / 2)) := by
  have hlo : Tendsto (fun t : ℝ => 1 / 2 - 5 / (12 * t)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun t : ℝ => 5 / (12 * t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (maYangLimit_repulsive_bounds hb0 hb1 ht).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (maYangLimit_repulsive_bounds hb0 hb1 ht).2

/-- Uniform attractive upper bound with bounded remainder:
`∃ C ≥ 0, ∀ a ≥ 1, ∀ b ∈ [0, 1/2], f_b(-a) ≤ -(a² / 4) * (1/2 - b) + C`. -/
theorem maYangLimit_attractive_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 1 ≤ a → ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 →
      maYangLimit b (-a) ≤ -(a ^ 2 / 4) * (1 / 2 - b) + C := by
  obtain ⟨C, hC_nn, hC⟩ := originalEnergy_attractive_dimer_upper
  refine ⟨C, hC_nn, fun a ha1 b hb0 hb1 => ?_⟩
  obtain ⟨n, M, hA, hN, hb⟩ := exists_admissible_sequence hb0 hb1
  have hlim := tendsto_originalEnergy_scaled (-a) b hb0 hb1 n M hA hN hb
  have hMN : Tendsto (fun k => (M k : ℝ) / ((n k + 2 : ℕ) : ℝ)) atTop (𝓝 (1 / 2 - b)) := by
    have heq : ∀ k, (M k : ℝ) / ((n k + 2 : ℕ) : ℝ) = 1 / 2 - spinFraction (n k) (M k) := fun k => by
      unfold spinFraction
      have hpos : (0 : ℝ) < ((n k + 2 : ℕ) : ℝ) := by positivity
      have hcast : ((n k : ℝ) + 2) = ((n k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; field_simp [hpos.ne']; ring
    simp_rw [heq]
    exact tendsto_const_nhds.sub hb
  have hrhs_lim : Tendsto (fun k => -(a ^ 2 / 4) * ((M k : ℝ) / ((n k + 2 : ℕ) : ℝ)) + C)
      atTop (𝓝 (-(a ^ 2 / 4) * (1 / 2 - b) + C)) :=
    (hMN.const_mul _).add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hlim hrhs_lim (Eventually.of_forall fun k => ?_)
  have h := hC (n k) (M k) (hA k) a ha1
  simpa [neg_mul] using h

end MaYang.RepulsiveFreeEndpoints
