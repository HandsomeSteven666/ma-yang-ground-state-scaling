import MaYang.TrappedUpperBound
import MaYang.TrappedLowerBound

/-! General trapped scaling limit theorem (Conjecture 1 / general scaling limit):
for every signed coupling `t ∈ ℝ`, polarization `b ∈ [0, 1/2]`, and admissible sequence
`(n k, M k)` with `n k + 2 → ∞`, `2 * M k ≤ n k + 2`, and `spinFraction (n k) (M k) → b`,
  `originalEnergy (n k) (M k) (t * √(n k + 2)) / (n k + 2)^2 → maYangLimit b t`
where `maYangLimit b t := trappedFunctional t (1/2 - b) (1/2 + b)`. -/

open Filter
open scoped Topology

namespace MaYang.TrappedScalingLimit

open TrappedVariational TrappedUpperBound TrappedLowerBound PolarizedRepulsiveScaling

/-- The Ma–Yang limiting function `f_b(t) := F_t(1/2 - b, 1/2 + b)` for `b ∈ [0, 1/2]`
and `t ∈ ℝ`. -/
noncomputable def maYangLimit (b t : ℝ) : ℝ :=
  trappedFunctional t (1 / 2 - b) (1 / 2 + b)

/-- **General Trapped Scaling Limit**:
Existence and sequence-independence of the Ma–Yang scaling limit for all signed couplings
`t ∈ ℝ` and all admissible total-spin sequences `J_k / N_k → b ∈ [0, 1/2]`. -/
theorem tendsto_originalEnergy_scaled
    (t b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (n M : ℕ → ℕ) (hA : ∀ k, 2 * M k ≤ n k + 2)
    (hN : Tendsto (fun k => ((n k + 2 : ℕ) : ℝ)) atTop atTop)
    (hb : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 b)) :
    Tendsto
      (fun k => originalEnergy (n k) (M k) (t * Real.sqrt (n k + 2 : ℝ)) / ((n k + 2 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (maYangLimit b t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := eventually_originalEnergy_scaled_lt t b hb0 hb1 n M hA hN hb hε
  have hlo := eventually_originalEnergy_scaled_gt t b hb0 hb1 n M hA hN hb hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hup.and hlo)
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hlt, hgt⟩ := hK k hk
  rw [Real.dist_eq, abs_lt]
  unfold maYangLimit
  exact ⟨by linarith, by linarith⟩

/-- Explicit admissible realization sequence `(n k, M k)` with `n k = k`, `N k = k + 2 → ∞`,
and `spinFraction (n k) (M k) → b` for any `b ∈ [0, 1/2]`. -/
theorem exists_admissible_sequence {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    ∃ (n M : ℕ → ℕ),
      (∀ k, 2 * M k ≤ n k + 2) ∧
      Tendsto (fun k => ((n k + 2 : ℕ) : ℝ)) atTop atTop ∧
      Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 b) := by
  let n : ℕ → ℕ := fun k => k
  let M : ℕ → ℕ := fun k => Nat.floor ((1 / 2 - b) * ((k + 2 : ℕ) : ℝ))
  refine ⟨n, M, ?_, ?_, ?_⟩
  · intro k
    have hnn : 0 ≤ (1 / 2 - b) * ((k + 2 : ℕ) : ℝ) := mul_nonneg (by linarith) (by positivity)
    have hfl : (M k : ℝ) ≤ (1 / 2 - b) * ((k + 2 : ℕ) : ℝ) := Nat.floor_le hnn
    have h2 : (2 : ℝ) * (M k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
      nlinarith
    exact_mod_cast h2
  · have h1 : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      Filter.Tendsto.atTop_add h1 tendsto_const_nhds
    exact h2.congr fun k => by dsimp [n]; push_cast; ring
  · -- spinFraction k (M k) = 1/2 - M k / (k + 2) → 1/2 - (1/2 - b) = b
    have hN : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      exact (Filter.Tendsto.atTop_add h1 (tendsto_const_nhds (x := (2 : ℝ)))).congr fun k => by push_cast; ring
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    have hMN : Tendsto (fun k : ℕ => (M k : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 (1 / 2 - b)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using (tendsto_const_nhds (x := 1 / 2 - b)).sub hinv)
        tendsto_const_nhds ?_ ?_
      · filter_upwards with k
        have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hfl : (1 / 2 - b) * ((k + 2 : ℕ) : ℝ) - 1 ≤ (M k : ℝ) := (Nat.sub_one_lt_floor _).le
        have hd := div_le_div_of_nonneg_right hfl hpos.le
        rw [sub_div, mul_div_cancel_right₀ _ hpos.ne'] at hd
        simpa [one_div] using hd
      · filter_upwards with k
        have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hfl : (M k : ℝ) ≤ (1 / 2 - b) * ((k + 2 : ℕ) : ℝ) :=
          Nat.floor_le (mul_nonneg (by linarith) hpos.le)
        have hd := div_le_div_of_nonneg_right hfl hpos.le
        rwa [mul_div_cancel_right₀ _ hpos.ne'] at hd
    have hsf : ∀ k, spinFraction (n k) (M k) = 1 / 2 - (M k : ℝ) / ((k + 2 : ℕ) : ℝ) := by
      intro k
      unfold spinFraction
      have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hcast : ((n k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) := by dsimp [n]; push_cast; ring
      rw [hcast]; field_simp [hpos.ne']
    simp_rw [hsf]
    simpa [sub_sub_cancel] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hMN

end MaYang.TrappedScalingLimit
