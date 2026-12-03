import MaYang.OscillatorFreeLower

/-! At limiting total spin fraction 1/2, the free Pauli lower bound squeezes
the original spin-resolved energy for arbitrary nonnegative couplings. -/
open Filter
open scoped Topology

namespace MaYang.PolarizedRepulsiveScaling
open PhysicalLadderEnergy PhysicalSpinDecomposition RepulsivePenalty OscillatorFreeLower

noncomputable def originalEnergy (n M : ℕ) (c : ℝ) : ℝ :=
  sInf (fullQuotients (n:=n) ((n+2:ℝ)/2-M) c)

noncomputable def spinFraction (n M : ℕ) : ℝ :=
  ((n+2:ℝ)/2-M)/(n+2:ℝ)

/-- This uses the physical energy in the full Casimir sector, not a
one-component sector. At nonnegative coupling the bounds are uniform. -/
theorem normalized_bounds (n M : ℕ) (hM : 2*M ≤ n+2) (c : ℝ) (hc : 0 ≤ c) :
    1/4 + spinFraction n M ^ 2 ≤ originalEnergy n M c / (n+2:ℝ)^2 ∧
    originalEnergy n M c / (n+2:ℝ)^2 ≤ 1/2 := by
  have hm : (0:ℝ) ≤ (n+2:ℝ)/2-M := by
    have H : (2:ℝ)*M ≤ (n:ℝ)+2 := by exact_mod_cast hM
    linarith
  have h0 := full_energy_zero_lower n M hM
  rw [full_top_infimum _ _ M hm rfl (quotients_nonempty n M hM 0)] at h0
  have hL := h0.trans (repulsive_infimum_monotone n M hM le_rfl hc)
  have hU := (repulsive_infimum_bounds n M hM hc).2
  have hn : (n+2:ℝ) ≠ 0 := by positivity
  have hfree : freeBound n M / (n+2:ℝ)^2 = 1/4 + spinFraction n M ^ 2 := by
    have hnat : M ≤ n+2 := by omega
    unfold freeBound spinFraction
    rw [Nat.cast_sub hnat, Nat.cast_add, Nat.cast_ofNat]
    field_simp
    ring
  unfold originalEnergy
  rw [full_top_infimum _ _ M hm rfl (quotients_nonempty n M hM c), ← hfree]
  constructor
  · exact div_le_div_of_nonneg_right hL (sq_nonneg _)
  · rw [div_le_iff₀ (sq_pos_of_ne_zero hn)]
    linarith

/-- In particular no assumption of eventually exact spin polarization is
needed, and the coupling may itself vary or diverge. -/
theorem tendsto_polarized_repulsive (n M : ℕ → ℕ) (c : ℕ → ℝ)
    (hM : ∀ k, 2*M k ≤ n k+2) (hc : ∀ᶠ k in atTop, 0 ≤ c k)
    (hspin : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 (1/2))) :
    Tendsto (fun k => originalEnergy (n k) (M k) (c k)/(n k+2:ℝ)^2) atTop (𝓝 (1/2)) := by
  have hbottom : Tendsto (fun k => 1/4 + spinFraction (n k) (M k)^2) atTop (𝓝 (1/2)) := by
    convert (tendsto_const_nhds (x := (1/4:ℝ))).add (hspin.pow 2) using 1; norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbottom tendsto_const_nhds ?_ ?_
  · exact hc.mono (fun k hk => (normalized_bounds (n k) (M k) (hM k) (c k) hk).1)
  · exact hc.mono (fun k hk => (normalized_bounds (n k) (M k) (hM k) (c k) hk).2)

theorem tendsto_original_scaling_polarized_repulsive (n M : ℕ → ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hM : ∀ k, 2*M k ≤ n k+2)
    (hspin : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 (1/2))) :
    Tendsto (fun k => originalEnergy (n k) (M k) (t * Real.sqrt (n k+2:ℝ)) /
      (n k+2:ℝ)^2) atTop (𝓝 (1/2)) :=
  tendsto_polarized_repulsive n M _ hM
    (Eventually.of_forall (fun _ => mul_nonneg ht (Real.sqrt_nonneg _))) hspin

end MaYang.PolarizedRepulsiveScaling
