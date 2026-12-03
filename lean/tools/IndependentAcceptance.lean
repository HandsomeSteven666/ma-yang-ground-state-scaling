import MaYang.MainTheorem

#print axioms MaYang.MainTheorem.ma_yang_conjectures
#print axioms MaYang.TrappedScalingLimit.exists_admissible_sequence
#print axioms MaYang.PhysicalSpinDecomposition.full_top_infimum
#print axioms MaYang.PhysicalLadderEnergy.rayleigh_eq_original
#print axioms MaYang.SpectatorProjection.cartesianTrace_eq_eval_core
#print axioms MaYang.ManyBodyCoordinates.toRelative_volume
#print axioms MaYang.WeightInfimum.finite_contact_weight_full_spin_eq
#print axioms MaYang.YangSharpContact.smooth_blockAntisym_sharp_contact_lower
#print axioms MaYang.YangSharpContact.originalEnergy_attractive_sharp_lower
#print axioms MaYang.YangSharpContact.maYangLimit_attractive_bounded_remainder
#print axioms MaYang.YangSharpContact.tendsto_maYangLimit_attractive_div_sq
#print axioms MaYang.TrappedScalingLimit.tendsto_originalEnergy_scaled

open Filter
open scoped Topology
open MaYang.PolarizedRepulsiveScaling MaYang.TrappedScalingLimit

-- Test the exact spin-zero claim on an arbitrary diverging balanced path.
theorem balanced_original_equation_7 (t : ℝ) (n M : ℕ → ℕ)
    (hbal : ∀ k, 2 * M k = n k + 2)
    (hN : Tendsto (fun k => ((n k + 2 : ℕ) : ℝ)) atTop atTop) :
    Tendsto
      (fun k => originalEnergy (n k) (M k) (t * Real.sqrt (n k + 2 : ℝ)) / ((n k + 2 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (maYangLimit 0 t)) := by
  have hspin : (fun k => spinFraction (n k) (M k)) = (fun _ => (0 : ℝ)) := by
    funext k
    have hc : (2 : ℝ) * (M k : ℝ) = (n k : ℝ) + 2 := by exact_mod_cast hbal k
    unfold spinFraction
    have hzero : ((n k : ℝ) + 2) / 2 - (M k : ℝ) = 0 := by linarith
    rw [hzero, zero_div]
  apply MaYang.MainTheorem.general_trapped_scaling_limit t 0 (by norm_num) (by norm_num)
    n M (fun k => (hbal k).le) hN
  rw [hspin]
  exact tendsto_const_nhds

#print axioms balanced_original_equation_7
