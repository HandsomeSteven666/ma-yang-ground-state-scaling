import MaYang.TrappedDensity

/-! The harmonic multiplier controls actual probability tails. -/
open MeasureTheory Set Filter
open scoped BigOperators
namespace MaYang.TrapTightness
open ManyBodyCoordinates TrappedGraphLinear MollifierLtwo
variable {N : ℕ}

theorem tail_sq_bound (p : trappedSubmodule N) {A : ℝ} (hA : 0 < A) :
    (∫ x in {x : Cartesian N | A < ‖x‖}, ‖p.val.1 x‖^2) ≤
      (∑ i, ‖p.val.2.2 i‖^2) / A^2 := by
  let S : Set (Cartesian N) := {x | A < ‖x‖}
  let U := fun x : Cartesian N => ‖p.val.1 x‖^2
  let G := fun x : Cartesian N => ∑ i, ‖p.val.2.2 i x‖^2
  have hm : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hU : Integrable U volume := (Lp.memLp p.val.1).integrable_norm_pow (by norm_num)
  have hG (i : Fin N) : Integrable (fun x => ‖p.val.2.2 i x‖^2) volume :=
    (Lp.memLp (p.val.2.2 i)).integrable_norm_pow (by norm_num)
  have hG' : Integrable G volume := integrable_finset_sum _ (fun i _ => hG i)
  have hae : ∀ᵐ x : Cartesian N ∂volume, ∀ i,
      p.val.2.2 i x = x i • p.val.1 x :=
    ae_all_iff.mpr (fun i => p.property.2 i)
  have h : ∀ᵐ x ∂(volume.restrict S), A^2 * U x ≤ G x := by
    filter_upwards [ae_restrict_of_ae hae,ae_restrict_mem (μ:=volume) hm] with x hx hS
    have H : ∃ i : Fin N, A < ‖x i‖ := by
      by_contra! hn
      exact (not_le_of_gt hS) ((pi_norm_le_iff_of_nonneg hA.le).2 hn)
    obtain ⟨i,hi⟩ := H
    calc
      A^2 * U x ≤ ‖x i‖^2 * U x :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hi.le 2) (sq_nonneg _)
      _ = ‖p.val.2.2 i x‖^2 := by rw [hx i,norm_smul,mul_pow]
      _ ≤ G x := by
        exact Finset.single_le_sum (f := fun i => ‖p.val.2.2 i x‖^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have H := integral_mono_ae (hU.restrict.const_mul (A^2)) hG'.restrict h
  rw [integral_const_mul] at H
  have HH : A^2 * (∫ x in S, U x) ≤ ∫ x, G x :=
    H.trans (setIntegral_le_integral hG'
     (Eventually.of_forall (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  unfold G at HH
  rw [integral_finset_sum _ (fun i _ => hG i)] at HH
  simp_rw [← norm_sq_integral] at HH
  apply (le_div_iff₀ (sq_pos_of_pos hA)).2
  rwa [mul_comm]

end MaYang.TrapTightness
