import MaYang.MollifierEquicont
import MaYang.TrapTightness

/-! Actual bounded-support approximants for the trapped graph. -/
open MeasureTheory Set Filter
open scoped BigOperators
namespace MaYang.MollifierCutoff
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear
open PhysicalMollifier MollifierLtwo MollifierError MollifierEquicont TrapTightness
variable {N : ℕ}

def box (N : ℕ) (A : ℝ) : Set (Cartesian N) := {x | ‖x‖ ≤ A}

private theorem box_measurable (N : ℕ) (A : ℝ) : MeasurableSet (box N A) :=
  (isClosed_le continuous_norm continuous_const).measurableSet

noncomputable def cutoff (A : ℝ) (u : Ltwo N) : Ltwo N :=
  ((Lp.memLp u).indicator (box_measurable N A)).toLp _

theorem cutoff_ae (A : ℝ) (u : Ltwo N) :
    (⇑(cutoff A u) : Cartesian N → ℂ) =ᵐ[volume] (box N A).indicator u :=
  ((Lp.memLp u).indicator (box_measurable N A)).coeFn_toLp

theorem cutoff_norm_le (A : ℝ) (u : Ltwo N) : ‖cutoff A u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_sq_integral,norm_sq_integral]
  apply integral_mono_ae ((Lp.memLp (cutoff A u)).integrable_norm_pow (by norm_num))
    ((Lp.memLp u).integrable_norm_pow (by norm_num))
  filter_upwards [cutoff_ae A u] with x hx
  rw [hx]
  by_cases h : x ∈ box N A
  · simp [h]
  · simp [h]

theorem cutoff_error_sq (A : ℝ) (u : Ltwo N) :
    ‖u - cutoff A u‖^2 = ∫ x in {x : Cartesian N | A < ‖x‖}, ‖u x‖^2 := by
  let S : Set (Cartesian N) := {x | A < ‖x‖}
  have hs : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [norm_sq_integral, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u (cutoff A u),cutoff_ae A u] with x h0 h1
  rw [h0]
  change ‖u x - cutoff A u x‖^2 = _
  rw [h1]
  by_cases h : ‖x‖ ≤ A
  · have hS : x ∉ S := not_lt_of_ge h
    have hB : x ∈ box N A := h
    simp [hS,hB]
  · have hS : x ∈ S := lt_of_not_ge h
    have hB : x ∉ box N A := h
    simp [hS,hB]

theorem smooth_cutoff_zero {R A : ℝ} (hR : 0 < R) (u : Ltwo N)
    (x : Cartesian N) (hx : A + 2*R < ‖x‖) : smooth R (cutoff A u) x = 0 := by
  apply smooth_zero_outside_box hR _ _ x hx
  filter_upwards [cutoff_ae A u] with z hz h
  rw [hz]
  have hn : z ∉ box N A := not_le_of_gt h
  simp [hn]

theorem smooth_cutoff_approx {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (p : trappedSubmodule N) :
    ‖p.val.1 - smoothCLM N hR.ne' (cutoff A p.val.1)‖ ≤
      Real.sqrt (((N : ℝ)*(2*R)^2) * ∑ i, ‖p.val.2.1 i‖^2) +
      Real.sqrt ((∑ i, ‖p.val.2.2 i‖^2)/A^2) := by
  let S := smoothCLM N hR.ne'
  have hu : ‖p.val.1-S p.val.1‖ ≤
      Real.sqrt (((N : ℝ)*(2*R)^2) * ∑ i, ‖p.val.2.1 i‖^2) := by
    rw [norm_sub_rev]
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    exact smooth_graph_estimate hR p
  have hv : ‖p.val.1 - cutoff A p.val.1‖ ≤
      Real.sqrt ((∑ i, ‖p.val.2.2 i‖^2)/A^2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity),cutoff_error_sq]
    exact tail_sq_bound p hA
  calc
    _ ≤ ‖p.val.1 - S p.val.1‖ + ‖S p.val.1 - S (cutoff A p.val.1)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      apply add_le_add hu
      rw [← map_sub]
      exact (smoothLp_norm_le hR.ne' _).trans hv

end MaYang.MollifierCutoff
