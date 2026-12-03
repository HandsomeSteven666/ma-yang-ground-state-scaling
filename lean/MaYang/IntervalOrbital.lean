import MaYang.DoubleOccupation
import MaYang.AttractiveTent

/-! Exact normalized interval orbital used by the attractive tent estimate. -/
open MeasureTheory Set Filter
open scoped Interval
namespace MaYang.IntervalOrbital

noncomputable def orbital (c d : ℝ) : ℝ → ℝ :=
  (Ioc (c-d) (c+d)).indicator (fun _ => 1/Real.sqrt (2*d))

theorem orbital_memLp (c d : ℝ) : MemLp (orbital c d) 2 volume :=
  memLp_indicator_const 2 measurableSet_Ioc _ (Or.inr
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne)

theorem orbital_norm (c d : ℝ) (hd : 0<d) : (∫ r, orbital c d r ^2) = 1 := by
  have h (r : ℝ) : orbital c d r ^2 =
      (Ioc (c-d) (c+d)).indicator (fun _ => (1/Real.sqrt (2*d))^2) r := by
    by_cases hr : r∈Ioc (c-d) (c+d) <;> simp [orbital,hr]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,
    Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul,div_pow,Real.sq_sqrt (by positivity)]
  have he : c+d-(c-d)=2*d := by ring
  rw [he]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem orbital_pairing (c d : ℝ) (hd : 0<d) (u : ℝ → E) :
    (∫ r, orbital c d r • u r) =
      (1/Real.sqrt (2*d):ℝ) • (∫ r in (c-d)..(c+d), u r) := by
  have he (r : ℝ) : orbital c d r • u r =
      (Ioc (c-d) (c+d)).indicator (fun r => (1/Real.sqrt (2*d):ℝ) • u r) r := by
    by_cases hr : r∈Ioc (c-d) (c+d) <;> simp [orbital,hr]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (by linarith),integral_smul]

variable [CompleteSpace E]

/-- The local attractive lower bound at any center, in the actual
interval orbital used by the coordinate projection. -/
theorem local_at_center {u g : ℝ → E}
    (hd : ∀ x, HasDerivAt u (g x) x) (hg : Continuous g)
    (c : ℝ) {d a α : ℝ} (hD : 0<d) (hA : 0<a) (hα : 0<α) (hcap : d≤3*α/(2*a)) :
    (α/2)*(∫ r in (c-d)..(c+d), ‖g r‖^2)-a*‖u c‖^2 ≥
      -(a/(2*d*(1-a*d/(3*α))))*‖∫ r, orbital c d r • u r‖^2 := by
  have hder (t : ℝ) : HasDerivAt (fun x => u (c+x)) (g (c+t)) t := by
    have hAdd : HasDerivAt (fun x : ℝ => c+x) 1 t := (hasDerivAt_id t).const_add c
    simpa only [Function.comp_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,one_smul,mul_one] using (hd (c+t)).hasFDerivAt.comp_hasDerivAt t hAdd
  have hh := AttractiveTent.local_constant_mode hder
    (hg.comp (continuous_const.add continuous_id)) hD hA hα hcap
  rw [intervalIntegral.integral_comp_add_left (fun r => ‖g r‖^2) c,
    intervalIntegral.integral_comp_add_left u c,add_zero,← sub_eq_add_neg,
    ← orbital_pairing c d hD u] at hh
  exact hh

end MaYang.IntervalOrbital
