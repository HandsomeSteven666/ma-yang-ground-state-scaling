import MaYang.ContactTrace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-! The explicit attractive two-body relative contact profile, with
mass, kinetic energy, contact trace and derivative jump. This verifies
the exact relative Rayleigh quotient, not membership in a closed form
domain or an assertion about a many-body operator. -/

open MeasureTheory Set

namespace MaYang.ContactWitness

noncomputable def profile (a x : ℝ) : ℂ :=
  Real.exp (-(a / 2) * |x|)

noncomputable def slope (a x : ℝ) : ℂ :=
  if x ≤ 0 then (a / 2 : ℝ) * profile a x else (-(a / 2) : ℝ) * profile a x

@[simp] theorem profile_zero (a : ℝ) : profile a 0 = 1 := by simp [profile]

theorem continuous_profile (a : ℝ) : Continuous (profile a) := by
  exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_abs))

theorem derivative_off_contact (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (profile a) (slope a x) x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · have he : profile a =ᶠ[nhds x] fun y => (Real.exp ((a / 2) * y) : ℂ) := by
      filter_upwards [gt_mem_nhds hn] with y hy
      simp [profile, abs_of_neg hy]
    have hd := ((hasDerivAt_id' x).const_mul (a / 2)).exp
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    apply (h.congr_of_eventuallyEq he).congr_deriv
    simp [slope, hn.le, profile, abs_of_neg hn, mul_comm]
  · have he : profile a =ᶠ[nhds x] fun y => (Real.exp (-(a / 2) * y) : ℂ) := by
      filter_upwards [lt_mem_nhds hp] with y hy
      simp [profile, abs_of_pos hy]
    have hd := ((hasDerivAt_id' x).const_mul (-(a / 2))).exp
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    apply (h.congr_of_eventuallyEq he).congr_deriv
    simp [slope, not_le_of_gt hp, profile, abs_of_pos hp, mul_comm]

theorem density_eq (a x : ℝ) :
    Complex.normSq (profile a x) = Real.exp (-a * |x|) := by
  rw [profile, Complex.normSq_ofReal, ← Real.exp_add]
  congr 1
  ring

theorem slope_density_eq (a x : ℝ) :
    Complex.normSq (slope a x) = (a / 2)^2 * Real.exp (-a * |x|) := by
  unfold slope
  split <;> simp [Complex.normSq_mul, Complex.normSq_ofReal, density_eq] <;> ring

private theorem density_left (a : ℝ) :
    EqOn (fun x => Real.exp (-a * |x|)) (fun x => Real.exp (a * x)) (Iic 0) := by
  intro x hx
  simp [abs_of_nonpos (mem_Iic.mp hx)]

private theorem density_right (a : ℝ) :
    EqOn (fun x => Real.exp (-a * |x|)) (fun x => Real.exp (-a * x)) (Ioi 0) := by
  intro x hx
  simp [abs_of_pos (mem_Ioi.mp hx)]

theorem density_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => Real.exp (-a * |x|)) := by
  have hl := (integrableOn_exp_mul_Iic ha 0).congr_fun (density_left a).symm measurableSet_Iic
  have hr := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun
    (density_right a).symm measurableSet_Ioi
  simpa only [Iic_union_Ioi, integrableOn_univ] using hl.union hr

theorem profile_mass {a : ℝ} (ha : 0 < a) :
    (∫ x, Complex.normSq (profile a x)) = 2 / a := by
  simp only [density_eq]
  have h := density_integrable ha
  rw [← intervalIntegral.integral_Iic_add_Ioi h.integrableOn h.integrableOn (b := (0 : ℝ)),
    setIntegral_congr_fun measurableSet_Iic (density_left a),
    setIntegral_congr_fun measurableSet_Ioi (density_right a), integral_exp_mul_Iic ha,
    integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp
  ring

theorem slope_kinetic {a : ℝ} (ha : 0 < a) :
    (∫ x, Complex.normSq (slope a x)) = a / 2 := by
  simp_rw [slope_density_eq, integral_const_mul, ← density_eq, profile_mass ha]
  field_simp
  ring

/-- The off-wall slopes have these two continuous extensions to the origin.
Their difference is the original jump −a times the profile trace. -/
theorem derivative_jump (a : ℝ) :
    (-(a / 2) : ℝ) * profile a 0 - (a / 2 : ℝ) * profile a 0 =
      (-a : ℝ) * profile a 0 := by
  simp [← Complex.ofReal_sub]
  ring

theorem profile_saturates_relative_energy {a : ℝ} (ha : 0 < a) :
    (∫ x, Complex.normSq (slope a x)) - a * Complex.normSq (profile a 0) =
      -(a^2 / 4) * (∫ x, Complex.normSq (profile a x)) := by
  rw [slope_kinetic ha, profile_mass ha]
  simp
  field_simp
  ring


private noncomputable def branch (k x : ℝ) : ℂ := Real.exp (k * x)

private theorem branch_deriv (k x : ℝ) :
    HasDerivAt (branch k) ((k : ℂ) * branch k x) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (((hasDerivAt_id' x).const_mul k).exp)
  simpa [branch, mul_comm] using h

theorem derivative_from_left (a : ℝ) :
    HasDerivWithinAt (profile a) ((a / 2 : ℝ) : ℂ) (Iic 0) 0 := by
  have h := (branch_deriv (a / 2) 0).hasDerivWithinAt (s := Iic 0)
  refine (h.congr_of_mem (f₁ := profile a) ?_ (by simp)).congr_deriv ?_
  · intro x hx
    simp [branch, profile, abs_of_nonpos (mem_Iic.mp hx)]
  · simp [branch]

theorem derivative_from_right (a : ℝ) :
    HasDerivWithinAt (profile a) ((-(a / 2) : ℝ) : ℂ) (Ici 0) 0 := by
  have h := (branch_deriv (-(a / 2)) 0).hasDerivWithinAt (s := Ici 0)
  refine (h.congr_of_mem (f₁ := profile a) ?_ (by simp)).congr_deriv ?_
  · intro x hx
    simp [branch, profile, abs_of_nonneg (mem_Ici.mp hx)]
  · simp [branch]

private theorem test_window {f d : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (d x) x)
    (hc : HasCompactSupport f) :
    ∃ L R : ℝ, L < 0 ∧ 0 < R ∧ f L = 0 ∧ f R = 0 ∧
      Function.support f ⊆ Ioc L R ∧ Function.support d ⊆ Ioc L R := by
  obtain ⟨l, r, h⟩ := bddBelow_bddAbove_iff_subset_Icc.mp ⟨hc.bddBelow, hc.bddAbove⟩
  let L := min (-1) (l - 1)
  let R := max 1 (r + 1)
  have hLl : L < l := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hrR : r < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hsub : tsupport f ⊆ Ioc L R := fun _ hx =>
    ⟨hLl.trans_le (h hx).1, (h hx).2.trans hrR.le⟩
  have hder : d = deriv f := funext fun t => (hd t).deriv.symm
  refine ⟨L,R,lt_of_le_of_lt (min_le_left _ _) (by norm_num),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_,?_,
    subset_closure.trans hsub,(hder ▸ support_deriv_subset).trans hsub⟩
  · by_contra hL
    exact (not_le_of_gt hLl) (h (subset_closure hL)).1
  · by_contra hR
    exact (not_le_of_gt hrR) (h (subset_closure hR)).2

/-- The explicitly square-integrable slope is the distributional first
derivative: pairing with a compactly supported complex C¹ test function
introduces no delta term at the contact. -/
theorem weak_derivative {f d : ℝ → ℂ}
    (hd : ∀ x, HasDerivAt f (d x) x) (hdc : Continuous d) (hc : HasCompactSupport f)
    (a : ℝ) :
    (∫ x, slope a x * f x) + (∫ x, profile a x * d x) = 0 := by
  obtain ⟨L,R,hL,hR,hfL,hfR,hsf,hsd⟩ := test_window hd hc
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  let A := fun x => slope a x * f x
  let B := fun x => profile a x * d x
  have hA : IntervalIntegrable A volume L 0 := by
    apply ((continuous_const.mul (continuous_profile a)).mul hf :
      Continuous (fun x => ((a / 2 : ℝ) : ℂ) * profile a x * f x)).intervalIntegrable L 0 |>.congr
    rw [uIoc_of_le hL.le]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ (fun x hx => by simp [A, slope, hx.2]))
  have hAr : IntervalIntegrable A volume 0 R := by
    apply ((continuous_const.mul (continuous_profile a)).mul hf :
      Continuous (fun x => ((-(a / 2) : ℝ) : ℂ) * profile a x * f x)).intervalIntegrable 0 R |>.congr
    rw [uIoc_of_le hR.le]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ (fun x hx => by simp [A, slope, not_le_of_gt hx.1]))
  have hB := (continuous_profile a).mul hdc
  have hFTC {u v : ℝ} (huv : u ≤ v) (hzero : ∀ x ∈ Ioo u v, x ≠ 0)
      (hAi : IntervalIntegrable A volume u v) :
      (∫ x in u..v, A x) + (∫ x in u..v, B x) =
        profile a v * f v - profile a u * f u := by
    rw [← intervalIntegral.integral_add hAi (hB.intervalIntegrable u v)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (((continuous_profile a).mul hf).continuousOn)
      (fun x hx => (derivative_off_contact a (hzero x hx)).mul (hd x))
      (hAi.add (hB.intervalIntegrable u v))
  have hl := hFTC hL.le (fun _ hx => ne_of_lt hx.2) hA
  have hr := hFTC hR.le (fun _ hx => ne_of_gt hx.1) hAr
  have hAF := intervalIntegral.integral_eq_integral_of_support_subset
    (a := L) (b := R) (μ := volume) (f := A) (fun x hx => hsf (fun hh => hx (by simp [A,hh])))
  have hBF := intervalIntegral.integral_eq_integral_of_support_subset
    (a := L) (b := R) (μ := volume) (f := B) (fun x hx => hsd (fun hh => hx (by simp [B,hh])))
  change (∫ x, A x) + (∫ x, B x) = 0
  rw [← hAF, ← hBF, ← intervalIntegral.integral_add_adjacent_intervals hA hAr,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hB.intervalIntegrable L 0) (hB.intervalIntegrable 0 R)]
  rw [hfL] at hl
  rw [hfR] at hr
  linear_combination hl + hr

theorem profile_memLp {a : ℝ} (ha : 0 < a) : MemLp (profile a) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_profile a).aestronglyMeasurable).2 ?_
  simp_rw [← Complex.normSq_eq_norm_sq, density_eq]
  exact density_integrable ha

theorem slope_memLp {a : ℝ} (ha : 0 < a) : MemLp (slope a) 2 volume := by
  have hm : Measurable (slope a) := by
    unfold slope
    change Measurable (Set.piecewise (Iic 0)
      (fun x => ((a / 2 : ℝ) : ℂ) * profile a x)
      (fun x => ((-(a / 2) : ℝ) : ℂ) * profile a x))
    exact Measurable.piecewise measurableSet_Iic
      (measurable_const.mul (continuous_profile a).measurable)
      (measurable_const.mul (continuous_profile a).measurable)
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  simp_rw [← Complex.normSq_eq_norm_sq, slope_density_eq]
  exact (density_integrable ha).const_mul _
end MaYang.ContactWitness
