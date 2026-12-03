import MaYang.CanonicalIntervalLower

/-! A trace inequality with no vanishing at the exterior faces of a unit box. -/
open Set MeasureTheory Filter
open scoped Interval ContDiff BigOperators
namespace MaYang.CanonicalUnitTrace
open ContactTrace

theorem cross_abs_le (η : ℝ) (hη : 0 < η) (z w : ℂ) :
    |cross z w| ≤ η⁻¹ * Complex.normSq z + η * Complex.normSq w := by
  have h := mul_inv_cancel₀ hη.ne'
  rw [abs_le]
  constructor
  · apply (mul_le_mul_left hη).mp
    simp only [mul_add, ← mul_assoc, h, mul_neg, one_mul]
    simp only [Complex.normSq_apply, cross]
    nlinarith only [sq_nonneg (z.re + η*w.re), sq_nonneg (z.im + η*w.im)]
  · apply (mul_le_mul_left hη).mp
    simp only [mul_add, ← mul_assoc, h, one_mul]
    simp only [Complex.normSq_apply, cross]
    nlinarith only [sq_nonneg (z.re - η*w.re), sq_nonneg (z.im - η*w.im)]

theorem trace_at_unit {f d : ℝ → ℂ}
    (hd : ∀ x, HasDerivAt f (d x) x) (hc : Continuous d)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (η : ℝ) (hη : 0 < η) :
    ‖f y‖^2 ≤ (1+η⁻¹) * (∫ x in Icc (0:ℝ) 1, ‖f x‖^2) +
      η * (∫ x in Icc (0:ℝ) 1, ‖d x‖^2) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let U (t : ℝ) : ℝ := Complex.normSq (f t)
  let V (t : ℝ) : ℝ := Complex.normSq (d t)
  let W (t : ℝ) : ℝ := cross (f t) (d t)
  let H (t : ℝ) : ℝ := η⁻¹ * U t + η * V t
  have cU : Continuous U := continuous_normSq_comp hf
  have cV : Continuous V := continuous_normSq_comp hc
  have cW : Continuous W := by
    unfold W cross
    fun_prop
  have cH : Continuous H := (continuous_const.mul cU).add (continuous_const.mul cV)
  have nh (t : ℝ) : 0 ≤ H t :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hη.le) (Complex.normSq_nonneg _))
      (mul_nonneg hη.le (Complex.normSq_nonneg _))
  have wh (t : ℝ) : |W t| ≤ H t := cross_abs_le η hη _ _
  let B := Icc (0:ℝ) 1
  have hHB : IntegrableOn H B := cH.continuousOn.integrableOn_compact isCompact_Icc
  have hU : IntegrableOn U B := cU.continuousOn.integrableOn_compact isCompact_Icc
  have hV : IntegrableOn V B := cV.continuousOn.integrableOn_compact isCompact_Icc
  have piece {x z : ℝ} (hx : x ∈ B) (hz : z ∈ B) (h : x ≤ z) :
      (∫ v in Icc x z, |W v|) ≤ ∫ v in B, H v := by
    have hs : Icc x z ⊆ B := Icc_subset_Icc hx.1 hz.2
    exact (setIntegral_mono_on (cW.abs.continuousOn.integrableOn_compact isCompact_Icc)
      (hHB.mono_set hs) measurableSet_Icc (fun v _ => wh v)).trans
        (setIntegral_mono_set hHB (Eventually.of_forall nh) (Eventually.of_forall hs))
  have hp (x : ℝ) (hx : x ∈ B) : U y ≤ U x + ∫ v in B, H v := by
    have ft (a b : ℝ) (hab : a ≤ b) : (∫ v in Icc a b, W v) = U b - U a := by
      have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
        (fun t _ => hasDerivAt_normSq (hd t)) (cW.intervalIntegrable a b)
      rwa [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hft
    rcases le_total x y with hxy|hyx
    · have hnm := norm_integral_le_integral_norm (μ := (volume : Measure ℝ).restrict (Icc x y)) W
      simp only [Real.norm_eq_abs, ft x y hxy] at hnm
      have hh := (le_abs_self (U y-U x)).trans (hnm.trans (piece hx hy hxy))
      linarith only [hh]
    · have hnm := norm_integral_le_integral_norm (μ := (volume : Measure ℝ).restrict (Icc y x)) W
      simp only [Real.norm_eq_abs, ft y x hyx] at hnm
      have hh := (neg_le_abs (U x-U y)).trans (hnm.trans (piece hy hx hyx))
      linarith only [hh]
  have h := setIntegral_mono_on (f := fun _ : ℝ => U y)
    (g := fun x => U x + ∫ v in B, H v) (integrableOn_const.2 (by simp [B,Real.volume_Icc]))
    (hU.add (integrableOn_const.2 (by simp [B,Real.volume_Icc])))
    measurableSet_Icc hp
  have oneB : (volume : Measure ℝ).real B = 1 := by
    simp [B,Measure.real,Real.volume_Icc]
  rw [setIntegral_const, oneB, one_smul, integral_add hU (integrableOn_const.2
    (by simp [B,Real.volume_Icc])), setIntegral_const, oneB, one_smul] at h
  unfold H at h
  rw [integral_add (hU.const_mul _) (hV.const_mul _), integral_const_mul,
    integral_const_mul] at h
  rw [add_mul, one_mul]
  simpa only [B,U,V,Complex.sq_norm,add_assoc] using h

end MaYang.CanonicalUnitTrace
