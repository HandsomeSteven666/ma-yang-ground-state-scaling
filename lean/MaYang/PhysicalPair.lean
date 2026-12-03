import MaYang.ContactMeasure
import MaYang.ContactTrace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Contact trace for two Cartesian particle coordinates on the smooth
complex core. The covector along the relative coordinate is (1/2,-1/2). -/

open MeasureTheory
open MaYang.ContactCoordinates

namespace MaYang.PhysicalPair

noncomputable abbrev relativeDirection : ℝ × ℝ := (1 / 2, -(1 / 2))

theorem hasDerivAt_particles_slice (c r : ℝ) :
    HasDerivAt (fun t => particles (c, t)) relativeDirection r := by
  have hm : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) r :=
    (hasDerivAt_id' r).div_const 2
  exact ((hasDerivAt_const r c).add hm).prodMk
    ((hasDerivAt_const r c).sub hm) |>.congr_deriv (by
      simp [relativeDirection, zero_sub])

/-- This is the δ(x−y) trace with the original d x d y Lebesgue volume and
d c along the contact, not an assumed trace identity. -/
theorem cartesian_core_trace {f : (ℝ × ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (ell : ℝ) (hell : 0 < ell) :
    (∫ c, Complex.normSq (f (c, c))) ≤
      (1 / (2 * ell)) * (∫ p, Complex.normSq (fderiv ℝ f p relativeDirection)) +
        (ell / 2) * (∫ p, Complex.normSq (f p)) := by
  let g : ℝ × ℝ → ℂ := f ∘ particles
  let d : ℝ × ℝ → ℂ := fun p => fderiv ℝ f (particles p) relativeDirection
  have hpc : Continuous particles := centerRelativeHomeomorph.symm.continuous
  have hgc : Continuous g := hf.continuous.comp hpc
  have hgs : HasCompactSupport g :=
    hc.comp_isClosedEmbedding centerRelativeHomeomorph.symm.isClosedEmbedding
  have hdc : Continuous d :=
    (ContinuousLinearMap.apply ℝ ℂ relativeDirection).continuous.comp
      ((hf.continuous_fderiv (by norm_num)).comp hpc)
  have hd : ∀ c r, HasDerivAt (fun t => g (c,t)) (d (c,r)) r := by
    intro c r
    have hp := hasDerivAt_particles_slice c r
    exact ((hf.differentiable (by norm_num) (particles (c,r))).hasFDerivAt).comp_hasDerivAt r hp
  have h := ContactTrace.product_core_trace_bound volume hgc hgs hdc hd ell hell
  change (∫ c, Complex.normSq (f (particles (c, 0)))) ≤
    (1 / (2 * ell)) * (∫ p, Complex.normSq (fderiv ℝ f (particles p) relativeDirection)) +
      (ell / 2) * (∫ p, Complex.normSq (f (particles p))) at h
  have hmp : MeasurePreserving centerRelativeEquiv.symm volume volume :=
    particles_measurePreserving
  have hk : (∫ p, Complex.normSq (fderiv ℝ f (particles p) relativeDirection)) =
      ∫ p, Complex.normSq (fderiv ℝ f p relativeDirection) :=
    hmp.integral_comp' (fun p => Complex.normSq (fderiv ℝ f p relativeDirection))
  have hm : (∫ p, Complex.normSq (f (particles p))) =
      ∫ p, Complex.normSq (f p) :=
    hmp.integral_comp' (fun p => Complex.normSq (f p))
  simpa only [hk, hm, on_collision] using h


private theorem relative_norm_le (A : (ℝ × ℝ) →L[ℝ] ℂ) :
    Complex.normSq (A relativeDirection) ≤
      (Complex.normSq (A (1,0)) + Complex.normSq (A (0,1))) / 2 := by
  have hdir : relativeDirection = (1 / 2 : ℝ) • ((1,0) - (0,1) : ℝ × ℝ) := by
    apply Prod.ext <;> norm_num [relativeDirection]
  rw [hdir, map_smul, map_sub]
  simp [Complex.normSq_apply]
  nlinarith only [sq_nonneg ((A (1,0)).re + (A (0,1)).re),
    sq_nonneg ((A (1,0)).im + (A (0,1)).im)]

/-- The physical trace bound against the original two-particle kinetic
form on compactly supported C¹ wavefunctions. -/
theorem cartesian_core_trace_kinetic {f : (ℝ × ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (ell : ℝ) (hell : 0 < ell) :
    (∫ c, Complex.normSq (f (c, c))) ≤
      (1 / (2 * ell)) * (∫ p,
        (Complex.normSq (fderiv ℝ f p (1,0)) +
          Complex.normSq (fderiv ℝ f p (0,1))) / 2) +
        (ell / 2) * (∫ p, Complex.normSq (f p)) := by
  have hi (v : ℝ × ℝ) : Integrable
      (fun p => Complex.normSq (fderiv ℝ f p v)) (volume : Measure (ℝ × ℝ)) := by
    have hcv : Continuous (fun p => fderiv ℝ f p v) :=
      (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp (hf.continuous_fderiv (by norm_num))
    have hcs := hc.fderiv_apply (𝕜 := ℝ) v
    have hc' := hcs.comp_left Complex.normSq_zero
    exact (ContactTrace.continuous_normSq_comp hcv).integrable_of_hasCompactSupport hc'
  have hmono : (∫ p, Complex.normSq (fderiv ℝ f p relativeDirection)) ≤
      ∫ p, (Complex.normSq (fderiv ℝ f p (1,0)) +
        Complex.normSq (fderiv ℝ f p (0,1))) / 2 :=
    integral_mono (hi _) (((hi (1,0)).add (hi (0,1))).div_const 2)
      (fun p => relative_norm_le (fderiv ℝ f p))
  exact (cartesian_core_trace hf hc ell hell).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hmono (by positivity)) _)


/-- The untrapped two-particle attractive energy on the complex C¹ core,
with the original 1/2 kinetic coefficient and exactly one contact. This
lower bound is not yet an attainment or full form-domain result. -/
theorem cartesian_core_pair_lower {f : (ℝ × ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (a : ℝ) (ha : 0 ≤ a) :
    -(a ^ 2 / 4) * (∫ p, Complex.normSq (f p)) ≤
      (∫ p, (Complex.normSq (fderiv ℝ f p (1,0)) +
        Complex.normSq (fderiv ℝ f p (0,1))) / 2) -
        a * (∫ c, Complex.normSq (f (c,c))) := by
  rcases eq_or_lt_of_le ha with he | hp
  · subst a
    have h := integral_nonneg (μ := (volume : Measure (ℝ × ℝ))) (fun p =>
      div_nonneg (add_nonneg (Complex.normSq_nonneg (fderiv ℝ f p (1,0)))
        (Complex.normSq_nonneg (fderiv ℝ f p (0,1)))) (by norm_num : (0 : ℝ) ≤ 2))
    simpa using h
  have h := cartesian_core_trace_kinetic hf hc (a / 2) (by linarith)
  have h' := mul_le_mul_of_nonneg_left h ha
  have ha' : a ≠ 0 := hp.ne'
  have hcoef : a * (1 / (2 * (a / 2))) = 1 := by field_simp
  rw [mul_add, ← mul_assoc, hcoef, one_mul, ← mul_assoc] at h'
  nlinarith only [h']

end MaYang.PhysicalPair
