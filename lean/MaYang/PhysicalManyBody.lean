import MaYang.ManyBodyCoordinates
import MaYang.ContactTrace
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! One genuine contact term of the finite-particle spatial Hamiltonian
on its compactly supported C¹ core. Spectators and pair center are
integrated using their ordinary Cartesian Lebesgue measure. -/

open MeasureTheory

namespace MaYang.PhysicalManyBody

open ManyBodyCoordinates

/-- No extra normalization factor is present in the contact measure.
The kinetic derivative is the exact directional derivative in the
relative coordinate (eᵢ−eⱼ)/2. -/
theorem cartesian_manyBody_core_trace {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {f : Cartesian (n+2) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ w : Cartesian n × ℝ, Complex.normSq (f ((toRelative i j).symm (w,0)))) ≤
      (1/(2*ℓ)) * (∫ x, Complex.normSq (fderiv ℝ f x (relativeDirection i j))) +
        (ℓ/2) * (∫ x, Complex.normSq (f x)) := by
  let F : ((Cartesian n × ℝ) × ℝ) → ℂ := f ∘ (toRelative i j).symm
  let D : ((Cartesian n × ℝ) × ℝ) → ℂ :=
    fun p => fderiv ℝ f ((toRelative i j).symm p) (relativeDirection i j)
  have hF : Continuous F := hf.continuous.comp (fromRelative_continuous i j)
  have hC : HasCompactSupport F :=
    hc.comp_isClosedEmbedding (toRelativeHomeomorph i j).symm.isClosedEmbedding
  have hD : Continuous D :=
    (ContinuousLinearMap.apply ℝ ℂ (relativeDirection i j)).continuous.comp
      ((hf.continuous_fderiv (by norm_num)).comp (fromRelative_continuous i j))
  have hder : ∀ w r, HasDerivAt (fun t => F (w,t)) (D (w,r)) r := by
    intro w r
    exact ((hf.differentiable (by norm_num) ((toRelative i j).symm (w,r))).hasFDerivAt)
      |>.comp_hasDerivAt r (fromRelative_slice_deriv i j w r)
  have h := ContactTrace.product_core_trace_bound volume hF hC hD hder ℓ hℓ
  have hmp := fromRelative_volume i j
  change (∫ w, Complex.normSq (f ((toRelative i j).symm (w,0)))) ≤
    (1/(2*ℓ)) * (∫ p, Complex.normSq (fderiv ℝ f ((toRelative i j).symm p) (relativeDirection i j))) +
      (ℓ/2) * (∫ p, Complex.normSq (f ((toRelative i j).symm p))) at h
  rwa [hmp.integral_comp' (fun x => Complex.normSq (fderiv ℝ f x (relativeDirection i j))),
    hmp.integral_comp' (fun x => Complex.normSq (f x))] at h

end MaYang.PhysicalManyBody
