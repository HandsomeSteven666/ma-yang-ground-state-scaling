import MaYang.WeakContactDomain
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The weak derivative, and hence its contact trace, depends only
on the almost-everywhere state class. -/

open MeasureTheory
open scoped ContDiff

namespace MaYang.WeakContact

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem IsWeakDerivative.congr_ae {u u' g g' : ℝ → H}
    (hw : IsWeakDerivative u g) (hu : u =ᵐ[volume] u') (hg : g =ᵐ[volume] g') :
    IsWeakDerivative u' g' := by
  intro f d hd hdc hc
  have h := hw f d hd hdc hc
  rw [integral_congr_ae (hg.mono (fun x hx => congrArg (f x • ·) hx)),
    integral_congr_ae (hu.mono (fun x hx => congrArg (d x • ·) hx))] at h
  exact h

/-- On the L² weak domain, the derivative is unique up to a.e. equality. -/
theorem weak_derivative_unique {u g g' : ℝ → H} (hg : MemLp g 2 volume)
    (hg' : MemLp g' 2 volume) (hw : IsWeakDerivative u g)
    (hw' : IsWeakDerivative u g') : g =ᵐ[volume] g' := by
  apply ae_eq_of_integral_contDiff_smul_eq
    (hg.locallyIntegrable (by norm_num)) (hg'.locallyIntegrable (by norm_num))
  intro f hf hc
  have hc1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hder : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x => (hc1.differentiable (by norm_num) x).hasDerivAt
  have hcont := hc1.continuous_deriv le_rfl
  exact (add_eq_zero_iff_eq_neg.mp (hw f _ hder hcont hc)).trans
    (add_eq_zero_iff_eq_neg.mp (hw' f _ hder hcont hc)).symm

theorem weakTrace_congr_state_ae {u u' g g' : ℝ → H}
    (hu : u =ᵐ[volume] u') (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume)
    (hw : IsWeakDerivative u g) (hw' : IsWeakDerivative u' g') :
    weakTrace u g = weakTrace u' g' :=
  weakTrace_congr_ae hu
    (weak_derivative_unique hg hg' (hw.congr_ae hu Filter.EventuallyEq.rfl) hw')

end MaYang.WeakContact
