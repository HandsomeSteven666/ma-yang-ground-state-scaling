import MaYang.CartesianWeak

/-! Multiplication on the genuine Cartesian weak derivative domain. -/

open MeasureTheory Set

namespace MaYang.CartesianWeak

open ManyBodyCoordinates

theorem directionalWeak_smul_multiplier {n : ℕ} {v : Cartesian n}
    {u g : Cartesian n → ℂ} {χ : Cartesian n → ℝ}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : IsDirectionalWeak v u g) (hχ : ContDiff ℝ 1 χ) :
    IsDirectionalWeak v (fun x => χ x • u x)
      (fun x => χ x • g x + fderiv ℝ χ x v • u x) := by
  intro φ hφ hφc
  let ψ := fun x => φ x * χ x
  let q := fun x => φ x * fderiv ℝ χ x v
  let r := fun x => fderiv ℝ φ x v * χ x
  have hψc : HasCompactSupport ψ := by
    apply hφc.mono'
    intro x hx
    apply subset_closure
    intro hz
    exact hx (by simp [ψ, hz])
  have hqc : HasCompactSupport q := by
    apply hφc.mono'
    intro x hx
    apply subset_closure
    intro hz
    exact hx (by simp [q, hz])
  have hrc : HasCompactSupport r := by
    apply (hφc.fderiv_apply (𝕜 := ℝ) v).mono'
    intro x hx
    apply subset_closure
    intro hz
    exact hx (by simp [r, hz])
  have cd {f : Cartesian n → ℝ} (h : ContDiff ℝ 1 f) :
      Continuous (fun x => fderiv ℝ f x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (h.continuous_fderiv (by norm_num))
  have hψg : Integrable (fun x => ψ x • g x) :=
    WeakContact.kernel_pairing_integrable
      (compactTest_memLp (hφ.continuous.mul hχ.continuous) hψc) hg
  have hqu : Integrable (fun x => q x • u x) :=
    WeakContact.kernel_pairing_integrable
      (compactTest_memLp (hφ.continuous.mul (cd hχ)) hqc) hu
  have hru : Integrable (fun x => r x • u x) :=
    WeakContact.kernel_pairing_integrable
      (compactTest_memLp ((cd hφ).mul hχ.continuous) hrc) hu
  have hD (x) : fderiv ℝ ψ x v = q x + r x := by
    have h := ((hφ.differentiable (by norm_num) x).hasFDerivAt.mul
      (hχ.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ ψ x = _ at h
    rw [h]
    simp [q, r, smul_eq_mul, mul_comm]
  have H := hw ψ (hφ.mul hχ) hψc
  simp_rw [hD, add_smul, integral_add hqu hru] at H
  change (∫ x, φ x • (χ x • g x + fderiv ℝ χ x v • u x)) +
    (∫ x, fderiv ℝ φ x v • (χ x • u x)) = 0
  simp_rw [smul_add, smul_smul]
  change (∫ x, ψ x • g x + q x • u x) + (∫ x, r x • u x) = 0
  rw [integral_add hψg hqu, add_assoc]
  exact H

end MaYang.CartesianWeak
