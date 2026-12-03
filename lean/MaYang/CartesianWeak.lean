import MaYang.ManyBodyCoordinates
import MaYang.WeakContactDomain
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Transport compact tensor tests for a physical Cartesian weak
derivative along the relative coordinate. -/

open MeasureTheory Set

namespace MaYang.CartesianWeak

open ManyBodyCoordinates

abbrev Relative (n : ℕ) := (Cartesian n × ℝ) × ℝ

noncomputable def toRelativeLinear {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    Cartesian (n+2) →L[ℝ] Relative n :=
  LinearMap.toContinuousLinearMap
    { toFun := toRelative i j
      map_add' := fun x y => by
        simp [toRelative_apply, add_div,Pi.add_def]; ring_nf; simp
      map_smul' := fun c x => by
        simp [toRelative_apply, Pi.smul_apply, Pi.smul_def, smul_eq_mul]; ring_nf; simp }

@[simp] theorem toRelativeLinear_apply {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (x : Cartesian (n+2)) :
    toRelativeLinear i j x = toRelative i j x := rfl

theorem toRelativeLinear_direction {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    toRelativeLinear i j (relativeDirection i j) = (0,1) := by
  have hji : i.succAbove j ≠ i := Fin.succAbove_ne i j
  have h (k : Fin n) : i.succAbove (j.succAbove k) ≠ i.succAbove j :=
    fun hh => (Fin.succAbove_ne j k) (Fin.succAbove_right_injective hh)
  simp only [toRelativeLinear_apply,toRelative_apply,relativeDirection,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul]
  apply Prod.ext
  · apply Prod.ext
    · funext k
      simp [h, Fin.succAbove_ne]
    · norm_num [hji,hji.symm]
  · norm_num [hji,hji.symm]

/-- Standard weak directional derivative on finite Cartesian space;
test functions are scalar, genuinely C¹, and compactly supported. -/
def IsDirectionalWeak {n : ℕ} (v : Cartesian n) (u g : Cartesian n → ℂ) : Prop :=
  ∀ φ : Cartesian n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, φ x • g x) + (∫ x, (fderiv ℝ φ x v) • u x) = 0

theorem relative_tensor_test {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u g : Cartesian (n+2) → ℂ} (hw : IsDirectionalWeak (relativeDirection i j) u g)
    {η : Cartesian n × ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    {φ d : ℝ → ℝ} (hφ : ∀ r, HasDerivAt φ (d r) r) (hd : Continuous d)
    (hφc : HasCompactSupport φ) :
    (∫ p : Relative n, (η p.1 * φ p.2) • g ((toRelative i j).symm p)) +
      (∫ p : Relative n, (η p.1 * d p.2) • u ((toRelative i j).symm p)) = 0 := by
  let L := toRelativeLinear i j
  let q : Cartesian (n+2) → ℝ := fun x => η (L x).1 * φ (L x).2
  have hφ' : ContDiff ℝ 1 φ := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun x => (hφ x).differentiableAt, by
      have hh : deriv φ = d := funext fun x => (hφ x).deriv
      rw [hh]
      exact hd⟩
  have hq : ContDiff ℝ 1 q := ((hη.comp L.contDiff.fst).mul (hφ'.comp L.contDiff.snd))
  have hqC : HasCompactSupport q := by
    have hh : HasCompactSupport (fun p : Relative n => η p.1 * φ p.2) := by
      apply HasCompactSupport.intro (hηc.prod hφc)
      intro p hp
      by_contra h
      exact hp ⟨subset_closure (fun hh => h (by simp [hh])),
        subset_closure (fun hh => h (by simp [hh]))⟩
    exact hh.comp_isClosedEmbedding (toRelativeHomeomorph i j).isClosedEmbedding
  have hqD (x : Cartesian (n+2)) :
      fderiv ℝ q x (relativeDirection i j) = η (L x).1 * d (L x).2 := by
    have hA := ((hη.differentiable (by norm_num) (L x).1).hasFDerivAt).comp x
      (L.hasFDerivAt.fst (x := x))
    have hB := ((hφ (L x).2).hasFDerivAt).comp x
      (L.hasFDerivAt.snd (x := x))
    change fderiv ℝ (fun x => η (L x).1 * φ (L x).2) x _ = _
    have hh := (hA.mul hB).fderiv
    simp only [Function.comp_apply] at hh
    rw [hh]
    have h0 : L (relativeDirection i j) = (0,1) := toRelativeLinear_direction i j
    simp [h0, mul_comm]
  have H := hw q hq hqC
  simp_rw [hqD] at H
  have hmp := fromRelative_volume i j
  rw [← hmp.integral_comp' (fun x => q x • g x),
    ← hmp.integral_comp' (fun x => (η (L x).1 * d (L x).2) • u x)] at H
  simpa [q,L, Function.comp_def] using H


theorem compactTest_memLp {n : ℕ} {f : Cartesian n → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 volume := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  have hs : HasCompactSupport (fun x => f x^2) := by
    apply hc.mono'
    intro x hx
    apply subset_closure
    by_contra h
    exact hx (by simp [not_not.mp h])
  exact (hf.pow 2).integrable_of_hasCompactSupport hs

theorem derivativeTest_memLp {n : ℕ} {φ : Cartesian n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : Cartesian n) :
    MemLp (fun x => fderiv ℝ φ x v) 2 volume :=
  compactTest_memLp
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by norm_num)))
    (hc.fderiv_apply (𝕜 := ℝ) v)

/-- Genuine Cartesian coordinate weak derivatives give the Cartesian
weak derivative in the true physical relative direction. -/
theorem relative_from_partials {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u : Cartesian (n+2) → ℂ}
    {g : Fin (n+2) → Cartesian (n+2) → ℂ} (hu : MemLp u 2 volume)
    (hg : ∀ k, MemLp (g k) 2 volume)
    (hw : ∀ k, IsDirectionalWeak (Pi.single k 1) u (g k)) :
    IsDirectionalWeak (relativeDirection i j) u
      (fun x => (1/2 : ℝ) • (g i x - g (i.succAbove j) x)) := by
  intro φ hφ hc
  let k := i.succAbove j
  let A : Cartesian (n+2) → ℂ := fun x => φ x • g i x
  let B : Cartesian (n+2) → ℂ := fun x => φ x • g k x
  let C : Cartesian (n+2) → ℂ := fun x => fderiv ℝ φ x (Pi.single i 1) • u x
  let D : Cartesian (n+2) → ℂ := fun x => fderiv ℝ φ x (Pi.single k 1) • u x
  have htest := compactTest_memLp hφ.continuous hc
  have hA : Integrable A := WeakContact.kernel_pairing_integrable htest (hg i)
  have hB : Integrable B := WeakContact.kernel_pairing_integrable htest (hg k)
  have hC : Integrable C :=
    WeakContact.kernel_pairing_integrable (derivativeTest_memLp hφ hc _) hu
  have hD : Integrable D :=
    WeakContact.kernel_pairing_integrable (derivativeTest_memLp hφ hc _) hu
  have hi : (∫ x, A x) + (∫ x, C x) = 0 := hw i φ hφ hc
  have hj : (∫ x, B x) + (∫ x, D x) = 0 := hw k φ hφ hc
  have h1 (x : Cartesian (n+2)) : φ x • ((1/2 : ℝ) • (g i x - g k x)) =
      (1/2 : ℝ) • (A x - B x) := by simp [A,B,smul_sub,smul_comm (φ x) (1/2 : ℝ)]; ring
  have h2 (x : Cartesian (n+2)) : fderiv ℝ φ x (relativeDirection i j) • u x =
      (1/2 : ℝ) • (C x - D x) := by
    simp [relativeDirection, k,C,D,smul_sub,sub_smul,mul_smul,smul_eq_mul]
  change (∫ x, φ x • ((1/2 : ℝ) • (g i x - g k x))) +
    (∫ x, fderiv ℝ φ x (relativeDirection i j) • u x) = 0
  simp_rw [h1,h2,integral_smul,integral_sub hA hB,integral_sub hC hD]
  rw [← smul_add, show (∫ x, A x) - (∫ x, B x) + ((∫ x, C x) - (∫ x, D x)) =
      ((∫ x, A x) + ∫ x, C x) - ((∫ x, B x) + ∫ x, D x) by abel, hi,hj]
  simp
end MaYang.CartesianWeak
