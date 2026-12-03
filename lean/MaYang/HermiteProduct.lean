import MaYang.HermiteL2
import MaYang.ManyBodyCoordinates
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite Cartesian products of the physical orthonormal modes. -/
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace MaYang.HermiteProduct
open HermiteL2 ManyBodyCoordinates
variable {N : ℕ}

noncomputable def productMode (a : Fin N → ℕ) (x : Cartesian N) : ℝ :=
  ∏ i, normalized (a i) (x i)

theorem productMode_continuous (a : Fin N → ℕ) : Continuous (productMode a) := by
  apply continuous_finset_prod
  intro i _
  exact (normalized_continuous (a i)).comp (continuous_apply i)

theorem productMode_integral (a b : Fin N → ℕ) :
    (∫ x, productMode a x * productMode b x) = if a=b then 1 else 0 := by
  classical
  simp only [productMode,← Finset.prod_mul_distrib]
  rw [integral_fin_nat_prod_eq_prod (E := fun _ : Fin N => ℝ)
    (fun i x => normalized (a i) x * normalized (b i) x)]
  simp_rw [normalized_integral]
  by_cases h : a=b
  · subst b
    simp
  · have hi : ∃ i, a i ≠ b i := by
      by_contra! hu
      exact h (funext hu)
    obtain ⟨i,hi⟩ := hi
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem productMode_memLp (a : Fin N → ℕ) : MemLp (productMode a) 2 volume := by
  apply (memLp_two_iff_integrable_sq (productMode_continuous a).aestronglyMeasurable).2
  simp only [pow_two,productMode,← Finset.prod_mul_distrib]
  exact Integrable.fin_nat_prod (fun i =>
    (normalized_memLp (a i)).integrable_mul (normalized_memLp (a i)))

noncomputable def productL2 (a : Fin N → ℕ) : Lp ℝ 2 (volume : Measure (Cartesian N)) :=
  (productMode_memLp a).toLp (productMode a)

theorem productL2_orthonormal : Orthonormal ℝ (@productL2 N) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [L2.inner_def,← productMode_integral a b]
  apply integral_congr_ae
  filter_upwards [(productMode_memLp a).coeFn_toLp,(productMode_memLp b).coeFn_toLp]
    with x ha hb
  change ⟪(productL2 a) x,(productL2 b) x⟫ = _
  rw [show (productL2 a) x = productMode a x from ha,
    show (productL2 b) x = productMode b x from hb]
  simp [real_inner_comm,mul_comm]

theorem productMode_differentiable (a : Fin N → ℕ) : Differentiable ℝ (productMode a) := by
  intro x
  have h (i : Fin N) : DifferentiableAt ℝ (fun y : Cartesian N => normalized (a i) (y i)) x := by
    have hh := (normalized_hasDeriv (a i) (x i)).hasFDerivAt.comp x
      (hasFDerivAt_apply (𝕜 := ℝ) i x)
    exact hh.differentiableAt
  exact (HasFDerivAt.finset_prod (u := Finset.univ) (fun i _ => (h i).hasFDerivAt)).differentiableAt

noncomputable def partialMode (a : Fin N → ℕ) (k : Fin N) (x : Cartesian N) : ℝ :=
  ∏ i, if i=k then deriv (normalized (a i)) (x i) else normalized (a i) (x i)

theorem productMode_fderiv_apply (a : Fin N → ℕ) (k : Fin N) (x : Cartesian N) :
    fderiv ℝ (productMode a) x (Pi.single k 1) = partialMode a k x := by
  classical
  let D (i : Fin N) : Cartesian N →L[ℝ] ℝ :=
    (deriv (normalized (a i)) (x i)) • ContinuousLinearMap.proj i
  have h (i : Fin N) : HasFDerivAt (fun y : Cartesian N => normalized (a i) (y i)) (D i) x := by
    have hh := (normalized_hasDeriv (a i) (x i)).hasFDerivAt.comp x
      (hasFDerivAt_apply (𝕜 := ℝ) i x)
    refine hh.congr_fderiv ?_
    ext y
    simp [D,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    ring
  have hF := (HasFDerivAt.finset_prod (u := Finset.univ) (fun i _ => h i)).fderiv
  unfold productMode
  rw [hF,ContinuousLinearMap.sum_apply,Finset.sum_eq_single k]
  · simp only [D, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same,smul_eq_mul,mul_one]
    unfold partialMode
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [if_pos rfl]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.ne_of_mem_erase hi]
  · intro i _ hi
    simp [D,Pi.single_eq_of_ne hi]
  · simp

private theorem prod_memLp {f : Fin N → ℝ → ℝ} (h : ∀ i, MemLp (f i) 2 volume)
    (hc : ∀ i, Continuous (f i)) :
    MemLp (fun x : Cartesian N => ∏ i, f i (x i)) 2 volume := by
  have hm : Continuous (fun x : Cartesian N => ∏ i, f i (x i)) := by
    apply continuous_finset_prod
    intro i _
    exact (hc i).comp (continuous_apply i)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  simp only [pow_two,← Finset.prod_mul_distrib]
  exact Integrable.fin_nat_prod (fun i => (h i).integrable_mul (h i))

theorem partialMode_memLp (a : Fin N → ℕ) (k : Fin N) : MemLp (partialMode a k) 2 volume := by
  apply prod_memLp (f := fun i x => if i=k then deriv (normalized (a i)) x else normalized (a i) x)
  · intro i
    by_cases h : i=k
    · simpa [h] using normalized_deriv_memLp (a i)
    · simpa [h] using normalized_memLp (a i)
  · intro i
    by_cases h : i=k
    · simpa [h] using normalized_deriv_continuous (a i)
    · simpa [h] using normalized_continuous (a i)

theorem product_x_memLp (a : Fin N → ℕ) (k : Fin N) :
    MemLp (fun x => x k * productMode a x) 2 volume := by
  have he : (fun x => x k * productMode a x) =
      fun x : Cartesian N => ∏ i, if i=k then x i * normalized (a i) (x i) else normalized (a i) (x i) := by
    funext x
    unfold productMode
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    symm
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),if_pos rfl,mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.ne_of_mem_erase hi]
  rw [he]
  apply prod_memLp (f := fun i x => if i=k then x*normalized (a i) x else normalized (a i) x)
  · intro i
    by_cases h : i=k
    · simpa [h] using normalized_x_memLp (a i)
    · simpa [h] using normalized_memLp (a i)
  · intro i
    by_cases h : i=k
    · simpa [h] using continuous_id.mul (normalized_continuous (a i))
    · simpa [h] using normalized_continuous (a i)

private theorem replaced_pair (a b : Fin N → ℕ) (k : Fin N) (f g : ℝ → ℝ) :
    (∫ x : Cartesian N,
       (∏ i, if i=k then f (x i) else normalized (a i) (x i)) *
       (∏ i, if i=k then g (x i) else normalized (b i) (x i))) =
    (∫ x, f x * g x) *
       ∏ i ∈ Finset.univ.erase k, (∫ x, normalized (a i) x * normalized (b i) x) := by
  classical
  simp only [← Finset.prod_mul_distrib]
  rw [integral_fin_nat_prod_eq_prod (E := fun _ : Fin N => ℝ)
    (fun i x => (if i=k then f x else normalized (a i) x) *
      (if i=k then g x else normalized (b i) x))]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [Finset.ne_of_mem_erase hi]

private theorem coordinate_replacement (a : Fin N → ℕ) (k : Fin N) (x : Cartesian N) :
    x k * productMode a x =
      ∏ i, if i=k then x i * normalized (a i) (x i) else normalized (a i) (x i) := by
  unfold productMode
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  symm
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),if_pos rfl,mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  simp [Finset.ne_of_mem_erase hi]

private theorem partial_pair (a b : Fin N → ℕ) (k : Fin N) :
    (∫ x, partialMode a k x * partialMode b k x) =
       (∫ x, deriv (normalized (a k)) x * deriv (normalized (b k)) x) *
         ∏ i ∈ Finset.univ.erase k, (∫ x, normalized (a i) x * normalized (b i) x) := by
  unfold partialMode
  have h (d : Fin N → ℕ) (x : Cartesian N) (i : Fin N) :
      (if i=k then deriv (normalized (d i)) (x i) else normalized (d i) (x i)) =
        (if i=k then deriv (normalized (d k)) (x i) else normalized (d i) (x i)) := by
    by_cases hi : i=k <;> simp [hi]
  simp only [h]
  exact replaced_pair a b k _ _

private theorem weighted_pair (a b : Fin N → ℕ) (k : Fin N) :
    (∫ x, (x k * productMode a x)*(x k * productMode b x)) =
       (∫ x, (x*normalized (a k) x)*(x*normalized (b k) x)) *
         ∏ i ∈ Finset.univ.erase k, (∫ x, normalized (a i) x * normalized (b i) x) := by
  simp only [coordinate_replacement]
  have h (d : Fin N → ℕ) (x : Cartesian N) (i : Fin N) :
      (if i=k then x i * normalized (d i) (x i) else normalized (d i) (x i)) =
        (if i=k then x i * normalized (d k) (x i) else normalized (d i) (x i)) := by
    by_cases hi : i=k <;> simp [hi]
  simp only [h]
  exact replaced_pair a b k (fun x => x * normalized (a k) x) (fun x => x * normalized (b k) x)

theorem product_coordinate_energy (a b : Fin N → ℕ) (k : Fin N) :
    (1/2 : ℝ)*(∫ x, partialMode a k x * partialMode b k x) +
      (1/2 : ℝ)*(∫ x, (x k * productMode a x)*(x k * productMode b x)) =
     ((b k : ℝ)+1/2) * (∫ x, productMode a x * productMode b x) := by
  rw [partial_pair,weighted_pair]
  simp only [productMode,← Finset.prod_mul_distrib]
  rw [integral_fin_nat_prod_eq_prod (E := fun _ : Fin N => ℝ)
    (fun i x => normalized (a i) x * normalized (b i) x)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),normalized_integral (a k) (b k)]
  linear_combination (∏ i ∈ Finset.univ.erase k, (∫ x, normalized (a i) x * normalized (b i) x)) *
    normalized_formPair (a k) (b k)

theorem product_form_energy (a b : Fin N → ℕ) :
    (∑ k, ((1/2 : ℝ)*(∫ x, partialMode a k x * partialMode b k x) +
      (1/2 : ℝ)*(∫ x, (x k * productMode a x)*(x k * productMode b x)))) =
     (∑ k, ((b k : ℝ)+1/2)) * (if a=b then 1 else 0) := by
  simp_rw [product_coordinate_energy]
  rw [← Finset.sum_mul,productMode_integral]


private theorem fderiv_scalar_product_coordinate (g : Fin N → ℝ → ℝ) (d : Fin N → ℝ)
    (x : Cartesian N) (k : Fin N) (h : ∀ i, HasDerivAt (g i) (d i) (x i)) :
    fderiv ℝ (fun y : Cartesian N => ∏ i, g i (y i)) x (Pi.single k 1) =
      d k * ∏ i ∈ Finset.univ.erase k, g i (x i) := by
  classical
  let D (i : Fin N) : Cartesian N →L[ℝ] ℝ := d i • ContinuousLinearMap.proj i
  have h' (i : Fin N) : HasFDerivAt (fun y : Cartesian N => g i (y i)) (D i) x := by
    refine ((h i).hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) i x)).congr_fderiv ?_
    ext y
    simp [D,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    ring
  rw [(HasFDerivAt.finset_prod (u := Finset.univ) (fun i _ => h' i)).fderiv,
    ContinuousLinearMap.sum_apply,Finset.sum_eq_single k]
  · simp [D,mul_comm]
  · intro i _ hi
    simp [D,Pi.single_eq_of_ne hi]
  · simp

theorem partialMode_fderiv_same (a : Fin N → ℕ) (k : Fin N) (x : Cartesian N) :
    fderiv ℝ (partialMode a k) x (Pi.single k 1) =
      deriv (deriv (normalized (a k))) (x k) *
        ∏ i ∈ Finset.univ.erase k, normalized (a i) (x i) := by
  let g (i : Fin N) (z : ℝ) := if i=k then deriv (normalized (a i)) z else normalized (a i) z
  let d (i : Fin N) := if i=k then deriv (deriv (normalized (a i))) (x i)
    else deriv (normalized (a i)) (x i)
  have h (i : Fin N) : HasDerivAt (g i) (d i) (x i) := by
    by_cases hi : i=k
    · subst i
      simp only [g,d,if_pos rfl]
      exact normalized_hasDeriv2 (a k) (x k)
    · simpa [g,d,hi] using normalized_hasDeriv (a i) (x i)
  change fderiv ℝ (fun y : Cartesian N => ∏ i, g i (y i)) x (Pi.single k 1) = _
  rw [fderiv_scalar_product_coordinate g d x k h]
  simp only [d,if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [g,Finset.ne_of_mem_erase hi]

theorem product_oscillator_coordinate (a : Fin N → ℕ) (k : Fin N) (x : Cartesian N) :
    -(1/2:ℝ)*fderiv ℝ (partialMode a k) x (Pi.single k 1) +
      ((x k)^2/2)*productMode a x = ((a k : ℝ)+1/2)*productMode a x := by
  rw [partialMode_fderiv_same, productMode,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  linear_combination (∏ i ∈ Finset.univ.erase k, normalized (a i) (x i)) *
    normalized_oscillator (a k) (x k)


theorem partialMode_contDiff (a : Fin N → ℕ) (k : Fin N) : ContDiff ℝ 1 (partialMode a k) := by
  unfold partialMode
  apply contDiff_prod
  intro i _
  by_cases hi : i=k
  · simp only [hi,if_pos rfl]
    exact (contDiff_one_iff_deriv.mpr
      ⟨fun x => (normalized_hasDeriv2 (a k) x).differentiableAt, normalized_deriv2_continuous (a k)⟩).comp
      ((ContinuousLinearMap.proj k : Cartesian N →L[ℝ] ℝ).contDiff)
  · simp only [hi,if_neg]
    exact (contDiff_one_iff_deriv.mpr
      ⟨fun x => (normalized_hasDeriv (a i) x).differentiableAt, normalized_deriv_continuous (a i)⟩).comp
      ((ContinuousLinearMap.proj i : Cartesian N →L[ℝ] ℝ).contDiff)

end MaYang.HermiteProduct
