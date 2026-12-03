import MaYang.HermiteProduct
import MaYang.FermionicSector
import Mathlib.Data.Fintype.Perm

/-! Exact normalization and alternating pointwise structure of the
spinless spatial determinant of the first N oscillator modes. -/

open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace MaYang.SlaterTrial
open ManyBodyCoordinates FermionicSector HermiteProduct
variable {N : ℕ}

def labels (τ : Equiv.Perm (Fin N)) : Fin N → ℕ := fun i => (τ i).val

theorem labels_injective (N : ℕ) :
    Function.Injective (@labels N) := by
  intro τ π h
  apply Equiv.ext
  intro i
  exact Fin.ext (congrFun h i)

theorem orbit_orthonormal (N : ℕ) :
    Orthonormal ℝ (fun τ : Equiv.Perm (Fin N) => productL2 (labels τ)) :=
  productL2_orthonormal.comp labels (labels_injective N)

noncomputable def rawL2 (N : ℕ) : Lp ℝ 2 (volume : Measure (Cartesian N)) :=
  ∑ τ : Equiv.Perm (Fin N), exchangeSign τ • productL2 (labels τ)

theorem sign_sq (τ : Equiv.Perm (Fin N)) : exchangeSign τ ^ 2 = 1 := by
  rcases Int.units_eq_one_or τ.sign with h | h <;> norm_num [exchangeSign,h]

theorem rawL2_norm_sq (N : ℕ) : ‖rawL2 N‖^2 = (N.factorial : ℝ) := by
  rw [← real_inner_self_eq_norm_sq,rawL2,(orbit_orthonormal N).inner_sum]
  simp_rw [RCLike.conj_to_real,← pow_two,sign_sq]
  simp [Fintype.card_perm]

noncomputable def slaterL2 (N : ℕ) : Lp ℝ 2 (volume : Measure (Cartesian N)) :=
  (Real.sqrt (N.factorial : ℝ))⁻¹ • rawL2 N

theorem slaterL2_norm_sq (N : ℕ) : ‖slaterL2 N‖^2 = 1 := by
  have hN : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hs := Real.sqrt_pos.2 hN
  rw [slaterL2,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hs),mul_pow,rawL2_norm_sq,
    inv_pow,Real.sq_sqrt hN.le,inv_mul_cancel₀ hN.ne']

noncomputable def raw (N : ℕ) (x : Cartesian N) : ℝ :=
  ∑ τ : Equiv.Perm (Fin N), exchangeSign τ * productMode (labels τ) x

noncomputable def slater (N : ℕ) (x : Cartesian N) : ℝ :=
  (Real.sqrt (N.factorial : ℝ))⁻¹ * raw N x

private theorem coe_sum_ae {I : Type*} (s : Finset I) (u : I → Lp ℝ 2 (volume : Measure (Cartesian N))) :
    (⇑(∑ i ∈ s, u i) : Cartesian N → ℝ) =ᵐ[volume] fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℝ 2 (volume : Measure (Cartesian N)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j),ih] with x h₁ h₂
    simpa only [Pi.add_apply,h₂] using h₁

theorem rawL2_ae (N : ℕ) : (⇑(rawL2 N) : Cartesian N → ℝ) =ᵐ[volume] raw N := by
  have hh (τ : Equiv.Perm (Fin N)) :
      (⇑(exchangeSign τ • productL2 (labels τ)) : Cartesian N → ℝ) =ᵐ[volume]
        fun x => exchangeSign τ * productMode (labels τ) x := by
    filter_upwards [Lp.coeFn_smul (exchangeSign τ) (productL2 (labels τ)),
      (productMode_memLp (labels τ)).coeFn_toLp] with x h₁ h₂
    rw [h₁,Pi.smul_apply,show productL2 (labels τ) x = productMode (labels τ) x from h₂]
    rfl
  have hEa := ae_all_iff.2 hh
  filter_upwards [coe_sum_ae Finset.univ (fun τ : Equiv.Perm (Fin N) =>
    exchangeSign τ • productL2 (labels τ)),hEa] with x hx hy
  unfold rawL2
  rw [hx]
  simp only [hy,raw]

theorem slaterL2_ae (N : ℕ) : (⇑(slaterL2 N) : Cartesian N → ℝ) =ᵐ[volume] slater N := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (N.factorial : ℝ))⁻¹ (rawL2 N),rawL2_ae N]
    with x h₁ h₂
  change ((Real.sqrt (N.factorial : ℝ))⁻¹ • rawL2 N) x = _
  rw [h₁,Pi.smul_apply,h₂]
  rfl

theorem slater_mass (N : ℕ) : ∫ x, (slater N x)^2 = 1 := by
  have h := slaterL2_norm_sq N
  rw [← real_inner_self_eq_norm_sq,L2.inner_def] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [slaterL2_ae N] with x hx
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

private theorem perm_product (τ π : Equiv.Perm (Fin N)) (x : Cartesian N) :
    productMode (labels τ) (permCoordinates π x) = productMode (labels (τ*π)) x := by
  unfold productMode
  apply Fintype.prod_equiv π.symm
  intro i
  rw [permCoordinates_apply]
  have hi : (τ*π) (π.symm i) = τ i := by
    change τ (π (π.symm i)) = τ i
    rw [π.apply_symm_apply]
  simp only [labels,hi]

theorem raw_permute (π : Equiv.Perm (Fin N)) (x : Cartesian N) :
    raw N (permCoordinates π x) = exchangeSign π * raw N x := by
  unfold raw
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight π)
  intro τ
  change exchangeSign τ * productMode (labels τ) (permCoordinates π x) =
    exchangeSign π * (exchangeSign (τ*π) * productMode (labels (τ*π)) x)
  have hs : exchangeSign (τ*π) = exchangeSign τ * exchangeSign π := by
    unfold exchangeSign
    rw [Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]
  rw [perm_product,hs]
  calc
    _ = exchangeSign π ^ 2 * (exchangeSign τ * productMode (labels (τ*π)) x) := by
      rw [sign_sq,one_mul]
    _ = _ := by ring

theorem slater_permute (π : Equiv.Perm (Fin N)) (x : Cartesian N) :
    slater N (permCoordinates π x) = exchangeSign π * slater N x := by
  unfold slater
  rw [raw_permute]
  ring

theorem slater_zero_on_wall {i j : Fin N} (hij : i ≠ j)
    (x : Cartesian N) (hx : x i = x j) : slater N x = 0 := by
  let π : Equiv.Perm (Fin N) := Equiv.swap i j
  have he : permCoordinates π x = x := by
    funext k
    rw [permCoordinates_apply]
    change x ((Equiv.swap i j).symm k) = x k
    rw [Equiv.symm_swap]
    by_cases hi : k=i
    · subst k
      simpa using hx.symm
    · by_cases hj : k=j
      · subst k
        simpa using hx
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hs : exchangeSign π = -1 := by
    simp [exchangeSign,π,Equiv.Perm.sign_swap hij]
  have h := slater_permute π x
  rw [he,hs] at h
  linarith

private theorem integral_sum_mul_sum {I : Type*} [Fintype I]
    (f : I → Cartesian N → ℝ) (h : ∀ i, MemLp (f i) 2 volume) :
    (∫ x, (∑ i, f i x)*(∑ j, f j x)) =
      ∑ i, ∑ j, (∫ x, f i x * f j x) := by
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finset_sum Finset.univ]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum Finset.univ]
    intro j _
    exact (h i).integrable_mul (h j)
  · intro i _
    apply integrable_finset_sum Finset.univ
    intro j _
    exact (h i).integrable_mul (h j)

private noncomputable def coefficient (τ : Equiv.Perm (Fin N)) : ℝ :=
  (Real.sqrt (N.factorial : ℝ))⁻¹ * exchangeSign τ

private theorem coefficient_sq (τ : Equiv.Perm (Fin N)) : coefficient τ ^ 2 = (N.factorial:ℝ)⁻¹ := by
  have hN : 0 ≤ (N.factorial:ℝ) := by positivity
  rw [coefficient,mul_pow,sign_sq,mul_one,inv_pow,Real.sq_sqrt hN]

private theorem coefficient_sum_sq (N : ℕ) : (∑ τ : Equiv.Perm (Fin N), coefficient τ ^ 2) = 1 := by
  simp only [coefficient_sq,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem slater_eq_sum (N : ℕ) : slater N = fun x =>
    ∑ τ : Equiv.Perm (Fin N), coefficient τ * productMode (labels τ) x := by
  funext x
  unfold slater raw coefficient
  rw [Finset.mul_sum]
  simp only [mul_assoc]

theorem slater_partial (N : ℕ) (k : Fin N) (x : Cartesian N) :
    fderiv ℝ (slater N) x (Pi.single k 1) =
      ∑ τ : Equiv.Perm (Fin N), coefficient τ * partialMode (labels τ) k x := by
  rw [slater_eq_sum]
  have hd (τ : Equiv.Perm (Fin N)) : DifferentiableAt ℝ
      (fun y => coefficient τ * productMode (labels τ) y) x :=
    (productMode_differentiable (labels τ) x).const_mul _
  rw [fderiv_sum (fun i _ => hd i),ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro τ _
  rw [fderiv_const_mul (productMode_differentiable (labels τ) x) (coefficient τ)]
  simp [productMode_fderiv_apply, smul_eq_mul]

private theorem slater_x_sum (N : ℕ) (k : Fin N) (x : Cartesian N) :
    x k * slater N x =
      ∑ τ : Equiv.Perm (Fin N), coefficient τ * (x k * productMode (labels τ) x) := by
  rw [slater_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  ring

theorem slater_coordinate_energy (N : ℕ) (k : Fin N) :
    (1/2:ℝ)*(∫ x, (fderiv ℝ (slater N) x (Pi.single k 1))^2) +
     (1/2:ℝ)*(∫ x, (x k * slater N x)^2) =
    ∑ τ : Equiv.Perm (Fin N), coefficient τ^2 * ((labels τ k:ℝ)+1/2) := by
  simp only [slater_partial,slater_x_sum,pow_two]
  rw [integral_sum_mul_sum (fun τ x => coefficient τ * partialMode (labels τ) k x)
        (fun τ => (partialMode_memLp (labels τ) k).const_mul _),
      integral_sum_mul_sum (fun τ x => coefficient τ * (x k * productMode (labels τ) x))
        (fun τ => (product_x_memLp (labels τ) k).const_mul _)]
  have pull (f g : Cartesian N → ℝ) (a b : ℝ) :
      (∫ x, (a*f x)*(b*g x)) = (a*b)*(∫ x, f x*g x) := by
    simp_rw [show ∀ x, (a*f x)*(b*g x) = (a*b)*(f x*g x) by intro x; ring,integral_const_mul]
  simp_rw [pull,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_eq_single τ]
  · have hc := product_coordinate_energy (labels τ) (labels τ) k
    rw [productMode_integral,if_pos rfl] at hc
    linear_combination coefficient τ ^ 2 * hc
  · intro π _ hπ
    have hh : labels τ ≠ labels π := fun h => hπ ((labels_injective N h).symm)
    have hc := product_coordinate_energy (labels τ) (labels π) k
    rw [productMode_integral,if_neg hh,mul_zero] at hc
    linear_combination (coefficient τ*coefficient π) * hc
  · simp

private theorem sum_labels_twice (N : ℕ) :
    (∑ k : Fin N, (k.val:ℝ)) * 2 = (N:ℝ)*((N:ℝ)-1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Fin.sum_univ_castSucc, Fin.coe_castSucc, Fin.val_last, Nat.cast_succ]
    nlinarith only [ih]

theorem slater_spatial_energy (N : ℕ) :
    (∑ k : Fin N, ((1/2:ℝ)*(∫ x, (fderiv ℝ (slater N) x (Pi.single k 1))^2) +
      (1/2:ℝ)*(∫ x, (x k * slater N x)^2))) = (N:ℝ)^2/2 := by
  simp_rw [slater_coordinate_energy]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hh (τ : Equiv.Perm (Fin N)) : (∑ k : Fin N, ((labels τ k:ℝ)+1/2)) = (N:ℝ)^2/2 := by
    change (∑ k : Fin N, ((↑(τ k).val:ℝ)+1/2)) = _
    rw [show (∑ k : Fin N, ((↑(τ k).val:ℝ)+1/2)) =
        ∑ k : Fin N, ((↑k.val:ℝ)+1/2) from Fintype.sum_equiv τ _ _ (fun _ => rfl)]
    simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    linarith [sum_labels_twice N]
  simp_rw [hh]
  rw [← Finset.sum_mul,coefficient_sum_sq,one_mul]

theorem slater_memLp (N : ℕ) : MemLp (slater N) 2 volume :=
  (Lp.memLp (slaterL2 N)).ae_eq (slaterL2_ae N)

theorem slater_partial_memLp (N : ℕ) (k : Fin N) :
    MemLp (fun x => fderiv ℝ (slater N) x (Pi.single k 1)) 2 volume := by
  simp_rw [slater_partial]
  exact memLp_finset_sum Finset.univ (fun τ _ => (partialMode_memLp (labels τ) k).const_mul _)

theorem slater_x_memLp (N : ℕ) (k : Fin N) :
    MemLp (fun x => x k * slater N x) 2 volume := by
  simp_rw [slater_x_sum]
  exact memLp_finset_sum Finset.univ (fun τ _ => (product_x_memLp (labels τ) k).const_mul _)

theorem slater_differentiable (N : ℕ) : Differentiable ℝ (slater N) := by
  rw [slater_eq_sum]
  exact Differentiable.sum (fun τ _ => (productMode_differentiable (labels τ)).const_mul _)

end MaYang.SlaterTrial
