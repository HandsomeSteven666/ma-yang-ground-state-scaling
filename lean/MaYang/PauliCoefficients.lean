import MaYang.HermiteTensorComplete
import MaYang.OscillatorFilling
import MaYang.SpinWeights
import MaYang.FermionicSector

/-! Pauli exclusion at the level of genuine complex oscillator coefficients. -/
open MeasureTheory Filter
open scoped BigOperators
namespace MaYang.PauliCoefficients
open ManyBodyCoordinates CartesianWeakGraph FermionicSector PhysicalSpin HermiteL2
open HermiteProduct HermiteTensorComplete
variable {N : ℕ}

theorem perm_productMode (a : Fin N → ℕ) (τ : Equiv.Perm (Fin N)) (x : Cartesian N) :
    productMode a (permCoordinates τ x) = productMode (a ∘ τ) x := by
  unfold productMode
  apply Fintype.prod_equiv τ.symm
  intro i
  rw [permCoordinates_apply]
  simp

private theorem comp_swap_eq {E : Type*} (a : Fin N → E) (i j : Fin N) (h : a i = a j) :
    a ∘ (Equiv.swap i j) = a := by
  funext k
  by_cases hi : k=i
  · subst k; simp [h]
  by_cases hj : k=j
  · subst k; simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Repeated oscillator labels on two equal-spin slots have zero weight
in the actual many-body Fourier–Hermite expansion. -/
theorem same_spin_repeated_label_coefficient_zero
    (u : Configuration N → Ltwo N) (hu : u ∈ antisymmetric)
    (σ : Configuration N) (a : Fin N → ℕ) (i j : Fin N)
    (hne : i ≠ j) (hs : σ i = σ j) (ha : a i = a j) :
    @inner ℂ (Ltwo N) _ (complexMode a) (u σ) = 0 := by
  let τ := Equiv.swap i j
  have hsign : exchangeSign τ = -1 := by
    unfold exchangeSign τ
    rw [Equiv.Perm.sign_swap hne]
    norm_num
  have hex : exchange τ u σ = (-1 : ℝ) • u σ := by
    rw [show exchange τ u = exchangeSign τ • u from hu τ,Pi.smul_apply,hsign]
  have hs' : σ ∘ τ.symm = σ := by simpa [τ] using comp_swap_eq σ i j hs
  have ha' : a ∘ τ = a := comp_swap_eq a i j ha
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) τ
  have hp' : MeasurePreserving (permCoordinates τ) :=
    hp
  have hzero : (∫ x, productMode a x • u σ x) = -(∫ x, productMode a x • u σ x) := by
    conv_lhs => rw [← hp'.integral_comp (permCoordinates τ).measurableEmbedding
      (fun x => productMode a x • u σ x)]
    rw [← integral_neg]
    apply integral_congr_ae
    have he := exchange_apply_ae τ u σ
    rw [hs',hex] at he
    filter_upwards [he,Lp.coeFn_smul (-1 : ℝ) (u σ)] with x h₁ h₂
    rw [show (fun k => x (τ.symm k)) = permCoordinates τ x from
      (funext (permCoordinates_apply τ x)).symm] at h₁
    rw [perm_productMode,ha', ← h₁,h₂]
    simp only [Pi.smul_apply,neg_one_smul,smul_neg]
  rw [complexMode_inner]
  linear_combination (1/2:ℂ) * hzero


open SpinWeights OscillatorFilling
open Finset

theorem nonzero_coefficient_filling_bound
    (u : Configuration N → Ltwo N) (hu : u ∈ antisymmetric)
    (σ : Configuration N) (a : Fin N → ℕ)
    (h : @inner ℂ (Ltwo N) _ (complexMode a) (u σ) ≠ 0) :
    (((N-downCount σ : ℕ):ℝ)^2 + (downCount σ : ℝ)^2)/2 ≤
      ∑ i : Fin N, ((a i : ℝ)+1/2) := by
  let D : Finset (Fin N) := univ.filter (fun i => σ i = false)
  let U : Finset (Fin N) := univ.filter (fun i => ¬ σ i = false)
  have hcD : D.card = downCount σ := rfl
  have hc : D.card+U.card=N := by
    simpa only [sum_const, smul_eq_mul, mul_one,card_univ,Fintype.card_fin] using
      (sum_filter_add_sum_filter_not (univ : Finset (Fin N)) (fun i => σ i = false) (fun _ => (1 : ℕ)))
  have hcU : U.card = N-downCount σ := by omega
  have hD : Set.InjOn a D := by
    intro i hi j hj hij
    by_contra hne
    have hs : σ i = σ j := ((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm
    exact h (same_spin_repeated_label_coefficient_zero u hu σ a i j hne hs hij)
  have hU : Set.InjOn a U := by
    intro i hi j hj hij
    by_contra hne
    have h₁ : σ i ≠ false := (mem_filter.mp hi).2
    have h₂ : σ j ≠ false := (mem_filter.mp hj).2
    have hs : σ i = σ j := by cases hsi : σ i <;> cases hsj : σ j <;> simp_all
    exact h (same_spin_repeated_label_coefficient_zero u hu σ a i j hne hs hij)
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin N))
    (fun i => σ i = false) (fun i => (a i : ℝ)+1/2)
  change (∑ i ∈ D, ((a i : ℝ)+1/2)) + (∑ i ∈ U, ((a i : ℝ)+1/2)) = _ at hsplit
  rw [← hsplit, ← hcU, ← hcD]
  have hD' := filling_lower_on_finset D a hD
  have hU' := filling_lower_on_finset U a hU
  linarith

end MaYang.PauliCoefficients
