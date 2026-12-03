import MaYang.SlaterModeTrial

/-! The exact norm of the unnormalized oscillator Slater trial. -/
open MeasureTheory
open scoped BigOperators
namespace MaYang.SlaterModeMass
open SlaterModeTrial ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear
open PhysicalSpin PhysicalLadderEnergy HermiteTensorComplete

variable {N : ℕ}

theorem coefficient_pred_iff (σ₀ σ : Configuration N) (τ : P N) :
    σ ∘ τ.symm = σ₀ ↔ σ = σ₀ ∘ τ := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (τ i)
    simpa using hi
  · intro h
    rw [h]
    funext i
    simp

theorem spin_modes_orthogonal (σ₀ σ : Configuration N) (a : Fin N → ℕ)
    (hinj : Function.Injective (fun i => (σ₀ i,a i))) (τ π : P N) :
    let V := fun ρ : P N => coefficient σ₀ σ ρ • complexMode (a ∘ ρ)
    @inner ℂ (Ltwo N) _ (V τ) (V π) =
      if τ=π then ((coefficient σ₀ σ τ : ℝ) : ℂ)^2 else 0 := by
  classical
  dsimp
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  rw [orthonormal_iff_ite.1 (complexMode_orthonormal (N:=N))]
  by_cases ht : τ=π
  · subst π
    simp [pow_two]
  · rw [if_neg ht]
    by_cases hs : σ ∘ τ.symm = σ₀
    · by_cases hs' : σ ∘ π.symm = σ₀
      · have hmode : a ∘ τ ≠ a ∘ π := by
          intro h
          apply ht
          apply Equiv.ext
          intro i
          apply hinj
          apply Prod.ext
          · exact (congrFun ((coefficient_pred_iff σ₀ σ τ).1 hs) i).symm.trans
              (congrFun ((coefficient_pred_iff σ₀ σ π).1 hs') i)
          · exact congrFun h i
        simp [hmode]
      · simp [coefficient,hs']
    · simp [coefficient,hs]

theorem trial_component_mass (σ₀ σ : Configuration N) (a : Fin N → ℕ)
    (hinj : Function.Injective (fun i => (σ₀ i,a i))) :
    ‖(trial σ₀ a σ).val.1‖^2 = ∑ τ : P N, coefficient σ₀ σ τ ^ 2 := by
  classical
  have H : @inner ℂ (Ltwo N) _ (trial σ₀ a σ).val.1 (trial σ₀ a σ).val.1 =
      ∑ τ : P N, ((coefficient σ₀ σ τ : ℝ) : ℂ)^2 := by
    rw [trial_state,sum_inner]
    simp_rw [inner_sum,spin_modes_orthogonal σ₀ σ a hinj]
    simp
  simp only [inner_self_eq_norm_sq_to_K] at H
  change (((‖(trial σ₀ a σ).val.1‖ : ℝ) : ℂ)^2) = _ at H
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum] at H
  exact Complex.ofReal_injective H

theorem trial_totalMass {n : ℕ} (σ₀ : Configuration (n+2)) (a : Fin (n+2) → ℕ)
    (hinj : Function.Injective (fun i => (σ₀ i,a i))) :
    totalMass (trial σ₀ a) = (Fintype.card (P (n+2)):ℝ) := by
  classical
  change (∑ σ, ‖(trial σ₀ a σ).val.1‖^2) = _
  simp_rw [trial_component_mass σ₀ _ a hinj]
  rw [Finset.sum_comm]
  have he (σ : Configuration (n+2)) (τ : P (n+2)) :
      coefficient σ₀ σ τ ^ 2 = if σ=σ₀ ∘ τ then 1 else 0 := by
    by_cases h : σ = σ₀ ∘ τ
    · have hp := (coefficient_pred_iff σ₀ σ τ).2 h
      simpa only [coefficient,if_pos h,if_pos hp,pow_two] using sign_sq τ
    · have hp : σ ∘ τ.symm ≠ σ₀ := fun h' => h ((coefficient_pred_iff σ₀ σ τ).1 h')
      simp [coefficient,h,hp]
  simp_rw [he]
  simp

end MaYang.SlaterModeMass
