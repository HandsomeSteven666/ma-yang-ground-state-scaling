import MaYang.FermionicSector
import MaYang.SpinAlgebra

/-! The concrete site spin operators commute with simultaneous
coordinate/spin exchange in the physical L² state space. -/
open scoped BigOperators
namespace MaYang.SpinExchange
open PhysicalSpin FermionicSector CartesianWeakGraph
variable {N : ℕ}

theorem perm_weight (τ : Equiv.Perm (Fin N)) (σ : Configuration N) :
    weight (σ ∘ τ.symm) = weight σ := by
  unfold weight
  exact Fintype.sum_equiv τ.symm _ _ (fun _ => rfl)

theorem perm_update (τ : Equiv.Perm (Fin N)) (σ : Configuration N) (k : Fin N) (b : Bool) :
    Function.update (σ ∘ τ.symm) (τ k) b = (Function.update σ k b) ∘ τ.symm := by
  funext i
  by_cases h : i = τ k
  · subst i
    simp only [Function.comp_apply,Equiv.symm_apply_apply,Function.update_self]
    rw [τ.symm_apply_apply, Function.update_self]
  · have hn : τ.symm i ≠ k := fun hh => h (by simpa using congrArg τ hh)
    simp [Function.update_of_ne h,Function.update_of_ne hn]

theorem exchange_Z (τ : Equiv.Perm (Fin N)) (u : Configuration N → Ltwo N) :
    exchange τ (spinZ u) = spinZ (exchange τ u) := by
  funext σ
  change permPullback τ (weight (σ ∘ τ.symm) • u (σ ∘ τ.symm)) = weight σ • _
  rw [map_smul,perm_weight]
  rfl

theorem exchange_raise (τ : Equiv.Perm (Fin N)) (u : Configuration N → Ltwo N) :
    exchange τ (spinRaise u) = spinRaise (exchange τ u) := by
  funext σ
  change permPullback τ (∑ i, if σ (τ.symm i) then
      u (Function.update (σ ∘ τ.symm) i false) else 0) =
    ∑ k, if σ k then permPullback τ (u ((Function.update σ k false) ∘ τ.symm)) else 0
  rw [map_sum]
  apply Fintype.sum_equiv τ.symm
  intro i
  have h := perm_update τ σ (τ.symm i) false
  simp only [Equiv.apply_symm_apply] at h
  rw [h]
  cases hi : σ (τ.symm i) <;> simp [hi]

theorem exchange_lower (τ : Equiv.Perm (Fin N)) (u : Configuration N → Ltwo N) :
    exchange τ (spinLower u) = spinLower (exchange τ u) := by
  funext σ
  change permPullback τ (∑ i, if σ (τ.symm i) then 0 else
      u (Function.update (σ ∘ τ.symm) i true)) =
    ∑ k, if σ k then 0 else permPullback τ (u ((Function.update σ k true) ∘ τ.symm))
  rw [map_sum]
  apply Fintype.sum_equiv τ.symm
  intro i
  have h := perm_update τ σ (τ.symm i) true
  simp only [Equiv.apply_symm_apply] at h
  rw [h]
  cases hi : σ (τ.symm i) <;> simp [hi]

noncomputable local instance : InnerProductSpace ℝ (Ltwo N) :=
  InnerProductSpace.rclikeToReal ℂ _

theorem raise_antisymmetric {u : Configuration N → Ltwo N} (hu : u ∈ antisymmetric) :
    spinRaise u ∈ antisymmetric := by
  intro τ
  rw [exchange_raise, hu τ, SpinAlgebra.spinRaise_smul]

theorem lower_antisymmetric {u : Configuration N → Ltwo N} (hu : u ∈ antisymmetric) :
    spinLower u ∈ antisymmetric := by
  intro τ
  rw [exchange_lower, hu τ, SpinAlgebra.spinLower_smul]

end MaYang.SpinExchange
