import MaYang.CanonicalGraphOrbit

/-! Group the actual spin-block orbit sum by distinct cell assignments. -/
open Set Function
open scoped BigOperators
namespace MaYang.CanonicalOrbitGrouping
open ManyBodyCoordinates PhysicalSpin FermionicSector GraphPermutation
  TrappedGraphLinear SpinOrbitComponent CanonicalGraphOrbit

variable {d : ℕ} {K : Type*}

noncomputable local instance finitePreserves (b : Fin d → K) :
    Fintype (preserves b) := Fintype.ofFinite _

def AssignmentOrbit (σ : Configuration d) (a : Fin d → K) :=
  Set.range (fun τ : preserves σ => a ∘ τ.val)

noncomputable def assignmentRep {σ : Configuration d} {a : Fin d → K}
    (b : AssignmentOrbit σ a) : preserves σ := Classical.choose b.property

theorem assignmentRep_spec {σ : Configuration d} {a : Fin d → K}
    (b : AssignmentOrbit σ a) : a ∘ (assignmentRep b).val = b.val :=
  Classical.choose_spec b.property

def assignmentClass {σ : Configuration d} (a : Fin d → K)
    (τ : preserves σ) : AssignmentOrbit σ a := ⟨_, ⟨τ,rfl⟩⟩

theorem assignmentClass_rep {σ : Configuration d} {a : Fin d → K}
    (b : AssignmentOrbit σ a) : assignmentClass a (assignmentRep b) = b :=
  Subtype.ext (assignmentRep_spec b)

noncomputable instance finiteOrbit (σ : Configuration d) (a : Fin d → K) :
    Fintype (AssignmentOrbit σ a) := by
  classical
  exact Fintype.ofSurjective (assignmentClass a) (fun b => ⟨_, assignmentClass_rep b⟩)

def CellStabilizer (σ : Configuration d) (a : Fin d → K) : Subgroup (Equiv.Perm (Fin d)) :=
  preserves σ ⊓ preserves a

noncomputable instance finiteCellStabilizer (σ : Configuration d) (a : Fin d → K) :
    Fintype (CellStabilizer σ a) := Fintype.ofFinite _

noncomputable def assignmentEquiv (σ : Configuration d) (a : Fin d → K) :
    preserves σ ≃ AssignmentOrbit σ a × CellStabilizer σ a where
  toFun τ :=
    let b := assignmentClass a τ
    let ρ := assignmentRep b
    (b, ⟨τ.val * ρ.val⁻¹, (preserves σ).mul_mem τ.property
      ((preserves σ).inv_mem ρ.property), assignment_stabilizer _ _ (assignmentRep_spec b).symm⟩)
  invFun B := ⟨B.2.val * (assignmentRep B.1).val,
    (preserves σ).mul_mem B.2.property.1 (assignmentRep B.1).property⟩
  left_inv τ := Subtype.ext (inv_mul_cancel_right _ _)
  right_inv := by
    rintro ⟨b,k⟩
    have he : assignmentClass a (⟨k.val * (assignmentRep b).val,
      (preserves σ).mul_mem k.property.1 (assignmentRep b).property⟩ : preserves σ) = b := by
      apply Subtype.ext
      change a ∘ ⇑(k.val * (assignmentRep b).val) = b.val
      rw [← assignmentRep_spec b]
      funext i
      exact congrFun k.property.2 ((assignmentRep b).val i)
    apply Prod.ext he
    apply Subtype.ext
    change k.val * (assignmentRep b).val * (assignmentRep _).val⁻¹ = k.val
    rw [he, mul_inv_cancel_right]

theorem cellStabilizer_card_pos (σ : Configuration d) (a : Fin d → K) :
    0 < Fintype.card (CellStabilizer σ a) :=
  Fintype.card_pos

theorem orbitSum_grouped (σ : Configuration d) (a : Fin d → K)
    (u : trappedSubmodule d)
    (hstab : ∀ π ∈ preserves σ, π ∈ preserves a → signedAct π u = u) :
    orbitSum σ u = Fintype.card (CellStabilizer σ a) •
      (∑ b : AssignmentOrbit σ a, signedAct (assignmentRep b).val u) := by
  classical
  unfold orbitSum
  calc
    _ = ∑ p : AssignmentOrbit σ a × CellStabilizer σ a,
          signedAct (assignmentRep p.1).val u := by
      apply Fintype.sum_equiv (assignmentEquiv σ a)
      intro τ
      exact same_assignment_signed hstab τ (assignmentRep (assignmentClass a τ))
        (assignmentRep_spec (assignmentClass a τ)).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp [Finset.sum_nsmul]

end MaYang.CanonicalOrbitGrouping
