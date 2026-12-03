import MaYang.CanonicalSmoothScalar

/-! Exact averaging into the spin-block scalar sector. Repeated assignments
give identical signed transforms when the original trial has the stabilizer. -/
open Set Function
open scoped BigOperators ContDiff
namespace MaYang.CanonicalGraphOrbit
open ManyBodyCoordinates PhysicalSpin FermionicSector GraphPermutation
  TrappedGraphLinear SpinOrbitComponent CanonicalSmoothScalar SmoothTrappedTrial

variable {d : ℕ}

def preserves {K : Type*} (a : Fin d → K) : Subgroup (Equiv.Perm (Fin d)) where
  carrier := {τ | a ∘ τ = a}
  one_mem' := rfl
  mul_mem' := by
    intro τ ρ ht hr
    funext i
    change a (τ (ρ i)) = a i
    exact (congrFun ht (ρ i)).trans (congrFun hr i)
  inv_mem' := by
    intro τ hτ
    funext i
    change a (τ.symm i) = a i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      (congrFun hτ (τ.symm i)).symm

noncomputable local instance finitePreserves {K : Type*} (a : Fin d → K) :
    Fintype (preserves a) := Fintype.ofFinite _

noncomputable def signedGraphMap (τ : Equiv.Perm (Fin d)) :
    trappedSubmodule d →ₗ[ℝ] trappedSubmodule d where
  toFun := signedAct τ
  map_add' u v := by
    apply stateLinear_injective d
    simp only [signedAct,map_smul,act_state,map_add,smul_add]
  map_smul' r u := by
    dsimp only [RingHom.id_apply]
    rw [signedAct,act_smul,smul_comm (exchangeSign τ) r]
    rfl

noncomputable def orbitSum (σ : Configuration d) (u : trappedSubmodule d) :
    trappedSubmodule d :=
  ∑ τ : preserves σ, signedAct τ.val u

theorem orbitSum_scalar (σ : Configuration d) (u : trappedSubmodule d) :
    orbitSum σ u ∈ scalarSector σ := by
  classical
  intro ρ hρ
  let ρ' : preserves σ := ⟨ρ,hρ⟩
  change signedGraphMap ρ (∑ τ : preserves σ, signedAct τ.val u) = _
  rw [map_sum]
  simp only [signedGraphMap,LinearMap.coe_mk,AddHom.coe_mk,signedAct_mul]
  exact Fintype.sum_equiv (Equiv.mulRight ρ') _ _ (fun _ => rfl)

theorem assignment_stabilizer {K : Type*} {a : Fin d → K}
    (τ ρ : Equiv.Perm (Fin d)) (h : a ∘ τ = a ∘ ρ) :
    τ*ρ⁻¹ ∈ preserves a := by
  change a ∘ ⇑(τ*ρ⁻¹) = a
  funext i
  change a (τ (ρ.symm i)) = a i
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h (ρ.symm i)

theorem same_assignment_signed {K : Type*} {σ : Configuration d} {a : Fin d → K}
    {u : trappedSubmodule d} (hstab : ∀ π ∈ preserves σ, π ∈ preserves a → signedAct π u = u)
    (τ ρ : preserves σ) (h : a ∘ τ.val = a ∘ ρ.val) :
    signedAct τ.val u = signedAct ρ.val u := by
  have hp : τ.val*ρ.val⁻¹ ∈ preserves σ := (preserves σ).mul_mem τ.property
    ((preserves σ).inv_mem ρ.property)
  have hh := hstab _ hp (assignment_stabilizer _ _ h)
  have ht := signedAct_mul (τ.val * ρ.val⁻¹) ρ.val u
  simp only [mul_assoc,inv_mul_cancel, mul_one,hh] at ht
  exact ht.symm

theorem smooth_stabilizer_fixed {K : Type*} {σ : Configuration d} {a : Fin d → K}
    {u : Cartesian d → ℂ} (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (ht : ∀ (i j : Fin d), i ≠ j → σ i = σ j → a i = a j →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x)
    (τ : Equiv.Perm (Fin d)) (hs : τ ∈ preserves σ) (ha : τ ∈ preserves a) :
    signedAct τ (fromSmooth hd hc) = fromSmooth hd hc := by
  let c := fun i : Fin d => (σ i,a i)
  have hv : c ∘ τ = c := by
    funext i
    exact Prod.ext (congrFun hs i) (congrFun ha i)
  apply perm_fixed_of_swaps _ τ hv
  intro i j hne he
  exact swap_fixed_graph_point hd hc hne (ht i j hne (congrArg Prod.fst he) (congrArg Prod.snd he))

theorem smooth_same_assignment_signed {K : Type*} {σ : Configuration d} {a : Fin d → K}
    {u : Cartesian d → ℂ} (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (ht : ∀ (i j : Fin d), i ≠ j → σ i = σ j → a i = a j →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x)
    (τ ρ : preserves σ) (h : a ∘ τ.val = a ∘ ρ.val) :
    signedAct τ.val (fromSmooth hd hc) = signedAct ρ.val (fromSmooth hd hc) :=
  same_assignment_signed (fun π hs ha => smooth_stabilizer_fixed hd hc ht π hs ha) τ ρ h

end MaYang.CanonicalGraphOrbit
