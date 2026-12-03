import MaYang.GraphPermutation
import MaYang.SlaterPointSeed

/-! One scalar trapped component, alternating within each species,
is exactly equivalent to the whole fixed-weight fermionic graph. -/
open Filter MeasureTheory Set
open scoped BigOperators
set_option synthInstance.maxHeartbeats 100000
namespace MaYang.SpinOrbitComponent
open ManyBodyCoordinates CartesianWeakGraph FermionicSector PhysicalSpin SpinExchange
  TrappedGraphLinear PhysicalLadderEnergy GraphPermutation SlaterPointSeed
variable {N : ℕ}
local notation "C" => Configuration N
local notation "P" => Equiv.Perm (Fin N)
local notation "G" => trappedSubmodule N

def scalarSector (σ₀ : C) : Set G :=
  {u | ∀ τ : P, σ₀ ∘ τ = σ₀ → signedAct τ u = u}

theorem perm_weight_right (σ : C) (τ : P) : weight (σ ∘ τ) = weight σ := by
  simpa using perm_weight τ.symm σ

theorem exists_rep {σ₀ σ : C} (h : weight σ = weight σ₀) : ∃ τ : P, σ = σ₀ ∘ τ := by
  obtain ⟨τ,hτ⟩ := exists_perm_of_weight_eq σ σ₀ h
  refine ⟨τ,funext fun i => ?_⟩
  have hh := congrFun hτ (τ i)
  simpa only [Function.comp_apply,τ.symm_apply_apply] using hh

theorem rep_independent {σ₀ : C} {u : G} (hu : u ∈ scalarSector σ₀)
    (π τ : P) (h : σ₀ ∘ π = σ₀ ∘ τ) : signedAct π u = signedAct τ u := by
  have hfix : σ₀ ∘ (π*τ⁻¹ : P) = σ₀ := by
    funext i
    exact (congrFun h (τ.symm i)).trans (congrArg σ₀ (τ.apply_symm_apply i))
  calc
    signedAct π u = signedAct ((π*τ⁻¹)*τ : P) u := by simp
    _ = signedAct τ (signedAct (π*τ⁻¹ : P) u) := (signedAct_mul _ _ _).symm
    _ = signedAct τ u := by rw [hu _ hfix]

noncomputable def extend (σ₀ : C) (u : G) (σ : C) : G :=
  if h : weight σ = weight σ₀ then signedAct (Classical.choose (exists_rep h)) u else 0

theorem extend_off {σ₀ σ : C} (u : G) (h : weight σ ≠ weight σ₀) :
    extend σ₀ u σ = 0 := by simp [extend,h]

theorem extend_orbit {σ₀ : C} {u : G} (hu : u ∈ scalarSector σ₀) (τ : P) :
    extend σ₀ u (σ₀ ∘ τ) = signedAct τ u := by
  unfold extend
  rw [dif_pos (perm_weight_right σ₀ τ)]
  apply rep_independent hu
  exact (Classical.choose_spec (exists_rep (perm_weight_right σ₀ τ))).symm

theorem extend_base {σ₀ : C} {u : G} (hu : u ∈ scalarSector σ₀) :
    extend σ₀ u σ₀ = u := by
  simpa only [Equiv.Perm.coe_one,Function.comp_id,signedAct_one] using extend_orbit hu (1:P)

theorem extend_equivariant {σ₀ : C} {u : G} (hu : u ∈ scalarSector σ₀) (τ : P) (σ : C) :
    signedAct τ (extend σ₀ u (σ ∘ τ.symm)) = extend σ₀ u σ := by
  by_cases h : weight σ = weight σ₀
  · obtain ⟨ρ,hr⟩ := exists_rep h
    rw [hr,show (σ₀ ∘ ρ) ∘ τ.symm = σ₀ ∘ (ρ*τ⁻¹ : P) from rfl]
    rw [extend_orbit hu,extend_orbit hu,signedAct_mul,inv_mul_cancel_right]
  · rw [extend_off u h,extend_off u (by rwa [perm_weight])]
    unfold signedAct
    have hz : act τ (0 : G) = 0 := by
      apply stateLinear_injective N
      rw [act_state,map_zero,map_zero]
    rw [hz]
    exact smul_zero (exchangeSign τ)

theorem graph_fermionic_iff (p : C → G) :
    (fun σ => stateLinear N (p σ)) ∈ antisymmetric ↔
      ∀ (τ : P) (σ : C), signedAct τ (p (σ ∘ τ.symm)) = p σ := by
  have sgn (τ : P) : exchangeSign τ * exchangeSign τ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [exchangeSign,h]
  constructor
  · intro h τ σ
    apply stateLinear_injective N
    have hh := congrFun (h τ) σ
    change permPullback τ (stateLinear N (p (σ ∘ τ.symm))) =
      exchangeSign τ • stateLinear N (p σ) at hh
    rw [signedAct,map_smul,act_state,hh,smul_smul,sgn,one_smul]
  · intro h τ
    funext σ
    have hh := congrArg (stateLinear N) (h τ σ)
    rw [signedAct,map_smul,act_state] at hh
    change permPullback τ (stateLinear N (p (σ ∘ τ.symm))) = exchangeSign τ • stateLinear N (p σ)
    rw [← hh,smul_smul,sgn,one_smul]

theorem restrict_scalar {σ₀ : C} {p : C → G}
    (hp : (fun σ => stateLinear N (p σ)) ∈ antisymmetric) : p σ₀ ∈ scalarSector σ₀ := by
  intro τ hτ
  have h : σ₀ ∘ τ.symm = σ₀ := by
    funext i
    have hh := congrFun hτ (τ.symm i)
    simpa only [Function.comp_apply,τ.apply_symm_apply] using hh.symm
  have H := (graph_fermionic_iff p).mp hp τ σ₀
  rwa [h] at H

theorem restrict_extend {σ₀ : C} {p : C → G}
    (hp : (fun σ => stateLinear N (p σ)) ∈ antisymmetric)
    (hoff : ∀ σ, weight σ ≠ weight σ₀ → p σ = 0) :
    extend σ₀ (p σ₀) = p := by
  funext σ
  by_cases h : weight σ = weight σ₀
  · obtain ⟨τ,hτ⟩ := exists_rep h
    have H := (graph_fermionic_iff p).mp hp τ σ
    rw [hτ,show (σ₀ ∘ τ) ∘ τ.symm = σ₀ by
      funext i; exact congrArg σ₀ (τ.apply_symm_apply i)] at H
    rw [hτ,extend_orbit (restrict_scalar hp),H]
  · rw [extend_off (p σ₀) h,hoff σ h]

theorem extend_fermionic {σ₀ : C} {u : G} (hu : u ∈ scalarSector σ₀) :
    (fun σ => stateLinear N (extend σ₀ u σ)) ∈ antisymmetric :=
  (graph_fermionic_iff (extend σ₀ u)).2 (fun τ σ => extend_equivariant hu τ σ)

theorem extend_component_norm {σ₀ σ : C} {u : G} (hu : u ∈ scalarSector σ₀)
    (h : weight σ = weight σ₀) :
    ‖stateLinear N (extend σ₀ u σ)‖ = ‖stateLinear N u‖ := by
  obtain ⟨τ,rfl⟩ := exists_rep h
  rw [extend_orbit hu,signedAct_mass]

end MaYang.SpinOrbitComponent
