import MaYang.PhysicalSpin
import Mathlib.GroupTheory.Perm.Sign

/-! Simultaneous permutation of coordinates and spin sites in L².
This defines the physical highest-weight sector without replacing it by
the entire fixed-magnetization sector. -/

open MeasureTheory Filter
open scoped Topology BigOperators
namespace MaYang.FermionicSector
open ManyBodyCoordinates CartesianWeakGraph CartesianFormComplete PhysicalSpin

noncomputable def permCoordinates {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    Cartesian N ≃ᵐ Cartesian N :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) τ

theorem permCoordinates_apply {N : ℕ} (τ : Equiv.Perm (Fin N)) (x : Cartesian N) (i : Fin N) :
    permCoordinates τ x i = x (τ.symm i) := by
  rw [permCoordinates,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,cast_eq]

noncomputable def permPullback {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    Ltwo N →ₗᵢ[ℝ] Ltwo N :=
  Lp.compMeasurePreservingₗᵢ ℝ (permCoordinates τ)
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ)

noncomputable def exchange {N : ℕ} (τ : Equiv.Perm (Fin N)) (u : Configuration N → Ltwo N) :
    Configuration N → Ltwo N :=
  fun σ => permPullback τ (u (σ ∘ τ.symm))

theorem exchange_apply_ae {N : ℕ} (τ : Equiv.Perm (Fin N))
    (u : Configuration N → Ltwo N) (σ : Configuration N) :
    (⇑(exchange τ u σ) : Cartesian N → ℂ) =ᵐ[volume]
      (fun x => u (σ ∘ τ.symm) (fun i => x (τ.symm i))) := by
  have h := Lp.coeFn_compMeasurePreserving (u (σ ∘ τ.symm))
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ)
  refine h.trans (Eventually.of_forall fun x => ?_)
  change u (σ ∘ τ.symm) (permCoordinates τ x) = _
  rw [show permCoordinates τ x = fun i => x (τ.symm i) from funext (permCoordinates_apply τ x)]

noncomputable def exchangeSign {N : ℕ} (τ : Equiv.Perm (Fin N)) : ℝ :=
  ((τ.sign : ℤˣ) : ℤ)

theorem exchange_continuous {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    Continuous (exchange τ) := by
  apply continuous_pi
  intro σ
  exact (permPullback τ).continuous.comp (continuous_apply (σ ∘ τ.symm))

def antisymmetric {N : ℕ} : Set (Configuration N → Ltwo N) :=
  {u | ∀ τ : Equiv.Perm (Fin N), exchange τ u = exchangeSign τ • u}

theorem antisymmetric_closed (N : ℕ) : IsClosed (antisymmetric (N := N)) := by
  let A (τ : Equiv.Perm (Fin N)) : Set (Configuration N → Ltwo N) :=
    {u | exchange τ u = exchangeSign τ • u}
  have h (τ : Equiv.Perm (Fin N)) : IsClosed (A τ) :=
    isClosed_eq (exchange_continuous τ) (continuous_id.const_smul _)
  convert isClosed_iInter h using 1
  ext u
  simp [antisymmetric,A]

def physicalGraph (N : ℕ) (J : ℝ) : Set (Configuration N → trappedGraph N) :=
  highestWeightGraph N J ∩ {u | (fun σ => (u σ).val.1) ∈ antisymmetric}

theorem physicalGraph_closed (N : ℕ) (J : ℝ) : IsClosed (physicalGraph N J) :=
  (highestWeightGraph_closed N J).inter ((antisymmetric_closed N).preimage
    (continuous_pi (fun σ => (continuous_fst.comp continuous_subtype_val).comp
      (continuous_apply σ))))

theorem physicalGraph_shifted_cauchy {n : ℕ} (J c : ℝ)
    (f : ℕ → Configuration (n+2) → trappedGraph (n+2))
    (hW : ∀ i, f i ∈ physicalGraph (n+2) J)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
      (∑ k, shifted c ((f i k).val - (f j k).val)) < ε) :
    ∃ p ∈ physicalGraph (n+2) J, Tendsto f atTop (𝓝 p) ∧
      Tendsto (fun i => ∑ k, shifted c ((f i k).val - (p k).val)) atTop (𝓝 0) := by
  obtain ⟨p,hp,hQ⟩ := finite_component_shifted_cauchy c f hf
  exact ⟨p,(physicalGraph_closed (n+2) J).mem_of_tendsto hp
    (Eventually.of_forall hW),hp,hQ⟩

end MaYang.FermionicSector
