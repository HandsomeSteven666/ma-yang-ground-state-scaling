import MaYang.ModulusEnergy
import MaYang.PhysicalLadderEnergy

/-! Exchange covariance and the assembly of the componentwise modulus
on a chosen physical spin support. -/
open MeasureTheory Filter
open scoped Topology BigOperators

namespace MaYang.ModulusSpin
open ManyBodyCoordinates TrappedGraphLinear SmoothTrappedTrial PhysicalSpin
open FermionicSector CartesianWeakGraph CartesianFormComplete SpinSmoothDensity
open SameSpinGate ModulusBulk ModulusEnergy CartesianContactSum
variable {n : ℕ}
local notation "X" => Cartesian (n+2)
local notation "C" => Configuration (n+2)

theorem seedSign_exchange (τ : Equiv.Perm (Fin (n+2))) (x : ℝ) :
    seedSign (exchangeSign τ * x) = exchangeSign τ * seedSign x := by
  have H : exchangeSign τ = 1 ∨ exchangeSign τ = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
      simp [exchangeSign,h]
  rcases H with h | h
  · simp [h]
  · rw [h]
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have hpos : 0 < (-1 : ℝ) * x := by linarith
      simp [seedSign,hx,(not_lt.mpr hx.le),hpos]
    · simp [hx,seedSign]
    · have hneg : (-1 : ℝ) * x < 0 := by linarith
      simp [seedSign,hx,hx.not_lt,hneg,(not_lt.mpr hneg.le)]

theorem abs_exchangeSign (τ : Equiv.Perm (Fin (n+2))) :
    |exchangeSign τ| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
    simp [exchangeSign,h]

theorem signedLimit_pointAntisym {Φ : C → X → ℝ} {f : C → X → ℂ}
    (hΦ : ∀ (τ : Equiv.Perm (Fin (n+2))) σ x,
      Φ (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ * Φ σ x)
    (hf : pointAntisym f) :
    pointAntisym (signedLimit Φ f) := by
  intro τ σ x
  have hn : ‖f (σ ∘ τ.symm) (permCoordinates τ x)‖ = ‖f σ x‖ := by
    rw [hf τ σ x,norm_smul,Real.norm_eq_abs,abs_exchangeSign,one_mul]
  simp only [signedLimit,hΦ,hn,seedSign_exchange,Complex.ofReal_mul,Complex.real_smul]
  ring

theorem fermionic_of_pointAntisym {u : C → Ltwo (n+2)} {f : C → X → ℂ}
    (h : ∀ σ, (⇑(u σ) : X → ℂ) =ᵐ[volume] f σ)
    (hf : pointAntisym f) : u ∈ antisymmetric := by
  intro τ
  funext σ
  apply Lp.ext
  have ha := exchange_apply_ae τ u σ
  have hp : MeasurePreserving (permCoordinates τ) :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ
  have hb := hp.quasiMeasurePreserving.ae_eq_comp (h (σ ∘ τ.symm))
  filter_upwards [ha,hb,Lp.coeFn_smul (exchangeSign τ) (u σ),h σ]
    with x h1 h2 h3 h4
  change exchange τ u σ x = (exchangeSign τ • u σ) x
  rw [h1,h3,Pi.smul_apply,h4]
  rw [← funext (permCoordinates_apply τ x)]
  change u (σ ∘ τ.symm) (permCoordinates τ x) = f (σ ∘ τ.symm) (permCoordinates τ x) at h2
  rw [h2,hf τ σ x]


theorem exists_spin_graph_signed_modulus {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0))
    (hd : ∀ k, 0 < δ k) (htd : Tendsto δ atTop (𝓝 0))
    {Φ : C → X → ℝ} {f : C → X → ℂ} (active : Set C)
    (hΦ : ∀ (τ : Equiv.Perm (Fin (n+2))) σ x,
      Φ (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ * Φ σ x)
    (hcont : ∀ σ, Continuous (Φ σ))
    (hf : pointAntisym f) (hc : ∀ σ, ContDiff ℝ 1 (f σ))
    (hs : ∀ σ, HasCompactSupport (f σ))
    (hzero : ∀ σ, σ ∉ active → ∀ x, f σ x = 0)
    (hnodes : ∀ σ, σ ∈ active → ∀ y, Φ σ y = 0 →
      ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j) :
    ∃ q : C → trappedSubmodule (n+2),
      (∀ σ, (⇑(stateLinear (n+2) (q σ)) : X → ℂ) =ᵐ[volume] signedLimit Φ f σ) ∧
      (fun σ => stateLinear (n+2) (q σ)) ∈ antisymmetric ∧
      (∀ σ, σ ∉ active → q σ = 0) ∧
      ∀ σ,
        mass (q σ).val.1 = mass (fromSmooth (hc σ) (hs σ)).val.1 ∧
        contacts (q σ).val.1 (fun i => ⇑((q σ).val.2.1 i)) =
          contacts (fromSmooth (hc σ) (hs σ)).val.1
            (fun i => ⇑((fromSmooth (hc σ) (hs σ)).val.2.1 i)) ∧
        ∀ c : ℝ, form c (q σ).val.1 (fun i => ⇑((q σ).val.2.1 i)) ≤
          form c (fromSmooth (hc σ) (hs σ)).val.1
            (fun i => ⇑((fromSmooth (hc σ) (hs σ)).val.2.1 i)) := by
  classical
  have h (σ : C) : ∃ q : trappedSubmodule (n+2),
      (⇑(stateLinear (n+2) q) : X → ℂ) =ᵐ[volume] signedLimit Φ f σ ∧
      (σ ∉ active → q = 0) ∧
      mass q.val.1 = mass (fromSmooth (hc σ) (hs σ)).val.1 ∧
      contacts q.val.1 (fun i => ⇑(q.val.2.1 i)) =
        contacts (fromSmooth (hc σ) (hs σ)).val.1
          (fun i => ⇑((fromSmooth (hc σ) (hs σ)).val.2.1 i)) ∧
      ∀ c : ℝ, form c q.val.1 (fun i => ⇑(q.val.2.1 i)) ≤
        form c (fromSmooth (hc σ) (hs σ)).val.1
          (fun i => ⇑((fromSmooth (hc σ) (hs σ)).val.2.1 i)) := by
    by_cases hσ : σ ∈ active
    · obtain ⟨q,he,hm,hctr,hform⟩ :=
        exists_graph_signed_modulus_energy_le ha hta hd htd σ (hcont σ) hf (hc σ) (hs σ)
          (hnodes σ hσ)
      exact ⟨q,he,fun hk => False.elim (hk hσ),hm,hctr,hform⟩
    · have hrep : (⇑(stateLinear (n+2) (0 : trappedSubmodule (n+2))) : X → ℂ)
          =ᵐ[volume] (0 : X → ℂ) := by
        rw [map_zero]
        exact Lp.coeFn_zero ℂ 2 volume
      have hfrom : fromSmooth (hc σ) (hs σ) = 0 := by
        apply stateLinear_injective (n+2)
        apply Lp.ext
        filter_upwards [fromSmooth_state_ae (hc σ) (hs σ),hrep] with x hx hz
        exact hx.trans ((hzero σ hσ x).trans hz.symm)
      refine ⟨0,hrep.trans (Eventually.of_forall (fun x => ?_)),fun _ => rfl,?_⟩
      · simp [signedLimit,hzero σ hσ x]
      · rw [hfrom]
        exact ⟨rfl,rfl,fun _ => le_rfl⟩
  choose q hq hqzero hm hcontact hform using h
  exact ⟨q,hq,fermionic_of_pointAntisym hq (signedLimit_pointAntisym hΦ hf),
    hqzero,fun σ => ⟨hm σ,hcontact σ,hform σ⟩⟩


open PhysicalLadderEnergy

set_option synthInstance.maxHeartbeats 120000 in
theorem spinZ_eq_of_zero_off_weight (J : ℝ) (q : C → trappedSubmodule (n+2))
    (h : ∀ σ, weight σ ≠ J → q σ = 0) : spinZ (states q) = J • states q := by
  funext σ
  by_cases hσ : weight σ = J
  · simp [spinZ,hσ]
  · simp [spinZ,states,h σ hσ]

theorem equal_totalMass (u q : C → trappedSubmodule (n+2))
    (h : ∀ σ, mass (q σ).val.1 = mass (u σ).val.1) : totalMass q = totalMass u := by
  unfold totalMass states
  apply Finset.sum_congr rfl
  intro σ _
  change ‖(q σ).val.1‖ ^ 2 = ‖(u σ).val.1‖ ^ 2
  rw [← mass_lp, ← mass_lp, h σ]

theorem rayleigh_le_of_components {u q : C → trappedSubmodule (n+2)}
    (hM : totalMass q = totalMass u) (hpos : 0 < totalMass u) (c : ℝ)
    (h : ∀ σ, form c (q σ).val.1 (fun i => ⇑((q σ).val.2.1 i)) ≤
      form c (u σ).val.1 (fun i => ⇑((u σ).val.2.1 i))) :
    rayleigh c q ≤ rayleigh c u := by
  rw [rayleigh_eq_original c q (hM.symm ▸ hpos), rayleigh_eq_original c u hpos, hM]
  apply div_le_div_of_nonneg_right _ hpos.le
  exact Finset.sum_le_sum fun σ _ => h σ

end MaYang.ModulusSpin
