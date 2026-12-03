import MaYang.CartesianTraceLinear
import MaYang.SpinEnergyTransport
import MaYang.SpinExchange

/-! The original shifted contact form and mass carry the same adjacent
spin-ladder factors. -/
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 440000
namespace MaYang.PhysicalLadderEnergy
open ManyBodyCoordinates CartesianWeakGraph CartesianFormComplete PhysicalSpin SpinAlgebra
open TrappedGraphLinear CartesianTraceLinear SpinEnergyTransport CartesianContactSum

variable {n : ℕ}
noncomputable local instance (N : ℕ) : InnerProductSpace ℝ (Ltwo N) :=
  InnerProductSpace.rclikeToReal ℂ _
noncomputable local instance (N : ℕ) :
    InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure (Cartesian N × ℝ))) :=
  InnerProductSpace.rclikeToReal ℂ _

noncomputable abbrev D (n : ℕ) := trappedSubmodule (n+2)

theorem graph_eigen (J m : ℝ) (u : Configuration (n+2) → D n)
    (hm : spinZ (fun σ => stateLinear (n+2) (u σ)) = m • (fun σ => stateLinear (n+2) (u σ)))
    (hc : spinCasimir (fun σ => stateLinear (n+2) (u σ)) =
      (J*(J+1)) • (fun σ => stateLinear (n+2) (u σ))) :
    spinZ u = m • u ∧ spinCasimir u = (J*(J+1)) • u := by
  constructor
  · funext σ
    apply stateLinear_injective (n+2)
    have ht := congrFun ((map_Z (stateLinear (n+2)) u).trans hm) σ
    simpa only [Pi.smul_apply,map_smul] using ht
  · funext σ
    apply stateLinear_injective (n+2)
    have ht := congrFun ((map_casimir (stateLinear (n+2)) u).trans hc) σ
    simpa only [Pi.smul_apply,map_smul] using ht

theorem shifted_components (c : ℝ) (u : D n) :
    shifted c u.val =
      (1/2 : ℝ) * (∑ k, ‖derivativeLinear k u‖^2) +
      (1/2 : ℝ) * (∑ k, ‖multiplierLinear k u‖^2) +
      c * (∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), ‖traceLinear p u‖^2) +
      (shift n c + 1) * ‖stateLinear (n+2) u‖^2 := by
  unfold shifted form contacts
  rw [kinetic_graph,trap_graph u.property,mass_lp]
  simp only [traceLinear_norm_sq]
  rfl

private theorem energy_transfer (c a : ℝ) (u v : Configuration (n+2) → D n)
    (hm : (∑ σ, ‖stateLinear (n+2) (v σ)‖^2) = a * (∑ σ, ‖stateLinear (n+2) (u σ)‖^2))
    (hd : ∀ k : Fin (n+2), (∑ σ, ‖derivativeLinear k (v σ)‖^2) =
      a * (∑ σ, ‖derivativeLinear k (u σ)‖^2))
    (hw : ∀ k : Fin (n+2), (∑ σ, ‖multiplierLinear k (v σ)‖^2) =
      a * (∑ σ, ‖multiplierLinear k (u σ)‖^2))
    (ht : ∀ p : Pair n, (∑ σ, ‖traceLinear p (v σ)‖^2) =
      a * (∑ σ, ‖traceLinear p (u σ)‖^2)) :
    (∑ σ, shifted c (v σ).val) = a * (∑ σ, shifted c (u σ).val) := by
  simp_rw [shifted_components,Finset.sum_add_distrib,← Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Configuration (n+2)))) (t := (Finset.univ : Finset (Fin (n+2)))),
    Finset.sum_comm (s := (Finset.univ : Finset (Configuration (n+2)))) (t := PairAccounting.pairIndices (Fin (n+2)))]
  simp_rw [hm,hd,hw,ht,← Finset.mul_sum]
  ring

theorem raised_shifted_energy (J m c : ℝ) (u : Configuration (n+2) → D n)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    (∑ σ, shifted c (spinRaise u σ).val) =
      (J*(J+1)-m*(m+1)) * (∑ σ, shifted c (u σ).val) := by
  apply energy_transfer c _ u (spinRaise u)
  · exact raised_mapped_energy (stateLinear (n+2)) J m u hm hc
  · intro k; exact raised_mapped_energy (derivativeLinear k) J m u hm hc
  · intro k; exact raised_mapped_energy (multiplierLinear k) J m u hm hc
  · intro p; exact raised_mapped_energy (traceLinear p) J m u hm hc

theorem lowered_shifted_energy (J m c : ℝ) (u : Configuration (n+2) → D n)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    (∑ σ, shifted c (spinLower u σ).val) =
      (J*(J+1)-m*(m-1)) * (∑ σ, shifted c (u σ).val) := by
  apply energy_transfer c _ u (spinLower u)
  · exact lowered_mapped_energy (stateLinear (n+2)) J m u hm hc
  · intro k; exact lowered_mapped_energy (derivativeLinear k) J m u hm hc
  · intro k; exact lowered_mapped_energy (multiplierLinear k) J m u hm hc
  · intro p; exact lowered_mapped_energy (traceLinear p) J m u hm hc

open FermionicSector SpinExchange

noncomputable def states (u : Configuration (n+2) → D n) : Configuration (n+2) → Ltwo (n+2) :=
  fun σ => stateLinear (n+2) (u σ)

noncomputable def totalMass (u : Configuration (n+2) → D n) : ℝ :=
  ∑ σ, ‖states u σ‖^2

noncomputable def shiftedEnergy (c : ℝ) (u : Configuration (n+2) → D n) : ℝ :=
  ∑ σ, shifted c (u σ).val

noncomputable def rayleigh (c : ℝ) (u : Configuration (n+2) → D n) : ℝ :=
  shiftedEnergy c u / totalMass u - (shift n c + 1)

theorem rayleigh_eq_original (c : ℝ) (u : Configuration (n+2) → D n)
    (hm : 0 < totalMass u) :
    rayleigh c u = (∑ σ, form c (u σ).val.1 (fun k => ⇑((u σ).val.2.1 k))) /
      totalMass u := by
  have hm' : totalMass u = ∑ σ, mass (u σ).val.1 := by
    unfold totalMass states
    apply Finset.sum_congr rfl
    intro σ _
    exact (mass_lp _).symm
  have h : shiftedEnergy c u =
      (∑ σ, form c (u σ).val.1 (fun k => ⇑((u σ).val.2.1 k))) +
        (shift n c + 1) * totalMass u := by
    rw [hm']
    simp only [shiftedEnergy,shifted,Finset.sum_add_distrib,Finset.mul_sum]
  rw [rayleigh,h,add_div,mul_div_cancel_right₀ _ hm.ne',add_sub_cancel_right]

def jointSector (J m : ℝ) (u : Configuration (n+2) → D n) : Prop :=
  states u ∈ antisymmetric ∧ spinZ (states u) = m • states u ∧
    spinCasimir (states u) = (J*(J+1)) • states u

def quotients (J m c : ℝ) : Set ℝ :=
  {e | ∃ u : Configuration (n+2) → D n, jointSector J m u ∧ 0 < totalMass u ∧ rayleigh c u = e}

theorem raised_in_sector (J m : ℝ) {u : Configuration (n+2) → D n}
    (h : jointSector J m u) : jointSector J (m+1) (spinRaise u) := by
  have he : states (spinRaise u) = spinRaise (states u) := map_raise (stateLinear (n+2)) u
  unfold jointSector
  rw [he]
  exact ⟨raise_antisymmetric h.1, raised_weight m (states u) h.2.1,
    raised_casimir J m (states u) h.2.1 h.2.2⟩

theorem lowered_in_sector (J m : ℝ) {u : Configuration (n+2) → D n}
    (h : jointSector J m u) : jointSector J (m-1) (spinLower u) := by
  have he : states (spinLower u) = spinLower (states u) := map_lower (stateLinear (n+2)) u
  unfold jointSector
  rw [he]
  exact ⟨lower_antisymmetric h.1, lowered_weight m (states u) h.2.1,
    lowered_casimir J m (states u) h.2.1 h.2.2⟩

theorem adjacent_quotients (J m c : ℝ) (hk : 0 < ladderFactor J m) :
    quotients (n := n) J m c = quotients (n := n) J (m+1) c := by
  ext e
  constructor
  · rintro ⟨u,hu,hm,hr⟩
    obtain ⟨hz,hC⟩ := graph_eigen J m u hu.2.1 hu.2.2
    have hmass : totalMass (spinRaise u) = ladderFactor J m * totalMass u :=
      raised_mapped_energy (stateLinear (n+2)) J m u hz hC
    have hE : shiftedEnergy c (spinRaise u) = ladderFactor J m * shiftedEnergy c u :=
      raised_shifted_energy J m c u hz hC
    refine ⟨spinRaise u,raised_in_sector J m hu,(by rw [hmass]; exact mul_pos hk hm),?_⟩
    rw [rayleigh,hE,hmass,mul_div_mul_left _ _ hk.ne']
    exact hr
  · rintro ⟨u,hu,hm,hr⟩
    obtain ⟨hz,hC⟩ := graph_eigen J (m+1) u hu.2.1 hu.2.2
    have hF : J*(J+1)-(m+1)*(m+1-1) = ladderFactor J m := by unfold ladderFactor; ring
    have hmass : totalMass (spinLower u) = ladderFactor J m * totalMass u :=
      (lowered_mapped_energy (stateLinear (n+2)) J (m+1) u hz hC).trans
        (congrArg (· * totalMass u) hF)
    have hE : shiftedEnergy c (spinLower u) = ladderFactor J m * shiftedEnergy c u :=
      (lowered_shifted_energy J (m+1) c u hz hC).trans
        (congrArg (· * shiftedEnergy c u) hF)
    have hd := lowered_in_sector J (m+1) hu
    rw [add_sub_cancel_right] at hd
    refine ⟨spinLower u,hd,(by rw [hmass]; exact mul_pos hk hm),?_⟩
    rw [rayleigh,hE,hmass,mul_div_mul_left _ _ hk.ne']
    exact hr

end MaYang.PhysicalLadderEnergy
