import MaYang.ProjectionOverlap
import MaYang.RepulsivePenalty
import MaYang.SlaterPointSeed

/-! Reduction from fixed magnetization to its lowest total-spin sector in the
original trapped contact model. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators InnerProductSpace
namespace MaYang.WeightInfimum
open ManyBodyCoordinates PhysicalSpin PhysicalLadderEnergy HighestProjection SpinProjectionLift
  CartesianWeakGraph CartesianFormComplete FermionicSector ProjectionOverlap
  SpinWeightDensity CartesianTraceLinear TrappedGraphLinear RepulsivePenalty
variable {n : ℕ}
local notation "C" => Configuration (n+2)
local notation "X" => Cartesian (n+2)
local notation "G" => D n

theorem shiftedEnergy_smul (c a : ℝ) (u : C → G) :
    shiftedEnergy c (a • u) = a^2 * shiftedEnergy c u := by
  unfold shiftedEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Pi.smul_apply,shifted_components,shifted_components]
  simp only [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← Finset.mul_sum]
  ring

theorem rayleigh_smul (c a : ℝ) (ha : a ≠ 0) (u : C → G) :
    rayleigh c (a • u) = rayleigh c u := by
  unfold rayleigh
  rw [shiftedEnergy_smul,totalMass_smul,mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

theorem weight_smul {J : ℝ} {u : C → G} (hA : states u ∈ antisymmetric)
    (hZ : spinZ (states u) = J • states u) (a : ℝ) :
    states (a • u) ∈ antisymmetric ∧ spinZ (states (a • u)) = J • states (a • u) := by
  have hz (w : C → Ltwo (n+2)) : spinZ (a • w) = a • spinZ w := by
    funext σ
    exact smul_comm (weight σ) a (w σ)
  constructor
  · intro τ
    change exchange τ (states (a • u)) = _
    rw [states_smul]
    calc
      exchange τ (a • states u) = a • exchange τ (states u) := by
        funext σ
        exact map_smul (permPullback τ) a _
      _ = exchangeSign τ • (a • states u) :=
        (congrArg (a • ·) (hA τ)).trans (smul_comm a (exchangeSign τ) _)
  · rw [states_smul,hz,hZ,smul_comm a J]

theorem stateInner_smul_left (a : ℝ) (u v : Ltwo (n+2)) :
    stateInner (a • u) v = a * stateInner u v := by
  letI : InnerProductSpace ℝ (Ltwo (n+2)) := physicalRealInner (n+2)
  exact real_inner_smul_left u v a

theorem absOverlap_smul_right (a : ℝ) (ha : 0 ≤ a) (u v : Ltwo (n+2)) :
    absOverlap u (a • v) = a * absOverlap u v := by
  rw [absOverlap_eq_integral,absOverlap_eq_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a v] with x hx
  rw [hx]
  change ‖u x‖ * ‖a • v x‖ = a * (‖u x‖ * ‖v x‖)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  ring

theorem normalize_signed {J : ℝ} {u v : C → G} (hm : 0 < totalMass u)
    (hA : states u ∈ antisymmetric) (hZ : spinZ (states u) = J • states u)
    (hs : ∀ σ, stateInner (states u σ) (states v σ) = absOverlap (states v σ) (states u σ)) :
    ∃ p : C → G, states p ∈ antisymmetric ∧ spinZ (states p) = J • states p ∧
      totalMass p = 1 ∧ (∀ σ, weight σ ≠ J → p σ = 0) ∧
      (∀ σ, stateInner (states p σ) (states v σ) = absOverlap (states v σ) (states p σ)) ∧
      ∀ c, rayleigh c p = rayleigh c u := by
  let a := (Real.sqrt (totalMass u))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  have h := weight_smul hA hZ a
  refine ⟨a • u,h.1,h.2,?_,zero_off_weight_of_spinZ J h.2,?_,
    fun c => rayleigh_smul c a ha.ne' u⟩
  · rw [totalMass_smul]
    unfold a
    rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  · intro σ
    rw [states_smul,Pi.smul_apply,stateInner_smul_left,absOverlap_smul_right a ha.le,hs]

def weightShiftQuotients (J c : ℝ) : Set ℝ :=
  {e | ∃ u : C → G, states u ∈ antisymmetric ∧ spinZ (states u) = J • states u ∧
    0 < totalMass u ∧ e = shiftedEnergy c u / totalMass u}

def highestShiftQuotients (J c : ℝ) : Set ℝ :=
  {e | ∃ u : C → G, states u ∈ antisymmetric ∧ states u ∈ highestWeight J ∧
    0 < totalMass u ∧ e = shiftedEnergy c u / totalMass u}

theorem highest_subset_weight (J c : ℝ) : highestShiftQuotients (n := n) J c ⊆
    weightShiftQuotients (n := n) J c := by
  rintro e ⟨u,hA,hH,hM,rfl⟩
  exact ⟨u,hA,hH.1,hM,rfl⟩

theorem weight_bddBelow (J c : ℝ) : BddBelow (weightShiftQuotients (n := n) J c) := by
  use 0
  rintro e ⟨u,_,_,hm,rfl⟩
  exact div_nonneg (Finset.sum_nonneg fun σ _ => shifted_nonneg c (u σ).property) hm.le

theorem exists_normalized_signed_near_inf {J : ℝ} {v : C → G}
    (Φ : C → X → ℝ)
    (hrep : ∀ σ, (⇑(states v σ) : X → ℂ) =ᵐ[volume] fun x => (Φ σ x : ℂ))
    (hΦ : ∀ (τ : Equiv.Perm (Fin (n+2))) σ x,
      Φ (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ * Φ σ x)
    (hcΦ : ∀ σ, Continuous (Φ σ))
    (hn : ∀ σ, weight σ = J → ∀ x, Φ σ x = 0 →
      ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j)
    (c : ℝ) (hQ : (weightShiftQuotients (n := n) J c).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : C → G, states p ∈ antisymmetric ∧ spinZ (states p) = J • states p ∧
      totalMass p = 1 ∧ (∀ σ, weight σ ≠ J → p σ = 0) ∧
      (∀ σ, stateInner (states p σ) (states v σ) = absOverlap (states v σ) (states p σ)) ∧
      shiftedEnergy c p < sInf (weightShiftQuotients (n := n) J c)+ε := by
  let I := sInf (weightShiftQuotients (n := n) J c)
  have hI : I < I+ε/2 := by linarith
  obtain ⟨e,he,hel⟩ := (csInf_lt_iff (weight_bddBelow (n := n) J c) hQ).mp hI
  obtain ⟨u,hA,hZ,hm,rfl⟩ := he
  obtain ⟨seq,hseq,_,hpos,hlim⟩ := exists_weightCore_rayleigh_approximation J c hA hZ hm
  have hb : rayleigh c u < I+ε-(CartesianContactSum.shift n c + 1) := by
    unfold rayleigh
    linarith
  obtain ⟨k,hkm,hkr⟩ := (hpos.and (hlim.eventually (eventually_lt_nhds hb))).exists
  obtain ⟨q,hqa,hqz,_,hqM,hqs,hqr⟩ :=
    exists_signed_of_weightCore (hseq k) hkm Φ hrep hΦ hcΦ hn
  obtain ⟨p,hpa,hpz,hpM,hpo,hps,hpr⟩ := normalize_signed (hqM.symm ▸ hkm) hqa hqz hqs
  refine ⟨p,hpa,hpz,hpM,hpo,hps,?_⟩
  have hR : rayleigh c p ≤ rayleigh c (seq k) := (hpr c).le.trans (hqr c)
  have hP := hR.trans_lt hkr
  unfold rayleigh at hP
  rw [hpM,div_one] at hP
  linarith

theorem shift_infima_eq_of_seed {J : ℝ} {v : C → G} (hv : states v ∈ highestWeight J)
    (Φ : C → X → ℝ)
    (hrep : ∀ σ, (⇑(states v σ) : X → ℂ) =ᵐ[volume] fun x => (Φ σ x : ℂ))
    (hΦ : ∀ (τ : Equiv.Perm (Fin (n+2))) σ x,
      Φ (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ * Φ σ x)
    (hcΦ : ∀ σ, Continuous (Φ σ))
    (hn : ∀ σ, weight σ = J → ∀ x, Φ σ x = 0 →
      ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j)
    (hvn : ∀ σ, weight σ = J → ∀ᵐ x : X ∂volume, states v σ x ≠ 0)
    (c : ℝ) (hQ : (weightShiftQuotients (n := n) J c).Nonempty) :
    sInf (highestShiftQuotients (n := n) J c) = sInf (weightShiftQuotients (n := n) J c) := by
  classical
  let I := sInf (weightShiftQuotients (n := n) J c)
  have heb : ∀ u : C → G, states u ∈ antisymmetric →
      spinZ (states u) = J • states u → 0 < totalMass u →
      I * totalMass u ≤ shiftedEnergy c u := by
    intro u hA hZ hM
    exact (le_div_iff₀ hM).1 (csInf_le (weight_bddBelow (n := n) J c) ⟨u,hA,hZ,hM,rfl⟩)
  have hI : 0 ≤ I := le_csInf hQ (fun e he => by
    obtain ⟨u,_,_,hm,rfl⟩ := he
    exact div_nonneg (Finset.sum_nonneg fun σ _ => shifted_nonneg c (u σ).property) hm.le)
  choose p hpA hpZ hpM hpo hps hpE using
    fun k : ℕ => exists_normalized_signed_near_inf Φ hrep hΦ hcΦ hn c hQ
      (inv_pos.mpr (SlaterCutoff.radius_pos k))
  have hupper (k : ℕ) : shiftedEnergy c (p k) ≤ I+1 := by
    have hr := SlaterCutoff.radius_inverse_norm k
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (SlaterCutoff.radius_pos k).le)] at hr
    exact (hpE k).le.trans (add_le_add_left hr I)
  have hl : Tendsto (fun k => shiftedEnergy c (p k)) atTop (𝓝 I) := by
    have hb (k : ℕ) : I ≤ shiftedEnergy c (p k) := by
      have hm : 0 < totalMass (p k) := by rw [hpM]; exact zero_lt_one
      simpa only [hpM,mul_one] using heb (p k) (hpA k) (hpZ k) hm
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ => I) (h := fun k => I+(SlaterCutoff.radius k)⁻¹)
      tendsto_const_nhds _ hb (fun k => (hpE k).le)
    simpa only [add_zero] using (tendsto_const_nhds (x := I)).add SlaterCutoff.radius_inverse_tendsto
  have hnear := approximate_highest_energy_of_signed_sequence hv p {σ | weight σ = J}
    hvn hpo hpM hps hpA hpZ c (I+1) (by positivity) hupper hl heb
  have hset (δ : ℝ) (hδ : 0 < δ) :
      ∃ e ∈ highestShiftQuotients (n := n) J c, e ≤ I+δ := by
    obtain ⟨u,ha,hh,hm,he⟩ := hnear δ hδ
    exact ⟨_,⟨u,ha,hh,hm,rfl⟩,(div_le_iff₀ hm).2 he⟩
  have hHQ : (highestShiftQuotients (n := n) J c).Nonempty := by
    obtain ⟨e,he,_⟩ := hset 1 zero_lt_one
    exact ⟨e,he⟩
  apply le_antisymm
  · by_contra! H
    obtain ⟨e,he,hel⟩ := hset ((sInf (highestShiftQuotients (n := n) J c)-I)/2)
      (by linarith)
    have hlower := csInf_le ((weight_bddBelow (n := n) J c).mono (highest_subset_weight (n := n) J c)) he
    linarith
  · exact csInf_le_csInf (weight_bddBelow (n := n) J c) hHQ (highest_subset_weight (n := n) J c)

open SlaterPointSeed SlaterModeTrial

theorem exists_oscillator_reference (N U M : ℕ) (hN : N = U+M) (hM : M ≤ U) :
    let J := (N : ℝ)/2-(M : ℝ)
    ∃ (v : Configuration N → trappedSubmodule N) (Φ : Configuration N → Cartesian N → ℝ),
      (fun σ => stateLinear N (v σ)) ∈ highestWeight J ∧
      (∀ σ, (⇑(stateLinear N (v σ)) : Cartesian N → ℂ) =ᵐ[volume] fun x => (Φ σ x : ℂ)) ∧
      (∀ (τ : Equiv.Perm (Fin N)) σ x,
        Φ (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ * Φ σ x) ∧
      (∀ σ, Continuous (Φ σ)) ∧
      (∀ σ, weight σ = J → ∀ x, Φ σ x = 0 →
        ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j) ∧
      (∀ σ, weight σ = J → ∀ᵐ x : Cartesian N ∂volume, stateLinear N (v σ) x ≠ 0) := by
  subst N
  dsimp only
  let σ₀ := fillingSpin U M
  let a := fillingLabel U M
  have H := filling_graph_has_pointSeed U M hM
  refine ⟨trial σ₀ a,seed σ₀ a,H.1,H.2,seed_exchange _ _,seed_continuous _ _,?_,?_⟩
  · intro σ hs x hx
    apply filling_seed_nodes U M σ _ x hx
    rwa [filling_weight]
  · intro σ hs
    have hh : weight σ = weight (fillingSpin U M) := by rwa [filling_weight]
    filter_upwards [H.2 σ,filling_seed_ae_ne_zero U M σ hh] with x hx hz
    change (⇑(trial (fillingSpin U M) (fillingLabel U M) σ).val.1) x ≠ 0
    rw [hx]
    exact Complex.ofReal_ne_zero.mpr hz

theorem finite_contact_shift_infima_eq (n M : ℕ) (hM : 2*M ≤ n+2) (c : ℝ) :
    let J := (n+2:ℝ)/2-(M:ℝ)
    sInf (highestShiftQuotients (n := n) J c) =
      sInf (weightShiftQuotients (n := n) J c) := by
  dsimp only
  let J := (n+2:ℝ)/2-(M:ℝ)
  let U := n+2-M
  have hu : M ≤ U := by dsimp [U]; omega
  have hN : n+2 = U+M := by dsimp [U]; omega
  obtain ⟨v,Φ,hv,hr,hΦ,hc,hn,hvn⟩ := exists_oscillator_reference (n+2) U M hN hu
  obtain ⟨u,hu0,hm,_,_⟩ := GatedRayleigh.top_zeroContact_lt_oscillator_add n M hM c 1 zero_lt_one
  have hQ : (weightShiftQuotients (n := n) J c).Nonempty :=
    ⟨_,⟨u,hu0.1,hu0.2.1,hm,rfl⟩⟩
  have hJ : (((n+2 : ℕ) : ℝ)/2-(M:ℝ)) = J := by simp [J]
  rw [hJ] at hv hn hvn
  exact shift_infima_eq_of_seed hv Φ hr hΦ hc hn hvn c hQ

def weightQuotients (J c : ℝ) : Set ℝ :=
  {e | ∃ u : C → G, states u ∈ antisymmetric ∧ spinZ (states u)=J • states u ∧
    0 < totalMass u ∧ e = rayleigh c u}

theorem finite_contact_weight_full_spin_eq (n M : ℕ) (hM : 2*M ≤ n+2) (c : ℝ) :
    let J := (n+2:ℝ)/2-(M:ℝ)
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) J c) =
      sInf (weightQuotients (n := n) J c) := by
  dsimp only
  let J := (n+2:ℝ)/2-(M:ℝ)
  let F := OrderIso.addRight (-(CartesianContactSum.shift n c+1))
  let A := highestShiftQuotients (n := n) J c
  let B := weightShiftQuotients (n := n) J c
  have ha : (F '' A) = quotients (n := n) J J c := by
    ext e
    constructor
    · rintro ⟨_,⟨u,ha,hu,hm,rfl⟩,rfl⟩
      exact ⟨u,(PhysicalSpinDecomposition.top_sector_iff J u).2 ⟨ha,hu⟩,hm,by
        simp [F,rayleigh,sub_eq_add_neg]⟩
    · rintro ⟨u,hu,hm,rfl⟩
      obtain ⟨hA,hH⟩ := (PhysicalSpinDecomposition.top_sector_iff J u).1 hu
      exact ⟨_,⟨u,hA,hH,hm,rfl⟩,by simp [F,rayleigh,sub_eq_add_neg]⟩
  have hb : (F '' B) = weightQuotients (n := n) J c := by
    ext e
    constructor
    · rintro ⟨_,⟨u,ha,hu,hm,rfl⟩,rfl⟩
      exact ⟨u,ha,hu,hm,by simp [F,rayleigh,sub_eq_add_neg]⟩
    · rintro ⟨u,ha,hu,hm,rfl⟩
      exact ⟨_,⟨u,ha,hu,hm,rfl⟩,by simp [F,rayleigh,sub_eq_add_neg]⟩
  obtain ⟨u,hu,hm,_,_⟩ := GatedRayleigh.top_zeroContact_lt_oscillator_add n M hM c 1 zero_lt_one
  have hA : A.Nonempty := by
    obtain ⟨hA,hH⟩ := (PhysicalSpinDecomposition.top_sector_iff J u).1 hu
    exact ⟨_,⟨u,hA,hH,hm,rfl⟩⟩
  have hsub : A ⊆ B := highest_subset_weight J c
  have hBd : BddBelow B := weight_bddBelow J c
  rw [ChamberPacket.physical_spin_infima_eq n M c hM]
  change sInf (quotients (n := n) J J c) = sInf (weightQuotients (n := n) J c)
  rw [← ha,← hb, ← F.map_csInf' hA (hBd.mono hsub), ← F.map_csInf' (hA.mono hsub) hBd]
  exact congrArg F (finite_contact_shift_infima_eq n M hM c)

end MaYang.WeightInfimum
