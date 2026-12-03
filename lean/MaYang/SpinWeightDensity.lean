import MaYang.ModulusSpin

/-! Smooth compact graph density at the original spin magnetization:
project the established fermionic core by the finite label mask. -/
open Filter MeasureTheory Set
open scoped ContDiff Topology BigOperators

namespace MaYang.SpinWeightDensity
open ManyBodyCoordinates TrappedGraphLinear SmoothTrappedTrial PhysicalSpin
open FermionicSector CartesianWeakGraph CartesianFormComplete SpinSmoothDensity
open PhysicalLadderEnergy SpinExchange
variable {n : ℕ}
local notation "X" => Cartesian (n+2)
local notation "C" => Configuration (n+2)
local notation "G" => trappedSubmodule (n+2)

noncomputable def mask {H : Type*} [Zero H] (J : ℝ) (u : C → H) : C → H :=
  fun σ => if weight σ = J then u σ else 0

theorem mask_continuous (J : ℝ) : Continuous (mask (n := n) (H := G) J) := by
  apply continuous_pi
  intro σ
  by_cases h : weight σ = J
  · simpa [mask,h] using (continuous_apply σ : Continuous (fun u : C → G => u σ))
  · simp only [mask,h,if_false]
    exact continuous_const

theorem mask_pointAntisym (J : ℝ) {f : C → X → ℂ} (hf : pointAntisym f) :
    pointAntisym (mask J f) := by
  intro τ σ x
  by_cases h : weight σ = J
  · simpa [mask,perm_weight,h] using hf τ σ x
  · simp [mask,perm_weight,h]

def weightCore (J : ℝ) : Set (C → G) :=
  {p | ∃ f : C → X → ℂ, ∃ hd : ∀ σ, ContDiff ℝ 1 (f σ),
    ∃ hc : ∀ σ, HasCompactSupport (f σ),
    pointAntisym f ∧ (∀ σ, weight σ ≠ J → ∀ x, f σ x = 0) ∧
    p = fun σ => fromSmooth (hd σ) (hc σ)}

theorem zero_fromSmooth {f : X → ℂ} (hd : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hzero : ∀ x, f x = 0) :
    fromSmooth hd hc = 0 := by
  apply stateLinear_injective (n+2)
  rw [map_zero]
  apply Lp.ext
  filter_upwards [fromSmooth_state_ae hd hc,Lp.coeFn_zero ℂ 2 (volume : Measure X)]
    with x hx hz
  exact hx.trans ((hzero x).trans hz.symm)

theorem mask_maps_core (J : ℝ) : MapsTo (mask (n := n) (H := G) J)
    (antisymCore (n+2)) (weightCore J) := by
  intro p hp
  obtain ⟨f,hd,hc,hf,rfl⟩ := hp
  let g : C → X → ℂ := mask J f
  have hgd (σ : C) : ContDiff ℝ 1 (g σ) := by
    by_cases h : weight σ = J
    · simpa [g,mask,h] using hd σ
    · simpa [g,mask,h] using (contDiff_const : ContDiff ℝ 1 (fun _ : X => (0 : ℂ)))
  have hgc (σ : C) : HasCompactSupport (g σ) := by
    by_cases h : weight σ = J
    · simpa [g,mask,h] using hc σ
    · simpa [g,mask,h] using (HasCompactSupport.zero : HasCompactSupport (0 : X → ℂ))
  refine ⟨g,hgd,hgc,mask_pointAntisym J hf,fun σ h x => by simp [g,mask,h],?_⟩
  funext σ
  by_cases h : weight σ = J
  · apply stateLinear_injective (n+2)
    apply Lp.ext
    simp only [mask,h,if_true]
    filter_upwards [fromSmooth_state_ae (hd σ) (hc σ),fromSmooth_state_ae (hgd σ) (hgc σ)]
      with x hx hy
    exact hx.trans ((by simp [g,mask,h] : f σ x = g σ x).trans hy.symm)
  · simp only [mask,h,if_false]
    exact (zero_fromSmooth (hgd σ) (hgc σ) (fun x => by simp [g,mask,h])).symm

theorem graph_mem_closure_weightCore (J : ℝ) {p : C → G}
    (hferm : states p ∈ antisymmetric) (hzero : ∀ σ, weight σ ≠ J → p σ = 0) :
    p ∈ closure (weightCore J) := by
  have hp : p ∈ closure (antisymCore (n+2)) := graph_mem_closure hferm
  have hfix : mask J p = p := by
    funext σ
    by_cases h : weight σ = J
    · simp [mask,h]
    · simp [mask,h,hzero σ h]
  have hmem := (image_closure_subset_closure_image (mask_continuous (n := n) J))
    ⟨p,hp,rfl⟩
  rw [hfix] at hmem
  exact closure_mono (mask_maps_core (n := n) J).image_subset hmem


theorem zero_off_weight_of_spinZ (J : ℝ) {p : C → G}
    (hp : spinZ (states p) = J • states p) :
    ∀ σ, weight σ ≠ J → p σ = 0 := by
  intro σ hσ
  have h := congrFun hp σ
  change weight σ • states p σ = J • states p σ at h
  have hz : (weight σ-J) • states p σ = 0 := by rw [sub_smul,h,sub_self]
  have he : states p σ = 0 := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hσ)
  exact stateLinear_injective (n+2) (he.trans (map_zero _).symm)

theorem exists_weightCore_approximation (J : ℝ) {p : C → G}
    (hferm : states p ∈ antisymmetric) (hp : spinZ (states p) = J • states p) :
    ∃ seq : ℕ → (C → G), (∀ k, seq k ∈ weightCore J) ∧ Tendsto seq atTop (𝓝 p) :=
  mem_closure_iff_seq_limit.mp
    (graph_mem_closure_weightCore J hferm (zero_off_weight_of_spinZ J hp))


open CartesianContactSum CartesianTraceLinear ModulusEnergy

theorem physical_form_continuous (c : ℝ) :
    Continuous (fun p : G => form c p.val.1 (fun i => ⇑(p.val.2.1 i))) := by
  have hk : Continuous (fun p : G => (1/2 : ℝ) * ∑ i, ‖p.val.2.1 i‖^2) :=
    continuous_const.mul (continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp (continuous_fst.comp
        (continuous_snd.comp continuous_subtype_val))).norm.pow 2)
  have ht : Continuous (fun p : G => (1/2 : ℝ) * ∑ i, ‖p.val.2.2 i‖^2) :=
    continuous_const.mul (continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val))).norm.pow 2)
  have hc : Continuous (fun p : G =>
      ∑ j ∈ PairAccounting.pairIndices (Fin (n+2)), ‖traceLinear j p‖^2) :=
    continuous_finset_sum _ fun _ hj => (traceLinear_continuous hj).norm.pow 2
  convert (hk.add ht).add ((continuous_const : Continuous (fun _ : G => c)).mul hc) using 1
  ext p
  unfold form contacts
  rw [kinetic_graph p.val,trap_graph p.property]
  simp_rw [traceLinear_norm_sq]

theorem totalMass_continuous : Continuous (totalMass (n := n)) := by
  unfold totalMass states
  exact continuous_finset_sum _ fun σ _ =>
    ((continuous_fst.comp (continuous_subtype_val.comp (continuous_apply σ))).norm).pow 2

theorem exists_weightCore_rayleigh_approximation (J c : ℝ) {p : C → G}
    (hferm : states p ∈ antisymmetric) (hp : spinZ (states p) = J • states p)
    (hM : 0 < totalMass p) :
    ∃ seq : ℕ → (C → G), (∀ k, seq k ∈ weightCore J) ∧ Tendsto seq atTop (𝓝 p) ∧
      (∀ᶠ k in atTop, 0 < totalMass (seq k)) ∧
      Tendsto (fun k => rayleigh c (seq k)) atTop (𝓝 (rayleigh c p)) := by
  obtain ⟨seq,hseq,hlim⟩ := exists_weightCore_approximation J hferm hp
  have hm := (totalMass_continuous (n := n)).continuousAt.tendsto.comp hlim
  have hpos : ∀ᶠ k in atTop, 0 < totalMass (seq k) := hm.eventually (lt_mem_nhds hM)
  have hsum : Continuous (fun u : C → G =>
      ∑ σ, form c (u σ).val.1 (fun i => ⇑((u σ).val.2.1 i))) :=
    continuous_finset_sum _ fun σ _ => (physical_form_continuous c).comp (continuous_apply σ)
  have hquot := (hsum.continuousAt.tendsto.comp hlim).div hm hM.ne'
  rw [← rayleigh_eq_original c p hM] at hquot
  refine ⟨seq,hseq,hlim,hpos,hquot.congr' ?_⟩
  filter_upwards [hpos] with k hk
  exact (rayleigh_eq_original c (seq k) hk).symm

end MaYang.SpinWeightDensity
