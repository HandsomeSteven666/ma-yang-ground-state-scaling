import MaYang.CanonicalFiniteOrthogonal
import MaYang.CanonicalOrbitGrouping

/-! Smooth signed orbit representatives and their actual form-domain graph. -/
open Set Function MeasureTheory
open scoped BigOperators ContDiff
namespace MaYang.CanonicalOrbitTrial
open ManyBodyCoordinates FermionicSector GraphPermutation TrappedGraphLinear
  SmoothTrappedTrial CanonicalFiniteOrthogonal CanonicalSupportOrthogonal
  CanonicalOrbitGrouping CanonicalGraphOrbit PhysicalSpin CartesianFormComplete
  CartesianContactSum PhysicalLadderEnergy CartesianTraceLinear
variable {d n : ℕ} {K ι : Type*}

noncomputable def permTrial (τ : Equiv.Perm (Fin d)) (u : Cartesian d → ℂ) :
    Cartesian d → ℂ := fun x => exchangeSign τ • u (permCoordinates τ x)

theorem diff_permTrial (τ : Equiv.Perm (Fin d)) {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) : ContDiff ℝ 1 (permTrial τ u) := by
  exact (hd.comp (permCL τ).contDiff).const_smul _

theorem compact_permTrial (τ : Equiv.Perm (Fin d)) {u : Cartesian d → ℂ}
    (hc : HasCompactSupport u) : HasCompactSupport (permTrial τ u) := by
  have h : HasCompactSupport (u ∘ permCoordinates τ) :=
    hc.comp_homeomorph (permCL τ).toHomeomorph
  exact h.of_isClosed_subset isClosed_closure
    (tsupport_smul_subset_right (fun _ => exchangeSign τ) (u ∘ permCoordinates τ))

theorem graph_permTrial (τ : Equiv.Perm (Fin d)) {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    fromSmooth (diff_permTrial τ hd) (compact_permTrial τ hc) =
      signedAct τ (fromSmooth hd hc) := by
  let v := fromSmooth hd hc
  apply stateLinear_injective d
  rw [signedAct,map_smul,act_state]
  apply Lp.ext
  have he := (perm_mp τ).quasiMeasurePreserving.ae_eq_comp (fromSmooth_state_ae hd hc)
  filter_upwards [Lp.coeFn_smul (exchangeSign τ) (permPullback τ (stateLinear d v)),
    pullback_ae τ (stateLinear d v), he,
    fromSmooth_state_ae (diff_permTrial τ hd) (compact_permTrial τ hc)] with x h1 h2 h3 h4
  change stateLinear d v (permCoordinates τ x) = u (permCoordinates τ x) at h3
  change (↑↑(exchangeSign τ • permPullback τ (stateLinear d v)) : Cartesian d → ℂ) x =
    exchangeSign τ • (permPullback τ (stateLinear d v)) x at h1
  rw [h4,h1]
  change exchangeSign τ • u (permCoordinates τ x) =
    exchangeSign τ • (permPullback τ (stateLinear d v)) x
  rw [h2,h3]

theorem fromSmooth_add {u v : Cartesian d → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) :
    fromSmooth (hu.add hv) (hcu.add hcv) = fromSmooth hu hcu + fromSmooth hv hcv := by
  apply stateLinear_injective d
  rw [map_add]
  apply Lp.ext
  filter_upwards [fromSmooth_state_ae (hu.add hv) (hcu.add hcv),
    fromSmooth_state_ae hu hcu,fromSmooth_state_ae hv hcv,
    Lp.coeFn_add (stateLinear d (fromSmooth hu hcu)) (stateLinear d (fromSmooth hv hcv))]
    with x h0 h1 h2 h3
  rw [h0,h3]
  change u x + v x = stateLinear d (fromSmooth hu hcu) x +
    stateLinear d (fromSmooth hv hcv) x
  rw [h1,h2]

theorem fromFamily_eq_sum (s : Finset ι) (f : ι → Cartesian d → ℂ)
    (hd : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i)) :
    fromFamily s f hd hc = ∑ i ∈ s, fromSmooth (hd i) (hc i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold fromFamily
    rw [fromSmooth_congr (show (fun x => ∑ i ∈ (∅ : Finset ι), f i x) = 0 by
      funext x; exact Finset.sum_empty) _ contDiff_const _ HasCompactSupport.zero,
      fromSmooth_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let df : ContDiff ℝ 1 (fun x => ∑ j ∈ s, f j x) := ContDiff.sum (fun j _ => hd j)
    let cf : HasCompactSupport (fun x => ∑ j ∈ s, f j x) :=
      compact_sum s f (fun j _ => hc j)
    have he : (fun x => ∑ j ∈ insert i s, f j x) =
        f i + (fun x => ∑ j ∈ s, f j x) := by
      funext x
      exact Finset.sum_insert hi
    unfold fromFamily
    rw [fromSmooth_congr he _ ((hd i).add df) _ ((hc i).add cf), fromSmooth_add,
      Finset.sum_insert hi]
    congr 1

theorem representative_separates (σ : Configuration d) (a : Fin d → K) {I : K → Set ℝ}
    {u : Cartesian d → ℂ} (hs : tsupport u ⊆ CanonicalIntervalMeasures.intervalBox (I ∘ a))
    (hI : Pairwise fun a b => Disjoint (I a) (I b)) :
    Separates Finset.univ (fun b : AssignmentOrbit σ a => permTrial (assignmentRep b).val u) := by
  intro b _ b' _ hne
  have ha : a ∘ (assignmentRep b).val ≠ a ∘ (assignmentRep b').val := by
    rw [assignmentRep_spec,assignmentRep_spec]
    exact fun h => hne (Subtype.ext h)
  apply (disjoint_permuted_boxes hs hI _ _ ha).mono
  · exact tsupport_smul_subset_right _ _
  · exact tsupport_smul_subset_right _ _

theorem shifted_real_smul (c r : ℝ) (v : trappedSubmodule (n+2)) :
    shifted c (r • v).val = r^2 * shifted c v.val := by
  rw [shifted_components,shifted_components]
  simp only [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum]
  ring

theorem mass_real_smul (r : ℝ) (v : trappedSubmodule d) :
    ‖stateLinear d (r • v)‖^2 = r^2 * ‖stateLinear d v‖^2 := by
  simp [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

noncomputable def orbitFactor (σ : Configuration d) (a : Fin d → K) : ℝ :=
  (Fintype.card (CellStabilizer σ a) : ℝ)^2 * (Fintype.card (AssignmentOrbit σ a) : ℝ)

theorem orbitFactor_pos (σ : Configuration d) (a : Fin d → K) :
    0 < orbitFactor σ a := by
  haveI : Nonempty (AssignmentOrbit σ a) := ⟨assignmentClass a ⟨1,(preserves σ).one_mem⟩⟩
  exact mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (cellStabilizer_card_pos σ a)))
    (Nat.cast_pos.mpr Fintype.card_pos)

set_option maxHeartbeats 1000000 in
theorem orbit_mass_energy (σ : Configuration (n+2)) (a : Fin (n+2) → K)
    {I : K → Set ℝ} {u : Cartesian (n+2) → ℂ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ CanonicalIntervalMeasures.intervalBox (I ∘ a))
    (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (ht : ∀ i j : Fin (n+2), i ≠ j → σ i = σ j → a i = a j →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x) (c : ℝ) :
    ‖stateLinear (n+2) (orbitSum σ (fromSmooth hd hc))‖^2 =
      orbitFactor σ a * ‖stateLinear (n+2) (fromSmooth hd hc)‖^2 ∧
    shifted c (orbitSum σ (fromSmooth hd hc)).val =
      orbitFactor σ a * shifted c (fromSmooth hd hc).val := by
  classical
  let f (b : AssignmentOrbit σ a) := permTrial (assignmentRep b).val u
  let df (b : AssignmentOrbit σ a) : ContDiff ℝ 1 (f b) := diff_permTrial _ hd
  let cf (b : AssignmentOrbit σ a) : HasCompactSupport (f b) := compact_permTrial _ hc
  have hsep : Separates Finset.univ f := representative_separates σ a hs hI
  have hgraph (b : AssignmentOrbit σ a) : fromSmooth (df b) (cf b) =
      signedAct (assignmentRep b).val (fromSmooth hd hc) := graph_permTrial _ hd hc
  have hgroup : orbitSum σ (fromSmooth hd hc) =
      (Fintype.card (CellStabilizer σ a) : ℝ) • fromFamily Finset.univ f df cf := by
    rw [orbitSum_grouped σ a (fromSmooth hd hc)
      (fun π hσ ha => smooth_stabilizer_fixed hd hc ht π hσ ha),
      fromFamily_eq_sum, Nat.cast_smul_eq_nsmul ℝ]
    simp only [hgraph]
  constructor
  · rw [hgroup,mass_real_smul,state_sq_family _ _ _ _ hsep]
    simp only [hgraph,signedAct_mass,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,orbitFactor]
    ring
  · rw [hgroup,shifted_real_smul,shifted_family _ _ _ _ hsep]
    simp only [hgraph,WallPermutation.shifted_signedAct,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,orbitFactor]
    ring

open SpeciesReduction

theorem scalar_infimum_le_supported_trial (σ : Configuration (n+2)) (a : Fin (n+2) → K)
    {I : K → Set ℝ} {u : Cartesian (n+2) → ℂ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ CanonicalIntervalMeasures.intervalBox (I ∘ a))
    (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (ht : ∀ i j : Fin (n+2), i ≠ j → σ i = σ j → a i = a j →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x) (c : ℝ)
    (hw : 0 < ‖stateLinear (n+2) (fromSmooth hd hc)‖^2) :
    sInf (scalarQuotients σ c) ≤
      shifted c (fromSmooth hd hc).val / ‖stateLinear (n+2) (fromSmooth hd hc)‖^2 -
        (shift n c + 1) := by
  let v := orbitSum σ (fromSmooth hd hc)
  obtain ⟨hm,hE⟩ := orbit_mass_energy σ a hd hc hs hI ht c
  have hv : 0 < ‖stateLinear (n+2) v‖^2 := by
    dsimp only [v]
    rw [hm]
    exact mul_pos (orbitFactor_pos σ a) hw
  have hmem : shifted c v.val / ‖stateLinear (n+2) v‖^2 - (shift n c+1) ∈
      scalarQuotients σ c := ⟨v,orbitSum_scalar σ _,hv,rfl⟩
  apply (csInf_le (CanonicalSmoothScalar.scalarQuotients_bddBelow σ c) hmem).trans
  dsimp only [v]
  rw [hm,hE,mul_div_mul_left _ _ (orbitFactor_pos σ a).ne']

theorem original_spin_infimum_le_supported_trial (n M : ℕ) (hM : 2*M ≤ n+2)
    (σ : Configuration (n+2)) (a : Fin (n+2) → K)
    (hσ : weight σ = (n+2:ℝ)/2-(M:ℝ))
    {I : K → Set ℝ} {u : Cartesian (n+2) → ℂ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ CanonicalIntervalMeasures.intervalBox (I ∘ a))
    (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (ht : ∀ i j : Fin (n+2), i ≠ j → σ i = σ j → a i = a j →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x) (c : ℝ)
    (hw : 0 < ‖stateLinear (n+2) (fromSmooth hd hc)‖^2) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) ≤
      shifted c (fromSmooth hd hc).val / ‖stateLinear (n+2) (fromSmooth hd hc)‖^2 -
        (shift n c + 1) := by
  rw [finite_contact_spin_scalar_eq n M hM c σ hσ]
  exact scalar_infimum_le_supported_trial σ a hd hc hs hI ht c hw

end MaYang.CanonicalOrbitTrial
