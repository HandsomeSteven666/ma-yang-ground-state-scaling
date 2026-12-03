import MaYang.CanonicalHomogeneousGraph
import MaYang.CanonicalOrbitTrial

/-! Equality of the trap-free quotient before and after the spin-preserving
signed orbit. The extension to the larger box is an actual smooth packet. -/
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalHomogeneousOrbit
open ManyBodyCoordinates TrappedGraphLinear SmoothTrappedTrial CanonicalOrbitTrial
  CanonicalFiniteOrthogonal CanonicalHomogeneousGraph CanonicalGraphOrbit
  CanonicalOrbitGrouping CanonicalIntervalMeasures CanonicalBoxLowerLift
  CanonicalSupportOrthogonal CanonicalSmoothScalar GraphPermutation FermionicSector
  PhysicalSpin CartesianFormComplete PhysicalLadderEnergy
open CartesianContactSum (shift)
variable {d n : ℕ} {K ι : Type*}

theorem trap_real_smul (r : ℝ) (v : trappedSubmodule d) :
    trap (r • v) = r^2 * trap v := by
  unfold trap
  simp only [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum]
  ring

theorem trap_signedAct (τ : Equiv.Perm (Fin d)) (v : trappedSubmodule d) :
    trap (signedAct τ v) = trap v := by
  rw [signedAct,trap_real_smul]
  have h : (exchangeSign τ)^2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [exchangeSign,h]
  rw [h,one_mul]
  unfold trap
  congr 1
  exact Fintype.sum_equiv τ _ _ fun i => by rw [act_multiplier,(permPullback τ).norm_map]

theorem trap_family (s : Finset ι) (f : ι → Cartesian d → ℂ)
    (hd : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i)) (hs : Separates s f) :
    trap (fromFamily s f hd hc) = ∑ i ∈ s, trap (fromSmooth (hd i) (hc i)) := by
  unfold trap
  simp_rw [multiplier_sq_family s f hd hc hs]
  rw [Finset.sum_comm]
  exact Finset.mul_sum _ _ _

theorem orbit_trap (σ : Configuration d) (a : Fin d → K)
    {I : K → Set ℝ} {u : Cartesian d → ℂ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ intervalBox (I ∘ a))
    (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (ht : ∀ i j : Fin d, i ≠ j → σ i = σ j → a i = a j →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x) :
    trap (orbitSum σ (fromSmooth hd hc)) = orbitFactor σ a * trap (fromSmooth hd hc) := by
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
  rw [hgroup,trap_real_smul,trap_family _ _ _ _ hsep]
  simp only [hgraph,trap_signedAct,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,orbitFactor]
  ring

theorem homogeneous_eq_shifted (c : ℝ) (v : trappedSubmodule (n+2)) :
    homogeneous c v =
      shifted c v.val - (shift n c + 1) * ‖stateLinear (n+2) v‖^2 - trap v := by
  unfold homogeneous
  simp only [CanonicalGeneralTwoBox.blockForm,CanonicalTensorEnergy.formGraph,shifted,mass_lp]
  change _ - trap v = _ + (shift n c + 1) * ‖stateLinear (n+2) v‖^2 - _ - _
  ring

theorem orbit_homogeneous (σ : Configuration (n+2)) (a : Fin (n+2) → K)
    {I : K → Set ℝ} {u : Cartesian (n+2) → ℂ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ intervalBox (I ∘ a))
    (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (ht : ∀ i j : Fin (n+2), i ≠ j → σ i = σ j → a i = a j →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x) (c : ℝ) :
    homogeneous c (orbitSum σ (fromSmooth hd hc)) =
      orbitFactor σ a * homogeneous c (fromSmooth hd hc) := by
  obtain ⟨hm,hE⟩ := orbit_mass_energy σ a hd hc hs hI ht c
  rw [homogeneous_eq_shifted,homogeneous_eq_shifted,hm,hE,orbit_trap σ a hd hc hs hI ht]
  ring

noncomputable local instance finitePreserves (σ : Configuration d) : Fintype (preserves σ) :=
  Fintype.ofFinite _

noncomputable def orbitTrial (σ : Configuration d) (u : Cartesian d → ℂ) : Cartesian d → ℂ :=
  fun x => ∑ τ : preserves σ, permTrial τ.val u x

theorem diff_orbitTrial (σ : Configuration d) {u : Cartesian d → ℂ} (hd : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (orbitTrial σ u) :=
  ContDiff.sum fun _ _ => diff_permTrial _ hd

theorem compact_orbitTrial (σ : Configuration d) {u : Cartesian d → ℂ} (hc : HasCompactSupport u) :
    HasCompactSupport (orbitTrial σ u) :=
  compact_sum Finset.univ _ fun _ _ => compact_permTrial _ hc

theorem graph_orbitTrial (σ : Configuration d) {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    fromSmooth (diff_orbitTrial σ hd) (compact_orbitTrial σ hc) = orbitSum σ (fromSmooth hd hc) := by
  change fromFamily Finset.univ (fun τ : preserves σ => permTrial τ.val u)
    (fun τ => diff_permTrial τ.val hd) (fun τ => compact_permTrial τ.val hc) = _
  rw [fromFamily_eq_sum]
  unfold orbitSum
  exact Finset.sum_congr rfl fun τ _ => graph_permTrial τ.val hd hc

theorem orbitTrial_support (σ : Configuration d) {u : Cartesian d → ℂ}
    {I : Set ℝ} (hs : tsupport u ⊆ intervalBox (fun _ => I)) :
    tsupport (orbitTrial σ u) ⊆ intervalBox (fun _ => I) := by
  let f : preserves σ → Cartesian d → ℂ := fun τ => permTrial τ.val u
  intro x hx i hi
  obtain ⟨τ,_,hτ⟩ := support_sum_mem Finset.univ f hx
  have h : tsupport (u ∘ permCoordinates τ.val) ⊆ intervalBox (fun _ => I) := by
    exact support_perm_box (κ := Unit) (a := fun _ => ()) (I := fun _ => I) hs τ.val
  exact h (tsupport_smul_subset_right (fun _ => exchangeSign τ.val) _ hτ) i hi

theorem orbitTrial_antisym (σ : Configuration d) {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) : blockAntisym σ (orbitTrial σ u) := by
  intro i j hij hσ x
  let τ := Equiv.swap i j
  let v := orbitTrial σ u
  let hv := diff_orbitTrial σ hd
  let hcv := compact_orbitTrial σ hc
  have h : signedAct τ (fromSmooth hv hcv) = fromSmooth hv hcv := by
    dsimp only [hv,hcv]
    rw [graph_orbitTrial σ hd hc]
    exact orbitSum_scalar σ _ τ (preserving_swap hσ)
  have hmass := congrArg (stateLinear d) ((graph_permTrial τ hv hcv).trans h)
  have hAE := (fromSmooth_state_ae (diff_permTrial τ hv) (compact_permTrial τ hcv)).symm.trans
    (hmass ▸ fromSmooth_state_ae hv hcv)
  have he := congrFun ((Continuous.ae_eq_iff_eq volume (diff_permTrial τ hv).continuous
    hv.continuous).mp hAE) x
  have hsign : exchangeSign τ = -1 := by simp [τ,exchangeSign,Equiv.Perm.sign_swap hij]
  change exchangeSign τ • v (permCoordinates τ x) = v x at he
  rw [hsign,neg_one_smul] at he
  exact neg_eq_iff_eq_neg.mp he

end MaYang.CanonicalHomogeneousOrbit
