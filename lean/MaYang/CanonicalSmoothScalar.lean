import MaYang.CanonicalDirichletWhole
import MaYang.SpeciesReduction

/-! Same-spin transpositions suffice for the actual finite scalar graph sector.
An interior Dirichlet trial gives an upper bound for the original spin infimum. -/
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalSmoothScalar
open ManyBodyCoordinates PhysicalSpin FermionicSector GraphPermutation SpinOrbitComponent
  TrappedGraphLinear SmoothTrappedTrial CanonicalBoxLowerLift CanonicalDirichletPush
  CanonicalDirichletWhole CanonicalBoxScaling CanonicalIntervalMeasures
  CanonicalBoxVariational SpeciesReduction  CartesianFormComplete CartesianContactSum

variable {d n : ℕ}

theorem preserving_swap {α : Type*} [DecidableEq α] {β : Type*}
    {σ : α → β} {i j : α} (h : σ i = σ j) : σ ∘ Equiv.swap i j = σ := by
  funext k
  change σ (Equiv.swap i j k) = σ k
  by_cases hi : k = i
  · rw [hi, Equiv.swap_apply_left, h]
  by_cases hj : k = j
  · rw [hj, Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem swap_fixed_graph_point {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    {i j : Fin d} (hne : i ≠ j)
    (hs : ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x) :
    signedAct (Equiv.swap i j) (fromSmooth hd hc) = fromSmooth hd hc := by
  let τ := Equiv.swap i j
  let v := fromSmooth hd hc
  apply stateLinear_injective d
  rw [signedAct,map_smul,act_state]
  apply Lp.ext
  have hsign : exchangeSign τ = -1 := by simp [τ,exchangeSign,Equiv.Perm.sign_swap hne]
  have h1 := pullback_ae τ (stateLinear d v)
  have h2 := (perm_mp τ).quasiMeasurePreserving.ae_eq_comp (fromSmooth_state_ae hd hc)
  filter_upwards [Lp.coeFn_smul (exchangeSign τ) (permPullback τ (stateLinear d v)),
    h1,h2,fromSmooth_state_ae hd hc] with x h0 h1' h2' h3
  change (↑↑(exchangeSign τ • permPullback τ (stateLinear d v)) : Cartesian d → ℂ) x =
    stateLinear d v x
  rw [h0]
  change exchangeSign τ • (permPullback τ (stateLinear d v)) x = stateLinear d v x
  rw [h1']
  change stateLinear d v (permCoordinates τ x) = u (permCoordinates τ x) at h2'
  change stateLinear d v x = u x at h3
  rw [h2', h3, hsign]
  simp only [neg_one_smul]
  rw [hs x,neg_neg]

theorem swap_fixed_graph {σ : Configuration d} {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hs : blockAntisym σ u)
    {i j : Fin d} (hne : i ≠ j) (hspin : σ i = σ j) :
    signedAct (Equiv.swap i j) (fromSmooth hd hc) = fromSmooth hd hc :=
  swap_fixed_graph_point hd hc hne (hs i j hne hspin)

theorem perm_fixed_of_swaps {K : Type*} {σ : Fin d → K} {v : trappedSubmodule d}
    (hv : ∀ i j : Fin d, i ≠ j → σ i = σ j → signedAct (Equiv.swap i j) v = v)
    (τ : Equiv.Perm (Fin d)) (hτ : σ ∘ τ = σ) :
    signedAct τ v = v := by
  classical
  by_cases h₁ : τ = 1
  · rw [h₁,signedAct_one]
  have hm : τ.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun he => h₁ (Equiv.Perm.support_eq_empty_iff.mp he))
  obtain ⟨i,hi⟩ := hm
  have hi' := Equiv.Perm.mem_support.mp hi
  have hσ : σ i = σ (τ i) := (congrFun hτ i).symm
  let ρ : Equiv.Perm (Fin d) := Equiv.swap i (τ i) * τ
  have hρ : σ ∘ ρ = σ := by
    funext j
    change σ (Equiv.swap i (τ i) (τ j)) = σ j
    exact (Equiv.apply_swap_eq_self hσ (τ j)).trans (congrFun hτ j)
  have hs := perm_fixed_of_swaps hv ρ hρ
  have hinv : Equiv.swap i (τ i) * ρ = τ := by
    apply Equiv.ext
    intro j
    change Equiv.swap i (τ i) (Equiv.swap i (τ i) (τ j)) = τ j
    exact Equiv.swap_apply_self i (τ i) (τ j)
  rw [← hinv,← signedAct_mul, hv i (τ i) hi'.symm hσ,hs]
termination_by τ.support.card
decreasing_by exact Equiv.Perm.card_support_swap_mul hi'

theorem fromSmooth_scalarSector {σ : Configuration d} {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hs : blockAntisym σ u) :
    fromSmooth hd hc ∈ scalarSector σ :=
  fun τ hτ => perm_fixed_of_swaps (fun _ _ hne hspin => swap_fixed_graph hd hc hs hne hspin) τ hτ

theorem scalarQuotients_bddBelow (σ : Configuration (n+2)) (c : ℝ) :
    BddBelow (scalarQuotients σ c) := by
  refine ⟨-(shift n c + 1),?_⟩
  rintro _ ⟨u,_,hm,rfl⟩
  have h := div_nonneg (shifted_nonneg c u.property) hm.le
  linarith

set_option maxHeartbeats 1000000 in
theorem scalar_infimum_dirichlet_upper (a L c B : ℝ) (hL : 0 < L)
    (hB : ∀ y ∈ Icc a (a+L), y^2 ≤ B) (σ : Configuration (n+2)) :
    sInf (scalarQuotients σ c) ≤
      dirichletUnit (L*c) σ / L^2 + ((1/2 : ℝ) * (n+2) * B) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : 0 < ε*L^2 := mul_pos hε (sq_pos_of_pos hL)
  obtain ⟨u,hd,hc,hi,hs,hm,hE⟩ := physical_trial_approx a L c hL σ he
  let v := fromSmooth hd hc
  have hi' : tsupport u ⊆ intervalBox (fun _ : Fin (n+2) => Icc a (a+L)) :=
    fun _ hx i hiu => Ioo_subset_Icc_self (hi hx i hiu)
  have hM : boxMass a L u = ‖stateLinear (n+2) v‖^2 := boxMass_eq_graph hd hc a L hi'
  have hpos : 0 < ‖stateLinear (n+2) v‖^2 := hM ▸ hm
  have hmem : shifted c v.val / ‖stateLinear (n+2) v‖^2 - (shift n c+1) ∈
      scalarQuotients σ c := ⟨v,fromSmooth_scalarSector hd hc hs,hpos,rfl⟩
  refine (csInf_le (scalarQuotients_bddBelow σ c) hmem).trans ?_
  have hbound := trapped_box_bound hd hc a L c B hi' hB
  have hR : (dirichletUnit (L*c) σ + ε*L^2) / L^2 =
      dirichletUnit (L*c) σ / L^2 + ε := by
    field_simp [hL.ne']
  rw [hR] at hE
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ hpos).mpr
  change shifted c v.val - (shift n c + 1) * ‖stateLinear (n+2) v‖^2 ≤ _ at hbound
  rw [hM] at hbound hE
  linarith

theorem original_spin_dirichlet_upper (n M : ℕ) (hM : 2*M ≤ n+2)
    (a L c B : ℝ) (hL : 0 < L) (hB : ∀ y ∈ Icc a (a+L), y^2 ≤ B)
    (σ : Configuration (n+2)) (hσ : weight σ = (n+2:ℝ)/2-(M:ℝ)) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) ≤
      dirichletUnit (L*c) σ / L^2 + ((1/2 : ℝ) * (n+2) * B) := by
  rw [finite_contact_spin_scalar_eq n M hM c σ hσ]
  exact scalar_infimum_dirichlet_upper a L c B hL hB σ

end MaYang.CanonicalSmoothScalar
