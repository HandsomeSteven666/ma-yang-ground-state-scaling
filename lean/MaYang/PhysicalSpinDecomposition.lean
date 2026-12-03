import MaYang.PhysicalLadderEnergy
import MaYang.SpinWeights

/-! Finite weight splitting of the original spinful variational problem. -/
open scoped BigOperators
set_option maxHeartbeats 700000
namespace MaYang.PhysicalSpinDecomposition
open CartesianWeakGraph CartesianFormComplete PhysicalSpin SpinAlgebra SpinWeights
open FermionicSector SpinExchange PhysicalLadderEnergy TrappedGraphLinear
variable {n : ℕ}
noncomputable local instance (N : ℕ) : InnerProductSpace ℝ (Ltwo N) :=
  InnerProductSpace.rclikeToReal ℂ _

theorem top_sector_iff (J : ℝ) (u : Configuration (n+2) → D n) :
    jointSector J J u ↔ states u ∈ antisymmetric ∧ states u ∈ highestWeight J := by
  constructor
  · intro h
    exact ⟨h.1, highestWeight_of_weight_casimir J (states u) h.2.1 h.2.2⟩
  · rintro ⟨ha,hw⟩
    exact ⟨ha,hw.1,highestWeight_casimir J hw⟩

theorem states_project (m : ℝ) (u : Configuration (n+2) → D n) :
    states (project m u) = project m (states u) := by
  funext σ
  by_cases h : weight σ = m <;> simp [states,project,h]

theorem exchange_project {N : ℕ} (τ : Equiv.Perm (Fin N)) (m : ℝ)
    (u : Configuration N → Ltwo N) :
    exchange τ (project m u) = project m (exchange τ u) := by
  funext σ
  by_cases h : weight σ = m <;> simp [exchange,project,perm_weight,h]

theorem projected_joint (J m : ℝ) (u : Configuration (n+2) → D n)
    (ha : states u ∈ antisymmetric)
    (hc : spinCasimir (states u) = (J*(J+1)) • states u) :
    jointSector J m (project m u) := by
  unfold jointSector
  rw [states_project]
  refine ⟨?_,project_weight m _,project_casimir_eigen J m _ hc⟩
  intro τ
  rw [exchange_project,ha τ,project_smul]

theorem mass_split (u : Configuration (n+2) → D n) :
    (∑ m ∈ allWeights (n+2), totalMass (project m u)) = totalMass u := by
  exact score_sum_weights (fun v => ‖stateLinear (n+2) v‖^2) (by simp) u

theorem energy_split (c : ℝ) (u : Configuration (n+2) → D n) :
    (∑ m ∈ allWeights (n+2), shiftedEnergy c (project m u)) = shiftedEnergy c u := by
  let F : D n → ℝ := fun v => shifted c v.val
  have hF : F 0 = 0 := by
    change shifted c (0 : D n).val = 0
    rw [shifted_components c (0 : D n)]
    simp
  exact score_sum_weights F hF u

theorem positive_mass_weight_bounds (J m : ℝ) (u : Configuration (n+2) → D n)
    (hJ : 0 ≤ J) (hu : jointSector J m u) (hM : 0 < totalMass u) :
    -J ≤ m ∧ m ≤ J := by
  have hp := raised_norm_sq J m (states u) hu.2.1 hu.2.2
  have hn := lowered_norm_sq J m (states u) hu.2.1 hu.2.2
  have h₁ : 0 ≤ (J*(J+1)-m*(m+1)) * totalMass u := by
    rw [totalMass,← hp]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ (J*(J+1)-m*(m-1)) * totalMass u := by
    rw [totalMass,← hn]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hf₁ := nonneg_of_mul_nonneg_left h₁ hM
  have hf₂ := nonneg_of_mul_nonneg_left h₂ hM
  constructor
  · by_contra! h
    have hh := mul_neg_of_neg_of_pos (show J+m < 0 by linarith) (show 0 < J-m+1 by linarith)
    nlinarith only [hf₂,hh]
  · by_contra! h
    have hh := mul_neg_of_neg_of_pos (show J-m < 0 by linarith) (show 0 < J+m+1 by linarith)
    nlinarith only [hf₁,hh]

theorem quotients_to_top (J m c : ℝ) (k : ℕ) (hJ : m+(k:ℝ)=J) (hmin : -J ≤ m) :
    quotients (n := n) J m c = quotients (n := n) J J c := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hJ
    rw [hJ]
  | succ k ih =>
    have hs : (m+1)+(k:ℝ)=J := by push_cast at hJ; linarith
    have hlt : m < J := by
      have hnon : 0 ≤ (k:ℝ) := by positivity
      linarith
    have hk : 0 < ladderFactor J m := by
      unfold ladderFactor
      have hh := mul_pos (show 0 < J-m by linarith) (show 0 < J+m+1 by linarith)
      nlinarith only [hh]
    exact (adjacent_quotients J m c hk).trans (ih (m+1) hs (by linarith))

theorem totalMass_nonneg (u : Configuration (n+2) → D n) : 0 ≤ totalMass u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem shiftedEnergy_zero (c : ℝ) : shiftedEnergy (n := n) c 0 = 0 := by
  unfold shiftedEnergy
  apply Finset.sum_eq_zero
  intro σ _
  change shifted c (0 : D n).val = 0
  rw [shifted_components c (0 : D n)]
  simp

theorem mass_zero_state_zero {u : Configuration (n+2) → D n}
    (hz : totalMass u = 0) : u = 0 := by
  funext σ
  apply stateLinear_injective (n+2)
  rw [Pi.zero_apply,map_zero]
  have h : ‖states u σ‖^2 ≤ totalMass u := Finset.single_le_sum
    (f := fun τ => ‖states u τ‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
  rw [hz] at h
  change states u σ = 0
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (states u σ)])

theorem weight_to_top {J m c : ℝ} {M : ℕ} (hJM : J = (n+2 : ℝ)/2 - M)
    (hm : m ∈ allWeights (n+2)) (hband : -J ≤ m ∧ m ≤ J) :
    quotients (n := n) J m c = quotients (n := n) J J c := by
  obtain ⟨σ,_,hσ⟩ := Finset.mem_image.mp hm
  have he := hσ.symm.trans (weight_eq_count σ)
  push_cast at he
  have hMR : (M:ℝ) ≤ downCount σ := by linarith only [hband.2,hJM,he]
  have hMN : M ≤ downCount σ := by exact_mod_cast hMR
  refine quotients_to_top J m c (downCount σ - M) ?_ hband.1
  rw [Nat.cast_sub hMN]
  linarith only [hJM,he]

/-- For the admissible physical label J = N/2 - M, the full
spin-J sector and its highest weight have the same variational lower
bounds under the original Rayleigh quotient. No spin-ordering result is used. -/
theorem full_lower_of_top (J c B : ℝ) (M : ℕ) (hJ : 0 ≤ J)
    (hJM : J = (n+2 : ℝ)/2 - M)
    (hB : ∀ e ∈ quotients (n := n) J J c, B ≤ e)
    (u : Configuration (n+2) → D n) (ha : states u ∈ antisymmetric)
    (hc : spinCasimir (states u) = (J*(J+1)) • states u) (hM : 0 < totalMass u) :
    B ≤ rayleigh c u := by
  let A := B + (CartesianContactSum.shift n c + 1)
  have hsum (m : ℝ) (hm : m ∈ allWeights (n+2)) :
      A * totalMass (project m u) ≤ shiftedEnergy c (project m u) := by
    by_cases hP : 0 < totalMass (project m u)
    · have hS := projected_joint J m u ha hc
      have hband := positive_mass_weight_bounds J m (project m u) hJ hS hP
      have he : rayleigh c (project m u) ∈ quotients (n := n) J m c :=
        ⟨project m u,hS,hP,rfl⟩
      rw [weight_to_top hJM hm hband] at he
      have hh := hB _ he
      change B ≤ shiftedEnergy c (project m u) / totalMass (project m u) -
        (CartesianContactSum.shift n c + 1) at hh
      exact (le_div_iff₀ hP).mp (by dsimp [A]; linarith)
    · have hz := le_antisymm (le_of_not_gt hP) (totalMass_nonneg (project m u))
      rw [hz,mul_zero,mass_zero_state_zero hz,shiftedEnergy_zero]
  have hs := Finset.sum_le_sum hsum
  rw [← Finset.mul_sum,mass_split,energy_split] at hs
  have hh := (le_div_iff₀ hM).mpr hs
  change B ≤ shiftedEnergy c u / totalMass u - (CartesianContactSum.shift n c + 1)
  dsimp [A] at hh
  linarith

theorem fixed_spin_lower_bounds_iff (J c B : ℝ) (M : ℕ) (hJ : 0 ≤ J)
    (hJM : J = (n+2 : ℝ)/2 - M) :
    (∀ e ∈ quotients (n := n) J J c, B ≤ e) ↔
    (∀ u : Configuration (n+2) → D n, states u ∈ antisymmetric →
      spinCasimir (states u) = (J*(J+1)) • states u →
      0 < totalMass u → B ≤ rayleigh c u) := by
  constructor
  · exact full_lower_of_top J c B M hJ hJM
  · intro h e he
    obtain ⟨u, hu, hm, rfl⟩ := he
    exact h u hu.1 hu.2.2 hm

def fullQuotients (J c : ℝ) : Set ℝ :=
  {e | ∃ u : Configuration (n+2) → D n, states u ∈ antisymmetric ∧
    spinCasimir (states u) = (J*(J+1)) • states u ∧
    0 < totalMass u ∧ rayleigh c u = e}

theorem full_top_lowerBounds (J c : ℝ) (M : ℕ) (hJ : 0 ≤ J)
    (hJM : J = (n+2 : ℝ)/2 - M) :
    lowerBounds (fullQuotients (n := n) J c) = lowerBounds (quotients (n := n) J J c) := by
  ext B
  have he := fixed_spin_lower_bounds_iff (n := n) J c B M hJ hJM
  constructor
  · intro h
    apply he.mpr
    intro u ha hc hu
    exact h ⟨u,ha,hc,hu,rfl⟩
  · intro h e he'
    obtain ⟨u,ha,hc,hu,rfl⟩ := he'
    exact he.mp h u ha hc hu

theorem full_top_infimum (J c : ℝ) (M : ℕ) (hJ : 0 ≤ J) (hJM : J = (n+2 : ℝ)/2 - M)
    (hn : (quotients (n := n) J J c).Nonempty) :
    sInf (fullQuotients (n := n) J c) = sInf (quotients (n := n) J J c) := by
  have hs : quotients (n := n) J J c ⊆ fullQuotients (n := n) J c := by
    rintro e ⟨u,hu,hm,hr⟩
    exact ⟨u,hu.1,hu.2.2,hm,hr⟩
  have hf : BddBelow (fullQuotients (n := n) J c) := by
    use -(CartesianContactSum.shift n c + 1)
    rintro e ⟨u,_,_,hm,rfl⟩
    have h : 0 ≤ shiftedEnergy c u := Finset.sum_nonneg fun σ _ =>
      shifted_nonneg c (u σ).property
    have hd := div_nonneg h hm.le
    change -(CartesianContactSum.shift n c + 1) ≤ shiftedEnergy c u / totalMass u -
      (CartesianContactSum.shift n c + 1)
    linarith
  rw [← csSup_lowerBounds_eq_csInf hf (hn.mono hs),
    ← csSup_lowerBounds_eq_csInf (hf.mono hs) hn, full_top_lowerBounds J c M hJ hJM]

end MaYang.PhysicalSpinDecomposition
