import MaYang.CanonicalTensorUpper

/-! The two-box physical trial estimate, including vacant and singleton blocks. -/
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalGeneralTwoBox
open ManyBodyCoordinates SmoothTrappedTrial TrappedGraphLinear
  CanonicalIntervalMeasures CanonicalTensorTrial CanonicalTensorEnergy CanonicalTensorSpin
  CanonicalTensorUpper CanonicalOrbitTrial CartesianContactSum PhysicalSpin FermionicSector
  PhysicalLadderEnergy
variable {m k n : ℕ}

/-- The unshifted trapped form in each finite dimension (no pairs below dimension two). -/
noncomputable def blockForm (c : ℝ) : {d : ℕ} → trappedSubmodule d → ℝ
  | 0, v => oneBody v
  | 1, v => oneBody v
  | d+2, v => formGraph (n := d) c v

@[simp] theorem blockForm_vacant (c : ℝ) (v : trappedSubmodule 0) :
    blockForm c v = 0 := by
  simp [blockForm,oneBody]

set_option maxHeartbeats 1600000 in
theorem tensor_blockForm (e : Fin m ⊕ Fin k ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ) :
    formGraph c (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) =
      blockForm c (fromSmooth hu hcu) * ‖stateLinear k (fromSmooth hv hcv)‖^2 +
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * blockForm c (fromSmooth hv hcv) := by
  letI : Subsingleton (Fin (0+1)) := Fin.subsingleton_iff_le_one.mpr (by omega)
  rcases m with _ | _ | m <;> rcases k with _ | _ | k
  all_goals simp only [blockForm]
  · exact tensor_formGraph_both_small e hu hv hcu hcv hI hJ hIJ c
  · exact tensor_formGraph_both_small e hu hv hcu hcv hI hJ hIJ c
  · exact tensor_formGraph_small_left e er hu hv hcu hcv hI hJ hIJ c
  · exact tensor_formGraph_both_small e hu hv hcu hcv hI hJ hIJ c
  · exact tensor_formGraph_both_small e hu hv hcu hcv hI hJ hIJ c
  · exact tensor_formGraph_small_left e er hu hv hcu hcv hI hJ hIJ c
  · exact tensor_formGraph_small_right e el hu hv hcu hcv hI hJ hIJ c
  · exact tensor_formGraph_small_right e el hu hv hcu hcv hI hJ hIJ c
  · exact tensor_formGraph e el er hu hv hcu hcv hI hJ hIJ c

theorem tensor_blockForm_all {N : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N)
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ) :
    blockForm c (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) =
      blockForm c (fromSmooth hu hcu) * ‖stateLinear k (fromSmooth hv hcv)‖^2 +
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * blockForm c (fromSmooth hv hcv) := by
  have hcard : m + k = N := by simpa using Fintype.card_congr e
  rcases N with _ | _ | N
  · rcases m with _ | m <;> rcases k with _ | k <;> try omega
    simpa only [blockForm] using tensor_graph_oneBody e hu hv hcu hcv
  · rcases m with _ | _ | m <;> rcases k with _ | _ | k <;> try omega
    all_goals simpa only [blockForm] using tensor_graph_oneBody e hu hv hcu hcv
  · exact tensor_blockForm e el er hu hv hcu hcv hI hJ hIJ c

theorem tensor_blockQuotient (e : Fin m ⊕ Fin k ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ)
    (hm : 0 < ‖stateLinear m (fromSmooth hu hcu)‖^2)
    (hk : 0 < ‖stateLinear k (fromSmooth hv hcv)‖^2) :
    formGraph c (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) /
      ‖stateLinear (n+2) (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 =
      blockForm c (fromSmooth hu hcu) / ‖stateLinear m (fromSmooth hu hcu)‖^2 +
      blockForm c (fromSmooth hv hcv) / ‖stateLinear k (fromSmooth hv hcv)‖^2 := by
  rw [tensor_blockForm e el er hu hv hcu hcv hI hJ hIJ c, tensor_graph_mass e hu hv hcu hcv]
  field_simp [ne_of_gt hm,ne_of_gt hk]
  ring

theorem original_spin_two_general_boxes (M : ℕ) (hM : 2*M ≤ n+2)
    (e : Fin m ⊕ Fin k ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    (σ : Configuration (n+2))
    (hσ : weight σ = (n+2:ℝ)/2-(M:ℝ))
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hl : ∀ i j, i ≠ j → σ (e (.inl i)) = σ (e (.inl j)) →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x)
    (hr : ∀ i j, i ≠ j → σ (e (.inr i)) = σ (e (.inr j)) →
      ∀ y, v (permCoordinates (Equiv.swap i j) y) = -v y)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ)
    (hm : 0 < ‖stateLinear m (fromSmooth hu hcu)‖^2)
    (hk : 0 < ‖stateLinear k (fromSmooth hv hcv)‖^2) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) ≤
      blockForm c (fromSmooth hu hcu) / ‖stateLinear m (fromSmooth hu hcu)‖^2 +
      blockForm c (fromSmooth hv hcv) / ‖stateLinear k (fromSmooth hv hcv)‖^2 := by
  have hT : 0 < ‖stateLinear (n+2)
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 := by
    rw [tensor_graph_mass e hu hv hcu hcv]
    exact mul_pos hm hk
  have H := original_spin_infimum_le_supported_trial n M hM σ (blockOf e) hσ
    (tensor_diff e hu hv) (tensor_compact e hcu hcv) (tensor_support_blockOf e hI hJ)
    (pairwise_blockInterval hIJ) (tensor_internal_swap e σ hl hr) c hT
  rw [formGraph_quotient_eq_shifted c _ hT,
    tensor_blockQuotient e el er hu hv hcu hcv hI hJ hIJ c hm hk] at H
  exact H

end MaYang.CanonicalGeneralTwoBox
