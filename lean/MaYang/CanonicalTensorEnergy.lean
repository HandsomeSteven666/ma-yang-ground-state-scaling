import MaYang.CanonicalTensorTrial
import MaYang.PhysicalLadderEnergy

/-! The unshifted Rayleigh quotient of two disjoint physical trial blocks. -/
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalTensorEnergy
open ManyBodyCoordinates SmoothTrappedTrial TrappedGraphLinear
  CanonicalIntervalMeasures CanonicalTensorTrial CartesianContactSum
  CartesianTraceLinear PairAccounting PhysicalLadderEnergy CartesianFormComplete
  CanonicalWallSlices
variable {m k n N : ℕ}

private theorem mem_pair {d : ℕ} (p : Fin d × Fin d) :
    p ∈ pairIndices (Fin d) ↔ p.1 < p.2 := by simp [pairIndices]

theorem sum_pairs_two_blocks (e : Fin m ⊕ Fin k ≃ Fin N)
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    (F : Fin N × Fin N → ℝ)
    (hlr : ∀ i j, e (.inl i) < e (.inr j) → F (e (.inl i),e (.inr j)) = 0)
    (hrl : ∀ j i, e (.inr j) < e (.inl i) → F (e (.inr j),e (.inl i)) = 0) :
    (∑ p ∈ pairIndices (Fin N), F p) =
      (∑ p ∈ pairIndices (Fin m), F (e (.inl p.1),e (.inl p.2))) +
      (∑ p ∈ pairIndices (Fin k), F (e (.inr p.1),e (.inr p.2))) := by
  classical
  let H : Fin N × Fin N → ℝ := fun p => if p.1 < p.2 then F p else 0
  have hL (i : Fin m) (j : Fin k) : H (e (.inl i),e (.inr j)) = 0 := by
    by_cases h : e (.inl i) < e (.inr j)
    · simp [H,h,hlr i j h]
    · simp [H,h]
  have hR (i : Fin k) (j : Fin m) : H (e (.inr i),e (.inl j)) = 0 := by
    by_cases h : e (.inr i) < e (.inl j)
    · simp [H,h,hrl i j h]
    · simp [H,h]
  calc
    _ = ∑ p, H p := by simp [pairIndices,Finset.sum_filter,H]
    _ = ∑ p : (Fin m ⊕ Fin k) × (Fin m ⊕ Fin k), H (e p.1,e p.2) :=
      (Equiv.sum_comp (Equiv.prodCongr e e) H).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,hL,hR,
        Finset.sum_const_zero,add_zero,zero_add]
      simp only [H,el.lt_iff_lt,er.lt_iff_lt,pairIndices,Finset.sum_filter,Fintype.sum_prod_type]

noncomputable def contactsGraph (u : D n) : ℝ :=
  ∑ p ∈ pairIndices (Fin (n+2)), ‖traceLinear p u‖^2

noncomputable def formGraph (c : ℝ) (u : D n) : ℝ :=
  form c u.val.1 (fun i => ⇑(u.val.2.1 i))

theorem formGraph_components (c : ℝ) (u : D n) :
    formGraph c u = oneBody u + c * contactsGraph u := by
  have h := shifted_components c u
  unfold shifted at h
  rw [mass_lp] at h
  change _ + (shift n c + 1) * ‖stateLinear (n+2) u‖ ^ 2 = _ at h
  unfold formGraph oneBody contactsGraph
  rw [Finset.sum_add_distrib]
  linarith

theorem tensor_contactsGraph (e : Fin (m+2) ⊕ Fin (k+2) ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    {u : Cartesian (m+2) → ℂ} {v : Cartesian (k+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) :
    contactsGraph (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) =
      contactsGraph (fromSmooth hu hcu) * ‖stateLinear (k+2) (fromSmooth hv hcv)‖^2 +
      ‖stateLinear (m+2) (fromSmooth hu hcu)‖^2 * contactsGraph (fromSmooth hv hcv) := by
  unfold contactsGraph
  rw [sum_pairs_two_blocks e el er _
    (fun i j h => by rw [tensor_graph_trace_cross e hu hv hcu hcv hI hJ hIJ i j ((mem_pair _).2 h)]; simp)
    (fun j i h => by rw [tensor_graph_trace_cross_rev e hu hv hcu hcv hI hJ hIJ i j ((mem_pair _).2 h)]; simp)]
  rw [Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro p hp
    exact tensor_graph_trace_left e hu hv hcu hcv p hp ((mem_pair _).2 (el ((mem_pair _).1 hp)))
  · apply Finset.sum_congr rfl
    intro p hp
    exact tensor_graph_trace_right e hu hv hcu hcv p hp ((mem_pair _).2 (er ((mem_pair _).1 hp)))

theorem tensor_formGraph (e : Fin (m+2) ⊕ Fin (k+2) ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    {u : Cartesian (m+2) → ℂ} {v : Cartesian (k+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ) :
    formGraph c (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) =
      formGraph c (fromSmooth hu hcu) * ‖stateLinear (k+2) (fromSmooth hv hcv)‖^2 +
      ‖stateLinear (m+2) (fromSmooth hu hcu)‖^2 * formGraph c (fromSmooth hv hcv) := by
  simp only [formGraph_components]
  rw [tensor_graph_oneBody e hu hv hcu hcv, tensor_contactsGraph e el er hu hv hcu hcv hI hJ hIJ]
  ring

theorem tensor_formGraph_quotient (e : Fin (m+2) ⊕ Fin (k+2) ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    {u : Cartesian (m+2) → ℂ} {v : Cartesian (k+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ)
    (hm : 0 < ‖stateLinear (m+2) (fromSmooth hu hcu)‖^2)
    (hk : 0 < ‖stateLinear (k+2) (fromSmooth hv hcv)‖^2) :
    formGraph c (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) /
      ‖stateLinear (n+2) (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 =
      formGraph c (fromSmooth hu hcu) / ‖stateLinear (m+2) (fromSmooth hu hcu)‖^2 +
      formGraph c (fromSmooth hv hcv) / ‖stateLinear (k+2) (fromSmooth hv hcv)‖^2 := by
  rw [tensor_formGraph e el er hu hv hcu hcv hI hJ hIJ, tensor_graph_mass e hu hv hcu hcv]
  field_simp [ne_of_gt hm,ne_of_gt hk]
  ring


theorem pairIndices_empty_of_subsingleton (d : ℕ) [Subsingleton (Fin d)] :
    pairIndices (Fin d) = ∅ := by
  ext p
  rw [mem_pair, Subsingleton.elim p.1 p.2]
  simp

set_option maxHeartbeats 1600000 in
theorem tensor_formGraph_small_right (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2))
    [Subsingleton (Fin k)] (el : StrictMono fun i => e (.inl i))
    {u : Cartesian (m+2) → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ) :
    formGraph c (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) =
      formGraph c (fromSmooth hu hcu) * ‖stateLinear k (fromSmooth hv hcv)‖^2 +
      ‖stateLinear (m+2) (fromSmooth hu hcu)‖^2 * oneBody (fromSmooth hv hcv) := by
  let T := fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)
  have er : StrictMono fun j : Fin k => e (.inr j) := by
    intro i j h
    exact False.elim ((lt_irrefl j) ((Subsingleton.elim i j) ▸ h))
  have hc : contactsGraph T =
      contactsGraph (fromSmooth hu hcu) * ‖stateLinear k (fromSmooth hv hcv)‖^2 := by
    unfold contactsGraph
    rw [sum_pairs_two_blocks e el er _
      (fun i j h => by dsimp only [T]; rw [tensor_graph_trace_cross e hu hv hcu hcv hI hJ hIJ i j ((mem_pair _).2 h)]; simp)
      (fun j i h => by dsimp only [T]; rw [tensor_graph_trace_cross_rev e hu hv hcu hcv hI hJ hIJ i j ((mem_pair _).2 h)]; simp)]
    rw [pairIndices_empty_of_subsingleton k,Finset.sum_empty,add_zero,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    exact tensor_graph_trace_left e hu hv hcu hcv p hp ((mem_pair _).2 (el ((mem_pair _).1 hp)))
  simp only [formGraph_components]
  rw [tensor_graph_oneBody e hu hv hcu hcv, show _ = _ from hc]
  ring

set_option maxHeartbeats 1600000 in
theorem tensor_formGraph_small_left (e : Fin m ⊕ Fin (k+2) ≃ Fin (n+2))
    [Subsingleton (Fin m)] (er : StrictMono fun i => e (.inr i))
    {u : Cartesian m → ℂ} {v : Cartesian (k+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ) :
    formGraph c (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) =
      oneBody (fromSmooth hu hcu) * ‖stateLinear (k+2) (fromSmooth hv hcv)‖^2 +
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * formGraph c (fromSmooth hv hcv) := by
  let T := fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)
  have el : StrictMono fun j : Fin m => e (.inl j) := by
    intro i j h
    exact False.elim ((lt_irrefl j) ((Subsingleton.elim i j) ▸ h))
  have hc : contactsGraph T =
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * contactsGraph (fromSmooth hv hcv) := by
    unfold contactsGraph
    rw [sum_pairs_two_blocks e el er _
      (fun i j h => by dsimp only [T]; rw [tensor_graph_trace_cross e hu hv hcu hcv hI hJ hIJ i j ((mem_pair _).2 h)]; simp)
      (fun j i h => by dsimp only [T]; rw [tensor_graph_trace_cross_rev e hu hv hcu hcv hI hJ hIJ i j ((mem_pair _).2 h)]; simp)]
    rw [pairIndices_empty_of_subsingleton m,Finset.sum_empty,zero_add,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact tensor_graph_trace_right e hu hv hcu hcv p hp ((mem_pair _).2 (er ((mem_pair _).1 hp)))
  simp only [formGraph_components]
  rw [tensor_graph_oneBody e hu hv hcu hcv, show _ = _ from hc]
  ring

theorem tensor_formGraph_both_small (e : Fin m ⊕ Fin k ≃ Fin (n+2))
    [Subsingleton (Fin m)] [Subsingleton (Fin k)]
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ) :
    formGraph c (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) =
      oneBody (fromSmooth hu hcu) * ‖stateLinear k (fromSmooth hv hcv)‖^2 +
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * oneBody (fromSmooth hv hcv) := by
  let T := fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)
  have el : StrictMono fun j : Fin m => e (.inl j) := by
    intro i j h
    exact False.elim ((lt_irrefl j) ((Subsingleton.elim i j) ▸ h))
  have er : StrictMono fun j : Fin k => e (.inr j) := by
    intro i j h
    exact False.elim ((lt_irrefl j) ((Subsingleton.elim i j) ▸ h))
  have hc : contactsGraph T = 0 := by
    unfold contactsGraph
    rw [sum_pairs_two_blocks e el er _
      (fun i j h => by dsimp only [T]; rw [tensor_graph_trace_cross e hu hv hcu hcv hI hJ hIJ i j ((mem_pair _).2 h)]; simp)
      (fun j i h => by dsimp only [T]; rw [tensor_graph_trace_cross_rev e hu hv hcu hcv hI hJ hIJ i j ((mem_pair _).2 h)]; simp)]
    rw [pairIndices_empty_of_subsingleton m,pairIndices_empty_of_subsingleton k,Finset.sum_empty,Finset.sum_empty,add_zero]
  simp only [formGraph_components]
  rw [tensor_graph_oneBody e hu hv hcu hcv, show _ = _ from hc, mul_zero,add_zero]


theorem formGraph_quotient_eq_shifted (c : ℝ) (u : D n)
    (hm : 0 < ‖stateLinear (n+2) u‖^2) :
    shifted c u.val / ‖stateLinear (n+2) u‖^2 - (shift n c+1) =
      formGraph c u / ‖stateLinear (n+2) u‖^2 := by
  unfold shifted formGraph
  rw [mass_lp]
  change (_ + (shift n c+1) * ‖stateLinear (n+2) u‖^2) / _ - _ = _
  field_simp [ne_of_gt hm]
  ring

end MaYang.CanonicalTensorEnergy
