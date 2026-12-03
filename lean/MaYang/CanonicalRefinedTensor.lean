import MaYang.CanonicalTensorSpin
import MaYang.CanonicalGeneralTwoBox

/-! Keep all the original cell labels when adjoining a tensor block. -/
open Set Function
namespace MaYang.CanonicalRefinedTensor
open ManyBodyCoordinates FermionicSector PhysicalSpin CanonicalTensorTrial CanonicalTensorSpin
  CanonicalIntervalMeasures
variable {m k N : ℕ} {A B : Type*}

def joinedAssignment (e : Fin m ⊕ Fin k ≃ Fin N) (a : Fin m → A) (b : Fin k → B)
    (i : Fin N) : A ⊕ B :=
  Sum.elim (Sum.inl ∘ a) (Sum.inr ∘ b) (e.symm i)

@[simp] theorem joinedAssignment_left (e : Fin m ⊕ Fin k ≃ Fin N)
    (a : Fin m → A) (b : Fin k → B) (i : Fin m) :
    joinedAssignment e a b (e (.inl i)) = .inl (a i) := by
  simp [joinedAssignment]

@[simp] theorem joinedAssignment_right (e : Fin m ⊕ Fin k ≃ Fin N)
    (a : Fin m → A) (b : Fin k → B) (i : Fin k) :
    joinedAssignment e a b (e (.inr i)) = .inr (b i) := by
  simp [joinedAssignment]

theorem supported_in_union {u : Cartesian m → ℂ} {a : Fin m → A}
    {I : A → Set ℝ} (hu : tsupport u ⊆ intervalBox (I ∘ a)) :
    tsupport u ⊆ intervalBox (fun _ => ⋃ c, I c) := by
  intro x hx i hi
  exact mem_iUnion.2 ⟨a i, hu hx i hi⟩

theorem pairwise_joined_intervals (I : A → Set ℝ) (J : B → Set ℝ)
    (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (hJ : Pairwise fun a b => Disjoint (J a) (J b))
    (hIJ : Disjoint (⋃ a, I a) (⋃ b, J b)) :
    Pairwise fun a b => Disjoint (Sum.elim I J a) (Sum.elim I J b) := by
  intro a b hab
  cases a with
  | inl x =>
    cases b with
    | inl y => exact hI (fun h => hab (congrArg Sum.inl h))
    | inr y => exact hIJ.mono (subset_iUnion I x) (subset_iUnion J y)
  | inr x =>
    cases b with
    | inl y => exact hIJ.symm.mono (subset_iUnion J x) (subset_iUnion I y)
    | inr y => exact hJ (fun h => hab (congrArg Sum.inr h))

theorem tensor_refined_support (e : Fin m ⊕ Fin k ≃ Fin N)
    (a : Fin m → A) (b : Fin k → B) {I : A → Set ℝ} {J : B → Set ℝ}
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : tsupport u ⊆ intervalBox (I ∘ a))
    (hv : tsupport v ⊆ intervalBox (J ∘ b)) :
    tsupport (tensor e u v) ⊆ intervalBox (Sum.elim I J ∘ joinedAssignment e a b) := by
  intro z hz i _
  have h := tensor_support e u v hz
  obtain ⟨p,rfl⟩ := e.surjective i
  have h₀ := MinoritySlices.join_apply e ((MinoritySlices.join e).symm z) p
  rw [(MinoritySlices.join e).apply_symm_apply] at h₀
  cases p with
  | inl l =>
    simp only [Function.comp_apply,joinedAssignment_left,Sum.elim_inl,h₀]
    exact hu h.1 l (mem_univ _)
  | inr r =>
    simp only [Function.comp_apply,joinedAssignment_right,Sum.elim_inr,h₀]
    exact hv h.2 r (mem_univ _)

theorem tensor_refined_swap (e : Fin m ⊕ Fin k ≃ Fin N) (σ : Configuration N)
    (a : Fin m → A) (b : Fin k → B)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hl : ∀ i j, i ≠ j → σ (e (.inl i)) = σ (e (.inl j)) → a i = a j →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x)
    (hr : ∀ i j, i ≠ j → σ (e (.inr i)) = σ (e (.inr j)) → b i = b j →
      ∀ y, v (permCoordinates (Equiv.swap i j) y) = -v y)
    (i j : Fin N) (hij : i ≠ j) (hσ : σ i = σ j)
    (hc : joinedAssignment e a b i = joinedAssignment e a b j)
    (z : Cartesian N) :
    tensor e u v (permCoordinates (Equiv.swap i j) z) = -tensor e u v z := by
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  obtain ⟨⟨x,y⟩,rfl⟩ := (MinoritySlices.join e).surjective z
  cases i <;> cases j
  · simp only [joinedAssignment_left, Sum.inl.injEq] at hc
    rw [join_swap_left,tensor_join,tensor_join,hl _ _ (fun h => hij (by rw [h])) hσ hc,neg_mul]
  · simp at hc
  · simp at hc
  · simp only [joinedAssignment_right, Sum.inr.injEq] at hc
    rw [join_swap_right,tensor_join,tensor_join,hr _ _ (fun h => hij (by rw [h])) hσ hc,mul_neg]


open scoped ContDiff
open SmoothTrappedTrial TrappedGraphLinear CanonicalGeneralTwoBox CanonicalTensorEnergy
  CanonicalOrbitTrial

theorem original_spin_refined_tensor_upper {n : ℕ} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (M : ℕ) (hM : 2*M ≤ n+2)
    (e : Fin m ⊕ Fin k ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    (σ : Configuration (n+2)) (hσ : weight σ = (n+2:ℝ)/2-(M:ℝ))
    (a : Fin m → A) (b : Fin k → B) {I : A → Set ℝ} {J : B → Set ℝ}
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hLu : tsupport u ⊆ intervalBox (I ∘ a)) (hRv : tsupport v ⊆ intervalBox (J ∘ b))
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (hJ : Pairwise fun i j => Disjoint (J i) (J j))
    (hIJ : Disjoint (⋃ i, I i) (⋃ j, J j))
    (hl : ∀ i j, i ≠ j → σ (e (.inl i)) = σ (e (.inl j)) → a i = a j →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x)
    (hr : ∀ i j, i ≠ j → σ (e (.inr i)) = σ (e (.inr j)) → b i = b j →
      ∀ y, v (permCoordinates (Equiv.swap i j) y) = -v y)
    (c : ℝ)
    (hm : 0 < ‖stateLinear m (fromSmooth hu hcu)‖^2)
    (hk : 0 < ‖stateLinear k (fromSmooth hv hcv)‖^2) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) ≤
      blockForm c (fromSmooth hu hcu) / ‖stateLinear m (fromSmooth hu hcu)‖^2 +
      blockForm c (fromSmooth hv hcv) / ‖stateLinear k (fromSmooth hv hcv)‖^2 := by
  have hT : 0 < ‖stateLinear (n+2)
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 := by
    rw [tensor_graph_mass e hu hv hcu hcv]
    exact mul_pos hm hk
  have H := original_spin_infimum_le_supported_trial n M hM σ (joinedAssignment e a b) hσ
    (tensor_diff e hu hv) (tensor_compact e hcu hcv) (tensor_refined_support e a b hLu hRv)
    (pairwise_joined_intervals I J hI hJ hIJ) (tensor_refined_swap e σ a b hl hr) c hT
  rw [formGraph_quotient_eq_shifted c _ hT, tensor_blockQuotient e el er hu hv hcu hcv
    (supported_in_union hLu) (supported_in_union hRv) hIJ c hm hk] at H
  exact H

end MaYang.CanonicalRefinedTensor
