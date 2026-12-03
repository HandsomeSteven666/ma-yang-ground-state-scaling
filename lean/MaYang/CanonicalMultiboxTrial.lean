import MaYang.CanonicalRefinedTensor

/-! Iterated products of spatially separate cell trials in the original form domain. -/
open Set Function
open scoped ContDiff
namespace MaYang.CanonicalMultiboxTrial
open ManyBodyCoordinates FermionicSector PhysicalSpin SmoothTrappedTrial TrappedGraphLinear
  CanonicalIntervalMeasures CanonicalTensorTrial CanonicalRefinedTensor CanonicalGeneralTwoBox
  CanonicalTensorEnergy CanonicalOrbitTrial
variable {d : ℕ} {S : Set ℝ}

inductive Tree : ℕ → Set ℝ → Type
  | cell {d : ℕ} {I : Set ℝ} (σ : Configuration d) (u : Cartesian d → ℂ)
      (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
      (hs : tsupport u ⊆ intervalBox (fun _ => I))
      (ha : ∀ i j, i ≠ j → σ i = σ j →
        ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x)
      (hm : 0 < ‖stateLinear d (fromSmooth hd hc)‖^2) : Tree d I
  | append {m k : ℕ} {I J : Set ℝ} (hIJ : Disjoint I J)
      (l : Tree m I) (r : Tree k J) : Tree (m+k) (I ∪ J)

def labels : {d : ℕ} → {S : Set ℝ} → Tree d S → Type
  | _, _, .cell .. => Unit
  | _, _, .append _ l r => Sum (labels l) (labels r)

def intervals : {d : ℕ} → {S : Set ℝ} → (t : Tree d S) → labels t → Set ℝ
  | _, S, .cell .. => fun _ => S
  | _, _, .append _ l r => Sum.elim (intervals l) (intervals r)

def assignments : {d : ℕ} → {S : Set ℝ} → (t : Tree d S) → Fin d → labels t
  | _, _, .cell .. => fun _ => ()
  | _, _, .append _ l r => joinedAssignment finSumFinEquiv (assignments l) (assignments r)

def configuration : {d : ℕ} → {S : Set ℝ} → Tree d S → Configuration d
  | _, _, .cell σ .. => σ
  | _, _, .append _ l r => Sum.elim (configuration l) (configuration r) ∘ finSumFinEquiv.symm

open scoped BigOperators in
theorem weight_append {m k : ℕ} {I J : Set ℝ} (h : Disjoint I J)
    (l : Tree m I) (r : Tree k J) :
    weight (configuration (.append h l r)) = weight (configuration l) + weight (configuration r) := by
  simp only [weight, configuration, Fin.sum_univ_add, Function.comp_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr]

noncomputable def packet : {d : ℕ} → {S : Set ℝ} → Tree d S → Cartesian d → ℂ
  | _, _, .cell _ u .. => u
  | _, _, .append _ l r => tensor finSumFinEquiv (packet l) (packet r)

noncomputable def labelsFintype : {d : ℕ} → {S : Set ℝ} → (t : Tree d S) → Fintype (labels t)
  | _, _, .cell .. => inferInstanceAs (Fintype Unit)
  | _, _, .append _ l r =>
    letI : Fintype (labels l) := labelsFintype l
    letI : Fintype (labels r) := labelsFintype r
    inferInstanceAs (Fintype (Sum (labels l) (labels r)))

theorem packet_diff (t : Tree d S) : ContDiff ℝ 1 (packet t) := by
  induction t with
  | cell σ u hd hc hs ha hm => exact hd
  | append h l r hl hr => exact tensor_diff finSumFinEquiv hl hr

theorem packet_compact (t : Tree d S) : HasCompactSupport (packet t) := by
  induction t with
  | cell σ u hd hc hs ha hm => exact hc
  | append h l r hl hr => exact tensor_compact finSumFinEquiv hl hr

noncomputable def packetGraph (t : Tree d S) : trappedSubmodule d :=
  fromSmooth (packet_diff t) (packet_compact t)

noncomputable def packetMass (t : Tree d S) : ℝ := ‖stateLinear d (packetGraph t)‖^2

theorem packet_mass_append {m k : ℕ} {I J : Set ℝ} (h : Disjoint I J)
    (l : Tree m I) (r : Tree k J) :
    packetMass (.append h l r) = packetMass l * packetMass r := by
  exact tensor_graph_mass finSumFinEquiv (packet_diff l) (packet_diff r)
    (packet_compact l) (packet_compact r)

theorem packet_mass_pos (t : Tree d S) : 0 < packetMass t := by
  induction t with
  | cell σ u hd hc hs ha hm => exact hm
  | append h l r hl hr =>
    rw [packet_mass_append]
    exact mul_pos hl hr

theorem intervals_subset (t : Tree d S) (i : labels t) : intervals t i ⊆ S := by
  induction t with
  | cell => exact subset_rfl
  | append h l r hl hr =>
    cases i with
    | inl x => exact (hl x).trans subset_union_left
    | inr y => exact (hr y).trans subset_union_right

theorem packet_intervals_pairwise (t : Tree d S) :
    Pairwise fun i j => Disjoint (intervals t i) (intervals t j) := by
  induction t with
  | cell => intro a b h; exact False.elim (h (@Subsingleton.elim Unit _ a b))
  | append h l r hl hr =>
    exact pairwise_joined_intervals (intervals l) (intervals r) hl hr
      (h.mono (iUnion_subset (intervals_subset l)) (iUnion_subset (intervals_subset r)))

theorem packet_support_refined (t : Tree d S) :
    tsupport (packet t) ⊆ intervalBox (intervals t ∘ assignments t) := by
  induction t with
  | cell σ u hd hc hs ha hm => exact hs
  | append h l r hl hr => exact tensor_refined_support finSumFinEquiv _ _ hl hr

theorem packet_support_union (t : Tree d S) :
    tsupport (packet t) ⊆ intervalBox (fun _ => S) := by
  intro x hx i hi
  exact intervals_subset t (assignments t i) (packet_support_refined t hx i hi)

theorem packet_antisym (t : Tree d S) :
    ∀ i j, i ≠ j → configuration t i = configuration t j →
      assignments t i = assignments t j →
      ∀ x, packet t (permCoordinates (Equiv.swap i j) x) = -packet t x := by
  induction t with
  | cell σ u hd hc hs ha hm =>
    intro i j hij hσ _ x
    exact ha i j hij hσ x
  | append h l r hl hr =>
    apply tensor_refined_swap finSumFinEquiv (configuration (.append h l r))
      (assignments l) (assignments r)
    · intro i j hij hσ ha x
      apply hl i j hij _ ha x
      simpa only [configuration,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl] using hσ
    · intro i j hij hσ ha x
      apply hr i j hij _ ha x
      simpa only [configuration,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr] using hσ

theorem finSum_inl_mono (m k : ℕ) :
    StrictMono fun i : Fin m => (finSumFinEquiv (.inl i) : Fin (m+k)) := by
  intro i j hij
  exact hij

theorem finSum_inr_mono (m k : ℕ) :
    StrictMono fun i : Fin k => (finSumFinEquiv (.inr i) : Fin (m+k)) := by
  intro i j hij
  exact Nat.add_lt_add_left hij m

noncomputable def packetQuotient (c : ℝ) (t : Tree d S) : ℝ :=
  blockForm c (packetGraph t) / packetMass t

theorem packet_quotient_append (c : ℝ) {m k : ℕ} {I J : Set ℝ} (h : Disjoint I J)
    (l : Tree m I) (r : Tree k J) :
    packetQuotient c (.append h l r) = packetQuotient c l + packetQuotient c r := by
  have he : blockForm c (packetGraph (.append h l r)) =
      blockForm c (packetGraph l) * packetMass r + packetMass l * blockForm c (packetGraph r) :=
    tensor_blockForm_all finSumFinEquiv (finSum_inl_mono m k) (finSum_inr_mono m k)
      (packet_diff l) (packet_diff r) (packet_compact l) (packet_compact r)
      (packet_support_union l) (packet_support_union r) h c
  simp only [packetQuotient, he, packet_mass_append]
  field_simp [(packet_mass_pos l).ne',(packet_mass_pos r).ne']
  ring

noncomputable def summedQuotients (c : ℝ) : {d : ℕ} → {S : Set ℝ} → Tree d S → ℝ
  | d, _, .cell _ _ hd hc .. => blockForm c (fromSmooth hd hc) / ‖stateLinear d (fromSmooth hd hc)‖^2
  | _, _, .append _ l r => summedQuotients c l + summedQuotients c r

theorem packet_quotient_eq_sum (c : ℝ) (t : Tree d S) :
    packetQuotient c t = summedQuotients c t := by
  induction t with
  | cell => rfl
  | append h l r hl hr =>
    rw [packet_quotient_append,hl,hr]
    rfl

theorem original_spin_le_multibox_trials (n M : ℕ) (hM : 2*M ≤ n+2)
    (t : Tree (n+2) S)
    (hσ : weight (configuration t) = (n+2:ℝ)/2-(M:ℝ)) (c : ℝ) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) ≤
      summedQuotients c t := by
  classical
  letI : Fintype (labels t) := labelsFintype t
  have H := original_spin_infimum_le_supported_trial n M hM (configuration t) (assignments t) hσ
    (packet_diff t) (packet_compact t) (packet_support_refined t) (packet_intervals_pairwise t)
      (packet_antisym t) c (packet_mass_pos t)
  rw [formGraph_quotient_eq_shifted c (fromSmooth (packet_diff t) (packet_compact t))
    (packet_mass_pos t)] at H
  rw [← packet_quotient_eq_sum c t]
  exact H

end MaYang.CanonicalMultiboxTrial
