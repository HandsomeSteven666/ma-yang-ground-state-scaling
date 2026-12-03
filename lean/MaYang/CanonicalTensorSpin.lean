import MaYang.CanonicalTensorTrial
import MaYang.CanonicalOrbitTrial

/-! Local same-spin swaps of a product trial agree with the physical label swaps. -/
open Set Function
open scoped ContDiff
namespace MaYang.CanonicalTensorSpin
open ManyBodyCoordinates MinoritySlices FermionicSector CanonicalTensorTrial PhysicalSpin
variable {m k N : ℕ}

theorem join_swap_left (e : Fin m ⊕ Fin k ≃ Fin N) (i j : Fin m)
    (x : Cartesian m) (y : Cartesian k) :
    permCoordinates (Equiv.swap (e (.inl i)) (e (.inl j))) (join e (x,y)) =
      join e (permCoordinates (Equiv.swap i j) x,y) := by
  classical
  funext a
  obtain ⟨a,rfl⟩ := e.surjective a
  cases a with
  | inl b =>
    rw [permCoordinates_apply,Equiv.symm_swap,join_left]
    change _ = permCoordinates (Equiv.swap i j) x b
    rw [permCoordinates_apply,Equiv.symm_swap]
    by_cases hbi : b = i
    · subst b
      simp
    by_cases hbj : b = j
    · subst b
      simp
    · simp [Equiv.swap_apply_of_ne_of_ne, hbi, hbj]
  | inr b =>
    rw [permCoordinates_apply,Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne
        (fun h => Sum.inr_ne_inl (e.injective h))
        (fun h => Sum.inr_ne_inl (e.injective h)), join_right, join_right]

theorem join_swap_right (e : Fin m ⊕ Fin k ≃ Fin N) (i j : Fin k)
    (x : Cartesian m) (y : Cartesian k) :
    permCoordinates (Equiv.swap (e (.inr i)) (e (.inr j))) (join e (x,y)) =
      join e (x,permCoordinates (Equiv.swap i j) y) := by
  classical
  funext a
  obtain ⟨a,rfl⟩ := e.surjective a
  cases a with
  | inl b =>
    rw [permCoordinates_apply,Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne
        (fun h => Sum.inl_ne_inr (e.injective h))
        (fun h => Sum.inl_ne_inr (e.injective h)), join_left, join_left]
  | inr b =>
    rw [permCoordinates_apply,Equiv.symm_swap,join_right]
    change _ = permCoordinates (Equiv.swap i j) y b
    rw [permCoordinates_apply,Equiv.symm_swap]
    by_cases hbi : b = i
    · subst b
      simp
    by_cases hbj : b = j
    · subst b
      simp
    · simp [Equiv.swap_apply_of_ne_of_ne, hbi, hbj]

def blockOf (e : Fin m ⊕ Fin k ≃ Fin N) (a : Fin N) : Bool :=
  Sum.elim (fun _ => false) (fun _ => true) (e.symm a)

def blockInterval (I J : Set ℝ) (b : Bool) : Set ℝ := if b then J else I

theorem tensor_support_blockOf (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ} {I J : Set ℝ}
    (hI : tsupport u ⊆ CanonicalIntervalMeasures.intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ CanonicalIntervalMeasures.intervalBox (fun _ => J)) :
    tsupport (tensor e u v) ⊆ CanonicalIntervalMeasures.intervalBox
      (blockInterval I J ∘ blockOf e) := by
  have h : blockInterval I J ∘ blockOf e =
      fun i => Sum.elim (fun _ : Fin m => I) (fun _ : Fin k => J) (e.symm i) := by
    funext i
    simp only [Function.comp_apply,blockOf]
    cases e.symm i <;> simp [blockInterval]
  rw [h]
  exact tensor_support_box e hI hJ

theorem tensor_internal_swap (e : Fin m ⊕ Fin k ≃ Fin N) (σ : Configuration N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hl : ∀ i j, i ≠ j → σ (e (.inl i)) = σ (e (.inl j)) →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x)
    (hr : ∀ i j, i ≠ j → σ (e (.inr i)) = σ (e (.inr j)) →
      ∀ y, v (permCoordinates (Equiv.swap i j) y) = -v y)
    (i j : Fin N) (hij : i ≠ j) (hσ : σ i = σ j) (hb : blockOf e i = blockOf e j)
    (z : Cartesian N) :
    tensor e u v (permCoordinates (Equiv.swap i j) z) = -tensor e u v z := by
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  obtain ⟨⟨x,y⟩,rfl⟩ := (join e).surjective z
  cases a <;> cases b
  · rw [join_swap_left, tensor_join, tensor_join, hl _ _ (fun he => hij (by rw [he])) hσ, neg_mul]
  · simp [blockOf] at hb
  · simp [blockOf] at hb
  · rw [join_swap_right, tensor_join, tensor_join, hr _ _ (fun he => hij (by rw [he])) hσ, mul_neg]

end MaYang.CanonicalTensorSpin
