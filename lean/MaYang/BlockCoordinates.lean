import MaYang.MinoritySlices

namespace MaYang.BlockCoordinates
open ManyBodyCoordinates MinoritySlices FermionicSector
variable {m k N : ℕ}

theorem join_swap_left (e : Fin m ⊕ Fin k ≃ Fin N) (i j : Fin m)
    (x : Cartesian m) (y : Cartesian k) :
    join e (permCoordinates (Equiv.swap i j) x,y) =
      permCoordinates (Equiv.swap (e (.inl i)) (e (.inl j))) (join e (x,y)) := by
  funext a
  obtain ⟨a,rfl⟩ := e.surjective a
  cases a with
  | inl l =>
    rw [join_left]
    change permCoordinates (Equiv.swap i j) x l = _
    rw [permCoordinates_apply,permCoordinates_apply,Equiv.symm_swap,Equiv.symm_swap]
    by_cases hi : l=i
    · subst l; simp
    by_cases hj : l=j
    · subst l; simp
    have hi' : e (.inl l) ≠ e (.inl i) := fun h => hi (Sum.inl.inj (e.injective h))
    have hj' : e (.inl l) ≠ e (.inl j) := fun h => hj (Sum.inl.inj (e.injective h))
    rw [Equiv.swap_apply_of_ne_of_ne hi hj,Equiv.swap_apply_of_ne_of_ne hi' hj',join_left]
  | inr l =>
    rw [join_right,permCoordinates_apply,Equiv.symm_swap]
    have hi : e (.inr l) ≠ e (.inl i) := fun h => Sum.inr_ne_inl (e.injective h)
    have hj : e (.inr l) ≠ e (.inl j) := fun h => Sum.inr_ne_inl (e.injective h)
    rw [Equiv.swap_apply_of_ne_of_ne hi hj,join_right]

theorem join_symm_left (e : Fin m ⊕ Fin k ≃ Fin N) (z : Cartesian N) (i : Fin m) :
    ((join e).symm z).1 i = z (e (.inl i)) := by
  rw [← join_left,ContinuousLinearEquiv.apply_symm_apply]

theorem join_symm_right (e : Fin m ⊕ Fin k ≃ Fin N) (z : Cartesian N) (j : Fin k) :
    ((join e).symm z).2 j = z (e (.inr j)) := by
  rw [← join_right,ContinuousLinearEquiv.apply_symm_apply]

theorem swapped_block_left (e : Fin m ⊕ Fin k ≃ Fin N) (z : Cartesian N) :
    ((join ((Equiv.sumComm (Fin k) (Fin m)).trans e)).symm z).1 = ((join e).symm z).2 := by
  funext j
  rw [join_symm_left,join_symm_right]
  rfl

end MaYang.BlockCoordinates
