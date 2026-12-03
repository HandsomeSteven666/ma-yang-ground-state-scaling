import MaYang.Algebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort

/-! Pauli filling lower bound for the actual oscillator mode labels. -/
open Finset
open scoped BigOperators
namespace MaYang.OscillatorFilling

private theorem index_le_orderEmbedding {m : ℕ} (e : Fin m ↪o ℕ) (i : Fin m) :
    i.val ≤ e i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i hi =>
      have h := e.strictMono (show i.castSucc < i.succ by exact Nat.lt_succ_self _)
      change i.val ≤ e i.castSucc at hi
      change i.val+1 ≤ e i.succ
      omega

theorem filling_lower_on_finset {ι : Type*} (S : Finset ι) (a : ι → ℕ) (ha : Set.InjOn a S) :
    ((S.card : ℝ)^2)/2 ≤ ∑ i ∈ S, ((a i : ℝ)+1/2) := by
  let U := S.image a
  let m := S.card
  have hcard : U.card = m := card_image_of_injOn ha
  let e := U.orderEmbOfFin hcard
  have he : univ.image e = U := image_orderEmbOfFin_univ U hcard
  have hs : (∑ i ∈ S, ((a i : ℝ)+1/2)) = ∑ j : Fin m, ((e j : ℝ)+1/2) := by
    calc
      _ = ∑ k ∈ U, ((k : ℝ)+1/2) :=
        (sum_image (f := fun k : ℕ => ((k : ℝ)+1/2)) ha).symm
      _ = ∑ j ∈ univ.image e, ((j : ℝ)+1/2) := by rw [he]
      _ = _ := sum_image (f := fun k : ℕ => ((k : ℝ)+1/2)) e.injective.injOn
  rw [hs, ← oscillator_filling_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro j _
  exact add_le_add_right (by exact_mod_cast index_le_orderEmbedding e j) _

end MaYang.OscillatorFilling
