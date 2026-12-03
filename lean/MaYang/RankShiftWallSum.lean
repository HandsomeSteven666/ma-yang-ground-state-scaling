import MaYang.RankShiftDrift
import MaYang.TraceOrientation
import MaYang.SmoothTrappedTrial

/-! Normalization of the wall sum obtained by integrating the rank-shift
drift over every coordinate line. -/
open MeasureTheory
open scoped BigOperators ContDiff
namespace MaYang.RankShiftWallSum
open ManyBodyCoordinates CartesianContactSum TrappedGraphLinear

noncomputable def orientedEval {n : ℕ} (f : Cartesian (n+2) → ℝ) (p : Pair n) : ℝ :=
  if p.2 = p.1 then 0 else
    ∫ w : Cartesian n × ℝ, f ((toRelative p.1 (secondIndex p)).symm (w,0))

theorem orientedEval_flip {n : ℕ} (f : Cartesian (n+2) → ℝ) (p : Pair n) :
    orientedEval f p.swap = orientedEval f p := by
  classical
  by_cases h : p.2 = p.1
  · simp [orientedEval,h]
  · unfold orientedEval
    simp only [Prod.snd_swap,Prod.fst_swap,if_neg h,if_neg (Ne.symm h)]
    exact TraceOrientation.wall_eval_flip p.2 p.1 (secondIndex p.swap) (secondIndex p)
      (secondIndex_spec_of_ne (Ne.symm h)) (secondIndex_spec_of_ne h) f

theorem wall_sum_twice {n : ℕ} (f : Cartesian (n+2) → ℝ) :
    (∑ i : Fin (n+2), ∑ j : Fin (n+1), ∫ z : Cartesian (n+1), f (i.insertNth (z j) z)) =
      2 * ∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), orientedEval f p := by
  classical
  rw [← PairAccounting.sum_pair_twice _ (orientedEval_flip f) (fun i => by simp [orientedEval]),
      Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succAbove _ i]
  simp only [orientedEval,if_true,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have h := Fin.succAbove_ne i j
  have hj : secondIndex (i,i.succAbove j) = j :=
    Fin.succAbove_right_injective (secondIndex_spec_of_ne (p:=(i,i.succAbove j)) h)
  simpa only [orientedEval,if_neg h,hj] using RankShiftDrift.wall_eval_integral i j f

theorem smooth_wall_sum_eq_contacts {n : ℕ} {u : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∑ i : Fin (n+2), ∑ j : Fin (n+1), ∫ z : Cartesian (n+1), ‖u (i.insertNth (z j) z)‖^2) =
      2 * contacts (SmoothTrappedTrial.fromSmooth hu hc).val.1
      (fun k => ⇑((SmoothTrappedTrial.fromSmooth hu hc).val.2.1 k)) := by
  rw [wall_sum_twice (fun x => ‖u x‖^2),contacts]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have h : p.2 ≠ p.1 := ne_of_gt (Finset.mem_filter.mp hp).2
  unfold orientedEval pairContact
  rw [if_neg h]
  apply integral_congr_ae
  let U := SmoothTrappedTrial.fromSmooth hu hc
  filter_upwards [SmoothTrappedTrial.fromSmooth_trace_eval_ae hu hc p hp,
    CartesianTraceLinear.traceLinear_eq_cartesian_ae p U] with w ha hb
  rw [← ha,hb]

end MaYang.RankShiftWallSum
