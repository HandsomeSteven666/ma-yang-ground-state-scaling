import MaYang.SpeciesReduction

/-! The scalar two-species sector retains only opposite-spin contact terms. -/
open Filter MeasureTheory Set
open scoped BigOperators
namespace MaYang.ScalarSameSpinTrace
open ManyBodyCoordinates CartesianWeakGraph CartesianFormComplete FermionicSector PhysicalSpin
  TrappedGraphLinear PhysicalLadderEnergy WallPermutation SpinOrbitComponent GraphPermutation
  CartesianContactSum CartesianTraceLinear
variable {n : ℕ}
local notation "C" => Configuration (n+2)
local notation "G" => D n
local notation "I" => Fin (n+2)
local notation "S" => Cartesian n × ℝ

theorem wallPoint_injective (p : Pair n) : Function.Injective (wallPoint p) := by
  intro u v huv
  exact congrArg Prod.fst ((toRelative p.1 (secondIndex p)).symm.injective huv)

theorem swap_sameWall (p : Pair n) : sameWall (Equiv.swap p.1 p.2) p p :=
  Or.inr ⟨Equiv.swap_apply_left _ _,Equiv.swap_apply_right _ _⟩

theorem swap_fixes_wall (p : Pair n) (hp : p.2 ≠ p.1) (w : S) :
    permCoordinates (Equiv.swap p.1 p.2) (wallPoint p w) = wallPoint p w := by
  funext i
  rw [permCoordinates_apply,Equiv.symm_swap]
  by_cases hi : i = p.1
  · rw [hi,Equiv.swap_apply_left,wallPoint_first,wallPoint_second p hp]
  by_cases hj : i = p.2
  · rw [hj,Equiv.swap_apply_right,wallPoint_first,wallPoint_second p hp]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem trace_swap_self (p : Pair n) (hp : p ∈ PairAccounting.pairIndices I) (u : G) :
    traceLinear p (act (Equiv.swap p.1 p.2) u) = traceLinear p u := by
  let hp' := ne_of_gt (Finset.mem_filter.mp hp).2
  let τ := Equiv.swap p.1 p.2
  rw [trace_act_eq τ p p hp hp (swap_sameWall p) u]
  have h (w : S) : wallMap τ p p hp' hp' (swap_sameWall p) w = w :=
    wallPoint_injective p ((wallPoint_transport τ p p hp' hp' (swap_sameWall p) w).symm.trans
      (swap_fixes_wall p hp' w))
  apply Lp.ext
  have he := Lp.coeFn_compMeasurePreserving (traceLinear p u)
    (wallMap_mp τ p p hp' hp' (swap_sameWall p))
  filter_upwards [he] with w hw
  change pullWall τ p p hp' hp' (swap_sameWall p) (traceLinear p u) w =
    traceLinear p u (wallMap τ p p hp' hp' (swap_sameWall p) w) at hw
  rw [hw,h]

theorem same_spin_trace_zero {σ : C} {u : G} (hu : u ∈ scalarSector σ) (p : Pair n)
    (hp : p ∈ PairAccounting.pairIndices I) (hs : σ p.1 = σ p.2) :
    traceLinear p u = 0 := by
  let τ := Equiv.swap p.1 p.2
  have h : σ ∘ τ = σ := by
    funext i
    change σ (Equiv.swap p.1 p.2 i) = σ i
    by_cases hi : i = p.1
    · rw [hi,Equiv.swap_apply_left,hs]
    by_cases hj : i = p.2
    · rw [hj,Equiv.swap_apply_right,hs]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have he := congrArg (traceLinear p) (hu τ h)
  have hsg : exchangeSign τ = -1 := by
    simp [τ,exchangeSign,Equiv.Perm.sign_swap (ne_of_lt (Finset.mem_filter.mp hp).2)]
  rw [signedAct,map_smul,trace_swap_self p hp u,hsg,neg_one_smul] at he
  have H : (2:ℝ) • traceLinear p u = 0 := by
    rw [two_smul ℝ]
    calc
      _ = -traceLinear p u + traceLinear p u := congrArg (fun z => z + traceLinear p u) he.symm
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp H).resolve_left (by norm_num)

theorem sum_trace_sq_opposite {σ : C} {u : G} (hu : u ∈ scalarSector σ) :
    (∑ p ∈ PairAccounting.pairIndices I, ‖traceLinear p u‖^2) =
      ∑ p ∈ (PairAccounting.pairIndices I).filter (fun p : Pair n => σ p.1 ≠ σ p.2),
        ‖traceLinear p u‖^2 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : σ p.1 = σ p.2
  · simp [h,same_spin_trace_zero hu p hp h]
  · simp [h]

end MaYang.ScalarSameSpinTrace
