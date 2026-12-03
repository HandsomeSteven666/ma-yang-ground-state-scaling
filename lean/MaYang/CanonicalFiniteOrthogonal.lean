import MaYang.CanonicalSupportOrthogonal

/-! Exact finite orthogonality for all of the physical quadratic components. -/
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalFiniteOrthogonal
open ManyBodyCoordinates TrappedGraphLinear SmoothTrappedTrial
  CanonicalSupportOrthogonal CartesianContactSum CartesianFormComplete PairAccounting
variable {d n : ℕ} {ι : Type*}

private theorem sum_insert_apply [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (f : ι → Cartesian d → ℂ) :
    (fun x => ∑ j ∈ insert i s, f j x) = f i + (fun x => ∑ j ∈ s, f j x) := by
  funext x
  exact Finset.sum_insert hi

theorem support_sum_mem (s : Finset ι) (f : ι → Cartesian d → ℂ)
    {x : Cartesian d} (hx : x ∈ tsupport (fun y => ∑ i ∈ s, f i y)) :
    ∃ i ∈ s, x ∈ tsupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tsupport] at hx
  | @insert i s hi ih =>
    rw [sum_insert_apply hi] at hx
    rcases tsupport_add hx with hx | hx
    · exact ⟨i, Finset.mem_insert_self _ _, hx⟩
    · obtain ⟨j,hj,hx⟩ := ih hx
      exact ⟨j,Finset.mem_insert_of_mem hj,hx⟩

theorem compact_sum (s : Finset ι) (f : ι → Cartesian d → ℂ)
    (hc : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (HasCompactSupport.zero :
      HasCompactSupport (0 : Cartesian d → ℂ))
  | @insert i s hi ih =>
    rw [sum_insert_apply hi]
    exact (hc i (Finset.mem_insert_self _ _)).add (ih (fun j hj =>
      hc j (Finset.mem_insert_of_mem hj)))

theorem fromSmooth_zero (hd : ContDiff ℝ 1 (0 : Cartesian d → ℂ))
    (hc : HasCompactSupport (0 : Cartesian d → ℂ)) :
    fromSmooth hd hc = 0 := by
  apply stateLinear_injective d
  rw [map_zero]
  apply Lp.ext
  exact (fromSmooth_state_ae hd hc).trans (Lp.coeFn_zero ℂ 2 volume).symm

theorem fromSmooth_congr {u v : Cartesian d → ℂ}
    (h : u = v) (du : ContDiff ℝ 1 u) (dv : ContDiff ℝ 1 v)
    (cu : HasCompactSupport u) (cv : HasCompactSupport v) :
    fromSmooth du cu = fromSmooth dv cv := by subst v; rfl

theorem graphQuadratic_sum (Q : trappedSubmodule d → ℝ)
    (hz : Q 0 = 0)
    (hadd : ∀ {u v : Cartesian d → ℂ}
      (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
      (hcu : HasCompactSupport u) (hcv : HasCompactSupport v),
      Disjoint (tsupport u) (tsupport v) →
      Q (fromSmooth (hu.add hv) (hcu.add hcv)) = Q (fromSmooth hu hcu) + Q (fromSmooth hv hcv))
    (s : Finset ι) (f : ι → Cartesian d → ℂ)
    (hd : ∀ i, ContDiff ℝ 1 (f i))
    (hc : ∀ i, HasCompactSupport (f i))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (tsupport (f i)) (tsupport (f j))) :
    Q (fromSmooth (ContDiff.sum (fun i _ => hd i)) (compact_sum s f (fun i _ => hc i))) =
      ∑ i ∈ s, Q (fromSmooth (hd i) (hc i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    rw [fromSmooth_congr (show (fun x => ∑ i ∈ (∅ : Finset ι), f i x) = 0 by
      funext x; exact Finset.sum_empty) _ contDiff_const _ HasCompactSupport.zero,
      fromSmooth_zero, hz]
  | @insert i s hi ih =>
    let dsum : ContDiff ℝ 1 (fun x => ∑ j ∈ s, f j x) :=
      ContDiff.sum (fun j _ => hd j)
    let csum := compact_sum s f (fun j _ => hc j)
    have hsep : Disjoint (tsupport (f i)) (tsupport (fun x => ∑ j ∈ s, f j x)) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,hj,hy⟩ := support_sum_mem s f hy
      exact Set.disjoint_left.mp
        (hs i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun h => hi (h.symm ▸ hj))) hx hy
    have hadd' := hadd (hd i) dsum (hc i) csum hsep
    rw [fromSmooth_congr (sum_insert_apply hi f) _ ((hd i).add dsum) _
      ((hc i).add csum), hadd']
    rw [Finset.sum_insert hi]
    congr 1
    exact ih (fun j hj k hk hne =>
      hs j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne)

open CartesianTraceLinear PhysicalLadderEnergy

noncomputable def fromFamily (s : Finset ι) (f : ι → Cartesian d → ℂ)
    (hd : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i)) :
    trappedSubmodule d :=
  fromSmooth (ContDiff.sum (fun i _ => hd i)) (compact_sum s f (fun i _ => hc i))

def Separates (s : Finset ι) (f : ι → Cartesian d → ℂ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (tsupport (f i)) (tsupport (f j))

theorem state_sq_family (s : Finset ι) (f : ι → Cartesian d → ℂ)
    (hd : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (hs : Separates s f) :
    ‖stateLinear d (fromFamily s f hd hc)‖^2 =
      ∑ i ∈ s, ‖stateLinear d (fromSmooth (hd i) (hc i))‖^2 :=
  graphQuadratic_sum (fun w => ‖stateLinear d w‖^2)
    (by simp) (fun hu hv hcu hcv h => mass_norm_add hu hv hcu hcv h) s f hd hc hs

theorem derivative_sq_family (s : Finset ι) (f : ι → Cartesian d → ℂ)
    (hd : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (hs : Separates s f) (k : Fin d) :
    ‖derivativeLinear k (fromFamily s f hd hc)‖^2 =
      ∑ i ∈ s, ‖derivativeLinear k (fromSmooth (hd i) (hc i))‖^2 :=
  graphQuadratic_sum (fun w => ‖derivativeLinear k w‖^2)
    (by simp) (fun hu hv hcu hcv h => deriv_norm_add hu hv hcu hcv h k) s f hd hc hs

theorem multiplier_sq_family (s : Finset ι) (f : ι → Cartesian d → ℂ)
    (hd : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (hs : Separates s f) (k : Fin d) :
    ‖multiplierLinear k (fromFamily s f hd hc)‖^2 =
      ∑ i ∈ s, ‖multiplierLinear k (fromSmooth (hd i) (hc i))‖^2 :=
  graphQuadratic_sum (fun w => ‖multiplierLinear k w‖^2)
    (by simp) (fun hu hv hcu hcv h => multiplier_norm_add hu hv hcu hcv h k) s f hd hc hs

theorem trace_sq_family (s : Finset ι) (f : ι → Cartesian (n+2) → ℂ)
    (hd : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (hs : Separates s f) (p : Pair n) (hp : p ∈ pairIndices (Fin (n+2))) :
    ‖traceLinear p (fromFamily s f hd hc)‖^2 =
      ∑ i ∈ s, ‖traceLinear p (fromSmooth (hd i) (hc i))‖^2 :=
  graphQuadratic_sum (fun w => ‖traceLinear p w‖^2)
    (by simp) (fun hu hv hcu hcv h => trace_norm_add hu hv hcu hcv h p hp) s f hd hc hs

theorem shifted_family (s : Finset ι) (f : ι → Cartesian (n+2) → ℂ)
    (hd : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (hs : Separates s f) (c : ℝ) :
    shifted c (fromFamily s f hd hc).val =
      ∑ i ∈ s, shifted c (fromSmooth (hd i) (hc i)).val :=
  graphQuadratic_sum (fun w => shifted c w.val)
    (by change shifted c (0 : trappedSubmodule (n+2)).val = 0; rw [shifted_components]; simp) (fun hu hv hcu hcv h =>
      shifted_add_disjoint hu hv hcu hcv h c) s f hd hc hs

end MaYang.CanonicalFiniteOrthogonal
