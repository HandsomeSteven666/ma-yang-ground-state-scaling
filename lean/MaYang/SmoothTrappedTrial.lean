import MaYang.CartesianTraceLinear
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Actual compact smooth test states are in the original trapped form. -/
open MeasureTheory Filter
open scoped ContDiff
namespace MaYang.SmoothTrappedTrial
open ManyBodyCoordinates CartesianWeak CartesianWeakGraph CartesianFormComplete TrappedGraphLinear
variable {N : ℕ}

theorem smoothWeak {u : Cartesian N → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (v : Cartesian N) : IsDirectionalWeak v u (fun x => fderiv ℝ u x v) := by
  intro φ hφ hp
  have hu' : Continuous (fun x => fderiv ℝ u x v) :=
    (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp (hu.continuous_fderiv (by norm_num))
  have hφ' : Continuous (fun x => fderiv ℝ φ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by norm_num))
  have hi : (∫ x, φ x • fderiv ℝ u x v) = - ∫ x, fderiv ℝ φ x v • u x :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((hφ'.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_left)
      ((hφ.continuous.smul hu').integrable_of_hasCompactSupport hp.smul_right)
      ((hφ.continuous.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_left)
      (hφ.differentiable (by norm_num)) (hu.differentiable (by norm_num))
  rw [hi,neg_add_cancel]

theorem weak_congr {u u' g g' : Cartesian N → ℂ} {v : Cartesian N}
    (hu : u =ᵐ[volume] u') (hg : g =ᵐ[volume] g') (hw : IsDirectionalWeak v u g) :
    IsDirectionalWeak v u' g' := by
  intro φ hφ hc
  rw [← integral_congr_ae (hg.mono (fun x h => congrArg (φ x • ·) h)),
    ← integral_congr_ae (hu.mono (fun x h => congrArg (fderiv ℝ φ x v • ·) h))]
  exact hw φ hφ hc

theorem compactMemLp {u : Cartesian N → ℂ} (hu : Continuous u) (hc : HasCompactSupport u) :
    MemLp u 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).2
  exact (hu.norm.pow 2).integrable_of_hasCompactSupport
    (hc.comp_left (g := fun x : ℂ => ‖x‖^2) (by simp))

private theorem dMemLp {u : Cartesian N → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (i : Fin N) : MemLp (fun x => fderiv ℝ u x (Pi.single i 1)) 2 volume :=
  compactMemLp ((ContinuousLinearMap.apply ℝ ℂ _).continuous.comp
    (hu.continuous_fderiv (by norm_num))) (hc.fderiv_apply ℝ _)

private theorem xMemLp {u : Cartesian N → ℂ} (hu : Continuous u) (hc : HasCompactSupport u)
    (i : Fin N) : MemLp (fun x => x i • u x) 2 volume :=
  compactMemLp ((continuous_apply i).smul hu) hc.smul_left

noncomputable def fromSmooth {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) : trappedSubmodule N := by
  refine ⟨((compactMemLp hu.continuous hc).toLp u,
    (fun i => (dMemLp hu hc i).toLp _), (fun i => (xMemLp hu.continuous hc i).toLp _)),?_,
    ?_⟩
  · intro i
    exact weak_congr (compactMemLp hu.continuous hc).coeFn_toLp.symm
      (dMemLp hu hc i).coeFn_toLp.symm (smoothWeak hu hc _)
  · intro i
    exact (xMemLp hu.continuous hc i).coeFn_toLp.trans
      ((compactMemLp hu.continuous hc).coeFn_toLp.symm.mono
        (fun x hx => congrArg (x i • ·) hx))

theorem fromSmooth_state_ae {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (⇑(stateLinear N (fromSmooth hu hc)) : Cartesian N → ℂ) =ᵐ[volume] u :=
  (compactMemLp hu.continuous hc).coeFn_toLp

theorem fromSmooth_state_ne_zero {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hn : u ≠ 0) :
    stateLinear N (fromSmooth hu hc) ≠ 0 := by
  intro h
  have he := fromSmooth_state_ae hu hc
  rw [h] at he
  have hae := he.symm.trans (Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian N)))
  exact hn ((Continuous.ae_eq_iff_eq volume hu.continuous continuous_const).mp hae)

theorem fromSmooth_derivative_ae {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (k : Fin N) :
    (⇑(derivativeLinear k (fromSmooth hu hc)) : Cartesian N → ℂ) =ᵐ[volume]
      fun x => fderiv ℝ u x (Pi.single k 1) :=
  (dMemLp hu hc k).coeFn_toLp

open CartesianTraceLinear CartesianContactSum SpectatorProjection

/-- The trace of a smooth compact representative on any ordered wall is
    its actual pointwise restriction, even when the pair is reversed. -/
theorem fromSmooth_ordered_trace_zero {n : ℕ} {u : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (i : Fin (n+2)) (j : Fin (n+1))
    (hzero : ∀ x, x i = x (i.succAbove j) → u x = 0) :
    cartesianTrace i j (fromSmooth hu hc).val.1
      (fun x => (1/2:ℝ) • ((fromSmooth hu hc).val.2.1 i x -
        (fromSmooth hu hc).val.2.1 (i.succAbove j) x)) =ᵐ[volume] 0 := by
  have hD : (fun x =>
      (1/2:ℝ) • (derivativeLinear i (fromSmooth hu hc) x -
        derivativeLinear (i.succAbove j) (fromSmooth hu hc) x)) =ᵐ[volume]
      (fun x => fderiv ℝ u x (relativeDirection i j)) := by
    filter_upwards [fromSmooth_derivative_ae hu hc i,
      fromSmooth_derivative_ae hu hc (i.succAbove j)] with x h1 h2
    rw [h1,h2]
    simp [relativeDirection,map_sub,map_smul]
  have ht := cartesianTrace_congr_ae i j (fromSmooth_state_ae hu hc) hD
  filter_upwards [ht] with w hw
  change cartesianTrace i j (stateLinear (n+2) (fromSmooth hu hc))
    (fun x => (1/2:ℝ) • (derivativeLinear i (fromSmooth hu hc) x -
      derivativeLinear (i.succAbove j) (fromSmooth hu hc) x)) w = 0
  rw [hw,cartesianTrace_eq_eval_core _ _ hu hc]
  apply hzero
  rw [fromRelative_first,fromRelative_second]
  simp

/-- The actual unordered-pair L² trace of a compact smooth test state
coincides with its point evaluations on the physical coincidence wall. -/
theorem fromSmooth_trace_eval_ae {n : ℕ} {u : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (p : Pair n) (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    (⇑(traceLinear p (fromSmooth hu hc)) : Cartesian n × ℝ → ℂ) =ᵐ[volume]
      (fun w => u ((toRelative p.1 (secondIndex p)).symm (w,0))) := by
  let i := p.1
  let j := secondIndex p
  have hji : i.succAbove j = p.2 := secondIndex_spec hp
  have hD : (fun x =>
      (1/2:ℝ) • (derivativeLinear p.1 (fromSmooth hu hc) x -
        derivativeLinear p.2 (fromSmooth hu hc) x)) =ᵐ[volume]
      (fun x => fderiv ℝ u x (relativeDirection i j)) := by
    filter_upwards [fromSmooth_derivative_ae hu hc p.1,fromSmooth_derivative_ae hu hc p.2]
      with x h1 h2
    rw [h1,h2]
    simp [relativeDirection,hji,i,map_sub,map_smul]
  have hT := cartesianTrace_congr_ae i j (fromSmooth_state_ae hu hc) hD
  filter_upwards [traceLinear_eq_cartesian_ae p (fromSmooth hu hc), hT] with w ha hb
  rw [ha]
  change cartesianTrace i j (stateLinear (n+2) (fromSmooth hu hc))
    (fun x => (1/2:ℝ) • (derivativeLinear p.1 (fromSmooth hu hc) x -
      derivativeLinear p.2 (fromSmooth hu hc) x)) w = _
  rw [hb,cartesianTrace_eq_eval_core _ _ hu hc]

theorem fromSmooth_trace_zero {n : ℕ} {u : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hzero : ∀ (p : Pair n), p.1 ≠ p.2 → ∀ x, x p.1 = x p.2 → u x = 0)
    (p : Pair n) (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    traceLinear p (fromSmooth hu hc) = 0 := by
  let i := p.1
  let j := secondIndex p
  have hji : i.succAbove j = p.2 := secondIndex_spec hp
  apply Lp.ext
  filter_upwards [fromSmooth_trace_eval_ae hu hc p hp,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian n × ℝ))] with w ha hz
  rw [ha,hz]
  apply hzero p (ne_of_lt (Finset.mem_filter.mp hp).2)
  change (toRelative i j).symm (w,0) i = (toRelative i j).symm (w,0) p.2
  rw [← hji,fromRelative_first,fromRelative_second]
  simp

end MaYang.SmoothTrappedTrial
