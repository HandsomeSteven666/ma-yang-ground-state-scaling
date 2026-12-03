import MaYang.HermiteBand
import MaYang.TraceNoncompact
import MaYang.OscillatorModeGraph

/-! The original trace of an oscillator mode is its actual wall evaluation. -/
open Filter MeasureTheory
open scoped Topology
namespace MaYang.OscillatorModeContact
open ManyBodyCoordinates HermiteProduct HermiteBand HermiteL2 CartesianWeak
open CartesianContactSum CartesianTraceLinear TraceNoncompact OscillatorModeGraph
open OscillatorModeForm HermiteTensorComplete SpectatorProjection

variable {n : ℕ}

theorem productMode_relative (a : Fin (n+2) → ℕ) (i : Fin (n+2)) (j : Fin (n+1))
    (w : Cartesian n × ℝ) (r : ℝ) :
    productMode a ((toRelative i j).symm (w,r)) =
      normalized (a i) (w.2+r/2) * (normalized (a (i.succAbove j)) (w.2-r/2) *
        ∏ k : Fin n, normalized (a (i.succAbove (j.succAbove k))) (w.1 k)) := by
  unfold productMode
  rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ j]
  simp

private theorem productMode_relative_atTop (a : Fin (n+2) → ℕ)
    (i : Fin (n+2)) (j : Fin (n+1)) (w : Cartesian n × ℝ) :
    Tendsto (fun r : ℝ => productMode a ((toRelative i j).symm (w,r))) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r/2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : 0<(2:ℝ))).2 tendsto_id
  have h₁ := tendsto_atTop_add_const_left _ w.2 h
  have h₂ := tendsto_atBot_add_const_left _ w.2 (tendsto_neg_atTop_atBot.comp h)
  have hA := (normalized_tendsto (a i)).comp h₁
  have hB := (normalized_tendsto_atBot (a (i.succAbove j))).comp h₂
  simpa [Function.comp_def,productMode_relative,sub_eq_add_neg] using
    hA.mul (hB.mul (tendsto_const_nhds
      (x := ∏ k : Fin n, normalized (a (i.succAbove (j.succAbove k))) (w.1 k))))

private theorem productMode_relative_atBot (a : Fin (n+2) → ℕ)
    (i : Fin (n+2)) (j : Fin (n+1)) (w : Cartesian n × ℝ) :
    Tendsto (fun r : ℝ => productMode a ((toRelative i j).symm (w,r))) atBot (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r/2) atBot atBot :=
    (tendsto_div_const_atBot_of_pos (by norm_num : 0<(2:ℝ))).2 tendsto_id
  have h₁ := tendsto_atBot_add_const_left _ w.2 h
  have h₂ := tendsto_atTop_add_const_left _ w.2 (tendsto_neg_atBot_atTop.comp h)
  have hA := (normalized_tendsto_atBot (a i)).comp h₁
  have hB := (normalized_tendsto (a (i.succAbove j))).comp h₂
  simpa [Function.comp_def,productMode_relative,sub_eq_add_neg] using
    hA.mul (hB.mul (tendsto_const_nhds
      (x := ∏ k : Fin n, normalized (a (i.succAbove (j.succAbove k))) (w.1 k))))

private theorem complex_productMode_fderiv (a : Fin (n+2) → ℕ)
    (x v : Cartesian (n+2)) :
    fderiv ℝ (fun y => (productMode a y : ℂ)) x v =
      ((fderiv ℝ (productMode a) x v : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x ((productMode_differentiable a x).hasFDerivAt)
  exact congrArg (fun D : Cartesian (n+2) →L[ℝ] ℂ => D v) h.fderiv

set_option maxHeartbeats 850000 in
theorem graphMode_trace_ae (a : Fin (n+2) → ℕ) (p : Pair n)
    (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    (⇑(traceLinear p (graphMode a)) : Cartesian n × ℝ → ℂ) =ᵐ[volume]
      fun w => (productMode a ((toRelative p.1 (secondIndex p)).symm (w,0)) : ℂ) := by
  let i := p.1
  let j := secondIndex p
  let u : Cartesian (n+2) → ℂ := fun x => (productMode a x : ℂ)
  let g : Cartesian (n+2) → ℂ := fun x => fderiv ℝ u x (relativeDirection i j)
  let q := graphMode a
  have he (x : Cartesian (n+2)) : g x =
      (1/2:ℝ) • ((partialMode a i x : ℂ) - (partialMode a (i.succAbove j) x : ℂ)) := by
    change fderiv ℝ u x (relativeDirection i j) = _
    rw [relativeDirection,map_smul,map_sub]
    dsimp [u]
    simp only [complex_productMode_fderiv, productMode_fderiv_apply]
  have hg : MemLp g 2 volume := by
    rw [funext he]
    exact ((Complex.ofRealCLM.comp_memLp' (partialMode_memLp a i)).sub
      (Complex.ofRealCLM.comp_memLp' (partialMode_memLp a (i.succAbove j)))).const_smul _
  have hU : MemLp u 2 volume := Complex.ofRealCLM.comp_memLp' (productMode_memLp a)
  have hdiff : Differentiable ℝ u :=
    Complex.ofRealCLM.differentiable.comp (productMode_differentiable a)
  have hminus (w : Cartesian n × ℝ) : Tendsto
      (fun r : ℝ => u ((toRelative i j).symm (w,r))) atBot (𝓝 0) := by
    simpa [u, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (productMode_relative_atBot a i j w)
  have hplus (w : Cartesian n × ℝ) : Tendsto
      (fun r : ℝ => u ((toRelative i j).symm (w,r))) atTop (𝓝 0) := by
    simpa [u, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (productMode_relative_atTop a i j w)
  have hG : (fun x => (1/2:ℝ) • (q.val.2.1 i x - q.val.2.1 (i.succAbove j) x)) =ᵐ[volume] g := by
    filter_upwards [(Complex.ofRealCLM.comp_memLp' (partialMode_memLp a i)).coeFn_toLp,
      (Complex.ofRealCLM.comp_memLp' (partialMode_memLp a (i.succAbove j))).coeFn_toLp]
      with x h1 h2
    change (1/2:ℝ) • (ofRealLtwo (partialMode_memLp a i) x -
      ofRealLtwo (partialMode_memLp a (i.succAbove j)) x) = g x
    change ofRealLtwo (partialMode_memLp a i) x = (partialMode a i x : ℂ) at h1
    change ofRealLtwo (partialMode_memLp a (i.succAbove j)) x =
      (partialMode a (i.succAbove j) x : ℂ) at h2
    rw [he,h1,h2]
  have hpair : i.succAbove j = p.2 := secondIndex_spec hp
  have hf : (⇑(traceLinear p q) : Cartesian n × ℝ → ℂ) =ᵐ[volume]
      cartesianTrace i j q.val.1
        (fun x => (1/2:ℝ) • (q.val.2.1 i x - q.val.2.1 (i.succAbove j) x)) := by
    rw [hpair]
    exact traceLinear_eq_cartesian_ae p q
  exact hf.trans ((cartesianTrace_congr_ae i j (complexMode_ae a) hG).trans
      (cartesianTrace_eq_eval_decay i j hdiff hU hg hminus hplus))


abbrev spectatorLevels (a : Fin (n+2) → ℕ) (i : Fin (n+2)) (j : Fin (n+1)) : Fin n → ℕ :=
  fun k => a (i.succAbove (j.succAbove k))

noncomputable def wallMode (a : Fin (n+2) → ℕ) (i : Fin (n+2)) (j : Fin (n+1))
    (w : Cartesian n × ℝ) : ℝ :=
  productMode a ((toRelative i j).symm (w,0))

/-- Spectator orthogonality on the contact wall: only differences in the
two colliding coordinates survive. The physical trace keeps the center
coordinate's original Lebesgue measure. -/
theorem wallMode_pair_integral (a b : Fin (n+2) → ℕ)
    (i : Fin (n+2)) (j : Fin (n+1)) :
    (∫ w, wallMode a i j w * wallMode b i j w) =
      (if spectatorLevels a i j = spectatorLevels b i j then 1 else 0) *
        (∫ x, (normalized (a i) x * normalized (a (i.succAbove j)) x) *
          (normalized (b i) x * normalized (b (i.succAbove j)) x)) := by
  classical
  let f := fun y : Cartesian n => productMode (spectatorLevels a i j) y *
    productMode (spectatorLevels b i j) y
  let g := fun x : ℝ => (normalized (a i) x * normalized (a (i.succAbove j)) x) *
    (normalized (b i) x * normalized (b (i.succAbove j)) x)
  have he (w : Cartesian n × ℝ) : wallMode a i j w * wallMode b i j w = f w.1 * g w.2 := by
    unfold wallMode
    rw [productMode_relative,productMode_relative]
    simp only [zero_div,add_zero,sub_zero,f,g,productMode,spectatorLevels]
    ring
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul]
  rw [show (∫ y, f y) = if spectatorLevels a i j = spectatorLevels b i j then 1 else 0
    from productMode_integral _ _]

end MaYang.OscillatorModeContact
