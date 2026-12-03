import MaYang.RankShiftSmoothIntegrable
import MaYang.TrappedDensity
import MaYang.TrappedTrace
import MaYang.PolarizedRepulsiveScaling

/-! Uniform repulsive estimate on the original weak trapped graph. -/
open Set Filter MeasureTheory
open scoped Topology
namespace MaYang.RankShiftGraph
open ManyBodyCoordinates TrappedGraphLinear MollifierLtwo SmoothTrappedTrial
open CartesianTraceLinear CartesianContactSum TrappedTrace

variable {n : ℕ}

noncomputable def rankBound (n : ℕ) (e α : ℝ) : ℝ :=
  let N := ((n+2 : ℕ) : ℝ)
  α*N^2 - α^2*(e^2*N*(N^2-1)/12)/(1-α^2)

noncomputable def massSq (u : trappedSubmodule (n+2)) : ℝ :=
  ‖stateLinear (n+2) u‖^2
noncomputable def kineticSq (u : trappedSubmodule (n+2)) : ℝ :=
  ∑ i, ‖derivativeLinear i u‖^2
noncomputable def trapSq (u : trappedSubmodule (n+2)) : ℝ :=
  ∑ i, ‖multiplierLinear i u‖^2
noncomputable def contactSq (u : trappedSubmodule (n+2)) : ℝ :=
  ∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), ‖traceLinear p u‖^2

private theorem massSq_continuous : Continuous (massSq (n:=n)) :=
  (continuous_fst.comp continuous_subtype_val).norm.pow 2

private theorem kineticSq_continuous : Continuous (kineticSq (n:=n)) :=
  continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val))).norm.pow 2

private theorem trapSq_continuous : Continuous (trapSq (n:=n)) :=
  continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtype_val))).norm.pow 2

private theorem contactSq_continuous : Continuous (contactSq (n:=n)) := by
  unfold contactSq
  apply continuous_finset_sum
  intro p hp
  exact (traceCLM p (ne_of_gt (Finset.mem_filter.mp hp).2)).continuous.norm.pow 2

private theorem smooth_trap_eq {u : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    trapSq (fromSmooth hu hc) = ∫ x, (∑ i, (x i)^2)*‖u x‖^2 := by
  let p := fromSmooth hu hc
  have hInt (i : Fin (n+2)) :
      Integrable (fun x => ‖multiplierLinear i p x‖^2) volume :=
    (Lp.memLp (multiplierLinear i p)).integrable_norm_pow (by norm_num)
  unfold trapSq
  simp_rw [norm_sq_integral]
  rw [← integral_finset_sum _ (fun i _ => hInt i)]
  apply integral_congr_ae
  filter_upwards [fromSmooth_state_ae hu hc,
    ae_all_iff.mpr (fun i : Fin (n+2) => (p.property.2 i))] with x hx hm
  change stateLinear (n+2) p x = u x at hx
  change ∀ i : Fin (n+2), multiplierLinear i p x = x i • stateLinear (n+2) p x at hm
  change (∑ i, ‖multiplierLinear i p x‖^2) = _
  simp [hm, hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.sum_mul]

theorem graph_form_lower (e α : ℝ) (he : 0<e) (hα : 0≤α) (ha : α<1)
    (u : trappedSubmodule (n+2)) :
    rankBound n e α * massSq u ≤ kineticSq u + trapSq u + (4/e)*contactSq u := by
  have hclosed : IsClosed {p : trappedSubmodule (n+2) |
      rankBound n e α * massSq p ≤ kineticSq p + trapSq p + (4/e)*contactSq p} :=
    isClosed_le (continuous_const.mul massSq_continuous)
      ((kineticSq_continuous.add trapSq_continuous).add
        (continuous_const.mul contactSq_continuous))
  refine closure_minimal ?_ hclosed (TrappedDensity.smoothCore_dense u)
  rintro p ⟨f,hf,hc,rfl⟩
  change rankBound n e α * massSq (fromSmooth hf hc) ≤
    kineticSq (fromSmooth hf hc) + trapSq (fromSmooth hf hc) + (4/e)*contactSq (fromSmooth hf hc)
  have hmass : massSq (fromSmooth hf hc) = ∫ x, ‖f x‖^2 := by
    unfold massSq
    rw [norm_sq_integral]
    exact integral_congr_ae ((fromSmooth_state_ae hf hc).mono (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))
  have hkin : kineticSq (fromSmooth hf hc) =
      ∑ i, ∫ x, ‖RankShiftSmoothIntegrable.partialAt f i x‖^2 := by
    unfold kineticSq
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_sq_integral]
    exact integral_congr_ae ((fromSmooth_derivative_ae hf hc i).mono (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))
  rw [hmass,hkin,smooth_trap_eq hf hc]
  unfold contactSq
  simp only [traceLinear_norm_sq]
  exact RankShiftSmoothIntegrable.smooth_form_lower e α he hα ha hf hc


open PhysicalSpin PhysicalLadderEnergy RepulsivePenalty GatedRayleigh
open PolarizedRepulsiveScaling PhysicalSpinDecomposition

/-- Applies the scalar graph estimate to each component of the actual spin packet. -/
theorem rayleigh_lower (c α : ℝ) (hc : 0<c) (hα : 0≤α) (ha : α<1)
    (u : Configuration (n+2) → D n) (hm : 0<totalMass u) :
    rankBound n (2/c) α / 2 ≤ rayleigh c u := by
  have he : 0 < 2/c := by positivity
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Configuration (n+2))))
      (fun σ _ => graph_form_lower (2/c) α he hα ha (u σ))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hh
  have hmass : (∑ σ, massSq (u σ)) = totalMass u := rfl
  have hkin : (∑ σ, kineticSq (u σ)) = kineticIntegral u := (HardCoreGraph.kinetic_eq_norm u).symm
  have htrap : (∑ σ, trapSq (u σ)) = trapIntegral u := (HardCoreGraph.trap_eq_norm u).symm
  have hcoef : 4/(2/c) = 2*c := by field_simp; ring
  rw [hmass,hkin,htrap,hcoef] at hh
  rw [rayleigh_eq_oscillator_penalty c u hm]
  unfold oscillator penalty
  rw [← mul_div_assoc, ← add_div,le_div_iff₀ hm]
  change _ ≤ (1/2:ℝ) * kineticIntegral u + (1/2:ℝ) * trapIntegral u +
    c * (∑ σ, contactSq (u σ))
  linarith only [hh]

theorem originalEnergy_bounds (n M : ℕ) (hM : 2*M ≤ n+2)
    (c α : ℝ) (hc : 0<c) (hα : 0≤α) (ha : α<1) :
    rankBound n (2/c) α / 2 ≤ originalEnergy n M c ∧
      originalEnergy n M c ≤ (n+2:ℝ)^2/2 := by
  have hm : (0:ℝ) ≤ (n+2:ℝ)/2-M := by
    have H : (2:ℝ)*M ≤ (n:ℝ)+2 := by exact_mod_cast hM
    linarith
  unfold originalEnergy
  rw [full_top_infimum _ _ M hm rfl (quotients_nonempty n M hM c)]
  refine ⟨le_csInf (quotients_nonempty n M hM c) ?_,(repulsive_infimum_bounds n M hM hc.le).2⟩
  rintro _ ⟨u,_,hmass,rfl⟩
  exact rayleigh_lower c α hc hα ha u hmass


private theorem scaled_rank_bound (n : ℕ) (t : ℝ) (ht : 0<t) :
    (1/2 - 5/(12*t))*(n+2:ℝ)^2 ≤
      rankBound n (2/(t*Real.sqrt (n+2:ℝ))) (2*t/(2*t+1)) / 2 := by
  let N : ℝ := (n:ℝ)+2
  have hN : 0<N := by dsimp [N]; positivity
  have hS := Real.sq_sqrt hN.le
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  let α : ℝ := 2*t/(2*t+1)
  have h2 : 0 < 2*t+1 := by positivity
  have h4 : 0 < 4*t+1 := by positivity
  have ha : α<1 := by dsimp [α]; rw [div_lt_iff₀ h2]; linarith
  have ha0 : 0≤α := by dsimp [α]; positivity
  have hden : 0 < 1-α^2 := by nlinarith [sq_nonneg (1-α)]
  have hα : α^2/(1-α^2) = 4*t^2/(4*t+1) := by
    apply (div_eq_div_iff (ne_of_gt hden) (ne_of_gt h4)).2
    dsimp [α]
    field_simp
    ring
  have he : (2/(t*Real.sqrt N))^2*N = 4/t^2 := by
    have hs0 := hs.ne'
    field_simp
    rw [mul_pow, hS]
    ring
  have hshape :
      rankBound n (2/(t*Real.sqrt N)) α / 2 =
        α * N^2/2 - (2/(3*(4*t+1))) * (N^2-1) := by
    have hmul (a b d : ℝ) : a*(b/12)/d = (a/d)*b/12 := by ring
    unfold rankBound
    push_cast
    change (α*N^2 - α^2*((2/(t*Real.sqrt N))^2*N*(N^2-1)/12)/(1-α^2))/2 = _
    rw [hmul, hα, he]
    field_simp
    ring
  change (1/2 - 5/(12*t))*N^2 ≤ rankBound n (2/(t*Real.sqrt N)) α / 2
  rw [hshape]
  have hαloss : 1/2 - 1/(4*t) ≤ α/2 := by
    dsimp [α]
    have H : 1/(2*(2*t+1)) ≤ 1/(4*t) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have H' : (2*t/(2*t+1))/2 = 1/2 - 1/(2*(2*t+1)) := by
      field_simp
      ring
    linarith
  have hcontact : 2/(3*(4*t+1)) ≤ 1/(6*t) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith
  have hterm := mul_le_mul_of_nonneg_right hαloss (sq_nonneg N)
  have hterm' := mul_le_mul_of_nonneg_right hcontact (sq_nonneg N)
  have hc : 0 ≤ 2/(3*(4*t+1)) := by positivity
  have hcoeff : 1/(4*t) + 1/(6*t) = 5/(12*t) := by
    field_simp
    ring
  have H : (1/2 - 5/(12*t))*N^2 =
      (1/2 - 1/(4*t))*N^2 - 1/(6*t)*N^2 := by rw [← hcoeff]; ring
  rw [H]
  linarith only [hterm,hterm',hc]

/-- Uniform for every admissible total spin, including spin varying with N. -/
theorem normalized_bounds (n M : ℕ) (hM : 2*M ≤ n+2) (t : ℝ) (ht : 0<t) :
    1/2 - 5/(12*t) ≤ originalEnergy n M (t*Real.sqrt (n+2:ℝ))/(n+2:ℝ)^2 ∧
      originalEnergy n M (t*Real.sqrt (n+2:ℝ))/(n+2:ℝ)^2 ≤ 1/2 := by
  let α : ℝ := 2*t/(2*t+1)
  have hα0 : 0≤α := by dsimp [α]; positivity
  have hα1 : α<1 := by dsimp [α]; rw [div_lt_iff₀ (by positivity)]; linarith
  have h := originalEnergy_bounds n M hM (t*Real.sqrt (n+2:ℝ)) α (by positivity)
    hα0 hα1
  have hn : 0 < (n+2:ℝ)^2 := by positivity
  exact ⟨(le_div_iff₀ hn).2 ((scaled_rank_bound n t ht).trans h.1),
    (div_le_iff₀ hn).2 (by linarith [h.2])⟩

/-- The joint strong-repulsive endpoint for the original normalized Casimir energy. -/
theorem tendsto_strong_repulsive (n M : ℕ → ℕ) (hM : ∀ k, 2*M k ≤ n k+2)
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    Tendsto (fun k => originalEnergy (n k) (M k) (t k*Real.sqrt (n k+2:ℝ))/(n k+2:ℝ)^2)
      atTop (𝓝 (1/2)) := by
  have hpos := ht.eventually (eventually_gt_atTop (0:ℝ))
  have hinv := tendsto_inv_atTop_zero.comp ht
  have hb : Tendsto (fun k => 1/2 - 5/(12*t k)) atTop (𝓝 (1/2)) := by
    have hh := (tendsto_const_nhds (x := (1/2:ℝ))).sub (hinv.const_mul (5/12))
    convert hh using 1
    · ext k
      simp only [Function.comp_apply, Pi.sub_apply]
      ring
    · norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
  · exact hpos.mono fun k hk => (normalized_bounds (n k) (M k) (hM k) (t k) hk).1
  · exact hpos.mono fun k hk => (normalized_bounds (n k) (M k) (hM k) (t k) hk).2

end MaYang.RankShiftGraph
