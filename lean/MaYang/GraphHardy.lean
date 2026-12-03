import MaYang.MinorityHardy
import MaYang.BoundedLtwoWeight
import MaYang.RankShiftGraph

/-! A regularized same-spin Hardy estimate on the original trapped graph. -/
open Set Filter MeasureTheory
open scoped BigOperators
namespace MaYang.GraphHardy
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear
open RankShiftDrift RankShiftPointwise HardCoreDrift MinorityHardy
open RankShiftGraph CartesianTraceLinear SmoothTrappedTrial TrappedTrace
open BoundedLtwoWeight MollifierLtwo RankShiftWallSum

variable {n : ℕ}

theorem bound_sqrt {N : ℕ} (e : ℝ) (he : 0<e) (x : Cartesian N) :
    |Real.sqrt (orderedInverseSq (shifted e x))| ≤ (N:ℝ)*e⁻¹ := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0≤(N:ℝ)*e⁻¹)).1
  rw [Real.sq_sqrt (orderedInverseSq_nonneg _),mul_pow]
  unfold orderedInverseSq
  calc
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (e⁻¹)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (shifted_abs_invGap_le e he x i j) _
    _ = _ := by simp [nsmul_eq_mul]; ring

noncomputable def weight (e : ℝ) (he : 0<e) :
    Ltwo (n+2) →L[ℝ] Ltwo (n+2) :=
  weightCLM (Real.continuous_sqrt.measurable.comp (weight_measurable e))
    (show 0≤((n+2:ℕ):ℝ)*e⁻¹ by positivity) (bound_sqrt e he)

theorem weight_norm_sq (e : ℝ) (he : 0<e) (u : Ltwo (n+2)) :
    ‖weight e he u‖^2 = ∫ x, orderedInverseSq (shifted e x)*‖u x‖^2 := by
  unfold weight
  rw [weightCLM_norm_sq]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply,Real.sq_sqrt (orderedInverseSq_nonneg _)]

theorem regularized (e : ℝ) (he : 0<e) (u : trappedSubmodule (n+2)) :
    (1/4)*‖weight e he (stateLinear (n+2) u)‖^2 ≤ kineticSq u+(2/e)*contactSq u := by
  have hW : Continuous (fun p : trappedSubmodule (n+2) =>
     (1/4:ℝ)*‖weight e he (stateLinear (n+2) p)‖^2) :=
    continuous_const.mul (((weight e he).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).norm.pow 2)
  have hK : Continuous (kineticSq (n:=n)) :=
    continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp (continuous_fst.comp
        (continuous_snd.comp continuous_subtype_val))).norm.pow 2
  have hC : Continuous (contactSq (n:=n)) := by
    unfold contactSq
    apply continuous_finset_sum
    intro p hp
    exact (traceCLM p (ne_of_gt (Finset.mem_filter.mp hp).2)).continuous.norm.pow 2
  refine closure_minimal ?_ (isClosed_le hW (hK.add (continuous_const.mul hC)))
    (TrappedDensity.smoothCore_dense u)
  rintro p ⟨f,hf,hc,rfl⟩
  change (1/4)*‖weight e he (stateLinear (n+2) (fromSmooth hf hc))‖^2 ≤
    kineticSq (fromSmooth hf hc)+(2/e)*contactSq (fromSmooth hf hc)
  have hWeight : ‖weight e he (stateLinear (n+2) (fromSmooth hf hc))‖^2 =
      ∫ x, orderedInverseSq (shifted e x)*‖f x‖^2 := by
    rw [weight_norm_sq]
    apply integral_congr_ae
    filter_upwards [fromSmooth_state_ae hf hc] with x hx
    change stateLinear (n+2) (fromSmooth hf hc) x = f x at hx
    rw [hx]
  have hkin : kineticSq (fromSmooth hf hc) =
      ∑ i, ∫ x, ‖RankShiftSmoothIntegrable.partialAt f i x‖^2 := by
    unfold kineticSq
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_sq_integral]
    exact integral_congr_ae ((fromSmooth_derivative_ae hf hc i).mono
      (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))
  have hR := smooth_regularized_wall hf hc e he
  rw [smooth_wall_sum_eq_contacts hf hc] at hR
  rw [hWeight,hkin]
  unfold contactSq
  simp only [traceLinear_norm_sq]
  change _ ≤ _+(2/e)*CartesianContactSum.contacts (fromSmooth hf hc).val.1
    (fun k => ⇑((fromSmooth hf hc).val.2.1 k))
  simpa only [← mul_assoc,show (1/e)*2=2/e by ring] using hR

theorem weight_integrable (e : ℝ) (he : 0<e) (u : Ltwo (n+2)) :
    Integrable (fun x => orderedInverseSq (shifted e x)*‖u x‖^2) := by
  apply ((Lp.memLp (weight e he u)).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).congr
  unfold weight
  filter_upwards [weightCLM_ae _ _ _ u] with x hx
  rw [hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [Function.comp_apply,Real.sq_sqrt (orderedInverseSq_nonneg _)]

/-- The singular Hardy inequality on the original graph whenever its
coincidence traces vanish. No pointwise boundary representative is assumed. -/
theorem hardy_of_zero_contacts (u : trappedSubmodule (n+2)) (hz : contactSq u = 0) :
    Integrable (fun x => orderedInverseSq x*‖stateLinear (n+2) u x‖^2) ∧
      (1/4)*(∫ x, orderedInverseSq x*‖stateLinear (n+2) u x‖^2) ≤ kineticSq u := by
  apply regularized_to_hardy (Lp.memLp _).aestronglyMeasurable
  · unfold kineticSq
    positivity
  intro e he
  refine ⟨weight_integrable e he _,?_⟩
  have h := regularized e he u
  simpa only [weight_norm_sq,hz,mul_zero,add_zero] using h

end MaYang.GraphHardy
