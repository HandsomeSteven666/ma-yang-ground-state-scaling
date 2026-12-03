import MaYang.TrappedDensity

/-! Segment bound for the true compact smooth core. -/
open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
namespace MaYang.SmoothShift
open ManyBodyCoordinates SmoothTrappedTrial
variable {N : ℕ}

theorem derivative_sq_le (D : Cartesian N →L[ℝ] ℂ) (h : Cartesian N) :
    ‖D h‖^2 ≤ ((N : ℝ) * ‖h‖^2) * ∑ i, ‖D (Pi.single i 1)‖^2 := by
  let f (i : Fin N) := ‖D (Pi.single i 1)‖
  have hsum : (∑ i, h i • (Pi.single i (1:ℝ) : Cartesian N)) = h := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  have h0 : ‖D h‖ ≤ ∑ i, ‖h i‖ * f i := calc
    ‖D h‖ = ‖∑ i, h i • D (Pi.single i 1)‖ := by
      conv_lhs => rw [← hsum]
      simp only [map_sum,map_smul]
    _ ≤ _ := by simpa only [norm_smul,f] using
      (norm_sum_le Finset.univ (fun i => h i • D (Pi.single i 1)))
  have hcard : (∑ i, ‖h i‖^2) ≤ (N:ℝ)*‖h‖^2 := by
    have hH := (pi_norm_le_iff_of_nonneg (norm_nonneg h)).mp (le_rfl : ‖h‖ ≤ ‖h‖)
    calc
      (∑ i, ‖h i‖^2) ≤ ∑ _ : Fin N, ‖h‖^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hH i) 2
      _ = _ := by simp
  exact ((pow_le_pow_left₀ (norm_nonneg _) h0 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖h i‖) f)).trans
    (mul_le_mul_of_nonneg_right hcard (by positivity))

private noncomputable def time : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc 0 1)

private instance : IsProbabilityMeasure time := by
  rw [isProbabilityMeasure_iff, time, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

private theorem onTime_integrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) : Integrable f time :=
  (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem segment_sq_le {u : Cartesian N → ℂ} (hu : ContDiff ℝ 1 u) (x h : Cartesian N) :
    ‖u (x+h)-u x‖^2 ≤ ((N : ℝ)*‖h‖^2) *
      ∫ t, (∑ i, ‖fderiv ℝ u (x+t • h) (Pi.single i 1)‖^2) ∂time := by
  let v := fun t : ℝ => x + t • h
  let w := fun t : ℝ => fderiv ℝ u (v t) h
  let H := fun t : ℝ => ∑ i, ‖fderiv ℝ u (v t) (Pi.single i 1)‖^2
  have hv : Continuous v := continuous_const.add (continuous_id.smul continuous_const)
  have hw : Continuous w :=
    ((ContinuousLinearMap.apply ℝ ℂ h).continuous.comp
      (hu.continuous_fderiv (by norm_num))).comp hv
  have hH : Continuous H := continuous_finset_sum _ fun i _ =>
    ((((ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1)).continuous.comp
      (hu.continuous_fderiv (by norm_num))).comp hv).norm).pow 2
  have hd (t : ℝ) : HasDerivAt (fun t => u (v t)) (w t) t := by
    have hi : HasDerivAt v h t := by
      simpa only [v,one_smul] using ((hasDerivAt_id t).smul_const h).const_add x
    exact ((hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hi
  have ht : ∫ t, w t ∂time = u (x+h)-u x := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=1) (fun t _ => hd t) (hw.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one] at hh
    simpa only [time,v,one_smul,zero_smul,add_zero] using hh
  rw [← ht]
  have hJ : ‖∫ t, w t ∂time‖^2 ≤ ∫ t, ‖w t‖^2 ∂time := by
    have h₁ := norm_integral_le_integral_norm (μ := time) w
    exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
      ((convexOn_pow (𝕜:=ℝ) 2).map_integral_le (continuous_pow 2).continuousOn
        isClosed_Ici (Eventually.of_forall fun t => norm_nonneg (w t))
        (onTime_integrable hw.norm) (onTime_integrable (hw.norm.pow 2)))
  refine hJ.trans ?_
  rw [← integral_const_mul]
  exact integral_mono (onTime_integrable (hw.norm.pow 2))
    ((onTime_integrable hH).const_mul _) (fun t => derivative_sq_le (fderiv ℝ u (v t)) h)


theorem compact_energy_shift {u : Cartesian N → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (h : Cartesian N) :
    (∫ x, ‖u (x+h)-u x‖^2) ≤ ((N : ℝ)*‖h‖^2) *
      ∑ i, ∫ x, ‖fderiv ℝ u x (Pi.single i 1)‖^2 := by
  let F := fun x : Cartesian N => ∑ i, ‖fderiv ℝ u x (Pi.single i 1)‖^2
  let G := fun v : ℝ × Cartesian N => F (v.2+v.1 • h)
  have hcF : Continuous F := continuous_finset_sum _ fun i _ =>
    (((ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1)).continuous.comp
      (hu.continuous_fderiv (by norm_num))).norm).pow 2
  have hi (i : Fin N) : Integrable (fun x => ‖fderiv ℝ u x (Pi.single i 1)‖^2) volume :=
    (((ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1)).continuous.comp
      (hu.continuous_fderiv (by norm_num))).norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ (Pi.single i 1)).norm.comp_left (g := fun x : ℝ => x^2) (by simp))
  have hFi : Integrable F volume := integrable_finset_sum _ (fun i _ => hi i)
  have hGc : Continuous G := hcF.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hn (x : Cartesian N) : 0 ≤ F x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGi : Integrable G (time.prod (volume : Measure (Cartesian N))) := by
    apply (integrable_prod_iff hGc.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall fun t =>
      ((measurePreserving_add_right volume (t • h)).integrable_comp
        hFi.aestronglyMeasurable).2 hFi,?_⟩
    have he : (fun t : ℝ => ∫ y, ‖G (t,y)‖) = fun _ => ∫ y, F y := by
      funext t
      simp only [G,Real.norm_of_nonneg (hn _)]
      exact integral_add_right_eq_self F (t • h)
    rw [he]
    exact integrable_const _
  have hshift : HasCompactSupport (fun x => u (x+h)) :=
    hc.comp_homeomorph (Homeomorph.addRight h)
  have hleft : Integrable (fun x => ‖u (x+h)-u x‖^2) volume :=
    ((hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous).norm.pow 2
      |>.integrable_of_hasCompactSupport
        ((show HasCompactSupport (fun x => u (x+h)-u x) from
          by simpa only [sub_eq_add_neg] using hshift.add (hc.comp_left (g := fun z : ℂ => -z) (by simp))).norm.comp_left (g := fun x : ℝ => x^2) (by simp))
  have hI := integral_mono hleft (hGi.integral_prod_right.const_mul ((N:ℝ)*‖h‖^2))
    (fun x => segment_sq_le hu x h)
  have he : (∫ x : Cartesian N, (∫ t : ℝ, G (t,x) ∂time)) = ∫ x, F x := calc
    _ = (∫ t : ℝ, (∫ x : Cartesian N, G (t,x)) ∂time) := integral_integral_swap hGi.swap
    _ = ∫ t, (∫ x, F x) ∂time := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => integral_add_right_eq_self F (t • h)
    _ = _ := by simp
  rw [integral_const_mul] at hI
  change _ ≤ _ * (∫ x : Cartesian N, (∫ t : ℝ, G (t,x) ∂time)) at hI
  rw [he,show (∫ x, F x) = ∑ i, ∫ x, ‖fderiv ℝ u x (Pi.single i 1)‖^2 from
    integral_finset_sum _ (fun i _ => hi i)] at hI
  exact hI


open CartesianWeakGraph TrappedGraphLinear MollifierLtwo TrappedDensity

noncomputable def shiftLp (h : Cartesian N) : Ltwo N →ₗᵢ[ℝ] Ltwo N :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x+h) (measurePreserving_add_right volume h)

theorem shiftLp_ae (h : Cartesian N) (u : Ltwo N) :
    (⇑(shiftLp h u) : Cartesian N → ℂ) =ᵐ[volume] fun x => u (x+h) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume h)

theorem shift_graph_estimate (h : Cartesian N) (p : trappedSubmodule N) :
    ‖shiftLp h p.val.1 - p.val.1‖^2 ≤
      ((N : ℝ)*‖h‖^2) * ∑ i, ‖p.val.2.1 i‖^2 := by
  let A : Set (trappedSubmodule N) := {p | ‖shiftLp h p.val.1 - p.val.1‖^2 ≤
    ((N : ℝ)*‖h‖^2) * ∑ i, ‖p.val.2.1 i‖^2}
  have hu : Continuous (fun p : trappedSubmodule N => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hA : IsClosed A :=
    isClosed_le ((((shiftLp h).continuous.comp hu).sub hu).norm.pow 2)
      (continuous_const.mul (continuous_finset_sum _ fun i _ =>
        (((continuous_apply i).comp (continuous_fst.comp
          (continuous_snd.comp continuous_subtype_val))).norm).pow 2))
  apply closure_minimal (s := smoothCore N) (t := A) ?_ hA (smoothCore_dense p)
  rintro q ⟨u,hs,hc,rfl⟩
  let q := fromSmooth hs hc
  have hq : (⇑q.val.1 : Cartesian N → ℂ) =ᵐ[volume] u := fromSmooth_state_ae hs hc
  have he : (⇑(shiftLp h q.val.1 - q.val.1) : Cartesian N → ℂ)
      =ᵐ[volume] fun x => u (x+h)-u x := by
    filter_upwards [Lp.coeFn_sub (shiftLp h q.val.1) q.val.1, shiftLp_ae h q.val.1, hq,
      (measurePreserving_add_right (volume : Measure (Cartesian N)) h).quasiMeasurePreserving.ae_eq_comp hq]
      with x h1 h2 h3 h4
    rw [h1]
    change shiftLp h q.val.1 x - q.val.1 x = _
    change q.val.1 (x+h) = u (x+h) at h4
    rw [h2,h3,h4]
  have hn : ‖shiftLp h q.val.1-q.val.1‖^2 = ∫ x, ‖u (x+h)-u x‖^2 := by
    rw [norm_sq_integral]
    exact integral_congr_ae (he.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  have hd (i : Fin N) : ‖q.val.2.1 i‖^2 = ∫ x, ‖fderiv ℝ u x (Pi.single i 1)‖^2 := by
    rw [norm_sq_integral]
    exact integral_congr_ae ((fromSmooth_derivative_ae hs hc i).mono fun _ h =>
      congrArg (fun z : ℂ => ‖z‖^2) h)
  change ‖shiftLp h q.val.1-q.val.1‖^2 ≤ ((N:ℝ)*‖h‖^2)*∑ i, ‖q.val.2.1 i‖^2
  simp_rw [hn, hd]
  exact compact_energy_shift hs hc h

end MaYang.SmoothShift
