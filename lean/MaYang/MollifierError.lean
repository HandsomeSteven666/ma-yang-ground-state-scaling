import MaYang.SmoothShift

/-! Quantified convolution error from the genuine Cartesian derivative graph. -/
open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
namespace MaYang.MollifierError
open ManyBodyCoordinates PhysicalMollifier MollifierLtwo SmoothShift
variable {N : ℕ}

theorem compact_energy_error {R : ℝ} (hR : 0 < R) {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∫ x, ‖smooth R u x-u x‖^2) ≤ ((N : ℝ)*(2*R)^2) *
      ∑ i, ∫ x, ‖fderiv ℝ u x (Pi.single i 1)‖^2 := by
  let E := ∑ i, ∫ x, ‖fderiv ℝ u x (Pi.single i 1)‖^2
  let F := fun (z x : Cartesian N) => ‖u (x-z)-u x‖^2
  let G := fun q : Cartesian N × Cartesian N => kernel R q.1 * F q.1 q.2
  let C := ((N : ℝ)*(2*R)^2) * E
  have hm : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport hc
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hs (z : Cartesian N) : Integrable (F z) volume := by
    have hv : HasCompactSupport (fun x => u (x-z)) := by
      simpa only [sub_eq_add_neg] using hc.comp_homeomorph (Homeomorph.addRight (-z))
    have hh : HasCompactSupport (fun x => u (x-z)-u x) := by
      simpa only [sub_eq_add_neg] using hv.add (hc.comp_left (g := fun t : ℂ => -t) (by simp))
    have hhC : Continuous (F z) :=
      (((hu.continuous.comp (continuous_id.sub (show Continuous (fun _ : Cartesian N => z) from continuous_const))).sub hu.continuous).norm.pow 2)
    exact hhC.integrable_of_hasCompactSupport (hh.norm.comp_left (g := fun t : ℝ => t^2) (by simp))
  have hbound (z : Cartesian N) : (∫ x, G (z,x)) ≤ kernel R z * C := by
    change (∫ x, kernel R z * F z x) ≤ _
    rw [integral_const_mul]
    by_cases hz : kernel R z = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_left _ (kernel_nonneg hR.ne' _)
    have H : (∫ x, F z x) ≤ ((N : ℝ)*‖z‖^2)*E := by
      simpa only [F,E,sub_eq_add_neg,norm_neg] using compact_energy_shift hu hc (-z)
    apply H.trans
    dsimp only [C]
    gcongr
    exact kernel_norm_le hR hz
  have hG : Continuous G :=
    ((kernel_smooth R).continuous.comp continuous_fst).mul
      (((hu.continuous.comp (continuous_snd.sub continuous_fst)).sub
        (hu.continuous.comp continuous_snd)).norm.pow 2)
  have hiG : Integrable G ((volume : Measure (Cartesian N)).prod volume) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall fun z => (hs z).const_mul (kernel R z), ?_⟩
    have hh := ((kernel_integrable (N := N) hR.ne').mul_const C)
    refine hh.mono' (hG.norm.aestronglyMeasurable.integral_prod_right') ?_
    filter_upwards with z
    have hn (x : Cartesian N) : 0 ≤ G (z,x) :=
      mul_nonneg (kernel_nonneg hR.ne' z) (sq_nonneg _)
    simp only [Real.norm_of_nonneg (hn _), Real.norm_of_nonneg (integral_nonneg hn)]
    exact hbound z
  have hJ (x : Cartesian N) : ‖smooth R u x-u x‖^2 ≤ ∫ z, G (z,x) := by
    letI := kernelMeasure_probability (N := N) hR.ne'
    let V := fun z => u (x-z)-u x
    have hv : Continuous V :=
      (hu.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
    have hh : ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
        (v : Cartesian N → B), Continuous v →
        Integrable v (kernelMeasure R) := by
      intro B _ _ v hv
      apply kernelMeasure_integrable hR.ne'
      exact ((kernel_smooth R).continuous.smul hv).integrable_of_hasCompactSupport
        (show HasCompactSupport ((kernel R : Cartesian N → ℝ) • v) from
          (kernel_compact hR.ne').smul_right)
    have hvi := hh V hv
    have hvs := hh (fun z => ‖V z‖^2) (hv.norm.pow 2)
    have hsub : (∫ z, V z ∂kernelMeasure R) = smooth R u x-u x := by
      dsimp only [V]
      have huX : Continuous (fun z => u (x-z)) :=
        hu.continuous.comp (continuous_const.sub continuous_id)
      rw [integral_sub (hh _ huX)
        (integrable_const _ : Integrable (fun _ : Cartesian N => u x) (kernelMeasure R))]
      rw [show (∫ _ : Cartesian N, u x ∂kernelMeasure R) = u x by simp,
        kernelMeasure_integral hR.ne', smooth_apply]
    rw [← hsub]
    have h₁ := norm_integral_le_integral_norm (μ := kernelMeasure R) V
    refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
    have h₂ := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_pow 2).continuousOn
      isClosed_Ici (Eventually.of_forall fun z => norm_nonneg (V z)) hvi.norm hvs
    simpa only [kernelMeasure_integral hR.ne',smul_eq_mul,G,F,V] using h₂
  have hleft := ((smooth_memLp hR.ne' hm).sub hm).integrable_norm_pow
    (by norm_num : (2:ℕ) ≠ 0)
  calc
    _ ≤ ∫ x, ∫ z, G (z,x) :=
      integral_mono hleft hiG.integral_prod_right hJ
    _ = ∫ z, ∫ x, G (z,x) := integral_integral_swap hiG.swap
    _ ≤ ∫ z, kernel R z * C :=
      integral_mono hiG.integral_prod_left ((kernel_integrable hR.ne').mul_const _) hbound
    _ = C := by rw [integral_mul_const,kernel_integral hR.ne',one_mul]


open CartesianWeakGraph TrappedGraphLinear TrappedDensity SmoothTrappedTrial

noncomputable def smoothLp (N : ℕ) {R : ℝ} (hR : R ≠ 0) : Ltwo N →ₗ[ℝ] Ltwo N where
  toFun u := (smooth_memLp hR (Lp.memLp u)).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(smooth_memLp hR (Lp.memLp (u+v))).coeFn_toLp,
      (smooth_memLp hR (Lp.memLp u)).coeFn_toLp,
      (smooth_memLp hR (Lp.memLp v)).coeFn_toLp,
      Lp.coeFn_add ((smooth_memLp hR (Lp.memLp u)).toLp (smooth R u))
        ((smooth_memLp hR (Lp.memLp v)).toLp (smooth R v))]
      with x h0 h1 h2 h3
    rw [h0,h3]
    rw [smooth_congr R (Lp.coeFn_add u v),smooth_add hR (Lp.memLp u) (Lp.memLp v)]
    simp only [Pi.add_apply, h1, h2]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(smooth_memLp hR (Lp.memLp (c • u))).coeFn_toLp,
      (smooth_memLp hR (Lp.memLp u)).coeFn_toLp,
      Lp.coeFn_smul c ((smooth_memLp hR (Lp.memLp u)).toLp (smooth R u))]
      with x h0 h1 h2
    change (smooth_memLp hR (Lp.memLp (c • u))).toLp (smooth R (⇑(c • u))) x =
      (c • (smooth_memLp hR (Lp.memLp u)).toLp (smooth R u)) x
    rw [h0,h2]
    change smooth R (⇑(c • u)) x = c • _
    rw [smooth_congr R (Lp.coeFn_smul c u),smooth_smul]
    change c • smooth R u x = _
    simp only [Pi.smul_apply,h1]

theorem smoothLp_ae {R : ℝ} (hR : R ≠ 0) (u : Ltwo N) :
    (⇑(smoothLp N hR u) : Cartesian N → ℂ) =ᵐ[volume] smooth R u :=
  (smooth_memLp hR (Lp.memLp u)).coeFn_toLp

theorem smoothLp_norm_le {R : ℝ} (hR : R ≠ 0) (u : Ltwo N) :
    ‖smoothLp N hR u‖ ≤ ‖u‖ := by
  have h := smooth_energy_le hR (Lp.memLp u)
  have h0 : ‖smoothLp N hR u‖^2 = ∫ x, ‖smooth R u x‖^2 := by
    rw [norm_sq_integral]
    exact integral_congr_ae ((smoothLp_ae hR u).mono fun _ hx =>
      congrArg (fun z : ℂ => ‖z‖^2) hx)
  rw [← h0,← norm_sq_integral] at h
  nlinarith [norm_nonneg (smoothLp N hR u),norm_nonneg u]

noncomputable def smoothCLM (N : ℕ) {R : ℝ} (hR : R ≠ 0) : Ltwo N →L[ℝ] Ltwo N :=
  (smoothLp N hR).mkContinuous 1 (fun u => by simpa only [one_mul] using smoothLp_norm_le hR u)

theorem smooth_graph_estimate {R : ℝ} (hR : 0 < R) (p : trappedSubmodule N) :
    ‖smoothCLM N hR.ne' p.val.1 - p.val.1‖^2 ≤
      ((N : ℝ)*(2*R)^2) * ∑ i, ‖p.val.2.1 i‖^2 := by
  let A : Set (trappedSubmodule N) := {p | ‖smoothCLM N hR.ne' p.val.1 - p.val.1‖^2 ≤
    ((N : ℝ)*(2*R)^2) * ∑ i, ‖p.val.2.1 i‖^2}
  have hp : Continuous (fun p : trappedSubmodule N => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hA : IsClosed A :=
    isClosed_le ((((smoothCLM N hR.ne').continuous.comp hp).sub hp).norm.pow 2)
      (continuous_const.mul (continuous_finset_sum _ fun i _ =>
        (((continuous_apply i).comp (continuous_fst.comp
          (continuous_snd.comp continuous_subtype_val))).norm).pow 2))
  apply closure_minimal (s := smoothCore N) (t := A) ?_ hA (smoothCore_dense p)
  rintro q ⟨u,hs,hc,rfl⟩
  let q := fromSmooth hs hc
  have hq : (⇑q.val.1 : Cartesian N → ℂ) =ᵐ[volume] u := fromSmooth_state_ae hs hc
  have he : (⇑(smoothCLM N hR.ne' q.val.1 - q.val.1) : Cartesian N → ℂ)
      =ᵐ[volume] fun x => smooth R u x-u x := by
    filter_upwards [Lp.coeFn_sub (smoothCLM N hR.ne' q.val.1) q.val.1,
      smoothLp_ae hR.ne' q.val.1,hq] with x h1 h2 h3
    rw [h1]
    change smoothLp N hR.ne' q.val.1 x - q.val.1 x = _
    rw [h2,h3,smooth_congr R hq]
  have hn : ‖smoothCLM N hR.ne' q.val.1-q.val.1‖^2 =
      ∫ x, ‖smooth R u x-u x‖^2 := by
    rw [norm_sq_integral]
    exact integral_congr_ae (he.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  have hd (i : Fin N) : ‖q.val.2.1 i‖^2 = ∫ x, ‖fderiv ℝ u x (Pi.single i 1)‖^2 := by
    rw [norm_sq_integral]
    exact integral_congr_ae ((fromSmooth_derivative_ae hs hc i).mono fun _ h =>
      congrArg (fun z : ℂ => ‖z‖^2) h)
  change ‖smoothCLM N hR.ne' q.val.1-q.val.1‖^2 ≤ ((N:ℝ)*(2*R)^2)*∑ i, ‖q.val.2.1 i‖^2
  simp_rw [hn, hd]
  exact compact_energy_error hR hs hc

end MaYang.MollifierError
