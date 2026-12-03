import MaYang.PhysicalMollifier
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Whole-space L² control for normalized physical convolution. -/
open MeasureTheory Set Filter
open scoped ContDiff Convolution ENNReal Topology
namespace MaYang.MollifierLtwo
open ManyBodyCoordinates PhysicalMollifier

variable {N : ℕ}

noncomputable def kernelMeasure (R : ℝ) : Measure (Cartesian N) :=
  volume.withDensity (fun z => ENNReal.ofReal (kernel R z))

theorem kernelDensity_measurable (R : ℝ) :
    Measurable (fun z : Cartesian N => ENNReal.ofReal (kernel R z)) :=
  (kernel_smooth R).continuous.measurable.ennreal_ofReal

theorem kernelMeasure_probability {R : ℝ} (hR : R ≠ 0) :
    IsProbabilityMeasure (kernelMeasure (N := N) R) := by
  rw [isProbabilityMeasure_iff,kernelMeasure,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal
     ((kernel_smooth R).continuous.integrable_of_hasCompactSupport (kernel_compact hR))
     (Eventually.of_forall (kernel_nonneg hR)),kernel_integral hR]
  norm_num

theorem kernelMeasure_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : R ≠ 0) (f : Cartesian N → E) :
    ∫ z, f z ∂kernelMeasure R = ∫ z, kernel R z • f z := by
  rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul (kernelDensity_measurable R)
    (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (kernel_nonneg hR _)]

theorem kernelMeasure_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : R ≠ 0) {f : Cartesian N → E}
    (hf : Integrable (fun z => kernel R z • f z) volume) :
    Integrable f (kernelMeasure R) := by
  apply (integrable_withDensity_iff_integrable_smul' (kernelDensity_measurable R)
    (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)).2
  simpa only [ENNReal.toReal_ofReal (kernel_nonneg hR _)] using hf

private theorem prob_sq_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℂ} (hf : Integrable f μ)
    (h2 : Integrable (fun z => ‖f z‖^2) μ) :
    ‖∫ z, f z ∂μ‖^2 ≤ ∫ z, ‖f z‖^2 ∂μ := by
  have h₁ := norm_integral_le_integral_norm (μ := μ) f
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
    ((convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_pow 2).continuousOn
      isClosed_Ici (Eventually.of_forall fun z => norm_nonneg (f z)) hf.norm h2)

noncomputable abbrev realBilinear : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.lsmul ℝ ℝ

noncomputable def squareBound (R : ℝ) (u : Cartesian N → ℂ) (x : Cartesian N) : ℝ :=
  ∫ z, kernel R z * ‖u (x-z)‖^2

theorem kernel_integrable {R : ℝ} (hR : R ≠ 0) :
    Integrable (kernel (N := N) R) volume :=
  (kernel_smooth R).continuous.integrable_of_hasCompactSupport (kernel_compact hR)

theorem squareBound_integrable_at {R : ℝ} (hR : R ≠ 0) {u : Cartesian N → ℂ}
    (hu : MemLp u 2 volume) (x : Cartesian N) :
    Integrable (fun z => kernel R z * ‖u (x-z)‖^2) volume :=
  (kernel_compact hR).convolutionExists_left realBilinear (kernel_smooth R).continuous
    (hu.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).locallyIntegrable x

theorem squareBound_integrable {R : ℝ} (hR : R ≠ 0) {u : Cartesian N → ℂ}
    (hu : MemLp u 2 volume) : Integrable (squareBound R u) volume :=
  (kernel_integrable hR).integrable_convolution realBilinear
    (hu.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))

theorem squareBound_integral {R : ℝ} (hR : R ≠ 0) {u : Cartesian N → ℂ}
    (hu : MemLp u 2 volume) :
    ∫ x, squareBound R u x = ∫ x, ‖u x‖^2 := by
  have h := integral_convolution realBilinear (kernel_integrable (N := N) hR)
    (hu.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
  simpa only [kernel_integral hR,ContinuousLinearMap.lsmul_apply,one_smul] using h

theorem smooth_square_le {R : ℝ} (hR : R ≠ 0) {u : Cartesian N → ℂ}
    (hu : MemLp u 2 volume) (x : Cartesian N) :
    ‖smooth R u x‖^2 ≤ squareBound R u x := by
  letI := kernelMeasure_probability (N := N) hR
  have hu' := kernelMeasure_integrable hR (smooth_integrable_at hR hu x)
  have h2 := kernelMeasure_integrable hR
    (show Integrable (fun z => kernel R z • ‖u (x-z)‖^2) volume from
      squareBound_integrable_at hR hu x)
  have H := prob_sq_bound hu' h2
  simpa only [kernelMeasure_integral hR,smooth_apply,squareBound,smul_eq_mul] using H

theorem smooth_memLp {R : ℝ} (hR : R ≠ 0) {u : Cartesian N → ℂ}
    (hu : MemLp u 2 volume) : MemLp (smooth R u) 2 volume := by
  have hm : AEStronglyMeasurable (smooth R u) volume :=
    (smooth_contDiff hR hu).continuous.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  apply (squareBound_integrable hR hu).mono' (hm.norm.pow 2)
  filter_upwards with x
  change ‖‖smooth R u x‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact smooth_square_le hR hu x

theorem smooth_energy_le {R : ℝ} (hR : R ≠ 0) {u : Cartesian N → ℂ}
    (hu : MemLp u 2 volume) : ∫ x, ‖smooth R u x‖^2 ≤ ∫ x, ‖u x‖^2 := by
  rw [← squareBound_integral hR hu]
  exact integral_mono ((smooth_memLp hR hu).integrable_norm_pow (by norm_num))
    (squareBound_integrable hR hu) (smooth_square_le hR hu)

theorem smooth_of_continuous_tendsto {R : ℕ → ℝ} (hp : ∀ n, 0 < R n)
    (ht : Tendsto R atTop (𝓝 0)) {u : Cartesian N → ℂ} (hu : Continuous u)
    (x : Cartesian N) : Tendsto (fun n => smooth (R n) u x) atTop (𝓝 (u x)) := by
  have hs : Tendsto (fun n => Function.support (kernel (R n) : Cartesian N → ℝ))
      atTop (𝓝 (0 : Cartesian N)).smallSets := by
    rw [tendsto_smallSets_iff]
    intro A hA
    obtain ⟨ε,hε,hεA⟩ := Metric.mem_nhds_iff.mp hA
    filter_upwards [ht.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))] with n hn
    intro z hz
    apply hεA
    rw [mem_ball_zero_iff]
    exact (kernel_norm_le (hp n) hz).trans_lt (by linarith [show R n < ε/2 from hn])
  exact convolution_tendsto_right
    (Eventually.of_forall fun n => kernel_nonneg (hp n).ne')
    (Eventually.of_forall fun n => kernel_integral (hp n).ne') hs
    (Eventually.of_forall fun _ => hu.aestronglyMeasurable)
    ((hu.continuousAt.tendsto).comp tendsto_snd) tendsto_const_nhds

private theorem smooth_norm_bound {R C : ℝ} (hR : R ≠ 0)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) (hb : ∀ x, ‖u x‖ ≤ C)
    (x : Cartesian N) : ‖smooth R u x‖ ≤ C := by
  letI := kernelMeasure_probability (N := N) hR
  have hfi := kernelMeasure_integrable hR (smooth_integrable_at hR hu x)
  rw [smooth_apply,← kernelMeasure_integral hR]
  calc
    _ ≤ ∫ z, ‖u (x-z)‖ ∂kernelMeasure R := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Cartesian N, C ∂kernelMeasure R :=
      integral_mono hfi.norm (integrable_const _) (fun z => hb (x-z))
    _ = C := by simp

theorem smooth_compact_energy_error {R : ℕ → ℝ} (hp : ∀ n, 0 < R n)
    (hunit : ∀ n, R n ≤ 1) (ht : Tendsto R atTop (𝓝 0))
    {u : Cartesian N → ℂ} (hu : Continuous u) (hc : HasCompactSupport u) :
    Tendsto (fun n => ∫ x, ‖smooth (R n) u x-u x‖^2) atTop (𝓝 0) := by
  classical
  have hm : MemLp u 2 volume := hu.memLp_of_hasCompactSupport hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hu
  let D := max 0 C
  have hD (x) : ‖u x‖ ≤ D := (hC x).trans (le_max_right _ _)
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall (0 : Cartesian N)
  let K := Metric.closedBall (0 : Cartesian N) (r+2)
  let bd := K.indicator (fun _ : Cartesian N => (2*D)^2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hbd : Integrable bd volume :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const.2 (Or.inr hK.measure_lt_top))
  have hzero (n) (x : Cartesian N) (hx : x ∉ K) :
      smooth (R n) u x = 0 ∧ u x = 0 := by
    have hn : r+2 < ‖x‖ := by
      exact lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)
    have hux : u x = 0 := by
      by_cases h' : u x = 0
      · exact h'
      exfalso
      have HH := mem_closedBall_zero_iff.mp (hr
        (subset_closure (show x ∈ Function.support u from h')))
      linarith
    refine ⟨?_,hux⟩
    rw [smooth_apply]
    have he (z : Cartesian N) : kernel (R n) z • u (x-z) = 0 := by
      by_cases hz : kernel (R n) z = 0
      · rw [hz, zero_smul]
      have hzB := kernel_norm_le (hp n) hz
      have huxz : u (x-z) = 0 := by
        by_cases H : u (x-z) = 0
        · exact H
        exfalso
        have hh := mem_closedBall_zero_iff.mp (hr
          (subset_closure (show x-z ∈ Function.support u from H)))
        have ht := norm_add_le (x-z) z
        rw [sub_add_cancel] at ht
        linarith [hunit n]
      rw [huxz,smul_zero]
    simp only [he,integral_zero]
  have H : Tendsto (fun n => ∫ x, ‖smooth (R n) u x-u x‖^2)
      atTop (𝓝 (∫ _ : Cartesian N, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence bd
    · intro n
      exact (((smooth_contDiff (hp n).ne' hm).continuous.sub hu).norm.pow 2).aestronglyMeasurable
    · exact hbd
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K
      · rw [show bd x = (2*D)^2 from indicator_of_mem hx _]
        have h := (norm_sub_le _ _).trans (add_le_add
          (smooth_norm_bound (hp n).ne' hm hD x) (hD x))
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [two_mul] using h) 2
      · simp [bd,hx,(hzero n x hx).1,(hzero n x hx).2]
    · filter_upwards with x
      have h := (smooth_of_continuous_tendsto hp ht hu x).sub_const (u x)
      simpa using h.norm.pow 2
  simpa using H

theorem smooth_energy_error {R : ℕ → ℝ} (hp : ∀ n, 0 < R n)
    (hunit : ∀ n, R n ≤ 1) (ht : Tendsto R atTop (𝓝 0))
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) :
    Tendsto (fun n => ∫ x, ‖smooth (R n) u x-u x‖^2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v,hvc,hev,hv,hvm⟩ :=
    MemLp.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) (by norm_num)
      (show MemLp u (ENNReal.ofReal 2) volume by simpa using hu)
      (show 0 < ε/12 by positivity)
  simp only [Real.rpow_two] at hev
  have hvm' : MemLp v 2 volume := by simpa using hvm
  have hw : MemLp (u-v) 2 volume := hu.sub hvm'
  have hvlim := smooth_compact_energy_error hp hunit ht hv hvc
  filter_upwards [hvlim.eventually (Iio_mem_nhds (show 0 < ε/12 by positivity))] with n hn
  have hn' : (∫ x, ‖smooth (R n) v x - v x‖^2) < ε/12 := hn
  let a := smooth (R n) (u-v)
  let b := smooth (R n) v - v
  let c := v - u
  have hR := (hp n).ne'
  have ha := (smooth_memLp hR hw).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hb := ((smooth_memLp hR hvm').sub hvm').integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hc := (hvm'.sub hu).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hi := ((smooth_memLp hR hu).sub hu).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hDecomp : smooth (R n) u - u = a + b + c := by
    have H := smooth_add hR hw hvm'
    rw [sub_add_cancel] at H
    dsimp only [a,b,c]
    rw [H]
    abel
  have hAt (x : Cartesian N) :
      ‖smooth (R n) u x - u x‖^2 ≤
        3 * (‖a x‖^2 + ‖b x‖^2 + ‖c x‖^2) := by
    change ‖(smooth (R n) u - u) x‖^2 ≤ _
    rw [hDecomp]
    simp only [Pi.add_apply]
    have hs := (norm_add_le (a x + b x) (c x)).trans
      (add_le_add_right (norm_add_le (a x) (b x)) _)
    apply (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
    nlinarith [sq_nonneg (‖a x‖-‖b x‖),sq_nonneg (‖b x‖-‖c x‖),
      sq_nonneg (‖a x‖-‖c x‖)]
  have hInt := integral_mono hi (((ha.add hb).add hc).const_mul 3) hAt
  rw [integral_const_mul] at hInt
  change (∫ x, ‖smooth (R n) u x - u x‖^2) ≤
    3 * ∫ x, ‖a x‖^2 + ‖b x‖^2 + ‖c x‖^2 at hInt
  have HAB : Integrable (fun x => ‖a x‖^2 + ‖b x‖^2) volume := ha.add hb
  have HC : Integrable (fun x => ‖c x‖^2) volume := hc
  have HA : Integrable (fun x => ‖a x‖^2) volume := ha
  have HB : Integrable (fun x => ‖b x‖^2) volume := hb
  rw [integral_add HAB HC,integral_add HA HB] at hInt
  have haE : (∫ x, ‖a x‖^2) ≤ ε/12 := (smooth_energy_le hR hw).trans hev
  have hCE : (∫ x, ‖c x‖^2) ≤ ε/12 := by
    simpa only [c,Pi.sub_apply,norm_sub_rev] using hev
  have ht0 : 0 ≤ ∫ x, ‖smooth (R n) u x - u x‖^2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht0]
  change (∫ x, ‖b x‖^2) < ε/12 at hn'
  linarith

noncomputable def coordinateError (R : ℝ) (i : Fin N)
    (u : Cartesian N → ℂ) (x : Cartesian N) : ℂ :=
  ∫ z, coordinateKernel R i z • u (x-z)

private theorem coordinateKernel_smooth (R : ℝ) (i : Fin N) :
    ContDiff ℝ ∞ (coordinateKernel R i) :=
  (contDiff_apply ℝ ℝ i).mul (kernel_smooth R)

theorem coordinateError_square_le {R : ℝ} (hR : 0 < R)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) (i : Fin N) (x : Cartesian N) :
    ‖coordinateError R i u x‖^2 ≤ (2*R)^2 * squareBound R u x := by
  letI := kernelMeasure_probability (N := N) hR.ne'
  have hu' := kernelMeasure_integrable hR.ne' (smooth_integrable_at hR.ne' hu x)
  have h2 := kernelMeasure_integrable hR.ne'
    (show Integrable (fun z => kernel R z • ‖u (x-z)‖^2) volume from
      squareBound_integrable_at hR.ne' hu x)
  have hInt := (coordinateKernel_compact hR.ne' i).convolutionExists_left scalarBilinear
    (coordinateKernel_smooth R i).continuous (hu.locallyIntegrable (by norm_num)) x
  have hInt' : Integrable (fun z => coordinateKernel R i z • u (x-z)) volume := hInt
  have hn : ‖coordinateError R i u x‖ ≤ (2*R) * ∫ z, ‖u (x-z)‖ ∂kernelMeasure R := by
    apply (norm_integral_le_integral_norm _).trans
    rw [kernelMeasure_integral hR.ne', ← integral_const_mul]
    apply integral_mono hInt'.norm
      ((smooth_integrable_at hR.ne' hu x).norm.congr
        (Eventually.of_forall fun z => by
          change ‖kernel R z • u (x-z)‖ = kernel R z • ‖u (x-z)‖
          rw [norm_smul,Real.norm_of_nonneg (kernel_nonneg hR.ne' z),smul_eq_mul]) |>.const_mul _)
    intro z
    change ‖coordinateKernel R i z • u (x-z)‖ ≤ (2*R) * (kernel R z • ‖u (x-z)‖)
    rw [norm_smul,Real.norm_eq_abs,smul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coordinateKernel_bound hR i z) (norm_nonneg _)
  have hs := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_pow 2).continuousOn
    isClosed_Ici (Eventually.of_forall fun z => norm_nonneg (u (x-z))) hu'.norm h2
  calc
    _ ≤ ((2*R) * ∫ z, ‖u (x-z)‖ ∂kernelMeasure R)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = (2*R)^2 * (∫ z, ‖u (x-z)‖ ∂kernelMeasure R)^2 := mul_pow ..
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [kernelMeasure_integral hR.ne',squareBound,smul_eq_mul] using hs

theorem coordinateError_memLp {R : ℝ} (hR : 0 < R)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) (i : Fin N) :
    MemLp (coordinateError R i u) 2 volume := by
  have hc : ContDiff ℝ ∞ (coordinateError R i u) :=
    (coordinateKernel_compact hR.ne' i).contDiff_convolution_left scalarBilinear
      (coordinateKernel_smooth R i) (hu.locallyIntegrable (by norm_num))
  have hm : AEStronglyMeasurable (coordinateError R i u) volume :=
    hc.continuous.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  apply ((squareBound_integrable hR.ne' hu).const_mul ((2*R)^2)).mono' (hm.norm.pow 2)
  filter_upwards with x
  change ‖‖coordinateError R i u x‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact coordinateError_square_le hR hu i x

theorem coordinateError_energy_le {R : ℝ} (hR : 0 < R)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) (i : Fin N) :
    ∫ x, ‖coordinateError R i u x‖^2 ≤ (2*R)^2 * ∫ x, ‖u x‖^2 := by
  rw [← squareBound_integral hR.ne' hu, ← integral_const_mul]
  exact integral_mono ((coordinateError_memLp hR hu i).integrable_norm_pow (by norm_num))
    ((squareBound_integrable hR.ne' hu).const_mul _) (coordinateError_square_le hR hu i)

open CartesianWeakGraph

noncomputable def smoothLp (R : ℝ) (hR : R ≠ 0) (u : Ltwo N) : Ltwo N :=
  (smooth_memLp hR (Lp.memLp u)).toLp _

theorem smoothLp_ae (R : ℝ) (hR : R ≠ 0) (u : Ltwo N) :
    (⇑(smoothLp R hR u) : Cartesian N → ℂ) =ᵐ[volume] smooth R u :=
  (smooth_memLp hR (Lp.memLp u)).coeFn_toLp

theorem norm_sq_integral (u : Ltwo N) : ‖u‖^2 = ∫ x, ‖u x‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ u, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  simp only [inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]
  apply integral_congr_ae
  filter_upwards with x
  change (↑‖u x‖ ^ 2 : ℂ).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply]

theorem smoothLp_tendsto {R : ℕ → ℝ} (hp : ∀ n, 0 < R n) (hb : ∀ n, R n ≤ 1)
    (ht : Tendsto R atTop (𝓝 0)) (u : Ltwo N) :
    Tendsto (fun n => smoothLp (R n) (hp n).ne' u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (n) : ‖smoothLp (R n) (hp n).ne' u - u‖^2 =
      ∫ x, ‖smooth (R n) u x - u x‖^2 := by
    rw [norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (smoothLp (R n) (hp n).ne' u) u,
      smoothLp_ae (R n) (hp n).ne' u] with x h1 h2
    simp only [h1,Pi.sub_apply,h2]
  have H : Tendsto (fun n => ‖smoothLp (R n) (hp n).ne' u - u‖^2) atTop (𝓝 0) := by
    simp_rw [he]
    exact smooth_energy_error hp hb ht (Lp.memLp u)
  have H' := Real.continuous_sqrt.continuousAt.tendsto.comp H
  change Tendsto (fun n => Real.sqrt (‖smoothLp (R n) (hp n).ne' u-u‖^2))
    atTop (𝓝 (Real.sqrt 0)) at H'
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H'

theorem coordinateError_energy_tendsto {R : ℕ → ℝ} (hp : ∀ n, 0 < R n)
    (ht : Tendsto R atTop (𝓝 0)) {u : Cartesian N → ℂ} (hu : MemLp u 2 volume)
    (i : Fin N) :
    Tendsto (fun n => ∫ x, ‖coordinateError (R n) i u x‖^2) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => coordinateError_energy_le (hp n) hu i)
  have H := (((tendsto_const_nhds (x := (2:ℝ))).mul ht).pow 2).mul
    (tendsto_const_nhds (x := ∫ x, ‖u x‖^2))
  simpa using H

end MaYang.MollifierLtwo
