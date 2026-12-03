import MaYang.WeakContactDomain

/-! Thin-strip estimates at a zero relative trace, for an interval primitive of an L² slope. -/
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal
namespace MaYang.RelativeStrip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem real_const_one_L2 {μ : Measure ℝ} [IsFiniteMeasure μ] :
    MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal (2:ℝ)) μ := memLp_const 1

/-- Interval primitive estimate without assuming pointwise differentiability of the slope. -/
theorem primitive_sq_le {g : ℝ → E} (hg : MemLp g 2 volume) (x : ℝ) :
    ‖∫ r in (0:ℝ)..x, g r‖ ^ 2 ≤ |x| * ∫ r in Ι (0:ℝ) x, ‖g r‖ ^ 2 := by
  let s := Ι (0:ℝ) x
  let μ : Measure ℝ := volume.restrict s
  haveI : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (isCompact_uIcc.measure_lt_top).trans_le' (measure_mono Ioc_subset_Icc_self)⟩
  have h2 : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  have hL : MemLp (fun r => ‖g r‖) (ENNReal.ofReal (2:ℝ)) μ := by
    rw [h2]
    exact hg.norm.restrict s
  have hc : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall fun r => norm_nonneg (g r))
    (Eventually.of_forall fun _ : ℝ => zero_le_one) hL (real_const_one_L2 (μ := μ))
  have hlen : μ.real univ = |x| := by
    rw [show μ.real univ = volume.real s by simp [μ, Measure.real] ]
    rw [show s = Ioc (min 0 x) (max 0 x) by rfl,
      Real.volume_real_Ioc_of_le (min_le_max)]
    by_cases hx : 0 ≤ x
    · simp [min_eq_left hx,max_eq_right hx,abs_of_nonneg hx]
    · have ht := le_of_not_ge hx
      simp [min_eq_right ht,max_eq_left ht,abs_of_nonpos ht]
  have hrp : ∀ y : ℝ, y ^ ((2:ℝ)) = y^2 := fun y => by norm_cast
  simp only [mul_one, hrp, one_pow, integral_const, smul_eq_mul, hlen] at hh
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hh
  have hp := intervalIntegral.norm_integral_le_integral_norm_uIoc (μ := volume)
    (a := (0:ℝ)) (b := x) (f := g)
  change ‖∫ r in (0:ℝ)..x, g r‖ ≤ ∫ r, ‖g r‖ ∂μ at hp
  have he : 0 ≤ ∫ r, ‖g r‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hb := hp.trans hh
  have hn := norm_nonneg (∫ r in (0:ℝ)..x, g r)
  have hs := pow_le_pow_left₀ hn hb 2
  rw [mul_pow, Real.sq_sqrt he, Real.sq_sqrt (abs_nonneg x)] at hs
  exact hs.trans_eq (mul_comm _ _)

/-- Uniform normalized strip bound, valid for any L² slope and a primitive vanishing at zero. -/
theorem primitive_strip_sq {g : ℝ → E} (hg : MemLp g 2 volume) (a : ℝ) (ha : 0 < a) :
    (∫ x in Icc (-a) a, ‖∫ r in (0:ℝ)..x, g r‖ ^ 2) ≤
      (2*a^2) * (∫ r in Icc (-a) a, ‖g r‖ ^ 2) := by
  let s := Icc (-a) a
  have hg' := hg.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hi (p q : ℝ) : IntervalIntegrable g volume p q := by
    rw [intervalIntegrable_iff]
    letI : IsFiniteMeasure (volume.restrict (Ι p q)) :=
      ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
        exact (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_uIcc.measure_lt_top⟩
    exact (hg.restrict (Ι p q)).integrable (by norm_num)
  have hu : Continuous (fun x => ∫ r in (0:ℝ)..x, g r) :=
    intervalIntegral.continuous_primitive hi 0
  have hcomp : IsCompact s := isCompact_Icc
  have huI : IntegrableOn (fun x => ‖∫ r in (0:ℝ)..x, g r‖ ^ 2) s :=
    (hu.norm.pow 2).continuousOn.integrableOn_compact hcomp
  have hlen : (volume : Measure ℝ).real s = 2*a := by
    rw [show s = Icc (-a) a by rfl, Real.volume_real_Icc_of_le (by linarith)]
    ring
  calc
    _ ≤ ∫ _x in s, a * (∫ r in s, ‖g r‖ ^ 2) := by
      apply setIntegral_mono_on huI (integrableOn_const.mpr (Or.inr hcomp.measure_lt_top)) measurableSet_Icc
      intro x hx
      have hw : |x| ≤ a := abs_le.mpr hx
      have hset : Ι (0:ℝ) x ⊆ s := by
        simp only [uIoc]
        exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (le_min (by linarith) hx.1)
          (max_le (by linarith) hx.2))
      refine (primitive_sq_le hg x).trans (mul_le_mul hw
        (setIntegral_mono_set hg'.integrableOn (Eventually.of_forall fun _ => sq_nonneg _) hset.eventuallyLE)
        (integral_nonneg fun _ => sq_nonneg _) ha.le)
    _ = _ := by simp only [setIntegral_const, hlen, smul_eq_mul]; ring

omit [NormedSpace ℝ E] in
/-- Local derivative energy disappears in any sequence of shrinking strips. -/
theorem derivative_strip_tendsto {g : ℝ → E} (hg : MemLp g 2 volume)
    {a : ℕ → ℝ} (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Icc (-a n) (a n), ‖g x‖ ^ 2) atTop (𝓝 0) := by
  let s (n : ℕ) := Icc (-a n) (a n)
  let F (n : ℕ) : ℝ → ℝ := (s n).indicator (fun x => ‖g x‖ ^ 2)
  have hg' := hg.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hm (n : ℕ) : MeasurableSet (s n) := measurableSet_Icc
  have ht' : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ _x : ℝ, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ ^ 2)
    · exact fun i => hg'.aestronglyMeasurable.indicator (hm i)
    · exact hg'
    · intro i
      filter_upwards with x
      by_cases hx : x ∈ s i <;> simp [F, hx]
    · have hz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [hz] with x hx
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [ht.eventually (Iio_mem_nhds (abs_pos.mpr hx))] with n hn
      have he : x ∉ s n := fun h => (not_le.mpr hn) (abs_le.mpr h)
      simp [F,he]
  simpa only [F, integral_indicator (hm _), integral_zero] using ht'

/-- The inverse-width-squared mass of a zero-trace primitive tends to zero. -/
theorem normalized_primitive_strip_tendsto {g : ℝ → E} (hg : MemLp g 2 volume)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x in Icc (-a n) (a n), ‖∫ r in (0:ℝ)..x, g r‖ ^ 2) / (a n)^2)
      atTop (𝓝 0) := by
  have hs (n : ℕ) :
      (∫ x in Icc (-a n) (a n), ‖∫ r in (0:ℝ)..x, g r‖ ^ 2) / (a n)^2 ≤
      2 * (∫ x in Icc (-a n) (a n), ‖g x‖ ^ 2) := by
    apply (div_le_iff₀ (pow_pos (ha n) 2)).mpr
    calc
      _ ≤ (2*(a n)^2) * (∫ r in Icc (-a n) (a n), ‖g r‖ ^ 2) := primitive_strip_sq hg (a n) (ha n)
      _ = _ := by ring
  have hl : Tendsto (fun n => 2 * (∫ x in Icc (-a n) (a n), ‖g x‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (derivative_strip_tendsto hg ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl _ hs
  intro n
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)

section Spectators
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
local notation "μ" => ν.prod (volume : Measure ℝ)

/-- Lift the thin-strip estimate to arbitrary spectator coordinates. The
    hypothesis is the fiber primitive identity, not an assumed pointwise derivative. -/
theorem product_primitive_strip_sq {u g : S × ℝ → E} (hu : MemLp u 2 μ)
    (hg : MemLp g 2 μ)
    (hp : ∀ᵐ w ∂ν, ∀ᵐ x ∂volume, u (w,x) = ∫ r in (0:ℝ)..x, g (w,r))
    (a : ℝ) (ha : 0 < a) :
    (∫ v in univ ×ˢ Icc (-a) a, ‖u v‖^2 ∂μ) ≤
      (2*a^2) * (∫ v in univ ×ˢ Icc (-a) a, ‖g v‖^2 ∂μ) := by
  let t := Icc (-a) a
  have hμ : (μ).restrict (univ ×ˢ t) = ν.prod (volume.restrict t) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hUi := hu.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hGi := hg.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hUj : Integrable (fun v => ‖u v‖^2) (ν.prod (volume.restrict t)) :=
    hμ ▸ hUi.integrableOn
  have hGj : Integrable (fun v => ‖g v‖^2) (ν.prod (volume.restrict t)) :=
    hμ ▸ hGi.integrableOn
  change (∫ v in univ ×ˢ t, ‖u v‖^2 ∂μ) ≤
      (2*a^2) * (∫ v in univ ×ˢ t, ‖g v‖^2 ∂μ)
  rw [hμ, integral_prod _ hUj, integral_prod _ hGj, ← integral_const_mul]
  apply integral_mono_ae hUj.integral_prod_left (hGj.integral_prod_left.const_mul _)
  filter_upwards [hp,hGi.prod_right_ae,hg.aestronglyMeasurable.prodMk_left] with w hw hgi hgm
  have hGl : MemLp (fun r => g (w,r)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hgm).2 hgi
  have hUw : (∫ x in t, ‖u (w,x)‖^2) = ∫ x in t, ‖∫ r in (0:ℝ)..x, g (w,r)‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self hw] with x hx
    rw [hx]
  rw [hUw]
  exact primitive_strip_sq hGl a ha

omit [NormedSpace ℝ E] [SFinite ν] in
/-- Derivative energy on shrinking relative strips vanishes with spectators as well. -/
theorem product_derivative_strip_tendsto {g : S × ℝ → E} (hg : MemLp g 2 μ)
    {a : ℕ → ℝ} (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ∫ v in univ ×ˢ Icc (-a n) (a n), ‖g v‖^2 ∂μ) atTop (𝓝 0) := by
  let s (n : ℕ) : Set (S × ℝ) := univ ×ˢ Icc (-a n) (a n)
  let F (n : ℕ) : S × ℝ → ℝ := (s n).indicator (fun v => ‖g v‖ ^ 2)
  have hg' := hg.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hm (n : ℕ) : MeasurableSet (s n) := MeasurableSet.univ.prod measurableSet_Icc
  have ht' : Tendsto (fun n => ∫ v, F n v ∂μ)
      atTop (𝓝 (∫ _v : S × ℝ, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun v => ‖g v‖ ^ 2)
    · exact fun i => hg'.aestronglyMeasurable.indicator (hm i)
    · exact hg'
    · intro i
      filter_upwards with v
      by_cases hx : v ∈ s i <;> simp [F, hx]
    · have hz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      have hs : ∀ᵐ v : S × ℝ ∂μ, v.2 ≠ 0 :=
        Measure.quasiMeasurePreserving_snd.ae hz
      filter_upwards [hs] with v hv
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [ht.eventually (Iio_mem_nhds (abs_pos.mpr hv))] with n hn
      have he : v ∉ s n := fun h => (not_le.mpr hn) (abs_le.mpr h.2)
      simp [F,he]
  simpa only [F, integral_indicator (hm _), integral_zero] using ht'

/-- Normalized wall-strip mass vanishes on the product when the fibers are zero-trace primitives. -/
theorem normalized_product_primitive_strip_tendsto {u g : S × ℝ → E}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hp : ∀ᵐ w ∂ν, ∀ᵐ x ∂volume, u (w,x) = ∫ r in (0:ℝ)..x, g (w,r))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => (∫ v in univ ×ˢ Icc (-a n) (a n), ‖u v‖^2 ∂μ) / (a n)^2)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun n => 2 * (∫ v in univ ×ˢ Icc (-a n) (a n), ‖g v‖ ^ 2 ∂μ))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (product_derivative_strip_tendsto hg ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
  · intro n
    exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)
  · intro n
    apply (div_le_iff₀ (pow_pos (ha n) 2)).mpr
    calc
      _ ≤ (2*(a n)^2) * (∫ v in univ ×ˢ Icc (-a n) (a n), ‖g v‖ ^ 2 ∂μ) :=
        product_primitive_strip_sq hu hg hp (a n) (ha n)
      _ = _ := by ring

end Spectators
end MaYang.RelativeStrip
