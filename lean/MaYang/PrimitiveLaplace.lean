import MaYang.RelativeFiber

/-! Laplace identities for genuine weak interval primitives. -/
open MeasureTheory Filter Set
open scoped Topology Interval
namespace MaYang.PrimitiveLaplace
open WeakPrimitive WeakContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Finite positive half-line Laplace transform of a Bochner primitive,
    including the exact endpoint term. -/
theorem positive_finite_primitive_laplace {g : ℝ → E} (hg : LocallyIntegrable g volume)
    (l b : ℝ) :
    l • (∫ x in Ioc (0:ℝ) b, Real.exp (-l*x) • (∫ r in (0:ℝ)..x, g r)) =
      (∫ x in Ioc (0:ℝ) b, Real.exp (-l*x) • g x) -
        Real.exp (-l*b) • (∫ x in Ioc (0:ℝ) b, g x) := by
  let f (x : ℝ) := Real.exp (-l*x)
  let d (x : ℝ) := -l * f x
  have hfd (x : ℝ) : HasDerivAt f (d x) x := by
    have h := ((hasDerivAt_id x).const_mul (-l)).exp
    simpa [d,f,mul_comm] using h
  have hf : Continuous f := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hd : Continuous d := continuous_const.mul hf
  have h := primitive_local_ibp hg hd hfd (a := 0) (b := b)
  have hg' : IntegrableOn g (Ioc (0:ℝ) b) :=
    (hg.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hf' : IntegrableOn (fun x => f x • g x) (Ioc (0:ℝ) b) := by
    refine (hg'.norm.const_mul (Real.exp (|l| * |b|))).mono'
      (hf.aestronglyMeasurable.smul hg'.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    change ‖Real.exp (-l*x) • g x‖ ≤ Real.exp (|l| * |b|) * ‖g x‖
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hxb : |x| ≤ |b| := by rw [abs_of_pos hx.1,abs_of_nonneg (hx.1.le.trans hx.2)]; exact hx.2
    calc
      -l*x ≤ |-l*x| := le_abs_self _
      _ = |l| * |x| := by rw [abs_mul,abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hxb (abs_nonneg l)
  simp only [d,mul_smul,sub_smul,integral_smul,neg_smul] at h
  have hi : IntegrableOn (fun x => f b • g x) (Ioc (0:ℝ) b) := hg'.smul _
  rw [integral_neg, integral_smul, integral_sub hi hf', integral_smul] at h
  apply neg_injective
  rw [neg_sub]
  exact h

omit [CompleteSpace E] in
/-- The integration-by-parts endpoint disappears for an L² slope. -/
theorem primitive_laplace_endpoint_zero {g : ℝ → E} (hg : MemLp g 2 volume)
    {l : ℝ} (hl : 0 < l) :
    Tendsto (fun b => Real.exp (-l*b) • (∫ r in (0:ℝ)..b, g r)) atTop (𝓝 0) := by
  let I : ℝ := ∫ r, ‖g r‖^2
  have hi : 0 ≤ I := integral_nonneg (fun _ => sq_nonneg _)
  have ht : Tendsto (fun b : ℝ => l*b) atTop atTop := tendsto_id.const_mul_atTop hl
  have h₁ : Tendsto (fun b : ℝ => b*Real.exp (-l*b)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul l⁻¹
    simp only [mul_zero] at h
    refine h.congr (fun b => ?_)
    simp only [Function.comp_apply,pow_one,neg_mul]
    rw [← mul_assoc l⁻¹ (l*b), ← mul_assoc l⁻¹ l, inv_mul_cancel₀ hl.ne', one_mul]
  have h₀ : Tendsto (fun b : ℝ => Real.exp (-l*b)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,pow_zero,one_mul,neg_mul] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp ht
  have hB : Tendsto (fun b : ℝ => Real.exp (-l*b)*(b+I)) atTop (𝓝 0) := by
    have h := h₁.add (h₀.mul (tendsto_const_nhds (x := I)))
    simpa only [zero_mul,add_zero,mul_add,mul_comm _ (Real.exp _)] using h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hbi := RelativeStrip.primitive_sq_le hg b
  rw [abs_of_nonneg hb] at hbi
  have htotal : (∫ r in Ι (0:ℝ) b, ‖g r‖^2) ≤ I :=
    setIntegral_le_integral (hg.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
      (Eventually.of_forall fun _ => sq_nonneg _)
  have hs := hbi.trans (mul_le_mul_of_nonneg_left htotal hb)
  apply le_of_not_gt
  intro hn
  have hm := mul_self_lt_mul_self (add_nonneg hb hi) hn
  nlinarith [sq_nonneg b,sq_nonneg I,mul_nonneg hb hi]

/-- Positive half-line weak primitive transform, by the finite identity,
    absolute integrability, and vanishing of the verified L² endpoint. -/
theorem positive_primitive_laplace {g : ℝ → E} (hg : MemLp g 2 volume)
    {l : ℝ} (hl : 0 < l)
    (hI : IntegrableOn (fun x => Real.exp (-l*x) • (∫ r in (0:ℝ)..x, g r)) (Ioi 0)) :
    l • (∫ x in Ioi (0:ℝ), Real.exp (-l*x) • (∫ r in (0:ℝ)..x, g r)) =
      ∫ x in Ioi (0:ℝ), Real.exp (-l*x) • g x := by
  have hG : IntegrableOn (fun x => Real.exp (-l*x) • g x) (Ioi 0) := by
    refine (kernel_pairing_integrable (even_memLp hl) hg).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simp [evenKernel,abs_of_pos (show 0 < x from hx)]
  have hL := (tendsto_const_nhds (x := l)).smul
    (intervalIntegral_tendsto_integral_Ioi 0 hI tendsto_id)
  have hR := (intervalIntegral_tendsto_integral_Ioi 0 hG tendsto_id).sub
    (primitive_laplace_endpoint_zero hg hl)
  simp only [sub_zero] at hR
  apply tendsto_nhds_unique_of_eventuallyEq hL hR
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  simp only [id_eq,intervalIntegral.integral_of_le hb]
  exact positive_finite_primitive_laplace (hg.locallyIntegrable (by norm_num)) l b

omit [CompleteSpace E] in
/-- A primitive of actual L² weak data is integrable after multiplication
    by the even exponential; the primitive itself need not be L². -/
theorem even_primitive_integrable {u g : ℝ → E} (hu : MemLp u 2 volume)
    {c : E} (hc : u =ᵐ[volume] fun x => c + ∫ r in (0:ℝ)..x, g r)
    {l : ℝ} (hl : 0 < l) :
    Integrable (fun x => evenKernel l x • (∫ r in (0:ℝ)..x, g r)) := by
  have hV := kernel_pairing_integrable (even_memLp hl) (MemLp.ae_eq hc hu)
  have hK : Integrable (evenKernel l) := ContactWitness.density_integrable hl
  have hC := hK.smul_const c
  refine (hV.sub hC).congr ?_
  filter_upwards with x
  simp only [Pi.sub_apply,smul_add,add_sub_cancel_left]

/-- Positive half-line transform with integrability derived from the L²
    state and primitive identity, rather than imposed as a new assumption. -/
theorem positive_laplace_of_ae_primitive {u g : ℝ → E} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) {c : E}
    (hc : u =ᵐ[volume] fun x => c + ∫ r in (0:ℝ)..x, g r)
    {l : ℝ} (hl : 0 < l) :
    l • (∫ x in Ioi (0:ℝ), Real.exp (-l*x) • (∫ r in (0:ℝ)..x, g r)) =
      ∫ x in Ioi (0:ℝ), Real.exp (-l*x) • g x := by
  apply positive_primitive_laplace hg hl
  refine (even_primitive_integrable hu hc hl).integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  simp [evenKernel,abs_of_pos (show 0 < x from hx)]

private theorem neg_preserves_volume :
    MeasurePreserving (fun x : ℝ => -x) volume volume :=
  ⟨continuous_neg.measurable, Measure.map_neg_eq_self _⟩

omit [CompleteSpace E] in
private theorem reflect_primitive (g : ℝ → E) (x : ℝ) :
    (∫ r in (0:ℝ)..x, g (-r)) = -(∫ r in (0:ℝ)..(-x), g r) := by
  rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm]

/-- The corresponding negative-half identity, with the sign fixed by
    the oriented integral defining the primitive. -/
theorem negative_laplace_of_ae_primitive {u g : ℝ → E} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) {c : E}
    (hc : u =ᵐ[volume] fun x => c + ∫ r in (0:ℝ)..x, g r)
    {l : ℝ} (hl : 0 < l) :
    l • (∫ x in Iic (0:ℝ), Real.exp (l*x) • (∫ r in (0:ℝ)..x, g r)) =
      -(∫ x in Iic (0:ℝ), Real.exp (l*x) • g x) := by
  let v (x : ℝ) := -u (-x)
  let q (x : ℝ) := g (-x)
  have hv : MemLp v 2 volume := (hu.comp_measurePreserving neg_preserves_volume).neg
  have hq : MemLp q 2 volume := hg.comp_measurePreserving neg_preserves_volume
  have he : v =ᵐ[volume] fun x => -c + ∫ r in (0:ℝ)..x, q r := by
    filter_upwards [neg_preserves_volume.quasiMeasurePreserving.ae_eq_comp hc] with x hx
    change u (-x) = c + ∫ r in (0:ℝ)..(-x), g r at hx
    change -u (-x) = -c + ∫ r in (0:ℝ)..x, g (-r)
    rw [reflect_primitive,hx,neg_add]
  have h := positive_laplace_of_ae_primitive hv hq he hl
  dsimp only [q] at h
  simp_rw [reflect_primitive,smul_neg] at h
  rw [integral_neg,smul_neg] at h
  have hlhs :
      (∫ x in Ioi (0:ℝ), Real.exp (-l*x) • (∫ r in (0:ℝ)..(-x), g r)) =
      ∫ x in Iic (0:ℝ), Real.exp (l*x) • (∫ r in (0:ℝ)..x, g r) := by
    simpa only [mul_neg,neg_mul,neg_zero] using
      (integral_comp_neg_Ioi 0 (fun x => Real.exp (l*x) • (∫ r in (0:ℝ)..x, g r)))
  have hrhs : (∫ x in Ioi (0:ℝ), Real.exp (-l*x) • g (-x)) =
      ∫ x in Iic (0:ℝ), Real.exp (l*x) • g x := by
    simpa only [mul_neg,neg_mul,neg_zero] using
      (integral_comp_neg_Ioi 0 (fun x => Real.exp (l*x) • g x))
  rw [hlhs,hrhs] at h
  rw [← h,neg_neg]

/-- The original scale-l exponential kernel computes the value at zero
    of the genuine primitive representative, not an arbitrary point value. -/
theorem traceAtScale_eq_primitive_origin {u g : ℝ → E} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) {c : E}
    (hc : u =ᵐ[volume] fun x => c + ∫ r in (0:ℝ)..x, g r)
    {l : ℝ} (hl : 0 < l) : traceAtScale l u g = c := by
  let P (x : ℝ) := ∫ r in (0:ℝ)..x, g r
  have hE := even_primitive_integrable hu hc hl
  have hO := kernel_pairing_integrable (odd_memLp hl) hg
  have hPos := positive_laplace_of_ae_primitive hu hg hc hl
  have hNeg := negative_laplace_of_ae_primitive hu hg hc hl
  have hEneg : EqOn (fun x => evenKernel l x • P x)
      (fun x => Real.exp (l*x) • P x) (Iic 0) := by
    intro x hx
    simp [evenKernel,abs_of_nonpos (show x ≤ 0 from hx)]
  have hEpos : EqOn (fun x => evenKernel l x • P x)
      (fun x => Real.exp (-l*x) • P x) (Ioi 0) := by
    intro x hx
    simp [evenKernel,abs_of_pos (show 0 < x from hx)]
  have hOneg : EqOn (fun x => oddKernel l x • g x)
      (fun x => -(Real.exp (l*x) • g x)) (Iic 0) := by
    intro x hx
    have hx' : x ≤ 0 := hx
    simp [oddKernel,hx',evenKernel,abs_of_nonpos hx']
  have hOpos : EqOn (fun x => oddKernel l x • g x)
      (fun x => Real.exp (-l*x) • g x) (Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    simp [oddKernel,not_le.mpr hx',evenKernel,abs_of_pos hx']
  have hEq : l • (∫ x, evenKernel l x • P x) = ∫ x, oddKernel l x • g x := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ)) hE.integrableOn hE.integrableOn,
      ← intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ)) hO.integrableOn hO.integrableOn,
      setIntegral_congr_fun measurableSet_Iic hEneg,
      setIntegral_congr_fun measurableSet_Ioi hEpos,
      setIntegral_congr_fun measurableSet_Iic hOneg,
      setIntegral_congr_fun measurableSet_Ioi hOpos,
      smul_add, integral_neg]
    exact congrArg₂ (· + ·) hNeg hPos
  have hmass : (∫ x, evenKernel l x) = 2/l := by
    simpa only [ContactWitness.density_eq,evenKernel] using ContactWitness.profile_mass hl
  have hKC := (ContactWitness.density_integrable hl).smul_const c
  rw [traceAtScale]
  have heen : (∫ x, evenKernel l x • u x) = (∫ x, evenKernel l x • c) +
      (∫ x, evenKernel l x • P x) := by
    rw [integral_congr_ae (hc.mono (fun x hx => congrArg (evenKernel l x • ·) hx))]
    simp only [smul_add]
    exact integral_add hKC hE
  rw [heen, smul_add, hEq, add_sub_cancel_right, integral_smul_const, hmass, smul_smul, smul_smul]
  rw [show (1 / 2 : ℝ) * l * (2/l) = 1 by field_simp [hl.ne'] ]
  exact one_smul ℝ c

open ManyBodyCoordinates CartesianWeak SpectatorProjection RelativeFiber

/-- Actual Cartesian zero contact implies vanishing inverse-square
    normalized mass on the shrinking relative wall strips. -/
theorem cartesian_zero_trace_strip_tendsto {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u g : Cartesian (n+2) → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : IsDirectionalWeak (relativeDirection i j) u g)
    (hz : cartesianTrace i j u g =ᵐ[volume] 0)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k =>
      (∫ v in univ ×ˢ Icc (-a k) (a k), ‖u ((toRelative i j).symm v)‖^2
        ∂(volume.prod volume)) / (a k)^2) atTop (𝓝 0) := by
  let U := u ∘ (toRelative i j).symm
  let G := g ∘ (toRelative i j).symm
  have hU : MemLp U 2 (volume.prod volume) := hu.comp_measurePreserving (fromRelative_volume i j)
  have hG : MemLp G 2 (volume.prod volume) := hg.comp_measurePreserving (fromRelative_volume i j)
  apply RelativeStrip.normalized_product_primitive_strip_tendsto hU hG _ ha ht
  filter_upwards [cartesian_ae_fiber_primitive i j hu hg hw,hz,
    (hU.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).prod_right_ae,
    (hG.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).prod_right_ae,
    hU.aestronglyMeasurable.prodMk_left,hG.aestronglyMeasurable.prodMk_left]
    with w hP hzero hui hgi hum hgm
  obtain ⟨c,hc⟩ := hP
  have he := traceAtScale_eq_primitive_origin
    ((memLp_two_iff_integrable_sq_norm hum).2 hui)
    ((memLp_two_iff_integrable_sq_norm hgm).2 hgi) hc (l := 1) zero_lt_one
  have hc0 : c = 0 := he.symm.trans hzero
  simpa only [hc0,zero_add] using hc

end MaYang.PrimitiveLaplace
