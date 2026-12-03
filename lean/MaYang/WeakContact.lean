import MaYang.ContactWitness

/-! Exponential-kernel construction of the candidate trace for an L²
relative state and its L² derivative, with arbitrary complete spectator
space. The quantitative bounds below only require the two L² conditions. -/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MaYang.WeakContact

section HilbertEstimate

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem l2_real_inner {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    @inner ℝ _ _ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hfx hgx
  rw [hfx,hgx]
  simp [real_inner_comm, mul_comm]

private theorem l2_real_norm_sq {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2_real_inner hf hf]
  simp_rw [pow_two]

private theorem product_integrable {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ :=
  hf.integrable_mul hg

/-- For any real L² kernel and complete real normed spectator space,
Bochner pairing is controlled by the product of the squared L² energies. -/
theorem kernel_pairing_sq {k : X → ℝ} {u : X → H}
    (hk : MemLp k 2 μ) (hu : MemLp u 2 μ) :
    ‖∫ x, k x • u x ∂μ‖ ^ 2 ≤
      (∫ x, k x ^ 2 ∂μ) * (∫ x, ‖u x‖ ^ 2 ∂μ) := by
  have hk' : MemLp (fun x => |k x|) 2 μ := by simpa only [Real.norm_eq_abs] using hk.norm
  have h := real_inner_le_norm (hk'.toLp (fun x => |k x|)) (hu.norm.toLp (fun x => ‖u x‖))
  rw [l2_real_inner hk' hu.norm] at h
  have hh : ‖∫ x, k x • u x ∂μ‖ ≤ ∫ x, |k x| * ‖u x‖ ∂μ := by
    simpa only [norm_smul, Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ) (fun x => k x • u x))
  calc
    _ ≤ (‖hk'.toLp (fun x => |k x|)‖ * ‖hu.norm.toLp (fun x => ‖u x‖)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hh.trans h) _
    _ = _ := by rw [mul_pow, l2_real_norm_sq hk', l2_real_norm_sq hu.norm]
                simp_rw [sq_abs]

theorem kernel_pairing_integrable {k : X → ℝ} {u : X → H}
    (hk : MemLp k 2 μ) (hu : MemLp u 2 μ) : Integrable (fun x => k x • u x) μ := by
  apply Integrable.mono' (product_integrable hk.norm hu.norm)
    (hk.aestronglyMeasurable.smul hu.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => by rw [norm_smul])

end HilbertEstimate

noncomputable def evenKernel (l x : ℝ) : ℝ := Real.exp (-l * |x|)

noncomputable def oddKernel (l x : ℝ) : ℝ :=
  if x ≤ 0 then -evenKernel l x else evenKernel l x

theorem even_continuous (l : ℝ) : Continuous (evenKernel l) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_abs)

theorem odd_measurable (l : ℝ) : Measurable (oddKernel l) :=
  Measurable.piecewise measurableSet_Iic
    ((even_continuous l).neg.measurable) ((even_continuous l).measurable)

theorem even_sq (l x : ℝ) : evenKernel l x ^ 2 = Real.exp (-(2*l) * |x|) := by
  rw [evenKernel, pow_two, ← Real.exp_add]
  congr 1
  ring

theorem odd_sq (l x : ℝ) : oddKernel l x ^ 2 = evenKernel l x ^ 2 := by
  unfold oddKernel
  split <;> simp

theorem even_memLp {l : ℝ} (hl : 0 < l) : MemLp (evenKernel l) 2 volume := by
  apply (memLp_two_iff_integrable_sq (even_continuous l).aestronglyMeasurable).2
  simp_rw [even_sq]
  exact ContactWitness.density_integrable (by linarith)

theorem odd_memLp {l : ℝ} (hl : 0 < l) : MemLp (oddKernel l) 2 volume := by
  apply (memLp_two_iff_integrable_sq (odd_measurable l).aestronglyMeasurable).2
  simp_rw [odd_sq]
  exact (even_memLp hl).integrable_sq

theorem even_mass {l : ℝ} (hl : 0 < l) : (∫ x, evenKernel l x ^ 2) = 1/l := by
  simp_rw [even_sq, ← ContactWitness.density_eq]
  rw [ContactWitness.profile_mass (by linarith : 0 < 2*l)]
  ring

theorem odd_mass {l : ℝ} (hl : 0 < l) : (∫ x, oddKernel l x ^ 2) = 1/l := by
  simp_rw [odd_sq]
  exact even_mass hl

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A candidate contact trace. No representative values at zero enter
the construction. -/
noncomputable def traceAtScale (l : ℝ) (u g : ℝ → H) : H :=
  (1 / 2 : ℝ) • (l • (∫ x, evenKernel l x • u x) - ∫ x, oddKernel l x • g x)

theorem traceAtScale_bound {l : ℝ} (hl : 0 < l) {u g : ℝ → H}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) :
    ‖traceAtScale l u g‖ ^ 2 ≤ (1/(2*l)) * (∫ x, ‖g x‖ ^ 2) +
      (l/2) * (∫ x, ‖u x‖ ^ 2) := by
  have hU := kernel_pairing_sq (even_memLp hl) hu
  have hG := kernel_pairing_sq (odd_memLp hl) hg
  rw [even_mass hl] at hU
  rw [odd_mass hl] at hG
  let U := ∫ x, evenKernel l x • u x
  let G := ∫ x, oddKernel l x • g x
  have hh : ‖l • U - G‖ ≤ l * ‖U‖ + ‖G‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hl] using norm_sub_le (l • U) G
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [traceAtScale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)), mul_pow]
  change (1/2 : ℝ)^2 * ‖l • U - G‖ ^ 2 ≤ _
  calc
    _ ≤ (1/2 : ℝ)^2 * (l * ‖U‖ + ‖G‖)^2 := by gcongr
    _ ≤ (l^2 * ‖U‖^2 + ‖G‖^2) / 2 := by nlinarith [sq_nonneg (l * ‖U‖ - ‖G‖)]
    _ ≤ _ := by
      change ‖U‖ ^ 2 ≤ _ at hU
      change ‖G‖ ^ 2 ≤ _ at hG
      calc
        _ ≤ (l^2 * (1/l * (∫ x, ‖u x‖ ^ 2)) + 1/l * (∫ x, ‖g x‖ ^ 2)) / 2 := by
          gcongr
        _ = _ := by field_simp; ring


theorem traceAtScale_congr_ae {u u' g g' : ℝ → H} (l : ℝ)
    (hu : u =ᵐ[volume] u') (hg : g =ᵐ[volume] g') :
    traceAtScale l u g = traceAtScale l u' g' := by
  rw [traceAtScale, traceAtScale,
    integral_congr_ae (hu.mono (fun x hx => congrArg (evenKernel l x • ·) hx)),
    integral_congr_ae (hg.mono (fun x hx => congrArg (oddKernel l x • ·) hx))]

theorem relative_lower_at_scale {a : ℝ} (ha : 0 < a) {u g : ℝ → H}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) :
    -(a^2/4) * (∫ x, ‖u x‖^2) ≤
      (∫ x, ‖g x‖^2) - a * ‖traceAtScale (a/2) u g‖^2 := by
  have h := mul_le_mul_of_nonneg_left (traceAtScale_bound (half_pos ha) hu hg) ha.le
  have hcoef : a * (1/(2*(a/2))) = 1 := by field_simp
  rw [mul_add, ← mul_assoc, hcoef, one_mul, ← mul_assoc] at h
  nlinarith only [h]

/-- The two jumps cancel: the difference of signed kernels really is a
continuously differentiable scalar test on the whole line. -/
theorem odd_difference_derivative (l m x : ℝ) :
    HasDerivAt (fun y => oddKernel l y - oddKernel m y)
      (-l * evenKernel l x + m * evenKernel m x) x := by
  let f := fun y => oddKernel l y - oddKernel m y
  have leftD (j y : ℝ) : HasDerivAt (fun y => -Real.exp (j*y)) (-j * Real.exp (j*y)) y := by
    simpa [mul_comm] using (((hasDerivAt_id' y).const_mul j).exp).neg
  have rightD (j y : ℝ) : HasDerivAt (fun y => Real.exp (-j*y)) (-j * Real.exp (-j*y)) y := by
    simpa [mul_comm] using ((hasDerivAt_id' y).const_mul (-j)).exp
  have hl (y : ℝ) (hy : y ∈ Iic 0) :
      f y = -Real.exp (l*y) - -Real.exp (m*y) := by
    have hn := mem_Iic.mp hy
    simp [f, oddKernel, evenKernel, hn, abs_of_nonpos hn]
  have hr (y : ℝ) (hy : y ∈ Ici 0) :
      f y = Real.exp (-l*y) - Real.exp (-m*y) := by
    have hp := mem_Ici.mp hy
    rcases eq_or_lt_of_le hp with he | hpos
    · subst y
      simp [f, oddKernel, evenKernel]
    · simp [f, oddKernel, evenKernel, not_le_of_gt hpos, abs_of_nonneg hp]
  have L (hy : x ∈ Iic 0) : HasDerivWithinAt f
      (-l * evenKernel l x + m * evenKernel m x) (Iic 0) x := by
    refine ((((leftD l x).sub (leftD m x)).hasDerivWithinAt).congr_of_mem hl hy).congr_deriv ?_
    simp [evenKernel, abs_of_nonpos (mem_Iic.mp hy), sub_eq_add_neg]
  have R (hy : x ∈ Ici 0) : HasDerivWithinAt f
      (-l * evenKernel l x + m * evenKernel m x) (Ici 0) x := by
    refine ((((rightD l x).sub (rightD m x)).hasDerivWithinAt).congr_of_mem hr hy).congr_deriv ?_
    simp [evenKernel, abs_of_nonneg (mem_Ici.mp hy), sub_eq_add_neg]
  rcases lt_trichotomy x 0 with hn | he | hp
  · exact (L hn.le).hasDerivAt (Iic_mem_nhds hn)
  · subst x
    apply ((L (mem_Iic.mpr le_rfl)).union (R (mem_Ici.mpr le_rfl))).hasDerivAt
    rw [Iic_union_Ici]
    exact Filter.univ_mem
  · exact (R hp.le).hasDerivAt (Ici_mem_nhds hp)

theorem odd_difference_continuous_derivative (l m : ℝ) :
    Continuous (fun x => -l * evenKernel l x + m * evenKernel m x) :=
  (continuous_const.mul (even_continuous l)).add (continuous_const.mul (even_continuous m))

section ScaleComparison

/-- If the weak derivative identity is known for the displayed C¹
difference test, the two scales agree. This theorem does not assert
that testing on compact support already allows the noncompact test. -/
theorem traceAtScale_eq_of_difference_test {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    {u g : ℝ → H} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (htest : (∫ x, (oddKernel l x - oddKernel m x) • g x) =
      ∫ x, (l * evenKernel l x - m * evenKernel m x) • u x) :
    traceAtScale l u g = traceAtScale m u g := by
  have hU (j : ℝ) (hj : 0 < j) := kernel_pairing_integrable (even_memLp hj) hu
  have hG (j : ℝ) (hj : 0 < j) := kernel_pairing_integrable (odd_memLp hj) hg
  have hG' : (∫ x, (oddKernel l x - oddKernel m x) • g x) =
      (∫ x, oddKernel l x • g x) - (∫ x, oddKernel m x • g x) := by
    simp_rw [sub_smul]
    exact integral_sub (hG l hl) (hG m hm)
  have hU' : (∫ x, (l * evenKernel l x - m * evenKernel m x) • u x) =
      l • (∫ x, evenKernel l x • u x) - m • (∫ x, evenKernel m x • u x) := by
    simp_rw [sub_smul, mul_smul]
    rw [integral_sub
      (show Integrable (fun x => l • (evenKernel l x • u x)) volume from (hU l hl).smul l)
      (show Integrable (fun x => m • (evenKernel m x • u x)) volume from (hU m hm).smul m),
      integral_smul, integral_smul]
  rw [hG',hU'] at htest
  simp only [traceAtScale]
  congr 1
  rw [sub_eq_iff_eq_add.mp htest]
  abel

end ScaleComparison

theorem candidate_recovers_dimer {l a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    traceAtScale l (ContactWitness.profile a) (ContactWitness.slope a) =
      ContactWitness.profile a 0 := by
  have hmass : (∫ x, evenKernel (l + a/2) x) = 2 / (l+a/2) := by
    simp_rw [evenKernel, ← ContactWitness.density_eq]
    exact ContactWitness.profile_mass (by linarith)
  have hU (x : ℝ) :
      evenKernel l x • ContactWitness.profile a x = (evenKernel (l+a/2) x : ℂ) := by
    simp only [ContactWitness.profile, Complex.real_smul, evenKernel, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2
    ring
  have hG (x : ℝ) :
      oddKernel l x • ContactWitness.slope a x =
        -((a/2) * evenKernel (l+a/2) x : ℝ) := by
    by_cases hx : x ≤ 0 <;>
      simp [oddKernel, ContactWitness.slope, hx, Complex.real_smul, ← mul_assoc] at *
    · simpa [Complex.real_smul, neg_mul, mul_comm, mul_left_comm, mul_assoc] using
        congrArg (fun z : ℂ => -(↑(a/2 : ℝ)) * z) (hU x)
    · simpa [Complex.real_smul, neg_mul, mul_comm, mul_left_comm, mul_assoc] using
        congrArg (fun z : ℂ => -(↑(a/2 : ℝ)) * z) (hU x)
  have hf : l+a/2 ≠ 0 := (by linarith : 0 < l+a/2).ne'
  rw [traceAtScale]
  simp only [hU,hG,integral_complex_ofReal, integral_neg, integral_const_mul, hmass,
    ContactWitness.profile_zero, Complex.real_smul]
  norm_cast
  field_simp
  all_goals ring

/-- On the actual compactly supported C¹ core the kernel construction
recovers the evaluation on the contact wall, with no extra factor. -/
theorem traceAtScale_eq_eval_smooth [CompleteSpace H] (l : ℝ) {u g : ℝ → H}
    (hd : ∀ x, HasDerivAt u (g x) x) (hg : Continuous g) (hc : HasCompactSupport u) :
    traceAtScale l u g = u 0 := by
  obtain ⟨a,b,hab⟩ := bddBelow_bddAbove_iff_subset_Icc.mp ⟨hc.bddBelow,hc.bddAbove⟩
  let L := min (-1) (a-1)
  let R := max 1 (b+1)
  have hL : L < a := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hR : b < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hL0 : L ≤ 0 := (min_le_left _ _).trans (by norm_num)
  have h0R : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hts : tsupport u ⊆ Ioc L R := fun _ hx =>
    ⟨hL.trans_le (hab hx).1, (hab hx).2.trans hR.le⟩
  have hsu : Function.support u ⊆ Ioc L R := subset_closure.trans hts
  have hsg : Function.support g ⊆ Ioc L R := by
    have h : g = deriv u := funext fun x => (hd x).deriv.symm
    exact (h ▸ support_deriv_subset).trans hts
  have huL : u L = 0 := by
    by_contra h
    exact (not_le_of_gt hL) (hab (subset_closure h)).1
  have huR : u R = 0 := by
    by_contra h
    exact (not_le_of_gt hR) (hab (subset_closure h)).2
  let F : ℝ → H := fun x => evenKernel l x • u x
  let K : ℝ → H := fun x => oddKernel l x • g x
  let W : ℝ → H := fun x => l • F x - K x
  have hsF : Function.support F ⊆ Function.support u :=
    fun x hx hu => hx (by simp [F,hu])
  have hsK : Function.support K ⊆ Function.support g :=
    fun x hx hu => hx (by simp [K,hu])
  have hsW : Function.support W ⊆ Ioc L R := by
    intro x hx
    by_contra hn
    have hf : F x = 0 := by
      by_contra h
      exact hn (hsu (hsF h))
    have hk : K x = 0 := by
      by_contra h
      exact hn (hsg (hsK h))
    exact hx (by simp [W,hf,hk])
  have hu : Continuous u := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hiF : Integrable F :=
    ((even_continuous l).smul hu).integrable_of_hasCompactSupport (hc.mono' (hsF.trans subset_closure))
  have hiK : Integrable K := by
    have hcG : HasCompactSupport g := by
      have h : g = deriv u := funext fun x => (hd x).deriv.symm
      exact h ▸ hc.mono' support_deriv_subset
    let f : ℝ → H := fun x => evenKernel l x • g x
    have hif : Integrable f :=
      ((even_continuous l).smul hg).integrable_of_hasCompactSupport
        (hcG.mono' (fun x hx => subset_closure (fun h => hx (by simp [f,h]))))
    refine hif.norm.mono' ((odd_measurable l).aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (fun x => by unfold K oddKernel; split <;> simp [f, neg_smul])
  have hWl (x : ℝ) (hx : x ≤ 0) :
      W x = (l * Real.exp (l*x)) • u x + Real.exp (l*x) • g x := by
    simp [W,F,K,oddKernel,evenKernel,hx,abs_of_nonpos hx,neg_smul,mul_smul,sub_eq_add_neg]
  have hWr (x : ℝ) (hx : 0 < x) :
      W x = -((-l * Real.exp (-l*x)) • u x + Real.exp (-l*x) • g x) := by
    simp [W,F,K,oddKernel,evenKernel,not_le_of_gt hx,abs_of_pos hx,mul_smul,neg_smul,sub_eq_add_neg,add_comm]
  have hPart (j x : ℝ) :
      HasDerivAt (fun t => Real.exp (j*t) • u t)
          ((j * Real.exp (j*x)) • u x + Real.exp (j*x) • g x) x := by
    have hder := (((hasDerivAt_id' x).const_mul j).exp).smul (hd x)
    simpa [mul_comm,add_comm] using hder
  have hiW : Integrable W := ((hiF.smul l).sub hiK)
  have hLeft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL0
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hu).continuousOn)
    (fun x (hx : x ∈ Ioo L 0) => (hPart l x).congr_deriv (hWl x hx.2.le).symm)
    (hiW.intervalIntegrable (a := L) (b := 0))
  have hRight := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0R
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hu).neg).continuousOn)
    (fun x (hx : x ∈ Ioo 0 R) => ((hPart (-l) x).neg).congr_deriv (hWr x hx.1).symm)
    (hiW.intervalIntegrable (a := 0) (b := R))
  simp [huL] at hLeft
  simp [huR] at hRight
  change (1/2 : ℝ) • (l • (∫ x, F x) - ∫ x, K x) = u 0
  have he : (∫ x, W x) = l • (∫ x, F x) - ∫ x, K x := by
    change (∫ x, l • F x - K x) = _
    rw [integral_sub
      (show Integrable (fun x => l • F x) volume from hiF.smul l) hiK, integral_smul]
  rw [← he, ← intervalIntegral.integral_eq_integral_of_support_subset hsW,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hiW.intervalIntegrable (a := L) (b := 0)) (hiW.intervalIntegrable (a := 0) (b := R)),
    hLeft,hRight, ← two_smul ℝ, smul_smul]
  norm_num
end MaYang.WeakContact
