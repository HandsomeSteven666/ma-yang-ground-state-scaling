import MaYang.GateEstimate
import MaYang.WeakMultiplier
import MaYang.PrimitiveLaplace

/-! An even smooth cutoff for a physical coincidence wall. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace MaYang.WallGate
open ManyBodyCoordinates GateEstimate

noncomputable def shape (t : ℝ) : ℝ :=
  Real.smoothTransition (t - 1) + Real.smoothTransition (-t - 1)

theorem shape_contDiff : ContDiff ℝ 1 shape := by
  unfold shape
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const))

theorem shape_even (t : ℝ) : shape (-t) = shape t := by
  simp [shape, add_comm]

theorem shape_zero {t : ℝ} (h : |t| ≤ 1) : shape t = 0 := by
  have ht := abs_le.mp h
  simp [shape, Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show -t - 1 ≤ 0 by linarith)]

theorem shape_one {t : ℝ} (h : 2 ≤ |t|) : shape t = 1 := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht] at h
    simp [shape, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t - 1 ≤ 0 by linarith)]
  · rw [← shape_even t]
    rw [abs_of_neg (lt_of_not_ge ht)] at h
    simp [shape, Real.smoothTransition.one_of_one_le (show 1 ≤ -t - 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]

theorem shape_bounds (t : ℝ) : 0 ≤ shape t ∧ shape t ≤ 1 := by
  by_cases ht : 0 ≤ t
  · simpa [shape, Real.smoothTransition.zero_of_nonpos (show -t - 1 ≤ 0 by linarith)] using
      And.intro (Real.smoothTransition.nonneg (t - 1)) (Real.smoothTransition.le_one (t - 1))
  · simpa [shape, Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)] using
      And.intro (Real.smoothTransition.nonneg (-t - 1)) (Real.smoothTransition.le_one (-t - 1))

theorem shape_deriv_zero {t : ℝ} (ht : 2 < |t|) : deriv shape t = 0 := by
  have h : shape =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with x hx
    exact shape_one (le_of_lt hx)
  rw [h.deriv_eq, deriv_const]

theorem shape_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖deriv shape t‖ ≤ C := by
  have hc := (contDiff_one_iff_deriv.1 shape_contDiff).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-2:ℝ) 2) hc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun t => ?_⟩
  by_cases h : |t| ≤ 2
  · exact (hC t (abs_le.mp h)).trans (le_max_right _ _)
  · simp [shape_deriv_zero (lt_of_not_ge h), le_max_left]

noncomputable def factor {N : ℕ} (i j : Fin N) (a : ℝ) (x : Cartesian N) : ℝ :=
  shape (a⁻¹ * gapCL i j x)

theorem factor_contDiff {N : ℕ} (i j : Fin N) (a : ℝ) :
    ContDiff ℝ 1 (factor i j a) :=
  shape_contDiff.comp (contDiff_const.mul (gapCL i j).contDiff)

theorem factor_deriv {N : ℕ} (i j : Fin N) (a : ℝ) (x v : Cartesian N) :
    fderiv ℝ (factor i j a) x v =
      deriv shape (a⁻¹ * gapCL i j x) * (a⁻¹ * gapCL i j v) := by
  let L : Cartesian N →L[ℝ] ℝ := a⁻¹ • gapCL i j
  have h := ((shape_contDiff.differentiable (by norm_num) (L x)).hasDerivAt.comp_hasFDerivAt
    x L.hasFDerivAt).fderiv
  change fderiv ℝ (factor i j a) x = _ at h
  rw [h]
  simp [L, smul_eq_mul]

theorem factor_deriv_bound {N : ℕ} (i j : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ x v : Cartesian N,
      ‖fderiv ℝ (factor i j a) x v‖ ≤
        if |gapCL i j x| ≤ 2*a then C * ‖v‖ / a else 0 := by
  obtain ⟨D, hD, hbound⟩ := shape_deriv_bound
  refine ⟨2 * D, by positivity, fun a ha x v => ?_⟩
  rw [factor_deriv, norm_mul, norm_mul, Real.norm_eq_abs a⁻¹, abs_of_pos (inv_pos.mpr ha)]
  split_ifs with h
  · calc
      _ ≤ D * (a⁻¹ * (2 * ‖v‖)) :=
        mul_le_mul (hbound _) (mul_le_mul_of_nonneg_left (gapCL_bound i j v) (inv_nonneg.mpr ha.le))
          (by positivity) hD
      _ = _ := by rw [div_eq_mul_inv]; ring
  · have hs : 2 < |a⁻¹ * gapCL i j x| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul, lt_div_iff₀ ha]
      exact lt_of_not_ge h
    rw [shape_deriv_zero hs, norm_zero, zero_mul]


/-- The product-rule term arising from an individual shrinking wall gate
vanishes in the actual zero-contact domain, in every fixed Cartesian direction. -/
theorem factor_error_energy_tendsto {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u g : Cartesian (n+2) → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : CartesianWeak.IsDirectionalWeak (relativeDirection i j) u g)
    (hz : SpectatorProjection.cartesianTrace i j u g =ᵐ[volume] 0)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : Tendsto a atTop (𝓝 0))
    (v : Cartesian (n+2)) :
    Tendsto (fun k => ∫ x, ‖fderiv ℝ (factor i (i.succAbove j) (a k)) x v • u x‖^2)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := factor_deriv_bound i (i.succAbove j)
  let e (k : ℕ) (x : Cartesian (n+2)) := fderiv ℝ (factor i (i.succAbove j) (a k)) x v
  let b (k : ℕ) := 2 * a k
  let D := (2 * C * ‖v‖)^2
  let F := (toRelative i j).symm
  let U := u ∘ F
  let S (k : ℕ) : Set (CartesianWeak.Relative n) := univ ×ˢ Icc (-b k) (b k)
  have hSm (k) : MeasurableSet (S k) := MeasurableSet.univ.prod measurableSet_Icc
  have hF := fromRelative_volume i j
  have hEval (p : CartesianWeak.Relative n) : |gapCL i (i.succAbove j) (F p)| = |p.2| := by
    have hp := congrArg Prod.snd ((toRelative i j).apply_symm_apply p)
    rw [toRelative_apply] at hp
    rw [gapCL_apply, ← abs_neg, neg_sub]
    exact congrArg abs hp
  have hb (k) : 0 < b k := mul_pos (by norm_num) (ha k)
  have hT : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_const_nhds (x := (2:ℝ))).mul ht
  have hlim := PrimitiveLaplace.cartesian_zero_trace_strip_tendsto i j hu hg hw hz hb hT
  have hEn : Integrable (fun p => ‖U p‖^2) (volume.prod volume) :=
    (hu.comp_measurePreserving hF).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hc (k) : Continuous (e k) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((factor_contDiff i (i.succAbove j) (a k)).continuous_fderiv (by norm_num))
  have he (k) : MemLp (fun x => e k x • u x) 2 volume := by
    apply hu.of_le_mul (c := C * ‖v‖ / a k)
      ((hc k).aestronglyMeasurable.smul hu.aestronglyMeasurable)
    filter_upwards with x
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h := hB (a k) (ha k) x v
    split_ifs at h
    · exact h
    · exact h.trans (div_nonneg (mul_nonneg hC (norm_nonneg _)) (ha k).le)
  have hupper (k) :
      (∫ x, ‖e k x • u x‖^2) ≤ D *
        ((∫ p in S k, ‖U p‖^2 ∂(volume.prod volume)) / (b k)^2) := by
    rw [← hF.integral_comp' (fun x => ‖e k x • u x‖^2)]
    let A := D / (b k)^2
    have hEq : D * ((∫ p in S k, ‖U p‖^2 ∂(volume.prod volume)) / (b k)^2) =
        ∫ p, (S k).indicator (fun p => A * ‖U p‖^2) p ∂(volume.prod volume) := by
      rw [integral_indicator (hSm k), integral_const_mul]
      dsimp [A]
      ring
    rw [hEq]
    apply integral_mono_ae
      (((he k).comp_measurePreserving hF).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
      ((hEn.const_mul A).indicator (hSm k))
    filter_upwards with p
    have h := hB (a k) (ha k) (F p) v
    rw [hEval] at h
    change ‖e k (F p) • U p‖^2 ≤ _
    rw [norm_smul, mul_pow]
    have hA : A = (C * ‖v‖ / a k)^2 := by
      dsimp [A,D,b]
      field_simp [(ha k).ne']
      ring
    by_cases hp : p ∈ S k
    · have hp' : |p.2| ≤ 2 * a k := abs_le.mpr hp.2
      rw [if_pos hp'] at h
      rw [indicator_of_mem hp, hA]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)
    · have hp' : ¬ |p.2| ≤ 2 * a k := fun h => hp ⟨mem_univ _, abs_le.mp h⟩
      rw [if_neg hp'] at h
      rw [indicator_of_not_mem hp, le_antisymm h (norm_nonneg _), zero_pow (by norm_num), zero_mul]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    _ (fun k => integral_nonneg (fun _ => sq_nonneg _)) hupper
  simpa only [mul_zero] using (tendsto_const_nhds (x := D)).mul hlim


theorem factor_bounds {N : ℕ} (i j : Fin N) (a : ℝ) (x : Cartesian N) :
    0 ≤ factor i j a x ∧ factor i j a x ≤ 1 := shape_bounds _

theorem factor_swap {N : ℕ} (i j : Fin N) (a : ℝ) (x : Cartesian N) :
    factor j i a x = factor i j a x := by
  have h : gapCL j i x = -gapCL i j x := by simp [gapCL_apply]
  simp [factor, h, shape_even]

theorem factor_eq_zero {N : ℕ} (i j : Fin N) {a : ℝ} (ha : 0 < a)
    {x : Cartesian N} (hx : |gapCL i j x| ≤ a) : factor i j a x = 0 := by
  apply shape_zero
  rwa [abs_mul, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul, div_le_iff₀ ha, one_mul]

theorem factor_eq_one {N : ℕ} (i j : Fin N) {a : ℝ} (ha : 0 < a)
    {x : Cartesian N} (hx : 2*a ≤ |gapCL i j x|) : factor i j a x = 1 := by
  apply shape_one
  rwa [abs_mul, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul, le_div_iff₀ ha]

/-- The old state, weak slope, and trap factors can all use this same L²
convergence lemma. It only requires that the two coordinates are distinct. -/
theorem factor_old_energy_tendsto {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    {z : Cartesian N → ℂ} (hz : MemLp z 2 volume)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖(factor i j (a k) x - 1) • z x‖^2) atTop (𝓝 0) := by
  let E (k : ℕ) (x : Cartesian N) := (factor i j (a k) x - 1) • z x
  have hZ := hz.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hm (k) : AEStronglyMeasurable (E k) volume :=
    ((factor_contDiff i j (a k)).continuous.sub continuous_const).aestronglyMeasurable.smul
      hz.aestronglyMeasurable
  have hb : Tendsto (fun k => 2 * a k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ht
  have H : Tendsto (fun k => ∫ x, ‖E k x‖^2) atTop (𝓝 (∫ _x : Cartesian N, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖z x‖^2)
    · exact fun k => (hm k).norm.pow 2
    · exact hZ
    · intro k
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul]
      have h := factor_bounds i j (a k) x
      have h1 : ‖factor i j (a k) x - 1‖ ≤ 1 :=
        abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      apply pow_le_pow_left₀ (by positivity) _ _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (z x))
    · filter_upwards [ae_injective_coordinates (I := Fin N)] with x hx
      have hgap : 0 < |gapCL i j x| :=
        abs_pos.mpr (by simpa [gapCL_apply, sub_eq_zero] using (fun h => hij (hx h.symm) : x j ≠ x i))
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [hb.eventually (Iio_mem_nhds hgap)] with k hk
      simp [E, factor_eq_one i j (ha k) (le_of_lt hk)]
  simpa [E] using H

end MaYang.WallGate
