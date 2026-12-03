import MaYang.DirichletSineUpper

/-! Explicit 1D C¹ periodic IMS partition of unity `χ_ε` with support strictly inside
`(-ε, 1 + ε)`, exact quadratic partition `∑_j χ_ε(u - j)² = 1`, uniform derivative
bound `∑_j χ'_ε(u - j)² ≤ C / ε²`, exact quartic shift average `q_ε ∈ [1 - ε, 1]`,
and the elementary 1D Dirichlet Poincaré bound `(1/2) ∫ |f'|² ≥ (π²/6L²) ∫ |f|²`. -/

open Set MeasureTheory Filter Function
open scoped BigOperators ContDiff Topology Interval

namespace MaYang.IMSPartition

open DirichletSineUpper

/-- Mother C¹ cutoff supported in `[-ε/2, 1 + ε/2] ⊂ (-ε, 1 + ε)` for `0 < ε < 1/4`. -/
noncomputable def chi (ε u : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * ramp ((u + ε / 2) / ε)) *
    Real.cos ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε))

noncomputable def chiDeriv (ε u : ℝ) : ℝ :=
  Real.cos ((Real.pi / 2) * ramp ((u + ε / 2) / ε)) *
      ((Real.pi / 2) * (rampDeriv ((u + ε / 2) / ε) * ε⁻¹)) *
      Real.cos ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε)) +
    Real.sin ((Real.pi / 2) * ramp ((u + ε / 2) / ε)) *
      (-(Real.sin ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε))) *
        ((Real.pi / 2) * (rampDeriv ((u - (1 - ε / 2)) / ε) * ε⁻¹)))

theorem hasDerivAt_chi (ε u : ℝ) :
    HasDerivAt (chi ε) (chiDeriv ε u) u := by
  have h1 : HasDerivAt (fun x => (x + ε / 2) / ε) ε⁻¹ u := by
    have := ((hasDerivAt_id u).add_const (ε / 2)).div_const ε
    simpa [one_div] using this
  have h2 : HasDerivAt (fun x => (x - (1 - ε / 2)) / ε) ε⁻¹ u := by
    have := ((hasDerivAt_id u).sub_const (1 - ε / 2)).div_const ε
    simpa [one_div] using this
  have hr1 : HasDerivAt (fun x => (Real.pi / 2) * ramp ((x + ε / 2) / ε))
      ((Real.pi / 2) * (rampDeriv ((u + ε / 2) / ε) * ε⁻¹)) u :=
    ((hasDerivAt_ramp _).comp u h1).const_mul (Real.pi / 2)
  have hr2 : HasDerivAt (fun x => (Real.pi / 2) * ramp ((x - (1 - ε / 2)) / ε))
      ((Real.pi / 2) * (rampDeriv ((u - (1 - ε / 2)) / ε) * ε⁻¹)) u :=
    ((hasDerivAt_ramp _).comp u h2).const_mul (Real.pi / 2)
  have hs : HasDerivAt (fun x => Real.sin ((Real.pi / 2) * ramp ((x + ε / 2) / ε)))
      (Real.cos ((Real.pi / 2) * ramp ((u + ε / 2) / ε)) *
        ((Real.pi / 2) * (rampDeriv ((u + ε / 2) / ε) * ε⁻¹))) u :=
    hr1.sin
  have hc : HasDerivAt (fun x => Real.cos ((Real.pi / 2) * ramp ((x - (1 - ε / 2)) / ε)))
      (-(Real.sin ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε))) *
        ((Real.pi / 2) * (rampDeriv ((u - (1 - ε / 2)) / ε) * ε⁻¹))) u :=
    hr2.cos
  exact hs.mul hc

theorem contDiff_chi (ε : ℝ) : ContDiff ℝ 1 (chi ε) := by
  unfold chi
  have h1 : ContDiff ℝ 1 (fun u : ℝ => (u + ε / 2) / ε) :=
    (contDiff_id.add contDiff_const).div_const ε
  have h2 : ContDiff ℝ 1 (fun u : ℝ => (u - (1 - ε / 2)) / ε) :=
    (contDiff_id.sub contDiff_const).div_const ε
  exact ((Real.contDiff_sin (n := 1)).comp
      (contDiff_const.mul (contDiff_ramp.comp h1))).mul
    ((Real.contDiff_cos (n := 1)).comp
      (contDiff_const.mul (contDiff_ramp.comp h2)))

theorem chi_nonneg {ε : ℝ} (u : ℝ) : 0 ≤ chi ε u := by
  unfold chi
  have h1 : 0 ≤ (Real.pi / 2) * ramp ((u + ε / 2) / ε) :=
    mul_nonneg (by positivity) (ramp_nonneg _)
  have h1' : (Real.pi / 2) * ramp ((u + ε / 2) / ε) ≤ Real.pi := by
    have := ramp_le_one ((u + ε / 2) / ε)
    nlinarith [Real.pi_pos]
  have h2 : -(Real.pi / 2) ≤ (Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε) := by
    have := ramp_nonneg ((u - (1 - ε / 2)) / ε)
    nlinarith [Real.pi_pos]
  have h2' : (Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε) ≤ Real.pi / 2 := by
    have := ramp_le_one ((u - (1 - ε / 2)) / ε)
    nlinarith [Real.pi_pos]
  exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1 h1')
    (Real.cos_nonneg_of_mem_Icc ⟨h2, h2'⟩)

theorem chi_le_one {ε : ℝ} (u : ℝ) : chi ε u ≤ 1 := by
  unfold chi
  have h1 : |Real.sin ((Real.pi / 2) * ramp ((u + ε / 2) / ε))| ≤ 1 :=
    Real.abs_sin_le_one _
  have h2 : |Real.cos ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε))| ≤ 1 :=
    Real.abs_cos_le_one _
  calc
    Real.sin _ * Real.cos _ ≤ |Real.sin _ * Real.cos _| := le_abs_self _
    _ = |Real.sin _| * |Real.cos _| := abs_mul _ _
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem chi_eq_zero_of_le {ε u : ℝ} (hε : 0 < ε) (hu : u ≤ -(ε / 2)) :
    chi ε u = 0 := by
  unfold chi
  have h : (u + ε / 2) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  rw [ramp_eq_zero h, mul_zero, Real.sin_zero, zero_mul]

theorem chi_eq_zero_of_ge {ε u : ℝ} (hε : 0 < ε) (hu : 1 + ε / 2 ≤ u) :
    chi ε u = 0 := by
  unfold chi
  have h : 1 ≤ (u - (1 - ε / 2)) / ε := (one_le_div hε).2 (by linarith)
  rw [ramp_eq_one h, mul_one, Real.cos_pi_div_two, mul_zero]

theorem chi_eq_one_of_mem {ε u : ℝ} (hε : 0 < ε) (h1 : ε / 2 ≤ u) (h2 : u ≤ 1 - ε / 2) :
    chi ε u = 1 := by
  unfold chi
  have ha : 1 ≤ (u + ε / 2) / ε := (one_le_div hε).2 (by linarith)
  have hb : (u - (1 - ε / 2)) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  rw [ramp_eq_one ha, ramp_eq_zero hb, mul_one, mul_zero, Real.sin_pi_div_two, Real.cos_zero,
    mul_one]

theorem chi_eq_sin_of_le {ε u : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (hu : u ≤ ε / 2) :
    chi ε u = Real.sin ((Real.pi / 2) * ramp ((u + ε / 2) / ε)) := by
  unfold chi
  have hb : (u - (1 - ε / 2)) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  rw [ramp_eq_zero hb, mul_zero, Real.cos_zero, mul_one]

theorem chi_eq_cos_of_ge {ε u : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (hu : 1 - ε / 2 ≤ u) :
    chi ε u = Real.cos ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε)) := by
  unfold chi
  have ha : 1 ≤ (u + ε / 2) / ε := (one_le_div hε).2 (by linarith)
  rw [ramp_eq_one ha, mul_one, Real.sin_pi_div_two, one_mul]

theorem tsupport_chi_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (chi ε) ⊆ Ioo (-ε) (1 + ε) := by
  have hsub : tsupport (chi ε) ⊆ Icc (-(ε / 2)) (1 + ε / 2) := by
    refine closure_minimal ?_ isClosed_Icc
    intro u hu
    rw [Function.mem_support] at hu
    by_contra h
    rw [mem_Icc, not_and_or] at h
    rcases h with h1 | h2
    · exact hu (chi_eq_zero_of_le hε (by linarith))
    · exact hu (chi_eq_zero_of_ge hε (by linarith))
  intro u hu
  have h := hsub hu
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem hasCompactSupport_chi {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (chi ε) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun u hu => by
    have := tsupport_chi_subset hε (subset_closure hu)
    exact ⟨this.1.le, this.2.le⟩

theorem chiDeriv_abs_le {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    |chiDeriv ε u| ≤ Real.pi ^ 2 / (2 * ε) := by
  unfold chiDeriv
  have hbound : ∀ x y a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |a * ((Real.pi / 2) * (rampDeriv x * ε⁻¹)) * b| ≤ Real.pi ^ 2 / (4 * ε) := by
    intro x y a b ha hb
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
      abs_of_pos (inv_pos.mpr hε)]
    have hr := rampDeriv_abs_le x
    have h1 : |a| * (Real.pi / 2 * (|rampDeriv x| * ε⁻¹)) * |b| ≤
        1 * (Real.pi / 2 * ((Real.pi / 2) * ε⁻¹)) * 1 := by
      have hmid : Real.pi / 2 * (|rampDeriv x| * ε⁻¹) ≤ Real.pi / 2 * ((Real.pi / 2) * ε⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (inv_nonneg.2 hε.le)) (by positivity)
      have hprod : |a| * (Real.pi / 2 * (|rampDeriv x| * ε⁻¹)) ≤
          1 * (Real.pi / 2 * ((Real.pi / 2) * ε⁻¹)) :=
        mul_le_mul ha hmid (by positivity) zero_le_one
      exact mul_le_mul hprod hb (abs_nonneg b) (by positivity)
    calc
      |a| * (Real.pi / 2 * (|rampDeriv x| * ε⁻¹)) * |b|
          ≤ 1 * (Real.pi / 2 * ((Real.pi / 2) * ε⁻¹)) * 1 := h1
      _ = Real.pi ^ 2 / (4 * ε) := by field_simp [hε.ne']; ring
  have hterm1 := hbound ((u + ε / 2) / ε) 0
    (Real.cos ((Real.pi / 2) * ramp ((u + ε / 2) / ε)))
    (Real.cos ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε)))
    (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have hterm2 : |Real.sin ((Real.pi / 2) * ramp ((u + ε / 2) / ε)) *
      (-(Real.sin ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε))) *
        ((Real.pi / 2) * (rampDeriv ((u - (1 - ε / 2)) / ε) * ε⁻¹)))| ≤ Real.pi ^ 2 / (4 * ε) := by
    have heq : Real.sin ((Real.pi / 2) * ramp ((u + ε / 2) / ε)) *
        (-(Real.sin ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε))) *
          ((Real.pi / 2) * (rampDeriv ((u - (1 - ε / 2)) / ε) * ε⁻¹))) =
        -(Real.sin ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε))) *
          ((Real.pi / 2) * (rampDeriv ((u - (1 - ε / 2)) / ε) * ε⁻¹)) *
          Real.sin ((Real.pi / 2) * ramp ((u + ε / 2) / ε)) := by ring
    rw [heq]
    exact hbound ((u - (1 - ε / 2)) / ε) 0
      (-(Real.sin ((Real.pi / 2) * ramp ((u - (1 - ε / 2)) / ε))))
      (Real.sin ((Real.pi / 2) * ramp ((u + ε / 2) / ε)))
      (by rw [abs_neg]; exact Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  calc
    |chiDeriv ε u| ≤ _ + _ := abs_add_le _ _
    _ ≤ Real.pi ^ 2 / (4 * ε) + Real.pi ^ 2 / (4 * ε) := add_le_add hterm1 hterm2
    _ = Real.pi ^ 2 / (2 * ε) := by ring

theorem chiDeriv_eq_zero_of_outside {ε u : ℝ} (hε : 0 < ε)
    (hu : u ≤ -(ε / 2) ∨ 1 + ε / 2 ≤ u) : chiDeriv ε u = 0 := by
  have hd : deriv (chi ε) u = chiDeriv ε u := (hasDerivAt_chi ε u).deriv
  rw [← hd]
  rcases hu with h1 | h2
  · rcases h1.eq_or_lt with rfl | h1'
    · rw [hd]
      unfold chiDeriv
      have ha : (-(ε / 2) + ε / 2) / ε = 0 := by simp
      rw [ha, ramp_eq_zero le_rfl, mul_zero, Real.sin_zero]
      have hrd : rampDeriv 0 = 0 := by simp [rampDeriv]
      rw [hrd]; ring
    · have hev : chi ε =ᶠ[𝓝 u] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds h1'] with y hy
        exact chi_eq_zero_of_le hε hy.le
      rw [hev.deriv_eq, deriv_const]
  · rcases h2.eq_or_lt with rfl | h2'
    · rw [hd]
      unfold chiDeriv
      have hb : (1 + ε / 2 - (1 - ε / 2)) / ε = 1 := by field_simp [hε.ne']
      rw [hb, ramp_eq_one le_rfl, mul_one, Real.cos_pi_div_two]
      have hrd : rampDeriv 1 = 0 := by simp [rampDeriv]
      rw [hrd]; ring
    · have hev : chi ε =ᶠ[𝓝 u] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [lt_mem_nhds h2'] with y hy
        exact chi_eq_zero_of_ge hε hy.le
      rw [hev.deriv_eq, deriv_const]

/-- Exact finite-sum quadratic partition of unity on any finite window `F : Finset ℤ`
containing `⌊u + ε/2⌋` and `⌊u + ε/2⌋ - 1`. -/
theorem chi_sq_sum_eq_one {ε u : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4)
    {F : Finset ℤ} (hk1 : ⌊u + ε / 2⌋ ∈ F) (hk2 : ⌊u + ε / 2⌋ - 1 ∈ F) :
    (∑ j ∈ F, (chi ε (u - (j : ℝ))) ^ 2) = 1 := by
  let k : ℤ := ⌊u + ε / 2⌋
  have hk_le : (k : ℝ) ≤ u + ε / 2 := Int.floor_le _
  have hk_lt : u + ε / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hzero : ∀ j ∈ F, j ≠ k → j ≠ k - 1 → chi ε (u - (j : ℝ)) = 0 := by
    intro j _ hjk hjk1
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle : j ≤ k - 2 := by omega
      have hcast : (j : ℝ) ≤ (k : ℝ) - 2 := by exact_mod_cast hle
      exact chi_eq_zero_of_ge hε (by linarith)
    · have hge : k + 1 ≤ j := by omega
      have hcast : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hge
      exact chi_eq_zero_of_le hε (by linarith)
  have hpair : (∑ j ∈ F, (chi ε (u - (j : ℝ))) ^ 2) =
      (chi ε (u - (k : ℝ))) ^ 2 + (chi ε (u - ((k - 1 : ℤ) : ℝ))) ^ 2 := by
    have hsub : ({k, k - 1} : Finset ℤ) ⊆ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · have hne : k ≠ k - 1 := by omega
      rw [Finset.sum_pair hne]
    · intro j hj hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hzero j hj hnot.1 hnot.2, zero_pow (by norm_num)]
  rw [hpair]
  by_cases hu : u - (k : ℝ) ≤ ε / 2
  · have h1 : chi ε (u - (k : ℝ)) = Real.sin ((Real.pi / 2) * ramp ((u - (k : ℝ) + ε / 2) / ε)) :=
      chi_eq_sin_of_le hε hε4 hu
    have h2_ge : 1 - ε / 2 ≤ u - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
    have h2 : chi ε (u - ((k - 1 : ℤ) : ℝ)) =
        Real.cos ((Real.pi / 2) * ramp ((u - ((k - 1 : ℤ) : ℝ) - (1 - ε / 2)) / ε)) :=
      chi_eq_cos_of_ge hε hε4 h2_ge
    have harg : u - ((k - 1 : ℤ) : ℝ) - (1 - ε / 2) = u - (k : ℝ) + ε / 2 := by push_cast; ring
    rw [h1, h2, harg, Real.sin_sq_add_cos_sq]
  · push_neg at hu
    have h1 : chi ε (u - (k : ℝ)) = 1 := chi_eq_one_of_mem hε hu.le (by linarith)
    have h2 : chi ε (u - ((k - 1 : ℤ) : ℝ)) = 0 :=
      chi_eq_zero_of_ge hε (by push_cast; linarith)
    rw [h1, h2]; norm_num

/-- Exact vanishing of the IMS cross term `∑_j χ_ε(u - j) χ'_ε(u - j) = 0`. -/
theorem chi_mul_chiDeriv_sum_eq_zero {ε u : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4)
    {F : Finset ℤ} (hwin : ∀ v, |v - u| < 1 / 4 → ⌊v + ε / 2⌋ ∈ F ∧ ⌊v + ε / 2⌋ - 1 ∈ F) :
    (∑ j ∈ F, chi ε (u - (j : ℝ)) * chiDeriv ε (u - (j : ℝ))) = 0 := by
  have hd : HasDerivAt (fun v => ∑ j ∈ F, (chi ε (v - (j : ℝ))) ^ 2)
      (∑ j ∈ F, 2 * chi ε (u - (j : ℝ)) * chiDeriv ε (u - (j : ℝ))) u := by
    have hterm : ∀ j ∈ F, HasDerivAt (fun v => (chi ε (v - (j : ℝ))) ^ 2)
        (2 * chi ε (u - (j : ℝ)) * chiDeriv ε (u - (j : ℝ))) u := by
      intro j _
      have hsub : HasDerivAt (fun v : ℝ => v - (j : ℝ)) 1 u := (hasDerivAt_id u).sub_const _
      have hchi := (hasDerivAt_chi ε (u - (j : ℝ))).comp u hsub
      have hpow := hchi.pow 2
      simpa [mul_one, pow_one, mul_assoc, mul_left_comm, mul_comm] using hpow
    exact HasDerivAt.sum hterm
  have hev : (fun v => ∑ j ∈ F, (chi ε (v - (j : ℝ))) ^ 2) =ᶠ[𝓝 u] (fun _ => (1 : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds u (by norm_num : (0 : ℝ) < 1 / 4)] with v hv
    rw [Metric.mem_ball, Real.dist_eq] at hv
    exact chi_sq_sum_eq_one hε hε4 (hwin v hv).1 (hwin v hv).2
  have hd0 : HasDerivAt (fun v => ∑ j ∈ F, (chi ε (v - (j : ℝ))) ^ 2) 0 u :=
    (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev
  have heq := hd.unique hd0
  rw [show (∑ j ∈ F, 2 * chi ε (u - (j : ℝ)) * chiDeriv ε (u - (j : ℝ))) =
      2 * ∑ j ∈ F, chi ε (u - (j : ℝ)) * chiDeriv ε (u - (j : ℝ)) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring] at heq
  linarith

/-- Uniform IMS derivative-square sum bound: at most 2 translates have nonzero derivative. -/
theorem chiDeriv_sq_sum_le {ε u : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (F : Finset ℤ) :
    (∑ j ∈ F, (chiDeriv ε (u - (j : ℝ))) ^ 2) ≤ Real.pi ^ 4 / (2 * ε ^ 2) := by
  let k : ℤ := ⌊u + ε / 2⌋
  have hk_le : (k : ℝ) ≤ u + ε / 2 := Int.floor_le _
  have hk_lt : u + ε / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hzero : ∀ j ∈ F, j ≠ k → j ≠ k - 1 → chiDeriv ε (u - (j : ℝ)) = 0 := by
    intro j _ hjk hjk1
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle : j ≤ k - 2 := by omega
      have hcast : (j : ℝ) ≤ (k : ℝ) - 2 := by exact_mod_cast hle
      exact chiDeriv_eq_zero_of_outside hε (Or.inr (by linarith))
    · have hge : k + 1 ≤ j := by omega
      have hcast : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hge
      exact chiDeriv_eq_zero_of_outside hε (Or.inl (by linarith))
  have hsub : (∑ j ∈ F, (chiDeriv ε (u - (j : ℝ))) ^ 2) ≤
      (chiDeriv ε (u - (k : ℝ))) ^ 2 + (chiDeriv ε (u - ((k - 1 : ℤ) : ℝ))) ^ 2 := by
    have h1 : (∑ j ∈ F, (chiDeriv ε (u - (j : ℝ))) ^ 2) =
        ∑ j ∈ F ∩ ({k, k - 1} : Finset ℤ), (chiDeriv ε (u - (j : ℝ))) ^ 2 := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
      have hnot' : j ∉ ({k, k - 1} : Finset ℤ) := fun h => hnot (Finset.mem_inter.2 ⟨hj, h⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot'
      rw [hzero j hj hnot'.1 hnot'.2, zero_pow (by norm_num)]
    rw [h1]
    have h2 : (∑ j ∈ F ∩ ({k, k - 1} : Finset ℤ), (chiDeriv ε (u - (j : ℝ))) ^ 2) ≤
        ∑ j ∈ ({k, k - 1} : Finset ℤ), (chiDeriv ε (u - (j : ℝ))) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _
    have hne : k ≠ k - 1 := by omega
    rwa [Finset.sum_pair hne] at h2
  have hsq : ∀ v : ℝ, (chiDeriv ε v) ^ 2 ≤ Real.pi ^ 4 / (4 * ε ^ 2) := by
    intro v
    have h := pow_le_pow_left₀ (abs_nonneg _) (chiDeriv_abs_le hε v) 2
    rw [sq_abs] at h
    calc
      (chiDeriv ε v) ^ 2 ≤ (Real.pi ^ 2 / (2 * ε)) ^ 2 := h
      _ = Real.pi ^ 4 / (4 * ε ^ 2) := by ring
  calc
    (∑ j ∈ F, (chiDeriv ε (u - (j : ℝ))) ^ 2)
        ≤ (chiDeriv ε (u - (k : ℝ))) ^ 2 + (chiDeriv ε (u - ((k - 1 : ℤ) : ℝ))) ^ 2 := hsub
    _ ≤ Real.pi ^ 4 / (4 * ε ^ 2) + Real.pi ^ 4 / (4 * ε ^ 2) := add_le_add (hsq _) (hsq _)
    _ = Real.pi ^ 4 / (2 * ε ^ 2) := by ring

/-- The quartic shift-averaged contact overlap factor `q_ε = ∫ χ_ε(u)^4 du`. -/
noncomputable def quarticFactor (ε : ℝ) : ℝ :=
  ∫ u : ℝ, (chi ε u) ^ 4

theorem chi_pow_four_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun u : ℝ => (chi ε u) ^ 4) volume :=
  ((contDiff_chi ε).continuous.pow 4).integrable_of_hasCompactSupport
    ((hasCompactSupport_chi hε).comp_left (g := fun x : ℝ => x ^ 4) (by norm_num))

theorem quarticFactor_bounds {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    1 - ε ≤ quarticFactor ε ∧ quarticFactor ε ≤ 1 := by
  have hint := chi_pow_four_integrable hε
  constructor
  · calc
      1 - ε = ∫ _ in Icc (ε / 2) (1 - ε / 2), (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      _ = ∫ u in Icc (ε / 2) (1 - ε / 2), (chi ε u) ^ 4 := by
        refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
        rw [chi_eq_one_of_mem hε hu.1 hu.2, one_pow]
      _ ≤ ∫ u : ℝ, (chi ε u) ^ 4 :=
        setIntegral_le_integral hint (Eventually.of_forall fun u => pow_nonneg (chi_nonneg u) 4)
  · have hint2 : Integrable (fun u : ℝ => (chi ε u) ^ 2) volume :=
      ((contDiff_chi ε).continuous.pow 2).integrable_of_hasCompactSupport
        ((hasCompactSupport_chi hε).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
    have h4le2 : quarticFactor ε ≤ ∫ u : ℝ, (chi ε u) ^ 2 := by
      refine integral_mono hint hint2 fun u => ?_
      have h0 : 0 ≤ chi ε u := chi_nonneg u
      have h1 : chi ε u ≤ 1 := chi_le_one u
      have hsq : (chi ε u) ^ 2 ≤ 1 := by nlinarith
      calc
        (chi ε u) ^ 4 = (chi ε u) ^ 2 * (chi ε u) ^ 2 := by ring
        _ ≤ (chi ε u) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (chi ε u) ^ 2 := mul_one _
    let F : Finset ℤ := Finset.Icc (-1) 1
    have hsupp2 : ∀ u : ℝ, u ∉ Ico (-1 : ℝ) 2 → (chi ε u) ^ 2 = 0 := by
      intro u hu
      have hnot : u ∉ Ioo (-ε) (1 + ε) := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
      have hz : chi ε u = 0 := by
        by_contra hne
        exact hnot (tsupport_chi_subset hε (subset_closure (Function.mem_support.2 hne)))
      rw [hz, zero_pow (by norm_num)]
    have hsplit : (∫ u : ℝ, (chi ε u) ^ 2) =
        ∑ j ∈ F, ∫ s in Ico (0 : ℝ) 1, (chi ε (s - (j : ℝ))) ^ 2 := by
      have hI : (∫ u : ℝ, (chi ε u) ^ 2) = ∫ u in Ico (-1 : ℝ) 2, (chi ε u) ^ 2 := by
        rw [← integral_indicator measurableSet_Ico]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ Ico (-1 : ℝ) 2
        · simp [hu]
        · simp [hu, hsupp2 u hu]
      rw [hI]
      have hunion : Ico (-1 : ℝ) 2 = ⋃ j ∈ F, Ico (-(j : ℝ)) (1 - (j : ℝ)) := by
        ext u
        simp only [mem_Ico, mem_iUnion, F, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases ha : u < 0
          · exact ⟨1, ⟨by omega, by omega⟩, by push_cast; linarith, by push_cast; linarith⟩
          · by_cases hb : u < 1
            · exact ⟨0, ⟨by omega, by omega⟩, by push_cast; linarith, by push_cast; linarith⟩
            · exact ⟨-1, ⟨by omega, by omega⟩, by push_cast; linarith, by push_cast; linarith⟩
        · rintro ⟨j, ⟨hj1, hj2⟩, h1, h2⟩
          have hc1 : (-1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          have hc2 : (j : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hj2
          exact ⟨by linarith, by linarith⟩
      have hdisj : Set.PairwiseDisjoint (F : Set ℤ) fun j => Ico (-(j : ℝ)) (1 - (j : ℝ)) := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        intro u hui huj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
          linarith [hui.1, huj.2]
        · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          linarith [huj.1, hui.2]
      rw [hunion, integral_finset_biUnion F (fun _ _ => measurableSet_Ico) hdisj
        (fun _ _ => hint2.integrableOn)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have htr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun u : ℝ => (Ico (-(j : ℝ)) (1 - (j : ℝ))).indicator (fun x => (chi ε x) ^ 2) u) (j : ℝ)
      rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico, ← htr]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Ico (0 : ℝ) 1
      · have hs' : s - (j : ℝ) ∈ Ico (-(j : ℝ)) (1 - (j : ℝ)) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simp [hs, hs']
      · have hs' : s - (j : ℝ) ∉ Ico (-(j : ℝ)) (1 - (j : ℝ)) := fun h =>
          hs ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [hs, hs']
    have hsum1 : (∑ j ∈ F, ∫ s in Ico (0 : ℝ) 1, (chi ε (s - (j : ℝ))) ^ 2) = 1 := by
      rw [← integral_finset_sum F (fun j _ => (hint2.comp_sub_right (j : ℝ)).integrableOn)]
      calc
        (∫ s in Ico (0 : ℝ) 1, ∑ j ∈ F, (chi ε (s - (j : ℝ))) ^ 2)
            = ∫ _ in Ico (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
          have hk0 : 0 ≤ ⌊s + ε / 2⌋ := Int.floor_nonneg.mpr (by linarith [hs.1])
          have hk1 : ⌊s + ε / 2⌋ ≤ 1 := by
            have : s + ε / 2 < (2 : ℤ) := by push_cast; linarith [hs.2]
            have hlt : ⌊s + ε / 2⌋ < 2 := Int.floor_lt.mpr this
            omega
          exact chi_sq_sum_eq_one hε hε4
            (Finset.mem_Icc.2 ⟨by omega, hk1⟩) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        _ = 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico, sub_zero,
            ENNReal.toReal_ofReal zero_le_one]
    linarith [h4le2, hsplit, hsum1]

/-- Exact shift-averaged quartic identity: for any `y ∈ ℝ` and finite window `F = Icc (-R) R`
containing `[y - 3, y + 3]`, `∫_{s ∈ [0,1)} ∑_{j ∈ F} χ_ε(y - s - j)^4 ds = quarticFactor ε`. -/
theorem quartic_shift_average {ε y : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4)
    {R : ℤ} (hyR : |y| + 3 ≤ (R : ℝ)) :
    (∫ s in Ico (0 : ℝ) 1, ∑ j ∈ Finset.Icc (-R) R, (chi ε (y - s - (j : ℝ))) ^ 4) =
      quarticFactor ε := by
  let F : Finset ℤ := Finset.Icc (-R) R
  have hint4 := chi_pow_four_integrable hε
  have hterm_int : ∀ j ∈ F, IntegrableOn (fun s : ℝ => (chi ε (y - s - (j : ℝ))) ^ 4)
      (Ico (0 : ℝ) 1) volume := fun j _ => by
    have heq : (fun s : ℝ => (chi ε (y - s - (j : ℝ))) ^ 4) =
        fun s => (chi ε (-(s - (y - (j : ℝ))))) ^ 4 := by funext s; congr 2; ring
    rw [heq]
    exact ((hint4.comp_neg).comp_sub_right (y - (j : ℝ))).integrableOn
  rw [integral_finset_sum F hterm_int]
  have hshift : ∀ j ∈ F,
      (∫ s in Ico (0 : ℝ) 1, (chi ε (y - s - (j : ℝ))) ^ 4) =
        ∫ u in Ioc (y - (j : ℝ) - 1) (y - (j : ℝ)), (chi ε u) ^ 4 := by
    intro j _
    let f : ℝ → ℝ := fun u => (Ioc (y - (j : ℝ) - 1) (y - (j : ℝ))).indicator
      (fun x => (chi ε x) ^ 4) u
    have h1 := MeasureTheory.integral_sub_left_eq_self f (μ := volume) (y - (j : ℝ))
    rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ioc, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have harg : y - (j : ℝ) - s = y - s - (j : ℝ) := by ring
    by_cases hs : s ∈ Ico (0 : ℝ) 1
    · have hs' : y - (j : ℝ) - s ∈ Ioc (y - (j : ℝ) - 1) (y - (j : ℝ)) :=
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      dsimp only [f]
      rw [indicator_of_mem hs, ← harg, indicator_of_mem hs']
    · have hs' : y - (j : ℝ) - s ∉ Ioc (y - (j : ℝ) - 1) (y - (j : ℝ)) := fun h =>
        hs ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [f, hs, hs']
  rw [Finset.sum_congr rfl hshift]
  have hdisj : Set.PairwiseDisjoint (F : Set ℤ) fun j => Ioc (y - (j : ℝ) - 1) (y - (j : ℝ)) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      linarith [hui.1, huj.2]
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      linarith [huj.1, hui.2]
  rw [← integral_finset_biUnion F (fun _ _ => measurableSet_Ioc) hdisj
    (fun _ _ => hint4.integrableOn)]
  have hcov : Ioo (-ε) (1 + ε) ⊆ ⋃ j ∈ F, Ioc (y - (j : ℝ) - 1) (y - (j : ℝ)) := by
    intro u hu
    simp only [mem_iUnion]
    let j : ℤ := ⌊y - u⌋
    have hj_le : (j : ℝ) ≤ y - u := Int.floor_le _
    have hj_lt : y - u < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have hy_abs : -|y| ≤ y ∧ y ≤ |y| := ⟨neg_abs_le y, le_abs_self y⟩
    have hj_mem : j ∈ F := by
      rw [Finset.mem_Icc]
      have hlo : (-(R : ℤ) : ℝ) < (j : ℝ) := by linarith [hu.2]
      have hhi : (j : ℝ) < ((R : ℤ) : ℝ) := by linarith [hu.1]
      exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩
    exact ⟨j, hj_mem, ⟨by linarith, by linarith⟩⟩
  unfold quarticFactor
  rw [← integral_indicator (Finset.measurableSet_biUnion F fun _ _ => measurableSet_Ioc)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ ⋃ j ∈ F, Ioc (y - (j : ℝ) - 1) (y - (j : ℝ))
  · simp [hu]
  · simp only [indicator_of_not_mem hu]
    have hnot : u ∉ Ioo (-ε) (1 + ε) := fun h => hu (hcov h)
    have hz : chi ε u = 0 := by
      by_cases h0 : chi ε u = 0
      · exact h0
      · exact False.elim (hnot (tsupport_chi_subset hε (subset_closure (Function.mem_support.2 h0))))
    rw [hz, zero_pow (by norm_num)]

/-! ### Elementary 1D Dirichlet Poincaré Inequality -/

/-- Elementary 1D Dirichlet Poincaré bound on `(a, a + L)`:
`(1/2) ∫ |f'(x)|² dx ≥ (π² / (6 L²)) ∫ |f(x)|² dx` for any `C¹` function `f : ℝ → ℂ`
whose topological support lies in `(a, a + L)`. -/
theorem dirichlet_poincare_1d {a L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ Ioo a (a + L)) :
    (Real.pi ^ 2 / (6 * L ^ 2)) * (∫ x : ℝ, ‖f x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x : ℝ, ‖deriv f x‖ ^ 2) := by
  have hcomp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx =>
      Ioo_subset_Icc_self (hs (subset_closure hx))
  have hf_zero_out : ∀ x, x ∉ Ioo a (a + L) → f x = 0 := fun x hx => by
    by_contra hne; exact hx (hs (subset_closure hne))
  have hd_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hf_int : Integrable (fun x : ℝ => ‖f x‖ ^ 2) volume :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hcomp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hd_int : Integrable (fun x : ℝ => ‖deriv f x‖ ^ 2) volume :=
    (hd_cont.norm.pow 2).integrable_of_hasCompactSupport
      ((hcomp.deriv).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  let m : ℝ := a + L / 2
  -- Pointwise Cauchy-Schwarz on [a, m] and [m, a+L]
  have hleft_pt : ∀ x ∈ Icc a m,
      ‖f x‖ ^ 2 ≤ (x - a) * ∫ t in a..m, ‖deriv f t‖ ^ 2 := by
    intro x hx
    have hftc : ∫ t in a..x, deriv f t = f x - f a :=
      intervalIntegral.integral_deriv_eq_sub (fun t _ => hf.differentiable le_rfl t)
        (hd_cont.intervalIntegrable a x)
    have hfa : f a = 0 := hf_zero_out a (by simp)
    rw [hfa, sub_zero] at hftc
    have hnorm : ‖f x‖ ≤ ∫ t in a..x, ‖deriv f t‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hx.1
    -- Cauchy-Schwarz: (∫_a^x 1 * ‖f'‖)^2 ≤ (x - a) * ∫_a^x ‖f'‖^2
    have hcs : (∫ t in a..x, ‖deriv f t‖) ^ 2 ≤ (x - a) * ∫ t in a..x, ‖deriv f t‖ ^ 2 := by
      have hsub : ∀ α : ℝ, 0 ≤ ∫ t in a..x, (α - ‖deriv f t‖) ^ 2 := fun α =>
        intervalIntegral.integral_nonneg hx.1 fun t _ => sq_nonneg _
      have hexp : ∀ α : ℝ, (∫ t in a..x, (α - ‖deriv f t‖) ^ 2) =
          α ^ 2 * (x - a) - 2 * α * (∫ t in a..x, ‖deriv f t‖) +
            ∫ t in a..x, ‖deriv f t‖ ^ 2 := by
        intro α
        have h1 : IntervalIntegrable (fun _ : ℝ => α ^ 2) volume a x := intervalIntegrable_const
        have h2 : IntervalIntegrable (fun t : ℝ => 2 * α * ‖deriv f t‖) volume a x :=
          (hd_cont.norm.intervalIntegrable a x).const_mul _
        have h3 : IntervalIntegrable (fun t : ℝ => ‖deriv f t‖ ^ 2) volume a x :=
          (hd_cont.norm.pow 2).intervalIntegrable a x
        have hfun : (fun t : ℝ => (α - ‖deriv f t‖) ^ 2) =
            fun t => (α ^ 2 - 2 * α * ‖deriv f t‖) + ‖deriv f t‖ ^ 2 := by funext t; ring
        rw [hfun, intervalIntegral.integral_add (h1.sub h2) h3,
          intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, smul_eq_mul]
        ring
      by_cases hxa : x = a
      · subst hxa; simp
      · have hpos : 0 < x - a := lt_of_le_of_ne (sub_nonneg.2 hx.1) (sub_ne_zero.2 hxa).symm
        have hquad := hsub ((∫ t in a..x, ‖deriv f t‖) / (x - a))
        rw [hexp] at hquad
        have halg : ((∫ t in a..x, ‖deriv f t‖) / (x - a)) ^ 2 * (x - a) -
            2 * ((∫ t in a..x, ‖deriv f t‖) / (x - a)) * (∫ t in a..x, ‖deriv f t‖) +
            ∫ t in a..x, ‖deriv f t‖ ^ 2 =
            (∫ t in a..x, ‖deriv f t‖ ^ 2) - (∫ t in a..x, ‖deriv f t‖) ^ 2 / (x - a) := by
          field_simp [hpos.ne']; ring
        rw [halg] at hquad
        have hle : (∫ t in a..x, ‖deriv f t‖) ^ 2 / (x - a) ≤ ∫ t in a..x, ‖deriv f t‖ ^ 2 := by
          linarith
        exact (div_le_iff₀ hpos).1 hle |>.trans (by rw [mul_comm])
    have hmono : ∫ t in a..x, ‖deriv f t‖ ^ 2 ≤ ∫ t in a..m, ‖deriv f t‖ ^ 2 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hd_cont.norm.pow 2).intervalIntegrable (μ := volume) a x)
        ((hd_cont.norm.pow 2).intervalIntegrable (μ := volume) x m)
      have hnn : 0 ≤ ∫ t in x..m, ‖deriv f t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ => sq_nonneg _
      linarith
    calc
      ‖f x‖ ^ 2 ≤ (∫ t in a..x, ‖deriv f t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (x - a) * ∫ t in a..x, ‖deriv f t‖ ^ 2 := hcs
      _ ≤ (x - a) * ∫ t in a..m, ‖deriv f t‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 hx.1)
  have hright_pt : ∀ x ∈ Icc m (a + L),
      ‖f x‖ ^ 2 ≤ (a + L - x) * ∫ t in m..(a + L), ‖deriv f t‖ ^ 2 := by
    intro x hx
    have hftc : ∫ t in x..(a + L), deriv f t = f (a + L) - f x :=
      intervalIntegral.integral_deriv_eq_sub (fun t _ => hf.differentiable le_rfl t)
        (hd_cont.intervalIntegrable x (a + L))
    have hfb : f (a + L) = 0 := hf_zero_out (a + L) (by simp)
    rw [hfb, zero_sub] at hftc
    have hnorm : ‖f x‖ ≤ ∫ t in x..(a + L), ‖deriv f t‖ := by
      have heq : ‖f x‖ = ‖-f x‖ := (norm_neg _).symm
      rw [heq, ← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hx.2
    have hcs : (∫ t in x..(a + L), ‖deriv f t‖) ^ 2 ≤
        (a + L - x) * ∫ t in x..(a + L), ‖deriv f t‖ ^ 2 := by
      have hsub : ∀ α : ℝ, 0 ≤ ∫ t in x..(a + L), (α - ‖deriv f t‖) ^ 2 := fun α =>
        intervalIntegral.integral_nonneg hx.2 fun t _ => sq_nonneg _
      have hexp : ∀ α : ℝ, (∫ t in x..(a + L), (α - ‖deriv f t‖) ^ 2) =
          α ^ 2 * (a + L - x) - 2 * α * (∫ t in x..(a + L), ‖deriv f t‖) +
            ∫ t in x..(a + L), ‖deriv f t‖ ^ 2 := by
        intro α
        have h1 : IntervalIntegrable (fun _ : ℝ => α ^ 2) volume x (a + L) := intervalIntegrable_const
        have h2 : IntervalIntegrable (fun t : ℝ => 2 * α * ‖deriv f t‖) volume x (a + L) :=
          (hd_cont.norm.intervalIntegrable x (a + L)).const_mul _
        have h3 : IntervalIntegrable (fun t : ℝ => ‖deriv f t‖ ^ 2) volume x (a + L) :=
          (hd_cont.norm.pow 2).intervalIntegrable x (a + L)
        have hfun : (fun t : ℝ => (α - ‖deriv f t‖) ^ 2) =
            fun t => (α ^ 2 - 2 * α * ‖deriv f t‖) + ‖deriv f t‖ ^ 2 := by funext t; ring
        rw [hfun, intervalIntegral.integral_add (h1.sub h2) h3,
          intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, smul_eq_mul]
        ring
      by_cases hxb : a + L = x
      · rw [hxb]; simp
      · have hpos : 0 < a + L - x := lt_of_le_of_ne (sub_nonneg.2 hx.2) (sub_ne_zero.2 hxb).symm
        have hquad := hsub ((∫ t in x..(a + L), ‖deriv f t‖) / (a + L - x))
        rw [hexp] at hquad
        have halg : ((∫ t in x..(a + L), ‖deriv f t‖) / (a + L - x)) ^ 2 * (a + L - x) -
            2 * ((∫ t in x..(a + L), ‖deriv f t‖) / (a + L - x)) * (∫ t in x..(a + L), ‖deriv f t‖) +
            ∫ t in x..(a + L), ‖deriv f t‖ ^ 2 =
            (∫ t in x..(a + L), ‖deriv f t‖ ^ 2) - (∫ t in x..(a + L), ‖deriv f t‖) ^ 2 / (a + L - x) := by
          field_simp [hpos.ne']; ring
        rw [halg] at hquad
        have hle : (∫ t in x..(a + L), ‖deriv f t‖) ^ 2 / (a + L - x) ≤
            ∫ t in x..(a + L), ‖deriv f t‖ ^ 2 := by linarith
        exact (div_le_iff₀ hpos).1 hle |>.trans (by rw [mul_comm])
    have hmono : ∫ t in x..(a + L), ‖deriv f t‖ ^ 2 ≤ ∫ t in m..(a + L), ‖deriv f t‖ ^ 2 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hd_cont.norm.pow 2).intervalIntegrable (μ := volume) m x)
        ((hd_cont.norm.pow 2).intervalIntegrable (μ := volume) x (a + L))
      have hnn : 0 ≤ ∫ t in m..x, ‖deriv f t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hx.1 fun _ _ => sq_nonneg _
      linarith
    calc
      ‖f x‖ ^ 2 ≤ (∫ t in x..(a + L), ‖deriv f t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (a + L - x) * ∫ t in x..(a + L), ‖deriv f t‖ ^ 2 := hcs
      _ ≤ (a + L - x) * ∫ t in m..(a + L), ‖deriv f t‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 hx.2)
  -- Integrate left and right halves
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ a + L := by dsimp [m]; linarith
  have hL1 : (∫ x in a..m, ‖f x‖ ^ 2) ≤ (L ^ 2 / 8) * ∫ t in a..m, ‖deriv f t‖ ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on ham
      ((hf.continuous.norm.pow 2).intervalIntegrable (μ := volume) a m)
      (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable (μ := volume) a m)
      hleft_pt
    have hlin : (∫ x in a..m, (x - a)) = L ^ 2 / 8 := by
      rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable (μ := volume) a m)
          intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      dsimp [m]; ring
    dsimp only [id] at h1
    rw [intervalIntegral.integral_mul_const, hlin] at h1
    exact h1
  have hR1 : (∫ x in m..(a + L), ‖f x‖ ^ 2) ≤ (L ^ 2 / 8) * ∫ t in m..(a + L), ‖deriv f t‖ ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on hmb
      ((hf.continuous.norm.pow 2).intervalIntegrable (μ := volume) m (a + L))
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable (μ := volume) m (a + L))
      hright_pt
    have hlin : (∫ x in m..(a + L), (a + L - x)) = L ^ 2 / 8 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_id'.intervalIntegrable (μ := volume) m (a + L)),
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      dsimp [m]; ring
    dsimp only [id] at h1
    rw [intervalIntegral.integral_mul_const, hlin] at h1
    exact h1
  have hfull_f : (∫ x : ℝ, ‖f x‖ ^ 2) = ∫ x in a..(a + L), ‖f x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + L),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc a (a + L)
    · simp [hx]
    · simp only [indicator_of_not_mem hx]
      have hnot : x ∉ Ioo a (a + L) := fun h => hx ⟨h.1, h.2.le⟩
      rw [hf_zero_out x hnot, norm_zero, zero_pow (by norm_num)]
  have hfull_d : ∫ t in a..(a + L), ‖deriv f t‖ ^ 2 ≤ ∫ t : ℝ, ‖deriv f t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + L)]
    exact setIntegral_le_integral hd_int (Eventually.of_forall fun _ => sq_nonneg _)
  have hsum_f := intervalIntegral.integral_add_adjacent_intervals
    ((hf.continuous.norm.pow 2).intervalIntegrable (μ := volume) a m)
    ((hf.continuous.norm.pow 2).intervalIntegrable (μ := volume) m (a + L))
  have hsum_d := intervalIntegral.integral_add_adjacent_intervals
    ((hd_cont.norm.pow 2).intervalIntegrable (μ := volume) a m)
    ((hd_cont.norm.pow 2).intervalIntegrable (μ := volume) m (a + L))
  have hpoinc : (∫ x : ℝ, ‖f x‖ ^ 2) ≤ (L ^ 2 / 8) * (∫ t : ℝ, ‖deriv f t‖ ^ 2) := by
    calc
      (∫ x : ℝ, ‖f x‖ ^ 2) = (∫ x in a..m, ‖f x‖ ^ 2) + ∫ x in m..(a + L), ‖f x‖ ^ 2 := by
        rw [hfull_f, ← hsum_f]
      _ ≤ ((L ^ 2 / 8) * ∫ t in a..m, ‖deriv f t‖ ^ 2) +
            ((L ^ 2 / 8) * ∫ t in m..(a + L), ‖deriv f t‖ ^ 2) := add_le_add hL1 hR1
      _ = (L ^ 2 / 8) * ∫ t in a..(a + L), ‖deriv f t‖ ^ 2 := by rw [← mul_add, hsum_d]
      _ ≤ (L ^ 2 / 8) * ∫ t : ℝ, ‖deriv f t‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hfull_d (by positivity)
  have hpi : Real.pi ^ 2 / 6 ≤ 4 := by
    have hp := Real.pi_le_four
    nlinarith [Real.pi_pos]
  have hmass_nn : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hcoef : Real.pi ^ 2 / (6 * L ^ 2) ≤ 4 / L ^ 2 := by
    have : Real.pi ^ 2 / (6 * L ^ 2) = (Real.pi ^ 2 / 6) / L ^ 2 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right hpi (sq_nonneg L)
  calc
    (Real.pi ^ 2 / (6 * L ^ 2)) * (∫ x : ℝ, ‖f x‖ ^ 2)
        ≤ (4 / L ^ 2) * (∫ x : ℝ, ‖f x‖ ^ 2) := mul_le_mul_of_nonneg_right hcoef hmass_nn
    _ ≤ (4 / L ^ 2) * ((L ^ 2 / 8) * (∫ t : ℝ, ‖deriv f t‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hpoinc (by positivity)
    _ = (1 / 2 : ℝ) * (∫ t : ℝ, ‖deriv f t‖ ^ 2) := by field_simp [hL.ne']; ring

end MaYang.IMSPartition
