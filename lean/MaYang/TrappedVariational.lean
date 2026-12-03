import MaYang.DirichletSineUpper
import MaYang.TrapPressureIntegral
import MaYang.CanonicalBulkJoint

/-! Scaling, stability bounds, spinless Thomas-Fermi identity, trapped variational
functional `F_t(p_-, p_+)` (eq. (1.2)), scaled functional `ℱ(u, a, c; p)` (eq. (8.3)),
exact scaling (9.2), and joint continuity on `ℝ × [0, ∞)²`. -/

open Set MeasureTheory Filter Function
open scoped BigOperators Topology Interval

namespace MaYang.TrappedVariational

open PhysicalSpin SpinWeights CanonicalHomogeneousDirichlet CanonicalBoxScaling
  CanonicalBoxVariational CanonicalBulkRationalRay CanonicalBulkInterior
  CanonicalBulkConvexity CanonicalBulkMinority CanonicalFreeBulkLower
  CanonicalPolarizedBulk CanonicalClosedQuadrantBulk CanonicalBulkClosedConvex
  CanonicalBulkUniform CanonicalBulkJoint DirichletSineUpper NeumannGrandPotential
  TrapPressureIntegral

/-! ### Exact scaling, lower bounds, monotonicity, and concavity of `quadrantBulk` -/

theorem quadrantBulk_scale (c D U lam : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U) (hlam : 0 < lam) :
    quadrantBulk c (lam * D) (lam * U) = lam ^ 3 * quadrantBulk (c / lam) D U := by
  rcases hD.eq_or_lt with rfl | hDp
  · simp [quadrantBulk, mul_pow]; ring
  rcases hU.eq_or_lt with rfl | hUp
  · have hld : lam * D ≠ 0 := mul_ne_zero hlam.ne' hDp.ne'
    simp [quadrantBulk, hld, hDp.ne', mul_pow]; ring
  obtain ⟨P⟩ := positive_densityPath_nonempty D U hDp hUp
  let V' : ℕ → ℝ := fun j => P.V j / lam
  have hV'pos (j : ℕ) : 0 < V' j := div_pos (P.volume_pos j) hlam
  have hV'top : Tendsto V' atTop atTop :=
    P.volume_atTop.atTop_mul_const (inv_pos.mpr hlam)
  have hD' : Tendsto (fun j => (downCount (P.spin j) : ℝ) / V' j) atTop (𝓝 (lam * D)) := by
    have h := P.down_limit.const_mul lam
    refine h.congr fun j => ?_
    dsimp [V']; field_simp [hlam.ne', (P.volume_pos j).ne']; ring
  have hU' : Tendsto (fun j => (upCount (P.spin j) : ℝ) / V' j) atTop (𝓝 (lam * U)) := by
    have h := P.up_limit.const_mul lam
    refine h.congr fun j => ?_
    dsimp [V']; field_simp [hlam.ne', (P.volume_pos j).ne']; ring
  let P' : DensityPath (lam * D) (lam * U) :=
    ⟨V', hV'pos, hV'top, P.N, P.spin, hD', hU'⟩
  have hlim1 := tendsto_quadrantBulk (mul_nonneg hlam.le hDp.le) (mul_nonneg hlam.le hUp.le) P' c
  have hlim2 := (tendsto_quadrantBulk hDp.le hUp.le P (c / lam)).const_mul (lam ^ 3)
  apply tendsto_nhds_unique hlim1
  refine hlim2.congr' ?_
  filter_upwards [population_atTop P hDp] with j hj
  obtain ⟨n, hn⟩ : ∃ n, P.N j = n + 2 := ⟨P.N j - 2, by omega⟩
  have hEq (d : ℕ) (hd : d = n + 2) (σ : Configuration d) :
      energy 0 (P.V j / lam) c σ / (P.V j / lam) =
        lam ^ 3 * (energy 0 (P.V j) (c / lam) σ / P.V j) := by
    subst d
    rw [energy_eq_unit 0 (P.V j / lam) c (div_pos (P.volume_pos j) hlam) σ,
      energy_eq_unit 0 (P.V j) (c / lam) (P.volume_pos j) σ]
    have hmul : P.V j / lam * c = P.V j * (c / lam) := by ring
    rw [hmul]
    field_simp [hlam.ne', (P.volume_pos j).ne']
    ring
  exact (hEq (P.N j) hn (P.spin j)).symm

theorem quadrantBulk_repulsive_lower {c D U : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    (Real.pi ^ 2 / 6) * (D ^ 3 + U ^ 3) ≤ quadrantBulk c D U := by
  rcases hD.eq_or_lt with rfl | hDp
  · simp [quadrantBulk, polarizedConstant_eq]; ring_nf; exact le_rfl
  rcases hU.eq_or_lt with rfl | hUp
  · simp [quadrantBulk, hDp.ne', polarizedConstant_eq]; ring_nf; exact le_rfl
  obtain ⟨P⟩ := positive_densityPath_nonempty D U hDp hUp
  have h := repulsive_limit_lower P hc (tendsto_quadrantBulk hDp.le hUp.le P c)
  unfold fermiDensity at h
  linarith

theorem quadrantBulk_mono_coupling {c c' D U : ℝ} (hcc' : c ≤ c') (hD : 0 ≤ D) (hU : 0 ≤ U) :
    quadrantBulk c D U ≤ quadrantBulk c' D U := by
  rcases hD.eq_or_lt with rfl | hDp
  · simp [quadrantBulk]
  rcases hU.eq_or_lt with rfl | hUp
  · simp [quadrantBulk, hDp.ne']
  rw [quadrantBulk, if_neg hDp.ne', if_neg hUp.ne',
    quadrantBulk, if_neg hDp.ne', if_neg hUp.ne']
  exact bulk_mono_coupling D U hDp hUp hcc'

theorem quadrantBulk_stability_lower (c D U θ : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * ((Real.pi ^ 2 / 6) * (D ^ 3 + U ^ 3)) -
        (14 / 3) * (max (-c) 0) ^ 2 / θ * min D U ≤
      quadrantBulk c D U := by
  by_cases hc : 0 ≤ c
  · have hm : max (-c) 0 = 0 := max_eq_right (by linarith)
    rw [hm, zero_pow (by decide), mul_zero, zero_div, zero_mul, sub_zero]
    have h0 := quadrantBulk_repulsive_lower hc hD hU
    have hpos : 0 ≤ (Real.pi ^ 2 / 6) * (D ^ 3 + U ^ 3) := by positivity
    nlinarith
  · push_neg at hc
    let a : ℝ := -c
    have ha : 0 < a := by dsimp [a]; linarith
    have hca : c = -a := by dsimp [a]; ring
    have hm : max (-c) 0 = a := max_eq_left ha.le
    rw [hm, hca]
    rcases hD.eq_or_lt with rfl | hDp
    · simp [quadrantBulk, polarizedConstant_eq, min_eq_left hU]
      have hpos : 0 ≤ U ^ 3 * (Real.pi ^ 2 / 6) := by positivity
      nlinarith
    rcases hU.eq_or_lt with rfl | hUp
    · simp [quadrantBulk, hDp.ne', polarizedConstant_eq, min_eq_right hDp.le]
      have hpos : 0 ≤ D ^ 3 * (Real.pi ^ 2 / 6) := by positivity
      nlinarith
    have hb := attractive_bulk_lower D U hDp hUp ha hθ hθ1
    have hfree := quadrantBulk_repulsive_lower (le_refl (0 : ℝ)) hDp.le hUp.le
    rw [quadrantBulk, if_neg hDp.ne', if_neg hUp.ne'] at hfree ⊢
    have h1 := mul_le_mul_of_nonneg_left hfree (sub_nonneg.mpr hθ1)
    linarith

theorem quadrantBulk_concave_coupling (D U : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ConcaveOn ℝ univ (fun c => quadrantBulk c D U) := by
  refine ⟨convex_univ, ?_⟩
  intro c₁ _ c₂ _ α β hα hβ hαβ
  rcases hD.eq_or_lt with rfl | hDp
  · simp only [quadrantBulk, ↓reduceIte, smul_eq_mul]
    rw [← add_mul, hαβ, one_mul]
  rcases hU.eq_or_lt with rfl | hUp
  · simp only [quadrantBulk, hDp.ne', ↓reduceIte, smul_eq_mul]
    rw [← add_mul, hαβ, one_mul]
  obtain ⟨P⟩ := positive_densityPath_nonempty D U hDp hUp
  have hlimL := ((tendsto_quadrantBulk hDp.le hUp.le P c₁).const_mul α).add
    ((tendsto_quadrantBulk hDp.le hUp.le P c₂).const_mul β)
  have hlimR := tendsto_quadrantBulk hDp.le hUp.le P (α * c₁ + β * c₂)
  apply le_of_tendsto_of_tendsto hlimL hlimR
  filter_upwards [population_atTop P hDp] with j hj
  dsimp only [DensityPath.normalized]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (P.volume_pos j).le
  apply le_csInf (values_nonempty 0 (P.V j) (α * c₁ + β * c₂) (P.volume_pos j) (P.spin j))
  rintro E ⟨u, hd, hc, hi, hs, hm, rfl⟩
  have h1 := csInf_le (values_bddBelow 0 (P.V j) c₁ (P.volume_pos j) (P.spin j))
    ⟨u, hd, hc, hi, hs, hm, rfl⟩
  have h2 := csInf_le (values_bddBelow 0 (P.V j) c₂ (P.volume_pos j) (P.spin j))
    ⟨u, hd, hc, hi, hs, hm, rfl⟩
  have hlin : CanonicalHomogeneousGraph.homogeneous (α * c₁ + β * c₂) (SmoothTrappedTrial.fromSmooth hd hc) =
      α * CanonicalHomogeneousGraph.homogeneous c₁ (SmoothTrappedTrial.fromSmooth hd hc) +
      β * CanonicalHomogeneousGraph.homogeneous c₂ (SmoothTrappedTrial.fromSmooth hd hc) := by
    obtain ⟨n, hn⟩ : ∃ n, P.N j = n + 2 := ⟨P.N j - 2, by omega⟩
    have hAux (d : ℕ) (hd_eq : d = n + 2) (v : TrappedGraphLinear.trappedSubmodule d) :
        CanonicalHomogeneousGraph.homogeneous (α * c₁ + β * c₂) v =
        α * CanonicalHomogeneousGraph.homogeneous c₁ v +
        β * CanonicalHomogeneousGraph.homogeneous c₂ v := by
      subst d
      simp only [CanonicalHomogeneousGraph.homogeneous_components]
      linear_combination -CanonicalHomogeneousGraph.kinetic v * hαβ
    exact hAux (P.N j) hn (SmoothTrappedTrial.fromSmooth hd hc)
  rw [hlin, add_div, mul_div_assoc, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)

theorem quadrantBulk_abs_bound (c D U : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    |quadrantBulk c D U| ≤
      (Real.pi ^ 2 / 6) * (D + U) ^ 3 + (28 / 3) * (max (-c) 0) ^ 2 * (D + U) := by
  have hup := quadrantBulk_le_total_cube c D U hD hU
  have hlo := quadrantBulk_stability_lower c D U (1 / 2) hD hU (by norm_num) (by norm_num)
  have hmin : min D U ≤ D + U := (min_le_left D U).trans (le_add_of_nonneg_right hU)
  have hcube : 0 ≤ (1 - (1 / 2 : ℝ)) * ((Real.pi ^ 2 / 6) * (D ^ 3 + U ^ 3)) := by positivity
  rw [abs_le]
  constructor
  · have h1 : (14 / 3 : ℝ) * (max (-c) 0) ^ 2 / (1 / 2) * min D U ≤
        (28 / 3) * (max (-c) 0) ^ 2 * (D + U) := by
      have he : (14 / 3 : ℝ) * (max (-c) 0) ^ 2 / (1 / 2) = (28 / 3) * (max (-c) 0) ^ 2 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hmin (by positivity)
    have h2 : 0 ≤ (Real.pi ^ 2 / 6) * (D + U) ^ 3 := by positivity
    linarith
  · have h2 : 0 ≤ (28 / 3) * (max (-c) 0) ^ 2 * (D + U) := by positivity
    linarith

/-! ### Spinless Thomas-Fermi variational identity (equation (9.3)) -/

/-- Pointwise Legendre inequality for `k (π²/6) r³ + (y²/2) r`. -/
theorem thomasFermi_pointwise {k r y mu : ℝ} (hk : 0 < k) (hr : 0 ≤ r) :
    mu * r - (1 / Real.sqrt k) * continuumPressure (localMu mu y) ≤
      k * (Real.pi ^ 2 / 6) * r ^ 3 + (y ^ 2 / 2) * r := by
  by_cases hloc : 0 ≤ localMu mu y
  · let a : ℝ := localMu mu y
    have ha : 0 ≤ a := hloc
    let r0 : ℝ := Real.sqrt (2 * a) / (Real.pi * Real.sqrt k)
    have hr0 : 0 ≤ r0 := by dsimp [r0]; positivity
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
    have hr0_sq : 3 * (k * (Real.pi ^ 2 / 6)) * r0 ^ 2 = a := by
      dsimp [r0]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk.le]
      field_simp [hpi.ne', hk.ne']
      ring
    have hr0_cube : 2 * (k * (Real.pi ^ 2 / 6)) * r0 ^ 3 =
        (1 / Real.sqrt k) * continuumPressure (localMu mu y) := by
      have h3 : r0 ^ 3 = r0 ^ 2 * r0 := by ring
      rw [h3]
      have h1 : 2 * (k * (Real.pi ^ 2 / 6)) * (r0 ^ 2 * r0) = (2 / 3) * a * r0 := by
        linear_combination (2 / 3) * r0 * hr0_sq
      rw [h1]
      unfold continuumPressure
      rw [max_eq_right hloc]
      change (2 / 3) * a * (Real.sqrt (2 * a) / (Real.pi * Real.sqrt k)) =
        (1 / Real.sqrt k) * ((2 * Real.sqrt 2 / (3 * Real.pi)) * a * Real.sqrt a)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) a]
      field_simp [hpi.ne', hsk.ne']
      ring
    have hcubic : 0 ≤ k * (Real.pi ^ 2 / 6) * (r - r0) ^ 2 * (r + 2 * r0) := by positivity
    have hexp : k * (Real.pi ^ 2 / 6) * r ^ 3 - 3 * (k * (Real.pi ^ 2 / 6)) * r0 ^ 2 * r +
        2 * (k * (Real.pi ^ 2 / 6)) * r0 ^ 3 =
        k * (Real.pi ^ 2 / 6) * (r - r0) ^ 2 * (r + 2 * r0) := by ring
    rw [hr0_sq, hr0_cube] at hexp
    have ha_def : a = mu - y ^ 2 / 2 := rfl
    rw [ha_def] at hexp
    linarith
  · push_neg at hloc
    have hcp : continuumPressure (localMu mu y) = 0 := by
      unfold continuumPressure
      rw [max_eq_left hloc.le, mul_zero, zero_mul]
    rw [hcp, mul_zero, sub_zero]
    have h1 : mu ≤ y ^ 2 / 2 := by unfold localMu at hloc; linarith
    have h2 : mu * r ≤ (y ^ 2 / 2) * r := mul_le_mul_of_nonneg_right h1 hr
    have h3 : 0 ≤ k * (Real.pi ^ 2 / 6) * r ^ 3 := by positivity
    linarith

theorem continuumPressure_zero_outside {mu y : ℝ} (hmu : 0 ≤ mu) (hy : edge mu ≤ |y|) :
    continuumPressure (localMu mu y) = 0 := by
  have hsq : 2 * mu ≤ y ^ 2 := by
    have h1 : (edge mu) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
    rw [edge, Real.sq_sqrt (by positivity), sq_abs] at h1
    exact h1
  have hle : localMu mu y ≤ 0 := by unfold localMu; linarith
  simp [continuumPressure, max_eq_left hle]

private theorem abs_ge_edge_of_not_Ioc {mu y : ℝ} (hy : y ∉ Ioc (-edge mu) (edge mu)) :
    edge mu ≤ |y| := by
  have h0 : 0 ≤ edge mu := Real.sqrt_nonneg _
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
  rcases hy with hl | hr
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

private theorem abs_ge_edge_of_not_Icc {mu y : ℝ} (hy : y ∉ Icc (-edge mu) (edge mu)) :
    edge mu ≤ |y| := by
  have h0 : 0 ≤ edge mu := Real.sqrt_nonneg _
  rw [mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with hl | hr
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem continuumPressure_integral_univ {mu : ℝ} (hmu : 0 ≤ mu) :
    (∫ y : ℝ, continuumPressure (localMu mu y)) = mu ^ 2 / 2 := by
  have hsupp : Function.support (fun y => continuumPressure (localMu mu y)) ⊆
      Ioc (-edge mu) (edge mu) := by
    intro y hy
    by_contra h
    exact hy (continuumPressure_zero_outside hmu (abs_ge_edge_of_not_Ioc h))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  exact pressure_full mu hmu

theorem continuumPressure_integrable {mu : ℝ} (hmu : 0 ≤ mu) :
    Integrable (fun y : ℝ => continuumPressure (localMu mu y)) volume := by
  have hc : Continuous (fun y : ℝ => continuumPressure (localMu mu y)) := by
    unfold continuumPressure localMu; fun_prop
  have hcs : HasCompactSupport (fun y : ℝ => continuumPressure (localMu mu y)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -edge mu) (b := edge mu))
      fun y hy => by
        by_contra h
        exact hy (continuumPressure_zero_outside hmu (abs_ge_edge_of_not_Icc h))
  exact hc.integrable_of_hasCompactSupport hcs

/-- Spinless Thomas-Fermi lower bound (first half of eq. (9.3)). -/
theorem thomasFermi_lower {k P : ℝ} (hk : 0 < k) (hP : 0 ≤ P) {r : ℝ → ℝ}
    (hr_nn : ∀ y, 0 ≤ r y) (hr_int : Integrable r volume)
    (hr_mass : (∫ y, r y) = P)
    (hr_cube : Integrable (fun y => r y ^ 3) volume)
    (hr_mom : Integrable (fun y => (y ^ 2 / 2) * r y) volume) :
    (Real.sqrt k / 2) * P ^ 2 ≤
      ∫ y, (k * (Real.pi ^ 2 / 6) * r y ^ 3 + (y ^ 2 / 2) * r y) := by
  let mu : ℝ := Real.sqrt k * P
  have hmu : 0 ≤ mu := by dsimp [mu]; positivity
  have hLHS_int : Integrable (fun y => mu * r y - (1 / Real.sqrt k) * continuumPressure (localMu mu y)) volume :=
    (hr_int.const_mul mu).sub ((continuumPressure_integrable hmu).const_mul (1 / Real.sqrt k))
  have hRHS_int : Integrable (fun y => k * (Real.pi ^ 2 / 6) * r y ^ 3 + (y ^ 2 / 2) * r y) volume :=
    (hr_cube.const_mul (k * (Real.pi ^ 2 / 6))).add hr_mom
  have hle := integral_mono hLHS_int hRHS_int (fun y => thomasFermi_pointwise hk (hr_nn y))
  rw [integral_sub (hr_int.const_mul mu) ((continuumPressure_integrable hmu).const_mul (1 / Real.sqrt k)),
    integral_const_mul, integral_const_mul, hr_mass, continuumPressure_integral_univ hmu] at hle
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hval : mu * P - 1 / Real.sqrt k * (mu ^ 2 / 2) = (Real.sqrt k / 2) * P ^ 2 := by
    dsimp [mu]
    field_simp [hsk]
    ring
  linarith

/-- Semicircle profile achieving the spinless Thomas-Fermi minimum (eq. (9.3)). -/
noncomputable def semicircle (P : ℝ) (y : ℝ) : ℝ :=
  Real.sqrt (2 * max 0 (localMu P y)) / Real.pi

theorem semicircle_nonneg (P y : ℝ) : 0 ≤ semicircle P y := by
  unfold semicircle; positivity

theorem semicircle_continuous (P : ℝ) : Continuous (semicircle P) := by
  unfold semicircle localMu; fun_prop

theorem semicircle_zero_outside {P y : ℝ} (hP : 0 ≤ P) (hy : edge P ≤ |y|) :
    semicircle P y = 0 := by
  have hsq : 2 * P ≤ y ^ 2 := by
    have h1 : (edge P) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
    rw [edge, Real.sq_sqrt (by positivity), sq_abs] at h1
    exact h1
  have hle : localMu P y ≤ 0 := by unfold localMu; linarith
  simp [semicircle, max_eq_left hle]

theorem semicircle_compact {P : ℝ} (hP : 0 ≤ P) : HasCompactSupport (semicircle P) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -edge P) (b := edge P))
    fun y hy => by
      by_contra h
      exact hy (semicircle_zero_outside hP (abs_ge_edge_of_not_Icc h))

private theorem second_cos :
    (∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos u ^ 2) = Real.pi / 4 := by
  have hpt : ∀ u : ℝ, Real.cos u ^ 2 = (1 + Real.cos (2 * u)) / 2 := by
    intro u
    have h := Real.cos_two_mul u
    linarith
  simp_rw [hpt, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 (Real.pi / 2))
    ((by fun_prop : Continuous (fun u => Real.cos (2 * u))).intervalIntegrable 0 (Real.pi / 2))]
  have hcos : (∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * u)) = 0 := by
    have hf : ∀ u ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x => Real.sin (2 * x) / 2) (Real.cos (2 * u)) u := by
      intro u _
      have hd := (((hasDerivAt_id' u).const_mul 2).sin).div_const 2
      convert hd using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf
      ((by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2))]
    norm_num [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  rw [hcos, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  ring

theorem semicircle_mass {P : ℝ} (hP : 0 ≤ P) : (∫ y, semicircle P y) = P := by
  have hsupp : Function.support (semicircle P) ⊆ Ioc (-edge P) (edge P) :=
    fun y hy => by
      by_contra h
      exact hy (semicircle_zero_outside hP (abs_ge_edge_of_not_Ioc h))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  have heven (y : ℝ) : semicircle P (-y) = semicircle P y := by
    simp [semicircle, localMu]
  have hneg := intervalIntegral.integral_comp_neg (f := semicircle P) (a := 0) (b := edge P)
  simp only [heven, neg_zero] at hneg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((semicircle_continuous P).intervalIntegrable (-edge P) 0)
    ((semicircle_continuous P).intervalIntegrable 0 (edge P)), ← hneg]
  have hhalf : (∫ y in (0 : ℝ)..edge P, semicircle P y) = P / 2 := by
    have hsq : (edge P) ^ 2 = 2 * P := Real.sq_sqrt (by positivity)
    have hC : Continuous (fun u => edge P * Real.cos u) := continuous_const.mul Real.continuous_cos
    have H := intervalIntegral.integral_comp_mul_deriv
      (a := 0) (b := Real.pi / 2) (g := semicircle P)
      (fun u _ => (Real.hasDerivAt_sin u).const_mul (edge P)) hC.continuousOn (semicircle_continuous P)
    simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at H
    rw [← H]
    have hpolar : (∫ u in (0 : ℝ)..(Real.pi / 2),
        (semicircle P ∘ fun t => edge P * Real.sin t) u * (edge P * Real.cos u)) =
        ∫ u in (0 : ℝ)..(Real.pi / 2), (2 * P / Real.pi) * Real.cos u ^ 2 := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hu
      have hcos : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
      have hm : localMu P (edge P * Real.sin u) = P * Real.cos u ^ 2 := by
        unfold localMu
        have hp := Real.sin_sq_add_cos_sq u
        linear_combination -(Real.sin u) ^ 2 / 2 * hsq - P * hp
      have hnn : 0 ≤ P * Real.cos u ^ 2 := mul_nonneg hP (sq_nonneg _)
      simp only [Function.comp_apply, semicircle, hm, max_eq_right hnn]
      rw [show 2 * (P * Real.cos u ^ 2) = (2 * P) * Real.cos u ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hcos]
      change (edge P * Real.cos u / Real.pi) * (edge P * Real.cos u) = _
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
      linear_combination Real.cos u ^ 2 * hsq
    rw [hpolar, intervalIntegral.integral_const_mul, second_cos]
    field_simp [Real.pi_pos.ne']
    ring
  rw [hhalf]; ring

theorem semicircle_energy {P : ℝ} (hP : 0 ≤ P) :
    (∫ y, ((Real.pi ^ 2 / 6) * (semicircle P y) ^ 3 + (y ^ 2 / 2) * semicircle P y)) = P ^ 2 / 2 := by
  have hpt : ∀ y : ℝ, (Real.pi ^ 2 / 6) * (semicircle P y) ^ 3 + (y ^ 2 / 2) * semicircle P y =
      P * semicircle P y - continuumPressure (localMu P y) := by
    intro y
    by_cases hloc : 0 ≤ localMu P y
    · have ha : max 0 (localMu P y) = localMu P y := max_eq_right hloc
      unfold semicircle continuumPressure
      rw [ha]
      have hcube : Real.sqrt (2 * localMu P y) ^ 3 = (2 * localMu P y) * Real.sqrt (2 * localMu P y) := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt (by linarith)]
      have h2 : Real.sqrt (2 * localMu P y) = Real.sqrt 2 * Real.sqrt (localMu P y) :=
        Real.sqrt_mul (by norm_num) _
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hy2 : y ^ 2 / 2 = P - localMu P y := by unfold localMu; ring
      rw [div_pow, hcube, h2, hy2]
      field_simp [hpi]
      ring
    · push_neg at hloc
      have ha : max 0 (localMu P y) = 0 := max_eq_left hloc.le
      simp [semicircle, continuumPressure, ha]
  simp_rw [hpt]
  have hint1 : Integrable (fun y => P * semicircle P y) volume :=
    ((semicircle_continuous P).integrable_of_hasCompactSupport (semicircle_compact hP)).const_mul P
  rw [integral_sub hint1 (continuumPressure_integrable hP), integral_const_mul,
    semicircle_mass hP, continuumPressure_integral_univ hP]
  ring

/-! ### Trapped variational functional `F_t(p_-, p_+)` and scaled functional `ℱ(u, a, c; p)` -/

structure AdmissibleProfile (pD pU : ℝ) where
  rD : ℝ → ℝ
  rU : ℝ → ℝ
  measD : Measurable rD
  measU : Measurable rU
  nonnegD : ∀ y, 0 ≤ rD y
  nonnegU : ∀ y, 0 ≤ rU y
  intD : Integrable rD volume
  intU : Integrable rU volume
  massD : (∫ y, rD y) = pD
  massU : (∫ y, rU y) = pU
  cubeD : Integrable (fun y => rD y ^ 3) volume
  cubeU : Integrable (fun y => rU y ^ 3) volume
  momD : Integrable (fun y => (y ^ 2 / 2) * rD y) volume
  momU : Integrable (fun y => (y ^ 2 / 2) * rU y) volume

theorem profile_bulk_integrable {pD pU : ℝ} (ρ : AdmissibleProfile pD pU) (c : ℝ) :
    Integrable (fun y => quadrantBulk c (ρ.rD y) (ρ.rU y)) volume := by
  have hmeas : AEStronglyMeasurable (fun y => quadrantBulk c (ρ.rD y) (ρ.rU y)) volume := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ => quadrantBulk c q.1 q.2) quadrant :=
      quadrantBulk_continuousOn c
    have hmap : Measurable (fun y => (ρ.rD y, ρ.rU y)) := ρ.measD.prodMk ρ.measU
    have hmem : ∀ y, (ρ.rD y, ρ.rU y) ∈ quadrant := fun y => ⟨ρ.nonnegD y, ρ.nonnegU y⟩
    have hm : Measurable (fun y => quadrantBulk c (ρ.rD y) (ρ.rU y)) :=
      (continuousOn_iff_continuous_restrict.mp hcont).measurable.comp
        (hmap.subtype_mk (h := hmem))
    exact hm.aestronglyMeasurable
  have hsum_cube : Integrable (fun y => (ρ.rD y + ρ.rU y) ^ 3) volume := by
    have hdom : Integrable (fun y => 4 * (ρ.rD y ^ 3 + ρ.rU y ^ 3)) volume :=
      (ρ.cubeD.add ρ.cubeU).const_mul 4
    refine hdom.mono' ((ρ.measD.add ρ.measU).pow_const 3).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (add_nonneg (ρ.nonnegD y) (ρ.nonnegU y)) 3)]
    have h1 := ρ.nonnegD y
    have h2 := ρ.nonnegU y
    nlinarith [sq_nonneg (ρ.rD y - ρ.rU y)]
  have hdom : Integrable (fun y => (Real.pi ^ 2 / 6) * (ρ.rD y + ρ.rU y) ^ 3 +
      (28 / 3) * (max (-c) 0) ^ 2 * (ρ.rD y + ρ.rU y)) volume :=
    (hsum_cube.const_mul _).add ((ρ.intD.add ρ.intU).const_mul _)
  refine hdom.mono' hmeas ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact quadrantBulk_abs_bound c (ρ.rD y) (ρ.rU y) (ρ.nonnegD y) (ρ.nonnegU y)

noncomputable def profileEnergy (t : ℝ) {pD pU : ℝ} (ρ : AdmissibleProfile pD pU) : ℝ :=
  ∫ y, (quadrantBulk t (ρ.rD y) (ρ.rU y) + (y ^ 2 / 2) * (ρ.rD y + ρ.rU y))

noncomputable def scaledProfileEnergy (u a c : ℝ) {pD pU : ℝ} (ρ : AdmissibleProfile pD pU) : ℝ :=
  ∫ y, (a * quadrantBulk u (ρ.rD y / a) (ρ.rU y / a) + c * ((y ^ 2 / 2) * (ρ.rD y + ρ.rU y)))

noncomputable def trappedFunctional (t pD pU : ℝ) : ℝ :=
  sInf (Set.range fun ρ : AdmissibleProfile pD pU => profileEnergy t ρ)

noncomputable def scaledTrappedFunctional (u a c pD pU : ℝ) : ℝ :=
  sInf (Set.range fun ρ : AdmissibleProfile pD pU => scaledProfileEnergy u a c ρ)

private theorem semicircle_cube_integrable {P : ℝ} (hP : 0 ≤ P) :
    Integrable (fun y => semicircle P y ^ 3) volume := by
  have hc : Continuous (fun y => semicircle P y ^ 3) := (semicircle_continuous P).pow 3
  have hcs : HasCompactSupport (fun y => semicircle P y ^ 3) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -edge P) (b := edge P))
      fun y hy => by
        by_contra h
        have h0 := semicircle_zero_outside hP (abs_ge_edge_of_not_Icc h)
        exact hy (by simp [h0])
  exact hc.integrable_of_hasCompactSupport hcs

private theorem semicircle_mom_integrable {P : ℝ} (hP : 0 ≤ P) :
    Integrable (fun y => (y ^ 2 / 2) * semicircle P y) volume := by
  have hc : Continuous (fun y => (y ^ 2 / 2) * semicircle P y) :=
    ((continuous_pow 2).div_const 2).mul (semicircle_continuous P)
  have hcs : HasCompactSupport (fun y => (y ^ 2 / 2) * semicircle P y) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -edge P) (b := edge P))
      fun y hy => by
        by_contra h
        have h0 := semicircle_zero_outside hP (abs_ge_edge_of_not_Icc h)
        exact hy (by simp [h0])
  exact hc.integrable_of_hasCompactSupport hcs

/-- The canonical semicircle trial profile at masses `(pD, pU)` (giving `F_t(pD, pU) ≤ (pD+pU)²/2`). -/
noncomputable def semicircleProfile {pD pU : ℝ} (hD : 0 ≤ pD) (hU : 0 ≤ pU) :
    AdmissibleProfile pD pU where
  rD := fun y => (if pD + pU = 0 then 0 else pD / (pD + pU)) * semicircle (pD + pU) y
  rU := fun y => (if pD + pU = 0 then 0 else pU / (pD + pU)) * semicircle (pD + pU) y
  measD := (continuous_const.mul (semicircle_continuous (pD + pU))).measurable
  measU := (continuous_const.mul (semicircle_continuous (pD + pU))).measurable
  nonnegD := fun y => mul_nonneg (by split_ifs <;> positivity) (semicircle_nonneg _ _)
  nonnegU := fun y => mul_nonneg (by split_ifs <;> positivity) (semicircle_nonneg _ _)
  intD := ((semicircle_continuous (pD + pU)).integrable_of_hasCompactSupport
    (semicircle_compact (add_nonneg hD hU))).const_mul _
  intU := ((semicircle_continuous (pD + pU)).integrable_of_hasCompactSupport
    (semicircle_compact (add_nonneg hD hU))).const_mul _
  massD := by
    rw [integral_const_mul, semicircle_mass (add_nonneg hD hU)]
    split_ifs with h0
    · linarith
    · exact div_mul_cancel₀ _ h0
  massU := by
    rw [integral_const_mul, semicircle_mass (add_nonneg hD hU)]
    split_ifs with h0
    · linarith
    · exact div_mul_cancel₀ _ h0
  cubeD := by
    have : (fun y => ((if pD + pU = 0 then 0 else pD / (pD + pU)) * semicircle (pD + pU) y) ^ 3) =
        fun y => (if pD + pU = 0 then 0 else pD / (pD + pU)) ^ 3 * semicircle (pD + pU) y ^ 3 :=
      funext fun y => mul_pow _ _ _
    rw [this]
    exact (semicircle_cube_integrable (add_nonneg hD hU)).const_mul _
  cubeU := by
    have : (fun y => ((if pD + pU = 0 then 0 else pU / (pD + pU)) * semicircle (pD + pU) y) ^ 3) =
        fun y => (if pD + pU = 0 then 0 else pU / (pD + pU)) ^ 3 * semicircle (pD + pU) y ^ 3 :=
      funext fun y => mul_pow _ _ _
    rw [this]
    exact (semicircle_cube_integrable (add_nonneg hD hU)).const_mul _
  momD := by
    have : (fun y => (y ^ 2 / 2) * ((if pD + pU = 0 then 0 else pD / (pD + pU)) * semicircle (pD + pU) y)) =
        fun y => (if pD + pU = 0 then 0 else pD / (pD + pU)) * ((y ^ 2 / 2) * semicircle (pD + pU) y) :=
      funext fun y => by ring
    rw [this]; exact (semicircle_mom_integrable (add_nonneg hD hU)).const_mul _
  momU := by
    have : (fun y => (y ^ 2 / 2) * ((if pD + pU = 0 then 0 else pU / (pD + pU)) * semicircle (pD + pU) y)) =
        fun y => (if pD + pU = 0 then 0 else pU / (pD + pU)) * ((y ^ 2 / 2) * semicircle (pD + pU) y) :=
      funext fun y => by ring
    rw [this]; exact (semicircle_mom_integrable (add_nonneg hD hU)).const_mul _

theorem admissible_nonempty {pD pU : ℝ} (hD : 0 ≤ pD) (hU : 0 ≤ pU) :
    Nonempty (AdmissibleProfile pD pU) :=
  ⟨semicircleProfile hD hU⟩

private theorem range_profileEnergy_nonempty {t pD pU : ℝ} (hD : 0 ≤ pD) (hU : 0 ≤ pU) :
    (Set.range fun ρ : AdmissibleProfile pD pU => profileEnergy t ρ).Nonempty :=
  ⟨_, semicircleProfile hD hU, rfl⟩

theorem profileEnergy_lower {t pD pU θ : ℝ} (hD : 0 ≤ pD) (hU : 0 ≤ pU)
    (hθ : 0 < θ) (hθ1 : θ < 1) (ρ : AdmissibleProfile pD pU) :
    (Real.sqrt (1 - θ) / 2) * (pD ^ 2 + pU ^ 2) -
        (14 / 3) * (max (-t) 0) ^ 2 / θ * min pD pU ≤
      profileEnergy t ρ := by
  have hk : 0 < 1 - θ := sub_pos.mpr hθ1
  let M : ℝ := (14 / 3) * (max (-t) 0) ^ 2 / θ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hmin_int : Integrable (fun y => min (ρ.rD y) (ρ.rU y)) volume := by
    refine ρ.intD.mono' (ρ.measD.min ρ.measU).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (ρ.nonnegD y) (ρ.nonnegU y))]
    exact min_le_left _ _
  have hmin_le : (∫ y, min (ρ.rD y) (ρ.rU y)) ≤ min pD pU := by
    rw [le_min_iff]
    exact ⟨(integral_mono hmin_int ρ.intD (fun y => min_le_left _ _)).trans_eq ρ.massD,
      (integral_mono hmin_int ρ.intU (fun y => min_le_right _ _)).trans_eq ρ.massU⟩
  have hA : Integrable (fun y => (1 - θ) * (Real.pi ^ 2 / 6) * ρ.rD y ^ 3 + (y ^ 2 / 2) * ρ.rD y) volume :=
    (ρ.cubeD.const_mul ((1 - θ) * (Real.pi ^ 2 / 6))).add ρ.momD
  have hB : Integrable (fun y => (1 - θ) * (Real.pi ^ 2 / 6) * ρ.rU y ^ 3 + (y ^ 2 / 2) * ρ.rU y) volume :=
    (ρ.cubeU.const_mul ((1 - θ) * (Real.pi ^ 2 / 6))).add ρ.momU
  have hC : Integrable (fun y => M * min (ρ.rD y) (ρ.rU y)) volume := hmin_int.const_mul M
  have hlow_int : Integrable (fun y =>
      ((1 - θ) * (Real.pi ^ 2 / 6) * ρ.rD y ^ 3 + (y ^ 2 / 2) * ρ.rD y) +
      ((1 - θ) * (Real.pi ^ 2 / 6) * ρ.rU y ^ 3 + (y ^ 2 / 2) * ρ.rU y) -
      M * min (ρ.rD y) (ρ.rU y)) volume := (hA.add hB).sub hC
  have hprof_int : Integrable (fun y => quadrantBulk t (ρ.rD y) (ρ.rU y) +
      (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) volume := by
    have hmom : Integrable (fun y => (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) volume := by
      have : (fun y => (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) =
          fun y => (y ^ 2 / 2) * ρ.rD y + (y ^ 2 / 2) * ρ.rU y := funext fun y => by ring
      rw [this]; exact ρ.momD.add ρ.momU
    exact (profile_bulk_integrable ρ t).add hmom
  have hstep := integral_mono hlow_int hprof_int fun y => by
    have hq := quadrantBulk_stability_lower t (ρ.rD y) (ρ.rU y) θ (ρ.nonnegD y) (ρ.nonnegU y)
      hθ hθ1.le
    dsimp [M]
    linarith
  have hsplit : (∫ y, (((1 - θ) * (Real.pi ^ 2 / 6) * ρ.rD y ^ 3 + (y ^ 2 / 2) * ρ.rD y) +
      ((1 - θ) * (Real.pi ^ 2 / 6) * ρ.rU y ^ 3 + (y ^ 2 / 2) * ρ.rU y) -
      M * min (ρ.rD y) (ρ.rU y))) =
      (∫ y, ((1 - θ) * (Real.pi ^ 2 / 6) * ρ.rD y ^ 3 + (y ^ 2 / 2) * ρ.rD y)) +
      (∫ y, ((1 - θ) * (Real.pi ^ 2 / 6) * ρ.rU y ^ 3 + (y ^ 2 / 2) * ρ.rU y)) -
      M * (∫ y, min (ρ.rD y) (ρ.rU y)) := by
    have hAB : Integrable (fun y =>
        ((1 - θ) * (Real.pi ^ 2 / 6) * ρ.rD y ^ 3 + (y ^ 2 / 2) * ρ.rD y) +
        ((1 - θ) * (Real.pi ^ 2 / 6) * ρ.rU y ^ 3 + (y ^ 2 / 2) * ρ.rU y)) volume := hA.add hB
    rw [integral_sub hAB hC, integral_add hA hB, integral_const_mul]
  rw [hsplit] at hstep
  have htfD := thomasFermi_lower hk hD ρ.nonnegD ρ.intD ρ.massD ρ.cubeD ρ.momD
  have htfU := thomasFermi_lower hk hU ρ.nonnegU ρ.intU ρ.massU ρ.cubeU ρ.momU
  have hMmin := mul_le_mul_of_nonneg_left hmin_le hM
  dsimp [profileEnergy, M] at hstep hMmin ⊢
  linarith

theorem trappedFunctional_bddBelow {t pD pU : ℝ} (hD : 0 ≤ pD) (hU : 0 ≤ pU) :
    BddBelow (Set.range fun ρ : AdmissibleProfile pD pU => profileEnergy t ρ) := by
  refine ⟨(Real.sqrt (1 - 1 / 2) / 2) * (pD ^ 2 + pU ^ 2) -
      (14 / 3) * (max (-t) 0) ^ 2 / (1 / 2) * min pD pU, ?_⟩
  rintro _ ⟨ρ, rfl⟩
  exact profileEnergy_lower hD hU (by norm_num) (by norm_num) ρ

/-- Bounds (9.4) on `F_t(p_-, p_+)`. -/
theorem trappedFunctional_bounds {t pD pU θ : ℝ} (hD : 0 ≤ pD) (hU : 0 ≤ pU)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    (Real.sqrt (1 - θ) / 2) * (pD ^ 2 + pU ^ 2) -
        (14 / 3) * (max (-t) 0) ^ 2 / θ * min pD pU ≤
      trappedFunctional t pD pU ∧
    trappedFunctional t pD pU ≤ (pD + pU) ^ 2 / 2 := by
  constructor
  · apply le_csInf (range_profileEnergy_nonempty hD hU)
    rintro _ ⟨ρ, rfl⟩
    exact profileEnergy_lower hD hU hθ hθ1 ρ
  · refine (csInf_le (trappedFunctional_bddBelow hD hU)
      ⟨semicircleProfile hD hU, rfl⟩).trans ?_
    have hP : 0 ≤ pD + pU := add_nonneg hD hU
    have hEq : ∀ y, (semicircleProfile hD hU).rD y + (semicircleProfile hD hU).rU y =
        semicircle (pD + pU) y := by
      intro y
      simp only [semicircleProfile]
      by_cases hsum : pD + pU = 0
      · simp only [hsum, ↓reduceIte, zero_mul, add_zero]
        have hzero : semicircle 0 y = 0 := by
          unfold semicircle localMu
          have hle : 0 - y ^ 2 / 2 ≤ 0 := by linarith [sq_nonneg y]
          rw [max_eq_left hle, mul_zero, Real.sqrt_zero, zero_div]
        exact hzero.symm
      · simp only [hsum, ↓reduceIte]
        rw [← add_mul, ← add_div, div_self hsum, one_mul]
    have hcube : Integrable (fun y => (Real.pi ^ 2 / 6) * semicircle (pD + pU) y ^ 3) volume :=
      (semicircle_cube_integrable hP).const_mul _
    have hmom : Integrable (fun y => (y ^ 2 / 2) * semicircle (pD + pU) y) volume :=
      semicircle_mom_integrable hP
    have hprof_int : Integrable (fun y => quadrantBulk t ((semicircleProfile hD hU).rD y)
        ((semicircleProfile hD hU).rU y) + (y ^ 2 / 2) *
        ((semicircleProfile hD hU).rD y + (semicircleProfile hD hU).rU y)) volume := by
      refine (profile_bulk_integrable (semicircleProfile hD hU) t).add ?_
      simpa [hEq] using hmom
    have hle := integral_mono hprof_int (hcube.add hmom) fun y => by
      have hq := quadrantBulk_le_total_cube t ((semicircleProfile hD hU).rD y)
        ((semicircleProfile hD hU).rU y) ((semicircleProfile hD hU).nonnegD y)
        ((semicircleProfile hD hU).nonnegU y)
      rw [hEq y] at hq ⊢
      dsimp only [Pi.add_apply]
      linarith
    exact hle.trans_eq (semicircle_energy hP)

/-- Exact scaling of the scaled trapped functional (eq. (9.2)). -/
theorem scaledTrappedFunctional_eq {u a c pD pU : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hD : 0 ≤ pD) (hU : 0 ≤ pU) :
    scaledTrappedFunctional u a c pD pU =
      (Real.sqrt c / a) * trappedFunctional (Real.sqrt a * (Real.sqrt (Real.sqrt c))⁻¹ * u) pD pU := by
  let β : ℝ := (Real.sqrt a)⁻¹ * (Real.sqrt (Real.sqrt c))⁻¹
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ_sq : β ^ 2 = (a * Real.sqrt c)⁻¹ := by
    dsimp [β]
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (Real.sqrt_nonneg c),
      mul_inv]
  have hcoef1 : a * (a * β)⁻¹ ^ 3 = β⁻¹ * (Real.sqrt c / a) := by
    have h1 : (a * β) ^ 3 = a ^ 3 * β ^ 2 * β := by ring
    rw [inv_pow, h1, hβ_sq]
    field_simp [ha.ne', hβ.ne', (Real.sqrt_pos.2 hc).ne']
    ring
  have hcoef2 : c * β ^ 2 = Real.sqrt c / a := by
    rw [hβ_sq]
    have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    field_simp [ha.ne', (Real.sqrt_pos.2 hc).ne']
    linear_combination -a * hsc
  have hcoupl : u / (a * β)⁻¹ = Real.sqrt a * (Real.sqrt (Real.sqrt c))⁻¹ * u := by
    dsimp [β]
    have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsc : Real.sqrt (Real.sqrt c) ≠ 0 := (Real.sqrt_pos.2 (Real.sqrt_pos.2 hc)).ne'
    field_simp [ha.ne', (Real.sqrt_pos.2 ha).ne', hsc]
    linear_combination -u * Real.sqrt (Real.sqrt c) * hsa
  let pull (s : AdmissibleProfile pD pU) : AdmissibleProfile pD pU := by
    have hmeas_div : Measurable (fun y : ℝ => y / β) := measurable_id.div_const β
    have hscale_int {f : ℝ → ℝ} (hf : Integrable f volume) :
        Integrable (fun y => f (y / β) / β) volume ∧ (∫ y, f (y / β) / β) = ∫ x, f x := by
      have h1 : Integrable (fun y => f (β⁻¹ * y)) volume :=
        hf.comp_mul_left' (inv_ne_zero hβ.ne')
      have h2 : (fun y => f (y / β) / β) = fun y => β⁻¹ * f (β⁻¹ * y) := by
        funext y; simp [div_eq_mul_inv, mul_comm]
      refine ⟨h2 ▸ h1.const_mul β⁻¹, ?_⟩
      rw [h2, integral_const_mul, Measure.integral_comp_mul_left f β⁻¹,
        inv_inv, abs_of_pos hβ, smul_eq_mul, inv_mul_cancel_left₀ hβ.ne']
    have hcube_int {f : ℝ → ℝ} (hf : Integrable (fun x => f x ^ 3) volume) :
        Integrable (fun y => (f (y / β) / β) ^ 3) volume := by
      have h1 : Integrable (fun y => f (β⁻¹ * y) ^ 3) volume :=
        hf.comp_mul_left' (inv_ne_zero hβ.ne')
      have h2 : (fun y => (f (y / β) / β) ^ 3) = fun y => (β ^ 3)⁻¹ * f (β⁻¹ * y) ^ 3 := by
        funext y; simp [div_eq_mul_inv, mul_pow, mul_comm]
      exact h2 ▸ h1.const_mul _
    have hmom_int {f : ℝ → ℝ} (hf : Integrable (fun x => (x ^ 2 / 2) * f x) volume) :
        Integrable (fun y => (y ^ 2 / 2) * (f (y / β) / β)) volume := by
      have h1 : Integrable (fun y => ((β⁻¹ * y) ^ 2 / 2) * f (β⁻¹ * y)) volume :=
        hf.comp_mul_left' (inv_ne_zero hβ.ne')
      have h2 : (fun y => (y ^ 2 / 2) * (f (y / β) / β)) =
          fun y => β * (((β⁻¹ * y) ^ 2 / 2) * f (β⁻¹ * y)) := by
        funext y; field_simp [hβ.ne']; ring
      exact h2 ▸ h1.const_mul β
    exact {
      rD := fun y => s.rD (y / β) / β,
      rU := fun y => s.rU (y / β) / β,
      measD := (s.measD.comp hmeas_div).div_const β,
      measU := (s.measU.comp hmeas_div).div_const β,
      nonnegD := fun y => div_nonneg (s.nonnegD _) hβ.le,
      nonnegU := fun y => div_nonneg (s.nonnegU _) hβ.le,
      intD := (hscale_int s.intD).1,
      intU := (hscale_int s.intU).1,
      massD := (hscale_int s.intD).2.trans s.massD,
      massU := (hscale_int s.intU).2.trans s.massU,
      cubeD := hcube_int s.cubeD,
      cubeU := hcube_int s.cubeU,
      momD := hmom_int s.momD,
      momU := hmom_int s.momU }
  have hpull_energy (s : AdmissibleProfile pD pU) :
      scaledProfileEnergy u a c (pull s) =
        (Real.sqrt c / a) * profileEnergy (Real.sqrt a * (Real.sqrt (Real.sqrt c))⁻¹ * u) s := by
    unfold scaledProfileEnergy profileEnergy
    have hsub : ∀ y : ℝ,
        a * quadrantBulk u ((pull s).rD y / a) ((pull s).rU y / a) +
          c * ((y ^ 2 / 2) * ((pull s).rD y + (pull s).rU y)) =
        β⁻¹ * ((Real.sqrt c / a) * (quadrantBulk (Real.sqrt a * (Real.sqrt (Real.sqrt c))⁻¹ * u)
          (s.rD (β⁻¹ * y)) (s.rU (β⁻¹ * y)) +
          ((β⁻¹ * y) ^ 2 / 2) * (s.rD (β⁻¹ * y) + s.rU (β⁻¹ * y)))) := by
      intro y
      dsimp only [pull]
      have hdivD : s.rD (y / β) / β / a = (a * β)⁻¹ * s.rD (β⁻¹ * y) := by
        rw [div_eq_inv_mul y β, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
        ring
      have hdivU : s.rU (y / β) / β / a = (a * β)⁻¹ * s.rU (β⁻¹ * y) := by
        rw [div_eq_inv_mul y β, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
        ring
      rw [hdivD, hdivU, quadrantBulk_scale u (s.rD (β⁻¹ * y)) (s.rU (β⁻¹ * y)) (a * β)⁻¹
        (s.nonnegD _) (s.nonnegU _) (inv_pos.mpr (mul_pos ha hβ)), hcoupl]
      have hq2 : c * ((y ^ 2 / 2) * (s.rD (y / β) / β + s.rU (y / β) / β)) =
          β⁻¹ * ((Real.sqrt c / a) * (((β⁻¹ * y) ^ 2 / 2) * (s.rD (β⁻¹ * y) + s.rU (β⁻¹ * y)))) := by
        rw [show y / β = β⁻¹ * y by rw [div_eq_mul_inv, mul_comm], ← hcoef2]
        field_simp [hβ.ne']
        ring
      rw [← mul_assoc, hcoef1, hq2]
      ring
    simp_rw [hsub]
    rw [integral_const_mul, integral_const_mul,
      Measure.integral_comp_mul_left (fun x => quadrantBulk (Real.sqrt a * (Real.sqrt (Real.sqrt c))⁻¹ * u)
        (s.rD x) (s.rU x) + (x ^ 2 / 2) * (s.rD x + s.rU x)) β⁻¹,
      inv_inv, abs_of_pos hβ, smul_eq_mul]
    field_simp [hβ.ne']
    ring
  have hsurj : ∀ r : AdmissibleProfile pD pU, ∃ s : AdmissibleProfile pD pU,
      scaledProfileEnergy u a c r =
        (Real.sqrt c / a) * profileEnergy (Real.sqrt a * (Real.sqrt (Real.sqrt c))⁻¹ * u) s := by
    intro r
    have hmeas_mul : Measurable (fun x : ℝ => β * x) := measurable_const.mul measurable_id
    have hpush_int {f : ℝ → ℝ} (hf : Integrable f volume) :
        Integrable (fun x => β * f (β * x)) volume ∧ (∫ x, β * f (β * x)) = ∫ y, f y := by
      have h1 : Integrable (fun x => f (β * x)) volume := hf.comp_mul_left' hβ.ne'
      refine ⟨h1.const_mul β, ?_⟩
      rw [integral_const_mul, Measure.integral_comp_mul_left f β,
        abs_of_pos (inv_pos.mpr hβ), smul_eq_mul, mul_inv_cancel_left₀ hβ.ne']
    have hcube_int {f : ℝ → ℝ} (hf : Integrable (fun y => f y ^ 3) volume) :
        Integrable (fun x => (β * f (β * x)) ^ 3) volume := by
      have h1 : Integrable (fun x => f (β * x) ^ 3) volume := hf.comp_mul_left' hβ.ne'
      have h2 : (fun x => (β * f (β * x)) ^ 3) = fun x => β ^ 3 * f (β * x) ^ 3 :=
        funext fun x => by ring
      exact h2 ▸ h1.const_mul _
    have hmom_int {f : ℝ → ℝ} (hf : Integrable (fun y => (y ^ 2 / 2) * f y) volume) :
        Integrable (fun x => (x ^ 2 / 2) * (β * f (β * x))) volume := by
      have h1 : Integrable (fun x => ((β * x) ^ 2 / 2) * f (β * x)) volume :=
        hf.comp_mul_left' hβ.ne'
      have h2 : (fun x => (x ^ 2 / 2) * (β * f (β * x))) =
          fun x => β⁻¹ * (((β * x) ^ 2 / 2) * f (β * x)) :=
        funext fun x => by field_simp [hβ.ne']; ring
      exact h2 ▸ h1.const_mul _
    let s : AdmissibleProfile pD pU := {
      rD := fun x => β * r.rD (β * x),
      rU := fun x => β * r.rU (β * x),
      measD := measurable_const.mul (r.measD.comp hmeas_mul),
      measU := measurable_const.mul (r.measU.comp hmeas_mul),
      nonnegD := fun x => mul_nonneg hβ.le (r.nonnegD _),
      nonnegU := fun x => mul_nonneg hβ.le (r.nonnegU _),
      intD := (hpush_int r.intD).1,
      intU := (hpush_int r.intU).1,
      massD := (hpush_int r.intD).2.trans r.massD,
      massU := (hpush_int r.intU).2.trans r.massU,
      cubeD := hcube_int r.cubeD,
      cubeU := hcube_int r.cubeU,
      momD := hmom_int r.momD,
      momU := hmom_int r.momU }
    refine ⟨s, ?_⟩
    rw [← hpull_energy s]
    unfold scaledProfileEnergy
    congr 1; funext y
    have heD : (pull s).rD y = r.rD y := by
      dsimp [pull, s]
      rw [mul_div_cancel₀ _ hβ.ne', mul_div_cancel_left₀ _ hβ.ne']
    have heU : (pull s).rU y = r.rU y := by
      dsimp [pull, s]
      rw [mul_div_cancel₀ _ hβ.ne', mul_div_cancel_left₀ _ hβ.ne']
    rw [heD, heU]
  have hset : (Set.range fun ρ : AdmissibleProfile pD pU => scaledProfileEnergy u a c ρ) =
      (fun z => (Real.sqrt c / a) * z) ''
        (Set.range fun s : AdmissibleProfile pD pU =>
          profileEnergy (Real.sqrt a * (Real.sqrt (Real.sqrt c))⁻¹ * u) s) := by
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨s, hs⟩ := hsurj r
      exact ⟨_, ⟨s, rfl⟩, hs.symm⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨pull s, hpull_energy s⟩
  unfold scaledTrappedFunctional trappedFunctional
  rw [hset]
  have hpos : 0 < Real.sqrt c / a := div_pos (Real.sqrt_pos.2 hc) ha
  have hne := range_profileEnergy_nonempty
    (t := Real.sqrt a * (Real.sqrt (Real.sqrt c))⁻¹ * u) hD hU
  have hbb := trappedFunctional_bddBelow (t := Real.sqrt a * (Real.sqrt (Real.sqrt c))⁻¹ * u) hD hU
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w, hw, hlt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf _) (div_pos hε hpos))
    have hbb' : BddBelow ((fun z => Real.sqrt c / a * z) ''
        range fun ρ : AdmissibleProfile pD pU =>
          profileEnergy (Real.sqrt a * (Real.sqrt (Real.sqrt c))⁻¹ * u) ρ) := by
      obtain ⟨B, hB⟩ := hbb
      exact ⟨Real.sqrt c / a * B, by rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hB hy) hpos.le⟩
    have hle := csInf_le hbb' ⟨w, hw, rfl⟩
    have hmul := mul_lt_mul_of_pos_left hlt hpos
    rw [mul_add, mul_div_cancel₀ _ hpos.ne'] at hmul
    exact hle.trans hmul.le
  · apply le_csInf (hne.image _)
    rintro _ ⟨w, hw, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbb hw) hpos.le

/-! ### Convexity in masses, concavity & monotonicity in coupling, and joint continuity of `F` -/

theorem trappedFunctional_mono_coupling {t t' pD pU : ℝ} (htt' : t ≤ t')
    (hD : 0 ≤ pD) (hU : 0 ≤ pU) :
    trappedFunctional t pD pU ≤ trappedFunctional t' pD pU := by
  apply le_csInf (range_profileEnergy_nonempty hD hU)
  rintro _ ⟨ρ, rfl⟩
  refine (csInf_le (trappedFunctional_bddBelow hD hU) ⟨ρ, rfl⟩).trans ?_
  unfold profileEnergy
  have hint (s : ℝ) : Integrable (fun y => quadrantBulk s (ρ.rD y) (ρ.rU y) +
      (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) volume := by
    refine (profile_bulk_integrable ρ s).add ?_
    have : (fun y => (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) =
        fun y => (y ^ 2 / 2) * ρ.rD y + (y ^ 2 / 2) * ρ.rU y := funext fun y => by ring
    rw [this]; exact ρ.momD.add ρ.momU
  exact integral_mono (hint t) (hint t') fun y =>
    add_le_add_right (quadrantBulk_mono_coupling htt' (ρ.nonnegD y) (ρ.nonnegU y)) _

theorem trappedFunctional_concave_coupling (pD pU : ℝ) (hD : 0 ≤ pD) (hU : 0 ≤ pU) :
    ConcaveOn ℝ univ (fun t => trappedFunctional t pD pU) := by
  refine ⟨convex_univ, ?_⟩
  intro t₁ _ t₂ _ α β hα hβ hαβ
  apply le_csInf (range_profileEnergy_nonempty hD hU)
  rintro _ ⟨ρ, rfl⟩
  have h1 := csInf_le (trappedFunctional_bddBelow (t := t₁) hD hU) ⟨ρ, rfl⟩
  have h2 := csInf_le (trappedFunctional_bddBelow (t := t₂) hD hU) ⟨ρ, rfl⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)).trans ?_
  have hint (s : ℝ) : Integrable (fun y => quadrantBulk s (ρ.rD y) (ρ.rU y) +
      (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) volume := by
    refine (profile_bulk_integrable ρ s).add ?_
    have : (fun y => (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) =
        fun y => (y ^ 2 / 2) * ρ.rD y + (y ^ 2 / 2) * ρ.rU y := funext fun y => by ring
    rw [this]; exact ρ.momD.add ρ.momU
  unfold profileEnergy
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint t₁).const_mul α) ((hint t₂).const_mul β)]
  refine integral_mono (((hint t₁).const_mul α).add ((hint t₂).const_mul β))
    (hint (α * t₁ + β * t₂)) fun y => ?_
  have hc := (quadrantBulk_concave_coupling (ρ.rD y) (ρ.rU y) (ρ.nonnegD y) (ρ.nonnegU y)).2
    (mem_univ t₁) (mem_univ t₂) hα hβ hαβ
  dsimp only [smul_eq_mul] at hc
  linear_combination hc + (y ^ 2 / 2) * (ρ.rD y + ρ.rU y) * hαβ

theorem trappedFunctional_convexOn (t : ℝ) :
    ConvexOn ℝ quadrant (fun p : ℝ × ℝ => trappedFunctional t p.1 p.2) := by
  refine ⟨quadrant_convex, ?_⟩
  intro p hp q hq α β hα hβ hαβ
  have hpq := quadrant_convex hp hq hα hβ hαβ
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨_, ⟨ρ₁, rfl⟩, h1⟩ := exists_lt_of_csInf_lt
    (range_profileEnergy_nonempty (t := t) hp.1 hp.2)
    (lt_add_of_pos_right (trappedFunctional t p.1 p.2) (half_pos hε))
  obtain ⟨_, ⟨ρ₂, rfl⟩, h2⟩ := exists_lt_of_csInf_lt
    (range_profileEnergy_nonempty (t := t) hq.1 hq.2)
    (lt_add_of_pos_right (trappedFunctional t q.1 q.2) (half_pos hε))
  have hmix_cube {f g : ℝ → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
      (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y)
      (hf : Integrable (fun y => f y ^ 3) volume) (hg : Integrable (fun y => g y ^ 3) volume) :
      Integrable (fun y => (α * f y + β * g y) ^ 3) volume := by
    have hdom : Integrable (fun y => α * f y ^ 3 + β * g y ^ 3) volume :=
      (hf.const_mul α).add (hg.const_mul β)
    refine hdom.mono' (((measurable_const.mul hf_m).add (measurable_const.mul hg_m)).pow_const 3).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (add_nonneg (mul_nonneg hα (hf_nn y))
      (mul_nonneg hβ (hg_nn y))) 3)]
    have hc := (convexOn_pow 3).2 (hf_nn y) (hg_nn y) hα hβ hαβ
    simpa [smul_eq_mul] using hc
  let ρ : AdmissibleProfile (α * p.1 + β * q.1) (α * p.2 + β * q.2) := {
    rD := fun y => α * ρ₁.rD y + β * ρ₂.rD y,
    rU := fun y => α * ρ₁.rU y + β * ρ₂.rU y,
    measD := (measurable_const.mul ρ₁.measD).add (measurable_const.mul ρ₂.measD),
    measU := (measurable_const.mul ρ₁.measU).add (measurable_const.mul ρ₂.measU),
    nonnegD := fun y => add_nonneg (mul_nonneg hα (ρ₁.nonnegD y)) (mul_nonneg hβ (ρ₂.nonnegD y)),
    nonnegU := fun y => add_nonneg (mul_nonneg hα (ρ₁.nonnegU y)) (mul_nonneg hβ (ρ₂.nonnegU y)),
    intD := (ρ₁.intD.const_mul α).add (ρ₂.intD.const_mul β),
    intU := (ρ₁.intU.const_mul α).add (ρ₂.intU.const_mul β),
    massD := by
      rw [integral_add (ρ₁.intD.const_mul α) (ρ₂.intD.const_mul β),
        integral_const_mul, integral_const_mul, ρ₁.massD, ρ₂.massD],
    massU := by
      rw [integral_add (ρ₁.intU.const_mul α) (ρ₂.intU.const_mul β),
        integral_const_mul, integral_const_mul, ρ₁.massU, ρ₂.massU],
    cubeD := hmix_cube ρ₁.measD ρ₂.measD ρ₁.nonnegD ρ₂.nonnegD ρ₁.cubeD ρ₂.cubeD,
    cubeU := hmix_cube ρ₁.measU ρ₂.measU ρ₁.nonnegU ρ₂.nonnegU ρ₁.cubeU ρ₂.cubeU,
    momD := by
      have : (fun y => (y ^ 2 / 2) * (α * ρ₁.rD y + β * ρ₂.rD y)) =
          fun y => α * ((y ^ 2 / 2) * ρ₁.rD y) + β * ((y ^ 2 / 2) * ρ₂.rD y) :=
        funext fun y => by ring
      rw [this]; exact (ρ₁.momD.const_mul α).add (ρ₂.momD.const_mul β),
    momU := by
      have : (fun y => (y ^ 2 / 2) * (α * ρ₁.rU y + β * ρ₂.rU y)) =
          fun y => α * ((y ^ 2 / 2) * ρ₁.rU y) + β * ((y ^ 2 / 2) * ρ₂.rU y) :=
        funext fun y => by ring
      rw [this]; exact (ρ₁.momU.const_mul α).add (ρ₂.momU.const_mul β) }
  have hle : trappedFunctional t (α * p.1 + β * q.1) (α * p.2 + β * q.2) ≤ profileEnergy t ρ :=
    csInf_le (trappedFunctional_bddBelow hpq.1 hpq.2) ⟨ρ, rfl⟩
  have hint_fn {a b : ℝ} (σ : AdmissibleProfile a b) :
      Integrable (fun y => quadrantBulk t (σ.rD y) (σ.rU y) +
        (y ^ 2 / 2) * (σ.rD y + σ.rU y)) volume := by
    refine (profile_bulk_integrable σ t).add ?_
    have : (fun y => (y ^ 2 / 2) * (σ.rD y + σ.rU y)) =
        fun y => (y ^ 2 / 2) * σ.rD y + (y ^ 2 / 2) * σ.rU y := funext fun y => by ring
    rw [this]; exact σ.momD.add σ.momU
  have hprof_le : profileEnergy t ρ ≤ α * profileEnergy t ρ₁ + β * profileEnergy t ρ₂ := by
    unfold profileEnergy
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_fn ρ₁).const_mul α) ((hint_fn ρ₂).const_mul β)]
    refine integral_mono (hint_fn ρ) (((hint_fn ρ₁).const_mul α).add ((hint_fn ρ₂).const_mul β)) fun y => ?_
    have hcv := (quadrantBulk_convexOn t).2 (show (ρ₁.rD y, ρ₁.rU y) ∈ quadrant from ⟨ρ₁.nonnegD y, ρ₁.nonnegU y⟩)
      (show (ρ₂.rD y, ρ₂.rU y) ∈ quadrant from ⟨ρ₂.nonnegD y, ρ₂.nonnegU y⟩) hα hβ hαβ
    dsimp only [ρ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcv ⊢
    linarith
  have h1' : α * profileEnergy t ρ₁ ≤ α * (trappedFunctional t p.1 p.2 + ε / 2) :=
    mul_le_mul_of_nonneg_left h1.le hα
  have h2' : β * profileEnergy t ρ₂ ≤ β * (trappedFunctional t q.1 q.2 + ε / 2) :=
    mul_le_mul_of_nonneg_left h2.le hβ
  have hsum_eps : α * (ε / 2) + β * (ε / 2) ≤ ε := by nlinarith
  change trappedFunctional t (α * p.1 + β * q.1) (α * p.2 + β * q.2) ≤
    α * trappedFunctional t p.1 p.2 + β * trappedFunctional t q.1 q.2 + ε
  linarith only [hle, hprof_le, h1', h2', hsum_eps]

private theorem one_sub_le_sqrt_one_sub {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 - θ ≤ Real.sqrt (1 - θ) := by
  have h0 : 0 ≤ 1 - θ := by linarith
  have hsq : (1 - θ) ^ 2 ≤ 1 - θ := by nlinarith
  calc
    1 - θ = Real.sqrt ((1 - θ) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (1 - θ) := Real.sqrt_le_sqrt hsq

theorem trappedFunctional_axis_left (t P : ℝ) (hP : 0 ≤ P) :
    trappedFunctional t 0 P = P ^ 2 / 2 := by
  apply le_antisymm
  · simpa using (trappedFunctional_bounds (t := t) (θ := 1 / 2) le_rfl hP (by norm_num) (by norm_num)).2
  · apply le_of_forall_pos_le_add
    intro ε hε
    let θ : ℝ := min (1 / 2) (ε / (P ^ 2 + 1))
    have hθ : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hlo := (trappedFunctional_bounds (t := t) le_rfl hP hθ hθ1).1
    rw [min_eq_left hP, mul_zero, sub_zero, zero_pow (by decide), zero_add] at hlo
    have hsq := one_sub_le_sqrt_one_sub hθ.le hθ1.le
    have hθe : θ * (P ^ 2 / 2) ≤ ε := by
      have h1 : θ ≤ ε / (P ^ 2 + 1) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < P ^ 2 + 1)).mp h1
      nlinarith [sq_nonneg P]
    nlinarith [sq_nonneg P]

theorem trappedFunctional_axis_right (t P : ℝ) (hP : 0 ≤ P) :
    trappedFunctional t P 0 = P ^ 2 / 2 := by
  apply le_antisymm
  · simpa using (trappedFunctional_bounds (t := t) (θ := 1 / 2) hP le_rfl (by norm_num) (by norm_num)).2
  · apply le_of_forall_pos_le_add
    intro ε hε
    let θ : ℝ := min (1 / 2) (ε / (P ^ 2 + 1))
    have hθ : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hlo := (trappedFunctional_bounds (t := t) hP le_rfl hθ hθ1).1
    rw [min_eq_right hP, mul_zero, sub_zero, zero_pow (by decide), add_zero] at hlo
    have hsq := one_sub_le_sqrt_one_sub hθ.le hθ1.le
    have hθe : θ * (P ^ 2 / 2) ≤ ε := by
      have h1 : θ ≤ ε / (P ^ 2 + 1) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < P ^ 2 + 1)).mp h1
      nlinarith [sq_nonneg P]
    nlinarith [sq_nonneg P]

/-- 1D convex Lipschitz estimate on an interior subinterval. -/
private theorem lipschitz_of_convexOn_Icc {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hm : ∀ x ∈ Icc a b, m ≤ f x) (hM : ∀ x ∈ Icc a b, f x ≤ M)
    {δ : ℝ} (hδ : 0 < δ) {x y : ℝ}
    (hx : x ∈ Icc (a + δ) (b - δ)) (hy : y ∈ Icc (a + δ) (b - δ)) :
    |f x - f y| ≤ ((M - m) / δ) * |x - y| := by
  have hslope {u v : ℝ} (hu : u ∈ Icc (a + δ) (b - δ)) (hv : v ∈ Icc (a + δ) (b - δ))
      (huv : u < v) : |f v - f u| ≤ ((M - m) / δ) * (v - u) := by
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, by linarith [hu.1, hu.2]⟩
    have hb_mem : b ∈ Icc a b := ⟨by linarith [hu.1, hu.2], le_rfl⟩
    have hu' : u ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv' : v ∈ Icc a b := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1 := hf.secant_mono hu' ha_mem hv' (ne_of_lt (by linarith [hu.1])) (ne_of_gt huv)
      (by linarith [hu.1])
    have h2 := hf.secant_mono hv' hu' hb_mem (ne_of_lt huv) (ne_of_gt (by linarith [hv.2]))
      (by linarith [hv.2])
    have heq1 : (f a - f u) / (a - u) = (f u - f a) / (u - a) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    have heq2 : (f u - f v) / (u - v) = (f v - f u) / (v - u) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [heq1] at h1
    rw [heq2] at h2
    have hMm : 0 ≤ M - m := by linarith [hm u hu', hM u hu']
    have ha_le : -((M - m) / δ) ≤ (f u - f a) / (u - a) := by
      have hua : δ ≤ u - a := by linarith [hu.1]
      have hnum : -(M - m) ≤ f u - f a := by linarith [hm u hu', hM a ha_mem]
      rw [← neg_div, div_le_div_iff₀ hδ (by linarith)]
      nlinarith
    have hb_le : (f b - f v) / (b - v) ≤ (M - m) / δ := by
      have hbv : δ ≤ b - v := by linarith [hv.2]
      have hnum : f b - f v ≤ M - m := by linarith [hM b hb_mem, hm v hv']
      rw [div_le_div_iff₀ (by linarith) hδ]
      nlinarith
    have hsec : |((f v - f u) / (v - u))| ≤ (M - m) / δ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos (sub_pos.mpr huv), div_le_iff₀ (sub_pos.mpr huv)] at hsec
    exact hsec
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy)]
    exact hslope hx hy hxy
  · simp
  · rw [abs_of_pos (sub_pos.mpr hyx)]
    exact hslope hy hx hyx

private theorem lipschitz_of_concaveOn_Icc {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hm : ∀ x ∈ Icc a b, m ≤ f x) (hM : ∀ x ∈ Icc a b, f x ≤ M)
    {δ : ℝ} (hδ : 0 < δ) {x y : ℝ}
    (hx : x ∈ Icc (a + δ) (b - δ)) (hy : y ∈ Icc (a + δ) (b - δ)) :
    |f x - f y| ≤ ((M - m) / δ) * |x - y| := by
  have hneg := lipschitz_of_convexOn_Icc (f := fun z => -f z) (a := a) (b := b) (m := -M) (M := -m)
    hf.neg (fun z hz => neg_le_neg (hM z hz)) (fun z hz => neg_le_neg (hm z hz)) hδ hx hy
  have h1 : |-f x - -f y| = |f x - f y| := by rw [← abs_neg]; congr 1; ring
  have h2 : -m - -M = M - m := by ring
  rwa [h1, h2] at hneg

/-- Joint continuity of `F_t(p_-, p_+)` on `ℝ × [0, ∞)²` (Section 9). -/
theorem trappedFunctional_continuousOn :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => trappedFunctional z.1 z.2.1 z.2.2)
      (univ ×ˢ quadrant) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, pD₀, pU₀⟩ ⟨_, hpD₀, hpU₀⟩ ε hε
  by_cases hint : 0 < pD₀ ∧ 0 < pU₀
  · let δ : ℝ := min (min pD₀ pU₀ / 2) 1
    have hδ : 0 < δ := lt_min (div_pos (lt_min hint.1 hint.2) two_pos) zero_lt_one
    have hδD : 2 * δ ≤ pD₀ := by
      have : δ ≤ min pD₀ pU₀ / 2 := min_le_left _ _
      linarith [min_le_left pD₀ pU₀]
    have hδU : 2 * δ ≤ pU₀ := by
      have : δ ≤ min pD₀ pU₀ / 2 := min_le_left _ _
      linarith [min_le_right pD₀ pU₀]
    let Tmax : ℝ := |t₀| + 2 * δ
    let Pmax : ℝ := pD₀ + pU₀ + 4 * δ
    let Mval : ℝ := Pmax ^ 2 / 2
    let mval : ℝ := -(28 / 3) * Tmax ^ 2 * Pmax
    have hbox_bounds : ∀ t pD pU, t ∈ Icc (t₀ - 2 * δ) (t₀ + 2 * δ) →
        pD ∈ Icc (pD₀ - 2 * δ) (pD₀ + 2 * δ) → pU ∈ Icc (pU₀ - 2 * δ) (pU₀ + 2 * δ) →
        mval ≤ trappedFunctional t pD pU ∧ trappedFunctional t pD pU ≤ Mval := by
      intro t pD pU ht hpD hpU
      have hD0 : 0 ≤ pD := by linarith [hpD.1]
      have hU0 : 0 ≤ pU := by linarith [hpU.1]
      have hb := trappedFunctional_bounds (t := t) hD0 hU0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have htsq : max (-t) 0 ≤ Tmax := by
        apply max_le _ (by dsimp [Tmax]; positivity)
        dsimp [Tmax]
        linarith [ht.1, neg_abs_le t₀]
      have hmin : min pD pU ≤ Pmax :=
        (min_le_left _ _).trans (by dsimp [Pmax]; linarith [hpD.2, hU0])
      constructor
      · have hpos : 0 ≤ (Real.sqrt (1 - 1 / 2) / 2) * (pD ^ 2 + pU ^ 2) := by positivity
        have h1 : (max (-t) 0) ^ 2 ≤ Tmax ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) htsq 2
        have h2 : (14 / 3 : ℝ) * (max (-t) 0) ^ 2 / (1 / 2) * min pD pU ≤
            (28 / 3) * Tmax ^ 2 * Pmax := by
          have he : (14 / 3 : ℝ) * (max (-t) 0) ^ 2 / (1 / 2) = (28 / 3) * (max (-t) 0) ^ 2 := by ring
          rw [he]
          have h1' : (28 / 3 : ℝ) * (max (-t) 0) ^ 2 ≤ (28 / 3) * Tmax ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
          exact mul_le_mul h1' hmin (le_min hD0 hU0) (by positivity)
        dsimp [mval]
        linarith [hb.1]
      · refine hb.2.trans ?_
        have hsum : pD + pU ≤ Pmax := by dsimp [Pmax]; linarith [hpD.2, hpU.2]
        have hsq := pow_le_pow_left₀ (add_nonneg hD0 hU0) hsum 2
        dsimp [Mval]
        exact div_le_div_of_nonneg_right hsq (by norm_num)
    let L : ℝ := (Mval - mval) / δ
    have hL : 0 ≤ L := by
      dsimp [L, Mval, mval]
      have hP : 0 ≤ Pmax := by dsimp [Pmax]; linarith
      have hnum : 0 ≤ Pmax ^ 2 / 2 - -(28 / 3) * Tmax ^ 2 * Pmax := by
        have h1 : 0 ≤ Pmax ^ 2 / 2 := by positivity
        have h2 : 0 ≤ (28 / 3) * Tmax ^ 2 * Pmax := by positivity
        linarith
      exact div_nonneg hnum hδ.le
    let r : ℝ := min δ (ε / (3 * (L + 1)))
    have hr : 0 < r := lt_min hδ (div_pos hε (by positivity))
    refine ⟨r, hr, ?_⟩
    rintro ⟨t, pD, pU⟩ ⟨_, hpD, hpU⟩ hdist
    dsimp only at hpD hpU ⊢
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
    have hd1 : |t - t₀| < r := by simpa [Real.dist_eq] using hdist.1
    have hd2 : |pD - pD₀| < r := by simpa [Real.dist_eq] using hdist.2.1
    have hd3 : |pU - pU₀| < r := by simpa [Real.dist_eq] using hdist.2.2
    have hrt : |t - t₀| < δ := hd1.trans_le (min_le_left _ _)
    have hrD : |pD - pD₀| < δ := hd2.trans_le (min_le_left _ _)
    have hrU : |pU - pU₀| < δ := hd3.trans_le (min_le_left _ _)
    have hstep1 : |trappedFunctional t pD pU - trappedFunctional t₀ pD pU| ≤ L * |t - t₀| := by
      have hconc : ConcaveOn ℝ (Icc (t₀ - 2 * δ) (t₀ + 2 * δ)) (fun s => trappedFunctional s pD pU) :=
        (trappedFunctional_concave_coupling pD pU hpD hpU).subset (subset_univ _) (convex_Icc _ _)
      have hmemD : pD ∈ Icc (pD₀ - 2 * δ) (pD₀ + 2 * δ) :=
        ⟨by linarith [(abs_lt.mp hrD).1], by linarith [(abs_lt.mp hrD).2]⟩
      have hmemU : pU ∈ Icc (pU₀ - 2 * δ) (pU₀ + 2 * δ) :=
        ⟨by linarith [(abs_lt.mp hrU).1], by linarith [(abs_lt.mp hrU).2]⟩
      exact lipschitz_of_concaveOn_Icc hconc
        (fun s hs => (hbox_bounds s pD pU hs hmemD hmemU).1)
        (fun s hs => (hbox_bounds s pD pU hs hmemD hmemU).2) hδ
        ⟨by linarith [(abs_lt.mp hrt).1], by linarith [(abs_lt.mp hrt).2]⟩
        ⟨by linarith, by linarith⟩
    have hstep2 : |trappedFunctional t₀ pD pU - trappedFunctional t₀ pD₀ pU| ≤ L * |pD - pD₀| := by
      have hconv : ConvexOn ℝ (Icc (pD₀ - 2 * δ) (pD₀ + 2 * δ)) (fun x => trappedFunctional t₀ x pU) := by
        refine ⟨convex_Icc _ _, fun x hx y hy α β hα hβ hαβ => ?_⟩
        have hx0 : 0 ≤ x := by linarith [hx.1]
        have hy0 : 0 ≤ y := by linarith [hy.1]
        have h := (trappedFunctional_convexOn t₀).2 (show (x, pU) ∈ quadrant from ⟨hx0, hpU⟩)
          (show (y, pU) ∈ quadrant from ⟨hy0, hpU⟩) hα hβ hαβ
        have hpU_eq : α * pU + β * pU = pU := by linear_combination pU * hαβ
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hpU_eq] using h
      have hmemU : pU ∈ Icc (pU₀ - 2 * δ) (pU₀ + 2 * δ) :=
        ⟨by linarith [(abs_lt.mp hrU).1], by linarith [(abs_lt.mp hrU).2]⟩
      have ht0_mem : t₀ ∈ Icc (t₀ - 2 * δ) (t₀ + 2 * δ) := ⟨by linarith, by linarith⟩
      exact lipschitz_of_convexOn_Icc hconv
        (fun x hx => (hbox_bounds t₀ x pU ht0_mem hx hmemU).1)
        (fun x hx => (hbox_bounds t₀ x pU ht0_mem hx hmemU).2) hδ
        ⟨by linarith [(abs_lt.mp hrD).1], by linarith [(abs_lt.mp hrD).2]⟩
        ⟨by linarith, by linarith⟩
    have hstep3 : |trappedFunctional t₀ pD₀ pU - trappedFunctional t₀ pD₀ pU₀| ≤ L * |pU - pU₀| := by
      have hconv : ConvexOn ℝ (Icc (pU₀ - 2 * δ) (pU₀ + 2 * δ)) (fun y => trappedFunctional t₀ pD₀ y) := by
        refine ⟨convex_Icc _ _, fun x hx y hy α β hα hβ hαβ => ?_⟩
        have hx0 : 0 ≤ x := by linarith [hx.1]
        have hy0 : 0 ≤ y := by linarith [hy.1]
        have h := (trappedFunctional_convexOn t₀).2 (show (pD₀, x) ∈ quadrant from ⟨hpD₀, hx0⟩)
          (show (pD₀, y) ∈ quadrant from ⟨hpD₀, hy0⟩) hα hβ hαβ
        have hpD_eq : α * pD₀ + β * pD₀ = pD₀ := by linear_combination pD₀ * hαβ
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hpD_eq] using h
      have hmemD : pD₀ ∈ Icc (pD₀ - 2 * δ) (pD₀ + 2 * δ) := ⟨by linarith, by linarith⟩
      have ht0_mem : t₀ ∈ Icc (t₀ - 2 * δ) (t₀ + 2 * δ) := ⟨by linarith, by linarith⟩
      exact lipschitz_of_convexOn_Icc hconv
        (fun y hy => (hbox_bounds t₀ pD₀ y ht0_mem hmemD hy).1)
        (fun y hy => (hbox_bounds t₀ pD₀ y ht0_mem hmemD hy).2) hδ
        ⟨by linarith [(abs_lt.mp hrU).1], by linarith [(abs_lt.mp hrU).2]⟩
        ⟨by linarith, by linarith⟩
    have hLr : L * r < ε / 3 := by
      have hr2 : r ≤ ε / (3 * (L + 1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 3 * (L + 1))).mp hr2
      nlinarith [hL, hr]
    have htri : |trappedFunctional t pD pU - trappedFunctional t₀ pD₀ pU₀| ≤
        |trappedFunctional t pD pU - trappedFunctional t₀ pD pU| +
        |trappedFunctional t₀ pD pU - trappedFunctional t₀ pD₀ pU| +
        |trappedFunctional t₀ pD₀ pU - trappedFunctional t₀ pD₀ pU₀| := by
      have h1 := abs_sub_le (trappedFunctional t pD pU) (trappedFunctional t₀ pD pU)
        (trappedFunctional t₀ pD₀ pU₀)
      have h2 := abs_sub_le (trappedFunctional t₀ pD pU) (trappedFunctional t₀ pD₀ pU)
        (trappedFunctional t₀ pD₀ pU₀)
      linarith
    rw [Real.dist_eq]
    have hm1 := mul_le_mul_of_nonneg_left hd1.le hL
    have hm2 := mul_le_mul_of_nonneg_left hd2.le hL
    have hm3 := mul_le_mul_of_nonneg_left hd3.le hL
    linarith
  · have hbd : pD₀ = 0 ∨ pU₀ = 0 := by
      rw [not_and_or, not_lt, not_lt] at hint
      exact hint.imp (fun h => le_antisymm h hpD₀) (fun h => le_antisymm h hpU₀)
    have hval0 : trappedFunctional t₀ pD₀ pU₀ = (pD₀ + pU₀) ^ 2 / 2 := by
      rcases hbd with rfl | rfl
      · simpa using trappedFunctional_axis_left t₀ pU₀ hpU₀
      · simpa using trappedFunctional_axis_right t₀ pD₀ hpD₀
    let P₀ : ℝ := pD₀ + pU₀
    have hP₀ : 0 ≤ P₀ := add_nonneg hpD₀ hpU₀
    let Tmax : ℝ := |t₀| + 1
    let θ : ℝ := min (1 / 2) (ε / (4 * ((P₀ + 2) ^ 2 + 1)))
    have hθ : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let Cmin : ℝ := (14 / 3) * Tmax ^ 2 / θ + 2 * (P₀ + 2) + 1
    have hCmin : 0 < Cmin := by dsimp [Cmin]; positivity
    let r : ℝ := min 1 (ε / (4 * Cmin))
    have hr : 0 < r := lt_min zero_lt_one (div_pos hε (by positivity))
    refine ⟨r, hr, ?_⟩
    rintro ⟨t, pD, pU⟩ ⟨_, hpD, hpU⟩ hdist
    dsimp only at hpD hpU ⊢
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
    have hd1 : |t - t₀| < r := by simpa [Real.dist_eq] using hdist.1
    have hd2 : |pD - pD₀| < r := by simpa [Real.dist_eq] using hdist.2.1
    have hd3 : |pU - pU₀| < r := by simpa [Real.dist_eq] using hdist.2.2
    have hr1 : r ≤ 1 := min_le_left _ _
    have htsq : max (-t) 0 ≤ Tmax := by
      apply max_le _ (by dsimp [Tmax]; positivity)
      dsimp [Tmax]
      linarith [(abs_lt.mp hd1).1, neg_abs_le t₀, hr1]
    have hmin_lt : min pD pU < r := by
      rcases hbd with h0 | h0
      · exact (min_le_left _ _).trans_lt (by rw [h0, sub_zero, abs_of_nonneg hpD] at hd2; exact hd2)
      · exact (min_le_right _ _).trans_lt (by rw [h0, sub_zero, abs_of_nonneg hpU] at hd3; exact hd3)
    have hsum_close : |(pD + pU) - P₀| < 2 * r := by
      dsimp [P₀]
      calc
        |(pD + pU) - (pD₀ + pU₀)| = |(pD - pD₀) + (pU - pU₀)| := by ring_nf
        _ ≤ |pD - pD₀| + |pU - pU₀| := abs_add_le _ _
        _ < 2 * r := by linarith only [hd2, hd3]
    have hsum_le : pD + pU ≤ P₀ + 2 := by linarith only [(abs_lt.mp hsum_close).2, hr1]
    have hsq_diff : |(pD + pU) ^ 2 / 2 - P₀ ^ 2 / 2| < (P₀ + 2) * (2 * r) := by
      have hfac : (pD + pU) ^ 2 / 2 - P₀ ^ 2 / 2 = ((pD + pU) + P₀) / 2 * ((pD + pU) - P₀) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
      have havg : ((pD + pU) + P₀) / 2 ≤ P₀ + 2 :=
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [hsum_le])
      calc
        ((pD + pU) + P₀) / 2 * |(pD + pU) - P₀|
            ≤ (P₀ + 2) * |(pD + pU) - P₀| := mul_le_mul_of_nonneg_right havg (abs_nonneg _)
        _ < (P₀ + 2) * (2 * r) := mul_lt_mul_of_pos_left hsum_close (by positivity)
    have hcross : pD * pU ≤ (P₀ + 2) * r := by
      have hmax : max pD pU ≤ P₀ + 2 := max_le (by linarith only [hsum_le, hpU]) (by linarith only [hsum_le, hpD])
      have hmul : pD * pU = min pD pU * max pD pU := (min_mul_max pD pU).symm
      rw [hmul]
      exact (mul_le_mul hmin_lt.le hmax (le_max_of_le_left hpD) (by positivity)).trans
        (by rw [mul_comm])
    have hb := trappedFunctional_bounds (t := t) hpD hpU hθ hθ1
    have hsqrt_le := one_sub_le_sqrt_one_sub hθ.le hθ1.le
    have hθ_err : θ * ((pD + pU) ^ 2 / 2) ≤ ε / 4 := by
      have h1 : θ ≤ ε / (4 * ((P₀ + 2) ^ 2 + 1)) := min_le_right _ _
      have hden : 0 < 4 * ((P₀ + 2) ^ 2 + 1) := by positivity
      have h2 : θ * (4 * ((P₀ + 2) ^ 2 + 1)) ≤ ε := (le_div_iff₀ hden).mp h1
      have hsq : (pD + pU) ^ 2 ≤ (P₀ + 2) ^ 2 := pow_le_pow_left₀ (add_nonneg hpD hpU) hsum_le 2
      have hhalf : (pD + pU) ^ 2 / 2 ≤ (P₀ + 2) ^ 2 + 1 := by
        calc
          (pD + pU) ^ 2 / 2 ≤ (pD + pU) ^ 2 := by
            have hnn : 0 ≤ (pD + pU) ^ 2 := sq_nonneg _
            linarith
          _ ≤ (P₀ + 2) ^ 2 := hsq
          _ ≤ (P₀ + 2) ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
      have hmul : θ * ((pD + pU) ^ 2 / 2) ≤ θ * ((P₀ + 2) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hhalf hθ.le
      have hmul4 : 4 * (θ * ((pD + pU) ^ 2 / 2)) ≤ ε := by
        calc
          4 * (θ * ((pD + pU) ^ 2 / 2)) ≤ 4 * (θ * ((P₀ + 2) ^ 2 + 1)) := by linarith only [hmul]
          _ = θ * (4 * ((P₀ + 2) ^ 2 + 1)) := by ring
          _ ≤ ε := h2
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by linarith only [hmul4])
    have hC_err : Cmin * r ≤ ε / 4 := by
      have h1 : r ≤ ε / (4 * Cmin) := min_le_right _ _
      have hden : 0 < 4 * Cmin := by positivity
      have h2 : r * (4 * Cmin) ≤ ε := (le_div_iff₀ hden).mp h1
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by linarith only [h2])
    have hmt : (14 / 3 : ℝ) * (max (-t) 0) ^ 2 / θ * min pD pU ≤
        ((14 / 3) * Tmax ^ 2 / θ) * r := by
      have h1 : (max (-t) 0) ^ 2 ≤ Tmax ^ 2 := pow_le_pow_left₀ (le_max_right _ _) htsq 2
      have h2 : (14 / 3 : ℝ) * (max (-t) 0) ^ 2 / θ ≤ (14 / 3) * Tmax ^ 2 / θ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hθ.le
      exact mul_le_mul h2 hmin_lt.le (le_min hpD hpU) (by positivity)
    have hsq_id : (pD ^ 2 + pU ^ 2) / 2 = (pD + pU) ^ 2 / 2 - pD * pU := by ring
    have hTnn : 0 ≤ (14 / 3) * Tmax ^ 2 / θ := by positivity
    rw [Real.dist_eq, hval0, abs_lt]
    change -ε < trappedFunctional t pD pU - P₀ ^ 2 / 2 ∧
      trappedFunctional t pD pU - P₀ ^ 2 / 2 < ε
    constructor
    · have hlow1 : (1 - θ) * ((pD ^ 2 + pU ^ 2) / 2) ≤ (Real.sqrt (1 - θ) / 2) * (pD ^ 2 + pU ^ 2) := by
        have hp2 : 0 ≤ pD ^ 2 + pU ^ 2 := by positivity
        nlinarith only [hsqrt_le, hp2]
      have h2 : (pD + pU) ^ 2 / 2 - θ * ((pD + pU) ^ 2 / 2) - pD * pU ≤
          (1 - θ) * ((pD + pU) ^ 2 / 2 - pD * pU) := by
        have hnn : 0 ≤ θ * (pD * pU) := mul_nonneg hθ.le (mul_nonneg hpD hpU)
        linarith only [hnn]
      have h3 : (P₀ + 2) * (2 * r) + ((14 / 3) * Tmax ^ 2 / θ) * r ≤ Cmin * r := by
        have hc : 2 * (P₀ + 2) + (14 / 3) * Tmax ^ 2 / θ ≤ Cmin := by
          change 2 * (P₀ + 2) + (14 / 3) * Tmax ^ 2 / θ ≤
            (14 / 3) * Tmax ^ 2 / θ + 2 * (P₀ + 2) + 1
          linarith
        have := mul_le_mul_of_nonneg_right hc hr.le
        linarith only [this]
      have h4 : (P₀ + 2) * r ≤ Cmin * r := by
        have hc : P₀ + 2 ≤ Cmin := by
          have heq : Cmin = (P₀ + 2) + ((14 / 3) * Tmax ^ 2 / θ + (P₀ + 2) + 1) := by dsimp [Cmin]; ring
          rw [heq]
          exact le_add_of_nonneg_right (by positivity)
        exact mul_le_mul_of_nonneg_right hc hr.le
      have hdiff_lo : -((P₀ + 2) * (2 * r)) < (pD + pU) ^ 2 / 2 - P₀ ^ 2 / 2 :=
        (abs_lt.mp hsq_diff).1
      rw [hsq_id] at hlow1
      have hchain : P₀ ^ 2 / 2 - (P₀ + 2) * (2 * r) - θ * ((pD + pU) ^ 2 / 2) - (P₀ + 2) * r -
          ((14 / 3) * Tmax ^ 2 / θ) * r < trappedFunctional t pD pU := by
        have hstepA : P₀ ^ 2 / 2 - (P₀ + 2) * (2 * r) < (pD + pU) ^ 2 / 2 := by linarith only [hdiff_lo]
        have hstepB : -( (P₀ + 2) * r ) ≤ -(pD * pU) := neg_le_neg hcross
        have hstep1 : P₀ ^ 2 / 2 - (P₀ + 2) * (2 * r) - θ * ((pD + pU) ^ 2 / 2) - (P₀ + 2) * r -
            ((14 / 3) * Tmax ^ 2 / θ) * r <
            (pD + pU) ^ 2 / 2 - θ * ((pD + pU) ^ 2 / 2) - pD * pU -
              ((14 / 3) * Tmax ^ 2 / θ) * r :=
          sub_lt_sub_right (add_lt_add_of_lt_of_le (sub_lt_sub_right hstepA _) hstepB) _
        have hstep2 : (pD + pU) ^ 2 / 2 - θ * ((pD + pU) ^ 2 / 2) - pD * pU -
            ((14 / 3) * Tmax ^ 2 / θ) * r ≤
            (1 - θ) * ((pD + pU) ^ 2 / 2 - pD * pU) -
              (14 / 3) * (max (-t) 0) ^ 2 / θ * min pD pU :=
          sub_le_sub h2 hmt
        have hstep3 : (1 - θ) * ((pD + pU) ^ 2 / 2 - pD * pU) -
            (14 / 3) * (max (-t) 0) ^ 2 / θ * min pD pU ≤
            Real.sqrt (1 - θ) / 2 * (pD ^ 2 + pU ^ 2) -
              (14 / 3) * (max (-t) 0) ^ 2 / θ * min pD pU :=
          sub_le_sub_right hlow1 _
        exact hstep1.trans_le (hstep2.trans (hstep3.trans hb.1))
      have herr_sum : (P₀ + 2) * (2 * r) + θ * ((pD + pU) ^ 2 / 2) + (P₀ + 2) * r +
          ((14 / 3) * Tmax ^ 2 / θ) * r < ε := by
        calc
          (P₀ + 2) * (2 * r) + θ * ((pD + pU) ^ 2 / 2) + (P₀ + 2) * r +
              ((14 / 3) * Tmax ^ 2 / θ) * r
              = ((P₀ + 2) * (2 * r) + ((14 / 3) * Tmax ^ 2 / θ) * r) +
                θ * ((pD + pU) ^ 2 / 2) + (P₀ + 2) * r := by ring
          _ ≤ Cmin * r + ε / 4 + Cmin * r := add_le_add (add_le_add h3 hθ_err) h4
          _ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add_right hC_err _) hC_err
          _ < ε := by linarith only [hε]
      linarith only [hchain, herr_sum]
    · have hc : 2 * (P₀ + 2) ≤ Cmin := by
        change 2 * (P₀ + 2) ≤ (14 / 3) * Tmax ^ 2 / θ + 2 * (P₀ + 2) + 1
        linarith only [hTnn]
      have h1 : (P₀ + 2) * (2 * r) ≤ Cmin * r := by
        have := mul_le_mul_of_nonneg_right hc hr.le
        linarith only [this]
      have hdiff_hi : (pD + pU) ^ 2 / 2 - P₀ ^ 2 / 2 < (P₀ + 2) * (2 * r) :=
        (abs_lt.mp hsq_diff).2
      calc
        trappedFunctional t pD pU - P₀ ^ 2 / 2
            ≤ (pD + pU) ^ 2 / 2 - P₀ ^ 2 / 2 := sub_le_sub_right hb.2 _
        _ < (P₀ + 2) * (2 * r) := hdiff_hi
        _ ≤ Cmin * r := h1
        _ ≤ ε / 4 := hC_err
        _ < ε := by linarith only [hε]

end MaYang.TrappedVariational
