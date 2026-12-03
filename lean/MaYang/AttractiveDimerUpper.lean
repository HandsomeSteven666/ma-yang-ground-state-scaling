import MaYang.TrappedUpperBound
import MaYang.DirichletSineUpper
import MaYang.ContactWitness

/-! Disjoint-dimer attractive upper bound:
1. For every `a ≥ 1` and opposite-spin pair `σ : Configuration 2`, the smooth
   center-of-mass / relative-coordinate trial state
     u(x₀, x₁) = g((x₀ + x₁)/2) * h(x₀ - x₁) * exp(-(a/2) * √((x₀ - x₁)² + a⁻⁶))
   gives `dirichletUnit (-a) σ ≤ -a² / 4 + C₀` with a universal constant `C₀`.
2. Packing `M` disjoint dimers and `N - 2M` singletons into `N - M` cells of width
   `N⁻¹/²` inside `[0, √N]` via `TrappedUpperBound.multibox_dirichletCells` yields
     E_{N, J}(-a √N) / N² ≤ -(a² / 4) * (M / N) + C
   uniformly for all `a ≥ 1` and all admissible `(n, M)` (`2M ≤ n + 2`). -/

open Set MeasureTheory Filter Function
open scoped BigOperators ContDiff Topology

namespace MaYang.AttractiveDimerUpper

open ManyBodyCoordinates PhysicalSpin SpinWeights FermionicSector
  SmoothTrappedTrial TrappedGraphLinear CanonicalIntervalMeasures
  CanonicalBoxLowerLift CanonicalBoxScaling CanonicalBoxVariational CanonicalDirichletWhole
  CanonicalTwoDirichlet CanonicalMultiboxDirichlet CanonicalHomogeneousDirichlet
  CartesianTraceLinear CartesianContactSum
  DirichletSineUpper ContactWitness TrappedUpperBound
  PolarizedRepulsiveScaling MollifierLtwo RankShiftSmoothIntegrable

private theorem lp_norm_sq_integral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp [inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]

private lemma mul_add_exp_neg_div_eight_le {a : ℝ} (ha1 : 1 ≤ a) :
    a * (1 + a) * Real.exp (-(a / 8)) ≤ 256 := by
  have ha : 0 < a := by linarith
  have hx : 0 < a / 8 := by positivity
  have hsq_le_exp : (a / 8) ^ 2 / 2 ≤ Real.exp (a / 8) := by
    have h := Real.sum_le_exp_of_nonneg hx.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    push_cast at h
    nlinarith
  rw [Real.exp_neg]
  have hinv_le : (Real.exp (a / 8))⁻¹ ≤ 128 / a ^ 2 := by
    have hpos1 : 0 < (a / 8) ^ 2 / 2 := by positivity
    have h := inv_anti₀ hpos1 hsq_le_exp
    have heq : ((a / 8) ^ 2 / 2)⁻¹ = 128 / a ^ 2 := by field_simp [ha.ne']; ring
    linarith
  have h1 : a * (1 + a) ≤ 2 * a ^ 2 := by nlinarith
  calc
    a * (1 + a) * (Real.exp (a / 8))⁻¹ ≤ (2 * a ^ 2) * (128 / a ^ 2) :=
      mul_le_mul h1 hinv_le (inv_nonneg.2 (Real.exp_pos _).le) (by positivity)
    _ = 256 := by field_simp [ha.ne']; ring

/-! ### Part 1: Explicit 1D Center-of-Mass and Relative Dimer Factors -/

/-- Smooth center-of-mass envelope supported in `[5/16, 11/16] ⊂ (1/4, 3/4)`,
equal to `1` on `[3/8, 5/8]`. -/
private noncomputable def comCut (R : ℝ) : ℝ := cut (1 / 8) (2 * R - 1 / 2)
private noncomputable def comCutDeriv (R : ℝ) : ℝ := 2 * cutDeriv (1 / 8) (2 * R - 1 / 2)

/-- Smooth relative-coordinate envelope supported in `[-3/16, 3/16] ⊂ (-1/4, 1/4)`,
equal to `1` on `[-1/8, 1/8]`. -/
private noncomputable def relCut (r : ℝ) : ℝ := cut (1 / 8) (2 * r + 1 / 2)
private noncomputable def relCutDeriv (r : ℝ) : ℝ := 2 * cutDeriv (1 / 8) (2 * r + 1 / 2)

/-- Hyperbolically smoothed attractive dimer profile `exp(-(a/2) * √(r² + a⁻⁶))`. -/
private noncomputable def dimerPhi (a r : ℝ) : ℝ :=
  Real.exp (-(a / 2) * Real.sqrt (r ^ 2 + (a⁻¹ ^ 3) ^ 2))

private noncomputable def dimerPhiDeriv (a r : ℝ) : ℝ :=
  (-(a / 2) * (r / Real.sqrt (r ^ 2 + (a⁻¹ ^ 3) ^ 2))) * dimerPhi a r

private theorem hasDerivAt_comCut (R : ℝ) : HasDerivAt comCut (comCutDeriv R) R := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1 / 2) 2 R := by
    simpa using ((hasDerivAt_id R).const_mul 2).sub_const (1 / 2 : ℝ)
  have h2 := (hasDerivAt_cut (1 / 8) (2 * R - 1 / 2)).comp R h1
  exact h2.congr_deriv (by dsimp [comCutDeriv]; ring)

private theorem contDiff_comCut : ContDiff ℝ 1 comCut :=
  (contDiff_cut (1 / 8)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem hasDerivAt_relCut (r : ℝ) : HasDerivAt relCut (relCutDeriv r) r := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x + 1 / 2) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).add_const (1 / 2 : ℝ)
  have h2 := (hasDerivAt_cut (1 / 8) (2 * r + 1 / 2)).comp r h1
  exact h2.congr_deriv (by dsimp [relCutDeriv]; ring)

private theorem contDiff_relCut : ContDiff ℝ 1 relCut :=
  (contDiff_cut (1 / 8)).comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private theorem hasDerivAt_dimerPhi {a : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (dimerPhi a) (dimerPhiDeriv a r) r := by
  let δ : ℝ := a⁻¹ ^ 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpos : 0 < r ^ 2 + δ ^ 2 := by positivity
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + δ ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).add_const (δ ^ 2))
  have hrt : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + δ ^ 2))
      ((2 * r) / (2 * Real.sqrt (r ^ 2 + δ ^ 2))) r :=
    hsq.sqrt hpos.ne'
  have hrt' : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + δ ^ 2))
      (r / Real.sqrt (r ^ 2 + δ ^ 2)) r := by
    refine hrt.congr_deriv ?_
    field_simp [(Real.sqrt_pos.2 hpos).ne']; ring
  have hexp := (hrt'.const_mul (-(a / 2))).exp
  exact hexp.congr_deriv (by dsimp [dimerPhi, dimerPhiDeriv, δ]; ring)

private theorem contDiff_dimerPhi {a : ℝ} (ha : 0 < a) : ContDiff ℝ 1 (dimerPhi a) := by
  let δ : ℝ := a⁻¹ ^ 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have harg : ContDiff ℝ 1 (fun r : ℝ => r ^ 2 + δ ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  have hrt : ContDiff ℝ 1 (fun r : ℝ => Real.sqrt (r ^ 2 + δ ^ 2)) :=
    harg.sqrt fun r => by positivity
  exact (Real.contDiff_exp (n := 1)).comp (contDiff_const.mul hrt)

private theorem comCut_zero_out {R : ℝ} (hR : R ∉ Ioo (5 / 16 : ℝ) (11 / 16)) : comCut R = 0 := by
  rw [mem_Ioo, not_and_or] at hR
  rcases hR with h1 | h2
  · exact cut_eq_zero_of_le (by norm_num) (by linarith)
  · exact cut_eq_zero_of_ge (by norm_num) (by linarith)

private theorem relCut_zero_out {r : ℝ} (hr : r ∉ Ioo (-3 / 16 : ℝ) (3 / 16)) : relCut r = 0 := by
  rw [mem_Ioo, not_and_or] at hr
  rcases hr with h1 | h2
  · exact cut_eq_zero_of_le (by norm_num) (by linarith)
  · exact cut_eq_zero_of_ge (by norm_num) (by linarith)

private theorem relCut_eq_one {r : ℝ} (hr : r ∈ Icc (-1 / 8 : ℝ) (1 / 8)) : relCut r = 1 :=
  cut_eq_one (by norm_num) (by linarith [hr.1]) (by linarith [hr.2])

private theorem relCutDeriv_zero_on {r : ℝ} (hr : r ∈ Icc (-1 / 8 : ℝ) (1 / 8)) :
    relCutDeriv r = 0 := by
  unfold relCutDeriv
  rw [cutDeriv_eq_zero_of_mem (by norm_num) (by linarith [hr.1]) (by linarith [hr.2]), mul_zero]

private theorem relCutDeriv_zero_out {r : ℝ} (hr : r ∉ Ioo (-3 / 16 : ℝ) (3 / 16)) :
    relCutDeriv r = 0 := by
  have hd : deriv relCut r = relCutDeriv r := (hasDerivAt_relCut r).deriv
  rw [mem_Ioo, not_and_or] at hr
  rcases hr with h1 | h2
  · push_neg at h1
    rcases h1.eq_or_lt with rfl | h1'
    · unfold relCutDeriv cutDeriv
      have ht1 : (2 * (-3 / 16 : ℝ) + 1 / 2 - 1 / 8) / (1 / 8) = 0 := by norm_num
      have ht2 : (1 - 1 / 8 - (2 * (-3 / 16 : ℝ) + 1 / 2)) / (1 / 8) = 6 := by norm_num
      rw [ht1, ht2, ramp_eq_zero le_rfl]
      have hrd : rampDeriv 0 = 0 := by simp [rampDeriv]
      rw [hrd]; ring
    · have hev : relCut =ᶠ[𝓝 r] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds h1'] with y hy
        exact relCut_zero_out (fun h => by linarith [h.1])
      rw [← hd, hev.deriv_eq, deriv_const]
  · push_neg at h2
    rcases h2.eq_or_lt with rfl | h2'
    · unfold relCutDeriv cutDeriv
      have ht1 : (2 * (3 / 16 : ℝ) + 1 / 2 - 1 / 8) / (1 / 8) = 6 := by norm_num
      have ht2 : (1 - 1 / 8 - (2 * (3 / 16 : ℝ) + 1 / 2)) / (1 / 8) = 0 := by norm_num
      rw [ht1, ht2, ramp_eq_zero le_rfl]
      have hrd : rampDeriv 0 = 0 := by simp [rampDeriv]
      rw [hrd]; ring
    · have hev : relCut =ᶠ[𝓝 r] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [lt_mem_nhds h2'] with y hy
        exact relCut_zero_out (fun h => by linarith [h.2])
      rw [← hd, hev.deriv_eq, deriv_const]

private theorem comCut_sq_mass_pos : 0 < ∫ R : ℝ, (comCut R) ^ 2 := by
  have hint : Integrable (fun R : ℝ => (comCut R) ^ 2) volume := by
    have hcomp : HasCompactSupport comCut :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun R hR => by
        by_contra hnot
        exact hR (comCut_zero_out fun h => hnot ⟨h.1.le, h.2.le⟩)
    exact (contDiff_comCut.continuous.pow 2).integrable_of_hasCompactSupport
      (hcomp.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  have h1 : (1 / 4 : ℝ) ≤ ∫ R : ℝ, (comCut R) ^ 2 := by
    calc
      (1 / 4 : ℝ) = ∫ _ in Icc (3 / 8 : ℝ) (5 / 8), (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num)]; norm_num
      _ = ∫ R in Icc (3 / 8 : ℝ) (5 / 8), (comCut R) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Icc fun R hR => ?_
        have : comCut R = 1 := cut_eq_one (by norm_num) (by linarith [hR.1]) (by linarith [hR.2])
        rw [this, one_pow]
      _ ≤ ∫ R : ℝ, (comCut R) ^ 2 :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
  linarith

set_option maxHeartbeats 800000 in
/-- Key 1D relative-coordinate Rayleigh bound for `f_a(r) = relCut r * dimerPhi a r`:
there is a universal constant `C_rel ≥ 0` such that for all `a ≥ 1`,
  `(∫ (f_a' r)^2 - a * (f_a 0)^2) / (∫ (f_a r)^2) ≤ -a^2 / 4 + C_rel`. -/
private theorem relative_dimer_quotient_le :
    ∃ Crel : ℝ, 0 ≤ Crel ∧ ∀ a : ℝ, 1 ≤ a →
      0 < (∫ r : ℝ, (relCut r * dimerPhi a r) ^ 2) ∧
      ((∫ r : ℝ, (relCutDeriv r * dimerPhi a r + relCut r * dimerPhiDeriv a r) ^ 2) -
          a * (relCut 0 * dimerPhi a 0) ^ 2) /
        (∫ r : ℝ, (relCut r * dimerPhi a r) ^ 2) ≤ -(a ^ 2 / 4) + Crel := by
  let c0 : ℝ := Real.exp (-1) * (2 * (1 - Real.exp (-(1 / 8 : ℝ))))
  have hc0 : 0 < c0 := by
    have h1 : Real.exp (-(1 / 8 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have h2 : 0 < Real.exp (-1) := Real.exp_pos _
    dsimp [c0]; nlinarith
  let Kcut : ℝ := (16 * Real.pi) ^ 2 + 16 * Real.pi
  let Crel : ℝ := (1 / c0) + (Kcut * 256) / c0
  have hCrel_nn : 0 ≤ Crel := by dsimp [Crel, Kcut]; positivity
  refine ⟨Crel, hCrel_nn, fun a ha1 => ?_⟩
  have ha : 0 < a := by linarith
  let δ : ℝ := a⁻¹ ^ 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have haδ_le : a * δ ≤ 1 / a ^ 2 := by
    dsimp [δ]; rw [inv_pow, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have haδ_le1 : a * δ ≤ 1 := by
    have h1 : 1 ≤ a ^ 2 := by nlinarith
    exact haδ_le.trans (div_le_one_of_le₀ h1 (by positivity))
  have hrel_comp : HasCompactSupport relCut :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 / 16 : ℝ)) (b := (3 / 16 : ℝ)))
      fun r hr => by by_contra hnot; exact hr (relCut_zero_out fun h => hnot (Ioo_subset_Icc_self h))
  have hphi_cont : Continuous (dimerPhi a) := (contDiff_dimerPhi ha).continuous
  have hf_int : Integrable (fun r : ℝ => (relCut r * dimerPhi a r) ^ 2) volume :=
    ((contDiff_relCut.continuous.mul hphi_cont).pow 2).integrable_of_hasCompactSupport
      ((hrel_comp.mul_right).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  -- Pointwise bounds on dimerPhi a r
  have hphi_sq_le : ∀ r : ℝ, (dimerPhi a r) ^ 2 ≤ Real.exp (-a * |r|) := by
    intro r
    dsimp only [dimerPhi]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hrt : |r| ≤ Real.sqrt (r ^ 2 + δ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    nlinarith
  have hphi_sq_ge : ∀ r : ℝ, Real.exp (-1) * Real.exp (-a * |r|) ≤ (dimerPhi a r) ^ 2 := by
    intro r
    dsimp only [dimerPhi]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hrt : Real.sqrt (r ^ 2 + δ ^ 2) ≤ |r| + δ := by
      have hnn : 0 ≤ |r| + δ := add_nonneg (abs_nonneg r) hδ.le
      rw [Real.sqrt_le_iff]
      refine ⟨hnn, ?_⟩
      have h1 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
      nlinarith [abs_nonneg r, hδ]
    nlinarith
  -- Mass bounds: c0 / a ≤ M ≤ 2 / a
  let M : ℝ := ∫ r : ℝ, (relCut r * dimerPhi a r) ^ 2
  have hM_le : M ≤ 2 / a := by
    have hd_int := ContactWitness.density_integrable ha
    have hmono : M ≤ ∫ r : ℝ, Real.exp (-a * |r|) := by
      refine integral_mono hf_int hd_int fun r => ?_
      rw [mul_pow]
      have hrc1 : (relCut r) ^ 2 ≤ 1 := by
        have h0 := cut_nonneg (1 / 8) (2 * r + 1 / 2)
        have h1 := cut_le_one (1 / 8) (2 * r + 1 / 2)
        dsimp [relCut]; nlinarith
      calc
        (relCut r) ^ 2 * (dimerPhi a r) ^ 2 ≤ 1 * (dimerPhi a r) ^ 2 :=
          mul_le_mul_of_nonneg_right hrc1 (sq_nonneg _)
        _ = (dimerPhi a r) ^ 2 := one_mul _
        _ ≤ Real.exp (-a * |r|) := hphi_sq_le r
    have hmass := ContactWitness.profile_mass ha
    simp_rw [ContactWitness.density_eq] at hmass
    linarith
  have hM_ge : c0 / a ≤ M := by
    -- Integrate over [-1/8, 1/8] where relCut = 1
    have h18_int : (∫ r in Icc (-1 / 8 : ℝ) (1 / 8), Real.exp (-a * |r|)) =
        (2 / a) * (1 - Real.exp (-(a / 8))) := by
      have hsplit : (∫ r in Icc (-1 / 8 : ℝ) (1 / 8), Real.exp (-a * |r|)) =
          (∫ r in (-1 / 8 : ℝ)..(0 : ℝ), Real.exp (a * r)) +
            (∫ r in (0 : ℝ)..(1 / 8 : ℝ), Real.exp (-a * r)) := by
        have h1 : (∫ r in Icc (-1 / 8 : ℝ) (1 / 8), Real.exp (-a * |r|)) =
            ∫ r in (-1 / 8 : ℝ)..(1 / 8 : ℝ), Real.exp (-a * |r|) := by
          rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
        have hcont_exp : Continuous (fun r : ℝ => Real.exp (-a * |r|)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_abs)
        rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_exp.intervalIntegrable (μ := volume) (-1 / 8 : ℝ) (0 : ℝ))
          (hcont_exp.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 8 : ℝ))]
        congr 1
        · refine intervalIntegral.integral_congr fun r hr => ?_
          rw [Set.uIcc_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 0)] at hr
          rw [abs_of_nonpos hr.2]; ring_nf
        · refine intervalIntegral.integral_congr fun r hr => ?_
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hr
          rw [abs_of_nonneg hr.1]
      rw [hsplit]
      have hL : (∫ r in (-1 / 8 : ℝ)..(0 : ℝ), Real.exp (a * r)) =
          (1 - Real.exp (-(a / 8))) / a := by
        have hd : ∀ r ∈ uIcc (-1 / 8 : ℝ) 0,
            HasDerivAt (fun x : ℝ => Real.exp (a * x) / a) (Real.exp (a * r)) r := fun r _ => by
          have := (((hasDerivAt_id r).const_mul a).exp).div_const a
          convert this using 1; field_simp [ha.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) _ _)]
        simp [mul_zero, Real.exp_zero, sub_div]
        ring_nf
      have hR : (∫ r in (0 : ℝ)..(1 / 8 : ℝ), Real.exp (-a * r)) =
          (1 - Real.exp (-(a / 8))) / a := by
        have hd : ∀ r ∈ uIcc (0 : ℝ) (1 / 8),
            HasDerivAt (fun x : ℝ => -(Real.exp (-a * x) / a)) (Real.exp (-a * r)) r := fun r _ => by
          have := ((((hasDerivAt_id r).const_mul (-a)).exp).div_const a).neg
          convert this using 1; field_simp [ha.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) _ _)]
        simp [mul_zero, Real.exp_zero]
        ring_nf
      rw [hL, hR]; ring
    have hexp_mono : Real.exp (-(a / 8)) ≤ Real.exp (-(1 / 8 : ℝ)) :=
      Real.exp_le_exp.2 (by linarith)
    calc
      c0 / a = Real.exp (-1) * ((2 / a) * (1 - Real.exp (-(1 / 8 : ℝ)))) := by dsimp [c0]; ring
      _ ≤ Real.exp (-1) * ((2 / a) * (1 - Real.exp (-(a / 8)))) := by
        have hpos1 : 0 ≤ Real.exp (-1) * (2 / a) := by positivity
        nlinarith
      _ = ∫ r in Icc (-1 / 8 : ℝ) (1 / 8), Real.exp (-1) * Real.exp (-a * |r|) := by
        rw [integral_const_mul, h18_int]
      _ ≤ ∫ r in Icc (-1 / 8 : ℝ) (1 / 8), (relCut r * dimerPhi a r) ^ 2 := by
        refine setIntegral_mono_on
          ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).integrableOn_Icc)
          hf_int.integrableOn measurableSet_Icc fun r hr => ?_
        rw [relCut_eq_one hr, one_mul]
        exact hphi_sq_ge r
      _ ≤ M := setIntegral_le_integral hf_int (Eventually.of_forall fun _ => sq_nonneg _)
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos hc0 ha) hM_ge
  refine ⟨hM_pos, ?_⟩
  -- Bound the derivative integral: (h' φ + h φ')^2 = h^2 φ'^2 + (h'^2 φ^2 + 2 h h' φ φ')
  have hphi'_abs : ∀ r : ℝ, |dimerPhiDeriv a r| ≤ (a / 2) * dimerPhi a r := by
    intro r
    dsimp only [dimerPhiDeriv]
    have hphi_pos : 0 < dimerPhi a r := Real.exp_pos _
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (half_pos ha),
      abs_of_pos hphi_pos, abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity : 0 < r ^ 2 + δ ^ 2))]
    have hfrac : |r| / Real.sqrt (r ^ 2 + δ ^ 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    have hnn : 0 ≤ (a / 2) * dimerPhi a r := by dsimp [dimerPhi]; positivity
    nlinarith [Real.exp_pos (-(a / 2) * Real.sqrt (r ^ 2 + δ ^ 2))]
  have hcut'_abs : ∀ r : ℝ, |relCutDeriv r| ≤ 16 * Real.pi := by
    intro r
    dsimp only [relCutDeriv]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := cutDeriv_abs_le (by norm_num : (0 : ℝ) < 1 / 8) (2 * r + 1 / 2)
    linarith
  -- Error term is supported in (-3/16, 3/16) \ [-1/8, 1/8], where |r| ≥ 1/8 and (dimerPhi a r)^2 ≤ e^(-a/8)
  have hkin_pt : ∀ r : ℝ,
      (relCutDeriv r * dimerPhi a r + relCut r * dimerPhiDeriv a r) ^ 2 ≤
        (a ^ 2 / 4) * (relCut r * dimerPhi a r) ^ 2 +
          (Icc (-3 / 16 : ℝ) (3 / 16)).indicator (fun _ => Kcut * (1 + a) * Real.exp (-(a / 8))) r := by
    intro r
    have hmain : (relCut r * dimerPhiDeriv a r) ^ 2 ≤ (a ^ 2 / 4) * (relCut r * dimerPhi a r) ^ 2 := by
      rw [mul_pow, mul_pow]
      have h1 : (dimerPhiDeriv a r) ^ 2 ≤ (a ^ 2 / 4) * (dimerPhi a r) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hphi'_abs r) 2
        rw [sq_abs] at this
        linarith
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (relCut r))
      linarith
    by_cases hr_in : r ∈ Icc (-1 / 8 : ℝ) (1 / 8)
    · rw [relCutDeriv_zero_on hr_in, zero_mul, zero_add]
      have hind_nn : 0 ≤ (Icc (-3 / 16 : ℝ) (3 / 16)).indicator (fun _ => Kcut * (1 + a) * Real.exp (-(a / 8))) r :=
        indicator_nonneg (fun _ _ => by dsimp [Kcut]; positivity) r
      linarith
    · by_cases hr_out : r ∉ Ioo (-3 / 16 : ℝ) (3 / 16)
      · rw [relCut_zero_out hr_out, relCutDeriv_zero_out hr_out]
        simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
        exact indicator_nonneg (fun _ _ => by dsimp [Kcut]; positivity) r
      · push_neg at hr_out
        have hr_cc : r ∈ Icc (-3 / 16 : ℝ) (3 / 16) := ⟨hr_out.1.le, hr_out.2.le⟩
        rw [indicator_of_mem hr_cc]
        have hr_ge : 1 / 8 ≤ |r| := by
          rw [mem_Icc, not_and_or] at hr_in
          rcases hr_in with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        have hphi_exp : (dimerPhi a r) ^ 2 ≤ Real.exp (-(a / 8)) := by
          refine (hphi_sq_le r).trans (Real.exp_le_exp.2 ?_)
          nlinarith
        have hrc_le : |relCut r| ≤ 1 := by
          dsimp only [relCut]
          rw [abs_of_nonneg (cut_nonneg _ _)]; exact cut_le_one _ _
        have herr1 : (relCutDeriv r * dimerPhi a r) ^ 2 ≤ (16 * Real.pi) ^ 2 * Real.exp (-(a / 8)) := by
          rw [mul_pow]
          have h1 : (relCutDeriv r) ^ 2 ≤ (16 * Real.pi) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hcut'_abs r) 2; rwa [sq_abs] at this
          exact mul_le_mul h1 hphi_exp (sq_nonneg _) (by positivity)
        have herr2 : 2 * (relCutDeriv r * dimerPhi a r) * (relCut r * dimerPhiDeriv a r) ≤
            (16 * Real.pi) * a * Real.exp (-(a / 8)) := by
          calc
            2 * (relCutDeriv r * dimerPhi a r) * (relCut r * dimerPhiDeriv a r)
                ≤ |2 * (relCutDeriv r * dimerPhi a r) * (relCut r * dimerPhiDeriv a r)| := le_abs_self _
            _ = 2 * |relCutDeriv r| * |relCut r| * dimerPhi a r * |dimerPhiDeriv a r| := by
              have hphi_pos : 0 < dimerPhi a r := Real.exp_pos _
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos hphi_pos]; ring
            _ ≤ 2 * (16 * Real.pi) * 1 * dimerPhi a r * ((a / 2) * dimerPhi a r) := by
              have h1 : 2 * |relCutDeriv r| * |relCut r| ≤ 2 * (16 * Real.pi) * 1 := by
                have := mul_le_mul (hcut'_abs r) hrc_le (abs_nonneg _) (by positivity)
                linarith
              have h2 : 2 * |relCutDeriv r| * |relCut r| * dimerPhi a r ≤
                  2 * (16 * Real.pi) * 1 * dimerPhi a r :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
              exact mul_le_mul h2 (hphi'_abs r) (abs_nonneg _) (by dsimp [dimerPhi]; positivity)
            _ = (16 * Real.pi) * a * (dimerPhi a r) ^ 2 := by ring
            _ ≤ (16 * Real.pi) * a * Real.exp (-(a / 8)) :=
              mul_le_mul_of_nonneg_left hphi_exp (by positivity)
        have hexp_sq : (relCutDeriv r * dimerPhi a r + relCut r * dimerPhiDeriv a r) ^ 2 =
            (relCut r * dimerPhiDeriv a r) ^ 2 + (relCutDeriv r * dimerPhi a r) ^ 2 +
              2 * (relCutDeriv r * dimerPhi a r) * (relCut r * dimerPhiDeriv a r) := by ring
        rw [hexp_sq]
        have hK : (16 * Real.pi) ^ 2 * Real.exp (-(a / 8)) + (16 * Real.pi) * a * Real.exp (-(a / 8)) ≤
            Kcut * (1 + a) * Real.exp (-(a / 8)) := by
          dsimp [Kcut]
          have he : 0 ≤ Real.exp (-(a / 8)) := (Real.exp_pos _).le
          have hpi : 0 ≤ 16 * Real.pi := by positivity
          nlinarith [sq_nonneg (16 * Real.pi)]
        linarith
  have hkin_int : Integrable (fun r : ℝ =>
      (relCutDeriv r * dimerPhi a r + relCut r * dimerPhiDeriv a r) ^ 2) volume := by
    have hcont : Continuous (fun r : ℝ => (relCutDeriv r * dimerPhi a r + relCut r * dimerPhiDeriv a r) ^ 2) := by
      have hd1 : Continuous relCutDeriv := by
        have heq : relCutDeriv = deriv relCut := funext fun r => (hasDerivAt_relCut r).deriv.symm
        rw [heq]; exact contDiff_relCut.continuous_deriv le_rfl
      have hd2 : Continuous (dimerPhiDeriv a) := by
        have heq : dimerPhiDeriv a = deriv (dimerPhi a) := funext fun r => (hasDerivAt_dimerPhi ha r).deriv.symm
        rw [heq]; exact (contDiff_dimerPhi ha).continuous_deriv le_rfl
      exact ((hd1.mul hphi_cont).add (contDiff_relCut.continuous.mul hd2)).pow 2
    have hcs : HasCompactSupport (fun r : ℝ => (relCutDeriv r * dimerPhi a r + relCut r * dimerPhiDeriv a r) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 / 16 : ℝ)) (b := (3 / 16 : ℝ))) fun r hr => by
        by_contra hnot
        have hout : r ∉ Ioo (-3 / 16 : ℝ) (3 / 16) := fun h => hnot (Ioo_subset_Icc_self h)
        apply hr
        simp [relCut_zero_out hout, relCutDeriv_zero_out hout]
    exact hcont.integrable_of_hasCompactSupport hcs
  have hind_int : Integrable ((Icc (-3 / 16 : ℝ) (3 / 16)).indicator
      (fun _ : ℝ => Kcut * (1 + a) * Real.exp (-(a / 8)))) volume :=
    (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)).integrable_indicator measurableSet_Icc
  have hkin_le : (∫ r : ℝ, (relCutDeriv r * dimerPhi a r + relCut r * dimerPhiDeriv a r) ^ 2) ≤
      (a ^ 2 / 4) * M + Kcut * (1 + a) * Real.exp (-(a / 8)) := by
    have hsum_int : Integrable (fun r : ℝ => (a ^ 2 / 4) * (relCut r * dimerPhi a r) ^ 2 +
        (Icc (-3 / 16 : ℝ) (3 / 16)).indicator (fun _ => Kcut * (1 + a) * Real.exp (-(a / 8))) r) volume :=
      (hf_int.const_mul (a ^ 2 / 4)).add hind_int
    have hm := integral_mono hkin_int hsum_int hkin_pt
    rw [integral_add (hf_int.const_mul _) hind_int, integral_const_mul,
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at hm
    have hvol_le : (3 / 16 - -3 / 16 : ℝ) ≤ 1 := by norm_num
    have hnn : 0 ≤ Kcut * (1 + a) * Real.exp (-(a / 8)) := by dsimp [Kcut]; positivity
    nlinarith
  -- Contact term: -a * (relCut 0 * dimerPhi a 0)^2 = -a * exp(-a*δ) ≤ -a + 1/a
  have hcont_at0 : a * (relCut 0 * dimerPhi a 0) ^ 2 ≥ a - 1 / a := by
    have hr0 : relCut 0 = 1 := relCut_eq_one ⟨by norm_num, by norm_num⟩
    have hp0 : (dimerPhi a 0) ^ 2 = Real.exp (-(a * δ)) := by
      dsimp only [dimerPhi]
      rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq hδ.le, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hr0, one_mul, hp0]
    have hexp_ge : 1 - a * δ ≤ Real.exp (-(a * δ)) := by
      have := Real.add_one_le_exp (-(a * δ)); linarith
    have h1 : 1 - 1 / a ^ 2 ≤ Real.exp (-(a * δ)) := by linarith [haδ_le]
    have h2 := mul_le_mul_of_nonneg_left h1 ha.le
    have halg : a * (1 - 1 / a ^ 2) = a - 1 / a := by field_simp [ha.ne']; ring
    linarith
  -- Elementary bound: a * (1 + a) * exp(-(a/8)) ≤ 256 for all a ≥ 1
  have hexp_decay : a * (1 + a) * Real.exp (-(a / 8)) ≤ 256 :=
    mul_add_exp_neg_div_eight_le ha1
  -- Combine numerator and divide by M ≥ c0 / a
  rw [div_le_iff₀ hM_pos]
  have hmain_neg : (a ^ 2 / 4) * M - a ≤ -(a ^ 2 / 4) * M := by
    have : M * a ≤ 2 := (le_div_iff₀ ha).1 hM_le
    nlinarith
  have herr_M1 : 1 / a ≤ (1 / c0) * M := by
    have h1 := mul_le_mul_of_nonneg_left hM_ge (by positivity : 0 ≤ 1 / c0)
    have halg : 1 / c0 * (c0 / a) = 1 / a := by
      rw [div_mul_div_comm, one_mul, mul_comm c0 a, div_mul_eq_div_div, div_right_comm, div_self hc0.ne']
    linarith
  have herr_M2 : Kcut * (1 + a) * Real.exp (-(a / 8)) ≤ ((Kcut * 256) / c0) * M := by
    have hKnn : 0 ≤ Kcut := by dsimp [Kcut]; positivity
    have h1 : Kcut * (1 + a) * Real.exp (-(a / 8)) ≤ Kcut * 256 / a := by
      rw [le_div_iff₀ ha]
      have := mul_le_mul_of_nonneg_left hexp_decay hKnn
      linarith
    have h2 := mul_le_mul_of_nonneg_left hM_ge (by positivity : 0 ≤ (Kcut * 256) / c0)
    have halg : Kcut * 256 / c0 * (c0 / a) = Kcut * 256 / a := by
      rw [div_mul_div_comm, mul_comm c0 a, mul_div_mul_right _ _ hc0.ne']
    linarith
  dsimp only [Crel]
  linarith

/-! ### Part 2: Two-Particle Unit-Box Attractive Bound -/

set_option maxHeartbeats 1200000 in
/-- Universal two-particle unit-box attractive upper bound:
for every `a ≥ 1` and opposite-spin pair `σ : Configuration 2`,
`dirichletUnit (-a) σ ≤ -(a² / 4) + C₀`. -/
theorem two_particle_attractive_unit_upper :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ a : ℝ, 1 ≤ a → ∀ σ : Configuration 2, σ 0 ≠ σ 1 →
      dirichletUnit (-a) σ ≤ -(a ^ 2 / 4) + C0 := by
  obtain ⟨Crel, hCrel_nn, hrel⟩ := relative_dimer_quotient_le
  have hg_comp : HasCompactSupport comCut :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun R hR => by
      by_contra hnot; exact hR (comCut_zero_out fun h => hnot ⟨h.1.le, h.2.le⟩)
  have hg_int : Integrable (fun R : ℝ => (comCut R) ^ 2) volume :=
    (contDiff_comCut.continuous.pow 2).integrable_of_hasCompactSupport
      (hg_comp.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  have hg'_cont : Continuous comCutDeriv := by
    have heq : comCutDeriv = deriv comCut := funext fun R => (hasDerivAt_comCut R).deriv.symm
    rw [heq]; exact contDiff_comCut.continuous_deriv le_rfl
  have hg'_int : Integrable (fun R : ℝ => (comCutDeriv R) ^ 2) volume :=
    (hg'_cont.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun R hR => by
        by_contra hnot
        have hout : R ∉ Ioo (5 / 16 : ℝ) (11 / 16) := fun h => hnot ⟨h.1.le, h.2.le⟩
        have heq : comCutDeriv R = 0 := by
          have hd : deriv comCut R = comCutDeriv R := (hasDerivAt_comCut R).deriv
          rw [mem_Ioo, not_and_or] at hout
          rcases hout with h1 | h2
          · push_neg at h1
            rcases h1.eq_or_lt with rfl | h1'
            · unfold comCutDeriv cutDeriv
              have ht1 : (2 * (5 / 16 : ℝ) - 1 / 2 - 1 / 8) / (1 / 8) = 0 := by norm_num
              have ht2 : (1 - 1 / 8 - (2 * (5 / 16 : ℝ) - 1 / 2)) / (1 / 8) = 6 := by norm_num
              rw [ht1, ht2, ramp_eq_zero le_rfl]
              have hrd : rampDeriv 0 = 0 := by simp [rampDeriv]
              rw [hrd]; ring
            · have hev : comCut =ᶠ[𝓝 R] (fun _ : ℝ => (0 : ℝ)) := by
                filter_upwards [gt_mem_nhds h1'] with y hy
                exact comCut_zero_out fun h => by linarith [h.1]
              rw [← hd, hev.deriv_eq, deriv_const]
          · push_neg at h2
            rcases h2.eq_or_lt with rfl | h2'
            · unfold comCutDeriv cutDeriv
              have ht1 : (2 * (11 / 16 : ℝ) - 1 / 2 - 1 / 8) / (1 / 8) = 6 := by norm_num
              have ht2 : (1 - 1 / 8 - (2 * (11 / 16 : ℝ) - 1 / 2)) / (1 / 8) = 0 := by norm_num
              rw [ht1, ht2, ramp_eq_zero le_rfl]
              have hrd : rampDeriv 0 = 0 := by simp [rampDeriv]
              rw [hrd]; ring
            · have hev : comCut =ᶠ[𝓝 R] (fun _ : ℝ => (0 : ℝ)) := by
                filter_upwards [lt_mem_nhds h2'] with y hy
                exact comCut_zero_out fun h => by linarith [h.2]
              rw [← hd, hev.deriv_eq, deriv_const]
        exact hR (by simp [heq]))
  let Mg : ℝ := ∫ R : ℝ, (comCut R) ^ 2
  have hMg_pos : 0 < Mg := comCut_sq_mass_pos
  let Ccom : ℝ := ((1 / 4 : ℝ) * ∫ R : ℝ, (comCutDeriv R) ^ 2) / Mg
  have hCcom_nn : 0 ≤ Ccom := div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)) hMg_pos.le
  refine ⟨Ccom + Crel, add_nonneg hCcom_nn hCrel_nn, fun a ha1 σ hσ => ?_⟩
  have ha : 0 < a := by linarith
  obtain ⟨hMf_pos, hrel_le⟩ := hrel a ha1
  let f : ℝ → ℝ := fun r => relCut r * dimerPhi a r
  let f' : ℝ → ℝ := fun r => relCutDeriv r * dimerPhi a r + relCut r * dimerPhiDeriv a r
  have hf_deriv : ∀ r, HasDerivAt f (f' r) r := fun r =>
    (hasDerivAt_relCut r).mul (hasDerivAt_dimerPhi ha r)
  let u : Cartesian 2 → ℂ := fun x =>
    ((comCut ((x 0 + x 1) / 2) * f (x 0 - x 1) : ℝ) : ℂ)
  have hu_diff : ContDiff ℝ 1 u := by
    have hR : ContDiff ℝ 1 (fun x : Cartesian 2 => (x 0 + x 1) / 2) :=
      (((contDiff_pi.mp contDiff_id) 0).add ((contDiff_pi.mp contDiff_id) 1)).div_const 2
    have hr : ContDiff ℝ 1 (fun x : Cartesian 2 => x 0 - x 1) :=
      ((contDiff_pi.mp contDiff_id) 0).sub ((contDiff_pi.mp contDiff_id) 1)
    have hf_cd : ContDiff ℝ 1 f := contDiff_relCut.mul (contDiff_dimerPhi ha)
    exact (Complex.ofRealCLM.contDiff.of_le le_top).comp
      ((contDiff_comCut.comp hR).mul (hf_cd.comp hr))
  have hu_supp : tsupport u ⊆ intervalBox (fun _ : Fin 2 => Ioo (0 : ℝ) 1) := by
    have hcl : tsupport u ⊆ intervalBox (fun _ : Fin 2 => Icc (1 / 8 : ℝ) (7 / 8)) := by
      refine closure_minimal ?_ ?_
      · intro x hx
        rw [Function.mem_support] at hx
        have hne_g : comCut ((x 0 + x 1) / 2) ≠ 0 := by
          intro h0; apply hx; simp [u, h0]
        have hne_r : relCut (x 0 - x 1) ≠ 0 := by
          intro h0; apply hx; simp [u, f, h0]
        have hR : (x 0 + x 1) / 2 ∈ Ioo (5 / 16 : ℝ) (11 / 16) := by
          by_contra hnot; exact hne_g (comCut_zero_out hnot)
        have hr : x 0 - x 1 ∈ Ioo (-3 / 16 : ℝ) (3 / 16) := by
          by_contra hnot; exact hne_r (relCut_zero_out hnot)
        intro i _
        fin_cases i
        · exact ⟨by change (1 / 8 : ℝ) ≤ x 0; linarith [hR.1, hr.1],
            by change x 0 ≤ (7 / 8 : ℝ); linarith [hR.2, hr.2]⟩
        · exact ⟨by change (1 / 8 : ℝ) ≤ x 1; linarith [hR.1, hr.2],
            by change x 1 ≤ (7 / 8 : ℝ); linarith [hR.2, hr.1]⟩
      · exact isClosed_set_pi fun _ _ => isClosed_Icc
    intro x hx i hi
    have h := hcl hx i hi
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hu_comp : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun _ => isCompact_Icc) fun x hx i hi =>
      Ioo_subset_Icc_self (hu_supp (subset_closure hx) i hi)
  have hu_anti : blockAntisym σ u := by
    intro i j hij hs
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact absurd hs hσ
    · exact absurd hs.symm hσ
    · exact absurd rfl hij
  -- Compute partial derivatives of u
  have hu_part0 : ∀ x : Cartesian 2,
      partialAt u 0 x =
        ((((1 / 2 : ℝ) * comCutDeriv ((x 0 + x 1) / 2) * f (x 0 - x 1) +
          comCut ((x 0 + x 1) / 2) * f' (x 0 - x 1)) : ℝ) : ℂ) := by
    intro x
    let e0 : Cartesian 2 := Pi.single 0 (1 : ℝ)
    let γ : ℝ → Cartesian 2 := fun s j => x j + s * e0 j
    have hγ_d : HasDerivAt γ e0 0 := by
      rw [hasDerivAt_pi]; intro j
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (e0 j)).const_add (x j)
      simpa only [one_mul, γ] using h
    have hγ0 : γ 0 = x := by funext j; simp [γ]
    have h1 : HasDerivAt (fun s => u (γ s)) (partialAt u 0 x) 0 := by
      have hfd : HasFDerivAt u (fderiv ℝ u x) (γ 0) := by
        rw [hγ0]; exact (hu_diff.differentiable le_rfl x).hasFDerivAt
      simpa [partialAt, e0] using hfd.comp_hasDerivAt 0 hγ_d
    have hγ_eq : (fun s => u (γ s)) = fun s =>
        ((comCut ((x 0 + x 1) / 2 + s / 2) * f (x 0 - x 1 + s) : ℝ) : ℂ) := by
      funext s; dsimp [u, γ, e0]; congr 1; congr 1 <;> congr 1 <;> simp <;> ring
    have hg_d : HasDerivAt (fun s : ℝ => comCut ((x 0 + x 1) / 2 + s / 2))
        ((1 / 2 : ℝ) * comCutDeriv ((x 0 + x 1) / 2)) 0 := by
      have ha' : HasDerivAt (fun s : ℝ => (x 0 + x 1) / 2 + s / 2) (1 / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add ((x 0 + x 1) / 2)
      have h := (hasDerivAt_comCut ((x 0 + x 1) / 2 + 0 / 2)).comp 0 ha'
      simp only [zero_div, add_zero] at h
      simpa [mul_comm] using h
    have hf_d : HasDerivAt (fun s : ℝ => f (x 0 - x 1 + s)) (f' (x 0 - x 1)) 0 := by
      have ha' : HasDerivAt (fun s : ℝ => x 0 - x 1 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0 - x 1)
      have h := (hf_deriv (x 0 - x 1 + 0)).comp 0 ha'
      simpa using h
    have h2 : HasDerivAt (fun s => u (γ s))
        ((((1 / 2 : ℝ) * comCutDeriv ((x 0 + x 1) / 2) * f (x 0 - x 1) +
          comCut ((x 0 + x 1) / 2) * f' (x 0 - x 1)) : ℝ) : ℂ) 0 := by
      rw [hγ_eq]
      have hm := hg_d.mul hf_d
      simp only [zero_div, add_zero] at hm
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hm
    exact h1.unique h2
  have hu_part1 : ∀ x : Cartesian 2,
      partialAt u 1 x =
        ((((1 / 2 : ℝ) * comCutDeriv ((x 0 + x 1) / 2) * f (x 0 - x 1) -
          comCut ((x 0 + x 1) / 2) * f' (x 0 - x 1)) : ℝ) : ℂ) := by
    intro x
    let e1 : Cartesian 2 := Pi.single 1 (1 : ℝ)
    let γ : ℝ → Cartesian 2 := fun s j => x j + s * e1 j
    have hγ_d : HasDerivAt γ e1 0 := by
      rw [hasDerivAt_pi]; intro j
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (e1 j)).const_add (x j)
      simpa only [one_mul, γ] using h
    have hγ0 : γ 0 = x := by funext j; simp [γ]
    have h1 : HasDerivAt (fun s => u (γ s)) (partialAt u 1 x) 0 := by
      have hfd : HasFDerivAt u (fderiv ℝ u x) (γ 0) := by
        rw [hγ0]; exact (hu_diff.differentiable le_rfl x).hasFDerivAt
      simpa [partialAt, e1] using hfd.comp_hasDerivAt 0 hγ_d
    have hγ_eq : (fun s => u (γ s)) = fun s =>
        ((comCut ((x 0 + x 1) / 2 + s / 2) * f (x 0 - x 1 - s) : ℝ) : ℂ) := by
      funext s; dsimp [u, γ, e1]; congr 1; congr 1 <;> congr 1 <;> simp <;> ring
    have hg_d : HasDerivAt (fun s : ℝ => comCut ((x 0 + x 1) / 2 + s / 2))
        ((1 / 2 : ℝ) * comCutDeriv ((x 0 + x 1) / 2)) 0 := by
      have ha' : HasDerivAt (fun s : ℝ => (x 0 + x 1) / 2 + s / 2) (1 / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add ((x 0 + x 1) / 2)
      have h := (hasDerivAt_comCut ((x 0 + x 1) / 2 + 0 / 2)).comp 0 ha'
      simp only [zero_div, add_zero] at h
      simpa [mul_comm] using h
    have hf_d : HasDerivAt (fun s : ℝ => f (x 0 - x 1 - s)) (-f' (x 0 - x 1)) 0 := by
      have ha' : HasDerivAt (fun s : ℝ => x 0 - x 1 - s) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (x 0 - x 1)).sub (hasDerivAt_id (0 : ℝ))
      have h := (hf_deriv (x 0 - x 1 - 0)).comp 0 ha'
      simpa using h
    have h2 : HasDerivAt (fun s => u (γ s))
        ((((1 / 2 : ℝ) * comCutDeriv ((x 0 + x 1) / 2) * f (x 0 - x 1) -
          comCut ((x 0 + x 1) / 2) * f' (x 0 - x 1)) : ℝ) : ℂ) 0 := by
      rw [hγ_eq]
      have hm := hg_d.mul hf_d
      simp only [zero_div, add_zero, sub_zero, mul_neg] at hm
      have hm' : HasDerivAt (fun s => comCut ((x 0 + x 1) / 2 + s / 2) * f (x 0 - x 1 - s))
          ((1 / 2 : ℝ) * comCutDeriv ((x 0 + x 1) / 2) * f (x 0 - x 1) -
            comCut ((x 0 + x 1) / 2) * f' (x 0 - x 1)) 0 := by
        convert hm using 1
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hm'
    exact h1.unique h2
  -- Evaluate integrals via toRelative (0 : Fin 2) (0 : Fin 1)
  have hfrv := fromRelative_volume (n := 0) (0 : Fin 2) (0 : Fin 1)
  have hrel_eval : ∀ (w : Cartesian 0 × ℝ) (r : ℝ),
      let x := (toRelative (0 : Fin 2) (0 : Fin 1)).symm (w, r)
      (x 0 + x 1) / 2 = w.2 ∧ x 0 - x 1 = r := by
    intro w r
    have h := (toRelative (0 : Fin 2) (0 : Fin 1)).apply_symm_apply (w, r)
    rw [toRelative_apply] at h
    have h01 : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := rfl
    rw [h01] at h
    exact ⟨congrArg Prod.snd (congrArg Prod.fst h), congrArg Prod.snd h⟩
  have hvol0 : (volume : Measure (Cartesian 0)) univ = 1 := by
    rw [MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  have hint_prod0 : ∀ (F : ℝ → ℝ), (∫ w : Cartesian 0 × ℝ, F w.2) = ∫ R : ℝ, F R := by
    intro F
    have heq : (fun w : Cartesian 0 × ℝ => F w.2) = fun w => (fun _ : Cartesian 0 => (1 : ℝ)) w.1 * F w.2 := by
      funext w; rw [one_mul]
    rw [heq, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun _ : Cartesian 0 => (1 : ℝ)) (g := F)]
    simp [Measure.real, hvol0]
  have hsupp_cc : tsupport u ⊆ intervalBox (fun _ : Fin 2 => Icc (0 : ℝ) (0 + 1)) := by
    simpa only [zero_add] using fun _ hx i hi => Ioo_subset_Icc_self (hu_supp hx i hi)
  have hmass_eq : boxMass 0 1 u = Mg * (∫ r : ℝ, (f r) ^ 2) := by
    rw [boxMass_eq_graph hu_diff hu_comp 0 1 hsupp_cc, norm_sq_integral]
    rw [integral_congr_ae ((fromSmooth_state_ae hu_diff hu_comp).mono
      fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)]
    rw [← hfrv.integral_comp (toRelative (0 : Fin 2) (0 : Fin 1)).symm.measurableEmbedding
      (fun x => ‖u x‖ ^ 2)]
    have heq : (fun p : (Cartesian 0 × ℝ) × ℝ => ‖u ((toRelative (0 : Fin 2) (0 : Fin 1)).symm p)‖ ^ 2) =
        fun p => (fun w : Cartesian 0 × ℝ => (comCut w.2) ^ 2) p.1 * (fun r : ℝ => (f r) ^ 2) p.2 := by
      funext ⟨w, r⟩
      obtain ⟨hR, hr⟩ := hrel_eval w r
      dsimp only [u]
      rw [hR, hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [heq, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun w : Cartesian 0 × ℝ => (comCut w.2) ^ 2)
        (g := fun r : ℝ => (f r) ^ 2),
      hint_prod0 (fun R => (comCut R) ^ 2)]
  have hmass_pos : 0 < boxMass 0 1 u := by
    rw [hmass_eq]; exact mul_pos hMg_pos hMf_pos
  have hkin_eq : (1 / 2 : ℝ) * (∑ i : Fin 2, ‖derivativeLinear i (fromSmooth hu_diff hu_comp)‖ ^ 2) =
      ((1 / 4 : ℝ) * ∫ R : ℝ, (comCutDeriv R) ^ 2) * (∫ r : ℝ, (f r) ^ 2) +
        Mg * (∫ r : ℝ, (f' r) ^ 2) := by
    have hsum2 : (∑ i : Fin 2, ‖derivativeLinear i (fromSmooth hu_diff hu_comp)‖ ^ 2) =
        ∫ x : Cartesian 2, (‖partialAt u 0 x‖ ^ 2 + ‖partialAt u 1 x‖ ^ 2) := by
      have h0 : ‖derivativeLinear 0 (fromSmooth hu_diff hu_comp)‖ ^ 2 =
          ∫ x : Cartesian 2, ‖partialAt u 0 x‖ ^ 2 := by
        rw [norm_sq_integral]
        exact integral_congr_ae ((fromSmooth_derivative_ae hu_diff hu_comp 0).mono
          fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
      have h1 : ‖derivativeLinear 1 (fromSmooth hu_diff hu_comp)‖ ^ 2 =
          ∫ x : Cartesian 2, ‖partialAt u 1 x‖ ^ 2 := by
        rw [norm_sq_integral]
        exact integral_congr_ae ((fromSmooth_derivative_ae hu_diff hu_comp 1).mono
          fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
      have hi0 : Integrable (fun x : Cartesian 2 => ‖partialAt u 0 x‖ ^ 2) volume :=
        (((hu_diff.continuous_fderiv le_rfl).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
          ((hu_comp.fderiv_apply ℝ (Pi.single 0 (1 : ℝ))).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
      have hi1 : Integrable (fun x : Cartesian 2 => ‖partialAt u 1 x‖ ^ 2) volume :=
        (((hu_diff.continuous_fderiv le_rfl).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
          ((hu_comp.fderiv_apply ℝ (Pi.single 1 (1 : ℝ))).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
      rw [Fin.sum_univ_two, h0, h1, ← integral_add hi0 hi1]
    rw [hsum2, ← integral_const_mul,
      ← hfrv.integral_comp (toRelative (0 : Fin 2) (0 : Fin 1)).symm.measurableEmbedding]
    have heq : (fun p : (Cartesian 0 × ℝ) × ℝ =>
          (1 / 2 : ℝ) * (‖partialAt u 0 ((toRelative (0 : Fin 2) (0 : Fin 1)).symm p)‖ ^ 2 +
            ‖partialAt u 1 ((toRelative (0 : Fin 2) (0 : Fin 1)).symm p)‖ ^ 2)) =
        fun p => ((1 / 4 : ℝ) * (comCutDeriv p.1.2) ^ 2) * (f p.2) ^ 2 +
          (comCut p.1.2) ^ 2 * (f' p.2) ^ 2 := by
      funext ⟨w, r⟩
      obtain ⟨hR, hr⟩ := hrel_eval w r
      rw [hu_part0, hu_part1, hR, hr, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    rw [heq]
    have hrel_cs : HasCompactSupport relCut :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 / 16 : ℝ)) (b := (3 / 16 : ℝ)))
        fun r hr => by
          by_contra hnot
          have hout : r ∉ Ioo (-3 / 16 : ℝ) (3 / 16) := fun h => hnot (Ioo_subset_Icc_self h)
          exact hr (relCut_zero_out hout)
    have hf_sq_int : Integrable (fun r : ℝ => (f r) ^ 2) volume :=
      ((contDiff_relCut.continuous.mul (contDiff_dimerPhi ha).continuous).pow 2).integrable_of_hasCompactSupport
        ((hrel_cs.mul_right).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
    have hf'_sq_int : Integrable (fun r : ℝ => (f' r) ^ 2) volume := by
      have hcont : Continuous f' := by
        have heq' : f' = deriv f := funext fun r => (hf_deriv r).deriv.symm
        rw [heq']; exact (contDiff_relCut.mul (contDiff_dimerPhi ha)).continuous_deriv le_rfl
      have hcs : HasCompactSupport f' :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 / 16 : ℝ)) (b := (3 / 16 : ℝ)))
          fun r hr => by
            by_contra hnot
            have hout : r ∉ Ioo (-3 / 16 : ℝ) (3 / 16) := fun h => hnot (Ioo_subset_Icc_self h)
            apply hr
            simp [f', relCut_zero_out hout, relCutDeriv_zero_out hout]
      exact (hcont.pow 2).integrable_of_hasCompactSupport
        (hcs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
    have h1_int : Integrable (fun p : (Cartesian 0 × ℝ) × ℝ =>
        ((1 / 4 : ℝ) * (comCutDeriv p.1.2) ^ 2) * (f p.2) ^ 2) volume := by
      have hw_int : Integrable (fun w : Cartesian 0 × ℝ => (1 / 4 : ℝ) * (comCutDeriv w.2) ^ 2) volume :=
        ((integrable_const (1 : ℝ)).mul_prod (hg'_int.const_mul (1 / 4 : ℝ))).congr
          (Eventually.of_forall fun w => by simp)
      exact hw_int.mul_prod hf_sq_int
    have h2_int : Integrable (fun p : (Cartesian 0 × ℝ) × ℝ =>
        (comCut p.1.2) ^ 2 * (f' p.2) ^ 2) volume := by
      have hw_int : Integrable (fun w : Cartesian 0 × ℝ => (comCut w.2) ^ 2) volume :=
        ((integrable_const (1 : ℝ)).mul_prod hg_int).congr
          (Eventually.of_forall fun w => by simp)
      exact hw_int.mul_prod hf'_sq_int
    have heq' : ((1 / 4 : ℝ) * ∫ R : ℝ, (comCutDeriv R) ^ 2) * (∫ r : ℝ, (f r) ^ 2) +
          Mg * (∫ r : ℝ, (f' r) ^ 2) =
        (∫ p : Cartesian 0 × ℝ, (1 / 4 : ℝ) * (comCutDeriv p.2) ^ 2) * (∫ r : ℝ, (f r) ^ 2) +
          (∫ p : Cartesian 0 × ℝ, (comCut p.2) ^ 2) * (∫ r : ℝ, (f' r) ^ 2) := by
      rw [hint_prod0 (fun R => (1 / 4 : ℝ) * (comCutDeriv R) ^ 2), hint_prod0 (fun R => (comCut R) ^ 2),
        integral_const_mul]
    rw [integral_add h1_int h2_int, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun w : Cartesian 0 × ℝ => (1 / 4 : ℝ) * (comCutDeriv w.2) ^ 2)
        (g := fun r : ℝ => (f r) ^ 2),
      MeasureTheory.integral_prod_mul (f := fun w : Cartesian 0 × ℝ => (comCut w.2) ^ 2)
        (g := fun r : ℝ => (f' r) ^ 2),
      ← heq']
  have hcont_eq : (∑ p ∈ PairAccounting.pairIndices (Fin 2),
        ‖traceLinear p (fromSmooth hu_diff hu_comp)‖ ^ 2) = Mg * (f 0) ^ 2 := by
    have hpair_set : PairAccounting.pairIndices (Fin 2) = {((0 : Fin 2), (1 : Fin 2))} := by
      decide
    rw [hpair_set, Finset.sum_singleton, lp_norm_sq_integral]
    have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ PairAccounting.pairIndices (Fin 2) := by
      rw [hpair_set]; exact Finset.mem_singleton_self _
    rw [integral_congr_ae ((fromSmooth_trace_eval_ae hu_diff hu_comp _ hmem).mono
      fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)]
    have hsec : secondIndex ((0 : Fin 2), (1 : Fin 2)) = (0 : Fin 1) :=
      Fin.ext (Nat.lt_one_iff.mp (secondIndex ((0 : Fin 2), (1 : Fin 2))).isLt)
    rw [hsec]
    have heq : (fun w : Cartesian 0 × ℝ =>
          ‖u ((toRelative (0 : Fin 2) (0 : Fin 1)).symm (w, 0))‖ ^ 2) =
        fun w => (comCut w.2) ^ 2 * (f 0) ^ 2 := by
      funext w
      obtain ⟨hR, hr⟩ := hrel_eval w 0
      dsimp only [u]
      rw [hR, hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [heq, integral_mul_const, hint_prod0 (fun R => (comCut R) ^ 2)]
  have henergy_eq : boxEnergy 0 1 (-a) u =
      ((1 / 4 : ℝ) * ∫ R : ℝ, (comCutDeriv R) ^ 2) * (∫ r : ℝ, (f r) ^ 2) +
        Mg * ((∫ r : ℝ, (f' r) ^ 2) - a * (f 0) ^ 2) := by
    rw [← CanonicalHomogeneousGraph.homogeneous_eq_box (-a) 0 1 hu_diff hu_comp hsupp_cc,
      CanonicalHomogeneousGraph.homogeneous_components]
    dsimp only [CanonicalHomogeneousGraph.kinetic, CanonicalTensorEnergy.contactsGraph]
    rw [hkin_eq, hcont_eq]
    ring
  have hval_mem : boxEnergy 0 1 (-a) u / boxMass 0 1 u ∈ dirichletValues (-a) σ :=
    ⟨u, hu_diff, hu_comp, hu_supp, hu_anti, hmass_pos, rfl⟩
  refine (csInf_le (dirichletValues_bddBelow (-a) σ) hval_mem).trans ?_
  rw [henergy_eq, hmass_eq]
  have hsplit :
      (((1 / 4 : ℝ) * ∫ R : ℝ, (comCutDeriv R) ^ 2) * (∫ r : ℝ, (f r) ^ 2) +
          Mg * ((∫ r : ℝ, (f' r) ^ 2) - a * (f 0) ^ 2)) / (Mg * (∫ r : ℝ, (f r) ^ 2)) =
        Ccom + ((∫ r : ℝ, (f' r) ^ 2) - a * (f 0) ^ 2) / (∫ r : ℝ, (f r) ^ 2) := by
    dsimp only [Ccom]
    field_simp [hMg_pos.ne', hMf_pos.ne']; ring
  rw [hsplit]
  linarith

/-! ### Part 3: Many-Body Disjoint-Dimer + Singleton Packing Upper Bound -/

/-- Uniform finite-`N` attractive upper bound: there exists a universal constant `C ≥ 0`
such that for all `n, M` with `2 * M ≤ n + 2` and all `a ≥ 1`,
  `originalEnergy n M (-a * √(n + 2)) / (n + 2)^2 ≤ -(a^2 / 4) * (M / (n + 2)) + C`. -/
theorem originalEnergy_attractive_dimer_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n M : ℕ), 2 * M ≤ n + 2 → ∀ a : ℝ, 1 ≤ a →
      originalEnergy n M (-(a * Real.sqrt (n + 2 : ℝ))) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
        -(a ^ 2 / 4) * ((M : ℝ) / ((n + 2 : ℕ) : ℝ)) + C := by
  obtain ⟨C0, hC0_nn, hC0⟩ := two_particle_attractive_unit_upper
  obtain ⟨C1, hC1_nn, hC1⟩ := exists_singleton_upper_const
  refine ⟨C0 + C1 + 3 / 2, by linarith, fun n M hA a ha1 => ?_⟩
  let N : ℕ := n + 2
  let K : ℕ := N - M
  have hNpos : 0 < N := by dsimp [N]; omega
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
  have hsqN_sq : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
  have hMleK : M ≤ K := by dsimp [K, N]; omega
  have hKleN : K ≤ N := Nat.sub_le N M
  let L : ℝ := (Real.sqrt N)⁻¹
  have hL : 0 < L := inv_pos.mpr hsqN
  let D : Fin K → ℕ := fun j => if (j : ℕ) < M then 1 else 0
  let U : Fin K → ℕ := fun _ => 1
  let B : Fin K → ℝ := fun _ => (N : ℝ)
  have hB : ∀ j : Fin K, ∀ y ∈ Icc (0 + (j : ℝ) * L) (0 + ((j : ℝ) + 1) * L), y ^ 2 ≤ B j := by
    intro j y hy
    have h0 : 0 ≤ y := by
      have : 0 ≤ (j : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
      linarith [hy.1]
    have hj1 : ((j : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hK_le : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKleN
    have hy_le : y ≤ Real.sqrt N := by
      calc
        y ≤ ((j : ℝ) + 1) * L := by linarith [hy.2]
        _ ≤ (N : ℝ) * L := mul_le_mul_of_nonneg_right (hj1.trans hK_le) hL.le
        _ = Real.sqrt N := by dsimp [L]; rw [← hsqN_sq]; field_simp [hsqN.ne']
    have hsq := pow_le_pow_left₀ h0 hy_le 2
    rwa [hsqN_sq] at hsq
  let c : ℝ := -(a * Real.sqrt (n + 2 : ℝ))
  have hcastN : ((n : ℝ) + 2) = (N : ℝ) := by dsimp [N]; push_cast; ring
  have hLc : L * c = -a := by
    dsimp [L, c]; rw [hcastN]; field_simp [hsqN.ne']
  obtain ⟨S, σ, _, hdown, hcells⟩ := multibox_dirichletCells c 0 L hL K D U B hB
  have hDsum : (∑ j : Fin K, D j) = M := by
    dsimp only [D]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun j : Fin K => (j : ℕ) < M).card = M := by
      let f : Fin M ↪ Fin K := ⟨Fin.castLE hMleK, Fin.castLE_injective hMleK⟩
      have heq : (Finset.univ.filter fun j : Fin K => (j : ℕ) < M) = Finset.univ.map f := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard
  have hUsum : (∑ j : Fin K, U j) = K := by simp [U]
  have htot : (∑ j : Fin K, (D j + U j)) = n + 2 := by
    rw [Finset.sum_add_distrib, hDsum, hUsum]
    dsimp [K, N]; omega
  have horig_le : originalEnergy n M c ≤
      ∑ j : Fin K, singleCellBound c (0 + (j : ℝ) * L) L (B j) (mkConfig (D j) (U j)) := by
    unfold originalEnergy
    let Esum := ∑ j : Fin K, singleCellBound c (0 + (j : ℝ) * L) L (B j) (mkConfig (D j) (U j))
    have hcast : ∀ {d : ℕ} (hd : d = n + 2) (σ' : Configuration d),
        downCount σ' = M → DirichletCells c σ' S Esum →
        sInf (PhysicalSpinDecomposition.fullQuotients (n := n) (((n : ℝ) + 2) / 2 - (M : ℝ)) c) ≤ Esum := by
      intro d hd σ' hdw hc'
      subst hd
      have hw : weight σ' = ((n : ℝ) + 2) / 2 - (M : ℝ) := by
        rw [weight_eq_count σ', hdw]; push_cast; ring
      exact original_spin_le_dirichlet_cells n M hA hw hc'
    exact hcast htot σ (hdown.trans hDsum) hcells
  -- Bound each cell j ∈ Fin K
  have hsc_congr : ∀ {d1 d2 : ℕ} (_ : d1 = d2) (U0 : ℕ) (a0 L0 B0 : ℝ),
      singleCellBound c a0 L0 B0 (mkConfig d1 U0) = singleCellBound c a0 L0 B0 (mkConfig d2 U0) := by
    rintro _ _ rfl _ _ _ _; rfl
  have hcell_le : ∀ j : Fin K,
      singleCellBound c (0 + (j : ℝ) * L) L (B j) (mkConfig (D j) (U j)) ≤
        (if (j : ℕ) < M then -(a ^ 2 / 4) * (N : ℝ) + (C0 + 1) * (N : ℝ)
          else (C1 + 1 / 2) * (N : ℝ)) := by
    intro j
    by_cases hj : (j : ℕ) < M
    · have hD1 : D j = 1 := if_pos hj
      rw [if_pos hj, hsc_congr hD1 (U j) _ _ _]
      change cellBound (d := 2) L (N : ℝ) (dirichletUnit (L * c) (mkConfig 1 1)) ≤ _
      rw [hLc]
      unfold cellBound
      have hpair_ne : mkConfig 1 1 0 ≠ mkConfig 1 1 1 := by decide
      have hd_le := hC0 a ha1 (mkConfig 1 1) hpair_ne
      have hLsq : L ^ 2 = (N : ℝ)⁻¹ := by dsimp [L]; rw [inv_pow, hsqN_sq]
      rw [hLsq, div_inv_eq_mul]
      have hmul := mul_le_mul_of_nonneg_right hd_le hNr.le
      push_cast
      linarith
    · have hD0 : D j = 0 := if_neg hj
      rw [if_neg hj, hsc_congr hD0 (U j) _ _ _]
      change sInf (singletonValues (Ioo (0 + (j : ℝ) * L) (0 + (j : ℝ) * L + L))) ≤ _
      have hB' : ∀ y ∈ Icc (0 + (j : ℝ) * L) (0 + (j : ℝ) * L + L), y ^ 2 ≤ (N : ℝ) := by
        intro y hy
        apply hB j y
        exact ⟨hy.1, by linarith [hy.2]⟩
      have hs := hC1 (0 + (j : ℝ) * L) L (N : ℝ) hL hB'
      have hLsq : L ^ 2 = (N : ℝ)⁻¹ := by dsimp [L]; rw [inv_pow, hsqN_sq]
      rw [hLsq, div_inv_eq_mul] at hs
      linarith
  have hsum_le : originalEnergy n M c ≤
      -(a ^ 2 / 4) * (M : ℝ) * (N : ℝ) + (C0 + C1 + 3 / 2) * (N : ℝ) ^ 2 := by
    refine horig_le.trans ((Finset.sum_le_sum fun j _ => hcell_le j).trans ?_)
    have hsplit :
        (∑ j : Fin K, if (j : ℕ) < M then -(a ^ 2 / 4) * (N : ℝ) + (C0 + 1) * (N : ℝ)
            else (C1 + 1 / 2) * (N : ℝ)) =
          (M : ℝ) * (-(a ^ 2 / 4) * (N : ℝ) + (C0 + 1) * (N : ℝ)) +
            ((K - M : ℕ) : ℝ) * ((C1 + 1 / 2) * (N : ℝ)) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcard1 : (Finset.univ.filter fun j : Fin K => (j : ℕ) < M).card = M := by
        let f : Fin M ↪ Fin K := ⟨Fin.castLE hMleK, Fin.castLE_injective hMleK⟩
        have heq : (Finset.univ.filter fun j : Fin K => (j : ℕ) < M) = Finset.univ.map f := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
            Function.Embedding.coeFn_mk]
          exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hcard2 : (Finset.univ.filter fun j : Fin K => ¬ (j : ℕ) < M).card = K - M := by
        have htot' := Finset.filter_card_add_filter_neg_card_eq_card
          (s := (Finset.univ : Finset (Fin K))) (p := fun j : Fin K => (j : ℕ) < M)
        rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot'
        omega
      rw [hcard1, hcard2]
    rw [hsplit]
    have hM_leN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hMleK.trans hKleN)
    have hKM_leN : ((K - M : ℕ) : ℝ) ≤ (N : ℝ) := by
      have : K - M ≤ N := (Nat.sub_le K M).trans hKleN
      exact_mod_cast this
    have h1 : (M : ℝ) * ((C0 + 1) * (N : ℝ)) ≤ (N : ℝ) * ((C0 + 1) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hM_leN (by positivity)
    have h2 : ((K - M : ℕ) : ℝ) * ((C1 + 1 / 2) * (N : ℝ)) ≤ (N : ℝ) * ((C1 + 1 / 2) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hKM_leN (by positivity)
    linarith
  rw [div_le_iff₀ (sq_pos_of_pos hNr)]
  have hrhs : (-(a ^ 2 / 4) * ((M : ℝ) / (N : ℝ)) + (C0 + C1 + 3 / 2)) * (N : ℝ) ^ 2 =
      -(a ^ 2 / 4) * (M : ℝ) * (N : ℝ) + (C0 + C1 + 3 / 2) * (N : ℝ) ^ 2 := by
    field_simp [hNr.ne']; ring
  dsimp only [N] at hrhs hsum_le ⊢
  linarith

end MaYang.AttractiveDimerUpper
