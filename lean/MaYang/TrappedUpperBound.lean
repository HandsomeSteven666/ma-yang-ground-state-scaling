import MaYang.TrappedVariational
import MaYang.CanonicalMultiboxDirichlet
import MaYang.CanonicalHomogeneousDirichlet
import MaYang.CanonicalBoxTrial
import MaYang.CanonicalDirichletPush
import MaYang.CanonicalBulkClosedConvex
import MaYang.WeakAttractiveScaling
import Mathlib.Analysis.Convex.Integral

/-! General trapped scaling upper bound (Section 6 of the scaling-limit proof).
Every admissible continuum density profile can be approximated by bounded,
compactly supported step profiles via truncation, mass restoration, and
cell-averaging (Jensen's inequality), and realized by disjoint physical
Dirichlet cells to prove
  limsup_k E_{N_k, J_k}(t * √N_k) / N_k^2 ≤ F_t(1/2 - b, 1/2 + b). -/

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace MaYang.TrappedUpperBound

open ManyBodyCoordinates PhysicalSpin SpinWeights FermionicSector
  SmoothTrappedTrial TrappedGraphLinear CanonicalIntervalMeasures
  CanonicalBoxAffine CanonicalBoxScaling CanonicalBoxLowerLift
  CanonicalBoxVariational CanonicalDirichletPush CanonicalDirichletWhole
  CanonicalTwoDirichlet CanonicalMultiboxDirichlet CanonicalHomogeneousDirichlet
  CanonicalClosedQuadrantBulk CanonicalBulkUniform CanonicalBulkClosedConvex
  CanonicalBulkRationalRay CanonicalBulkInterior TrappedVariational
  PolarizedRepulsiveScaling MollifierLtwo RankShiftSmoothIntegrable

/-! ### Part 1: Step-profile approximation of `trappedFunctional` -/

private theorem integrable_indicator_Icc_const (a b c : ℝ) :
    Integrable ((Icc a b).indicator (fun _ : ℝ => c)) volume :=
  (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)).integrable_indicator measurableSet_Icc

/-- Any admissible profile can be approximated in energy by one that is bounded and
vanishes outside `[-R, R]` for some `R ≥ 1`. -/
theorem exists_bounded_compact_profile_lt {t pD pU ε : ℝ}
    (hpD : 0 ≤ pD) (hpU : 0 ≤ pU) (hε : 0 < ε) :
    ∃ (R M : ℝ) (ρ : AdmissibleProfile pD pU),
      1 ≤ R ∧ 0 ≤ M ∧
      (∀ y, y ∉ Icc (-R) R → ρ.rD y = 0 ∧ ρ.rU y = 0) ∧
      (∀ y, ρ.rD y ≤ M ∧ ρ.rU y ≤ M) ∧
      profileEnergy t ρ < trappedFunctional t pD pU + ε := by
  have hne : (range fun ρ : AdmissibleProfile pD pU => profileEnergy t ρ).Nonempty :=
    ⟨profileEnergy t (semicircleProfile hpD hpU), semicircleProfile hpD hpU, rfl⟩
  obtain ⟨val, ⟨ρ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (trappedFunctional t pD pU) (half_pos hε))
  -- For n : ℕ, set R_n = (n + 1 : ℝ), truncate to A_n = {y ∈ [-R_n, R_n] | rD y ≤ R_n ∧ rU y ≤ R_n},
  -- and restore missing mass on [0, 1].
  let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  let A : ℕ → Set ℝ := fun n =>
    Icc (-(Rseq n)) (Rseq n) ∩ {y | ρ.rD y ≤ Rseq n} ∩ {y | ρ.rU y ≤ Rseq n}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    (measurableSet_Icc.inter (measurableSet_le ρ.measD measurable_const)).inter
      (measurableSet_le ρ.measU measurable_const)
  let tD : ℕ → ℝ → ℝ := fun n => (A n).indicator ρ.rD
  let tU : ℕ → ℝ → ℝ := fun n => (A n).indicator ρ.rU
  have htD_int : ∀ n, Integrable (tD n) volume := fun n => ρ.intD.indicator (hA_meas n)
  have htU_int : ∀ n, Integrable (tU n) volume := fun n => ρ.intU.indicator (hA_meas n)
  have htD_le : ∀ n y, tD n y ≤ ρ.rD y := fun n y => by
    by_cases hy : y ∈ A n
    · simp [tD, hy]
    · simp [tD, hy, ρ.nonnegD y]
  have htU_le : ∀ n y, tU n y ≤ ρ.rU y := fun n y => by
    by_cases hy : y ∈ A n
    · simp [tU, hy]
    · simp [tU, hy, ρ.nonnegU y]
  have htD_nn : ∀ n y, 0 ≤ tD n y := fun n y =>
    indicator_nonneg (fun _ _ => ρ.nonnegD _) y
  have htU_nn : ∀ n y, 0 ≤ tU n y := fun n y =>
    indicator_nonneg (fun _ _ => ρ.nonnegU _) y
  have hev_mem : ∀ y : ℝ, ∀ᶠ n in atTop, y ∈ A n := by
    intro y
    obtain ⟨N, hN⟩ := exists_nat_gt (max |y| (max (ρ.rD y) (ρ.rU y)))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hRn : max |y| (max (ρ.rD y) (ρ.rU y)) < Rseq n := by
      have : (N : ℝ) ≤ Rseq n := by
        dsimp only [Rseq]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact lt_of_lt_of_le hN this
    have habs : |y| ≤ Rseq n := (le_max_left _ _).trans hRn.le
    have h1 : y ∈ Icc (-(Rseq n)) (Rseq n) := abs_le.mp habs
    have h2 : ρ.rD y ≤ Rseq n := ((le_max_left _ _).trans (le_max_right _ _)).trans hRn.le
    have h3 : ρ.rU y ≤ Rseq n := ((le_max_right _ _).trans (le_max_right _ _)).trans hRn.le
    exact ⟨⟨h1, h2⟩, h3⟩
  have htD_tendsto : ∀ y, Tendsto (fun n => tD n y) atTop (𝓝 (ρ.rD y)) := by
    intro y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_mem y] with n hn
    simp [tD, hn]
  have htU_tendsto : ∀ y, Tendsto (fun n => tU n y) atTop (𝓝 (ρ.rU y)) := by
    intro y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_mem y] with n hn
    simp [tU, hn]
  have hint_tD_tendsto : Tendsto (fun n => ∫ y, tD n y) atTop (𝓝 pD) := by
    rw [← ρ.massD]
    refine tendsto_integral_of_dominated_convergence ρ.rD
      (fun n => (htD_int n).aestronglyMeasurable) ρ.intD
      (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall htD_tendsto)
    rw [Real.norm_of_nonneg (htD_nn n y)]
    exact htD_le n y
  have hint_tU_tendsto : Tendsto (fun n => ∫ y, tU n y) atTop (𝓝 pU) := by
    rw [← ρ.massU]
    refine tendsto_integral_of_dominated_convergence ρ.rU
      (fun n => (htU_int n).aestronglyMeasurable) ρ.intU
      (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall htU_tendsto)
    rw [Real.norm_of_nonneg (htU_nn n y)]
    exact htU_le n y
  let dD : ℕ → ℝ := fun n => pD - ∫ y, tD n y
  let dU : ℕ → ℝ := fun n => pU - ∫ y, tU n y
  have hdD_nn : ∀ n, 0 ≤ dD n := fun n => by
    dsimp only [dD]
    rw [← ρ.massD]
    exact sub_nonneg.mpr (integral_mono (htD_int n) ρ.intD (htD_le n))
  have hdU_nn : ∀ n, 0 ≤ dU n := fun n => by
    dsimp only [dU]
    rw [← ρ.massU]
    exact sub_nonneg.mpr (integral_mono (htU_int n) ρ.intU (htU_le n))
  have hdD_le : ∀ n, dD n ≤ pD := fun n => by
    dsimp only [dD]
    have hnn : 0 ≤ ∫ y, tD n y := integral_nonneg (htD_nn n)
    linarith
  have hdU_le : ∀ n, dU n ≤ pU := fun n => by
    dsimp only [dU]
    have hnn : 0 ≤ ∫ y, tU n y := integral_nonneg (htU_nn n)
    linarith
  have hdD_zero : Tendsto dD atTop (𝓝 0) := by
    simpa [dD] using (tendsto_const_nhds (x := pD)).sub hint_tD_tendsto
  have hdU_zero : Tendsto dU atTop (𝓝 0) := by
    simpa [dU] using (tendsto_const_nhds (x := pU)).sub hint_tU_tendsto
  let I01 : Set ℝ := Icc 0 1
  have hI01_vol : (∫ y : ℝ, I01.indicator (fun _ => (1 : ℝ)) y) = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  let rD : ℕ → ℝ → ℝ := fun n y => tD n y + I01.indicator (fun _ => dD n) y
  let rU : ℕ → ℝ → ℝ := fun n y => tU n y + I01.indicator (fun _ => dU n) y
  have hrD_nn : ∀ n y, 0 ≤ rD n y := fun n y =>
    add_nonneg (htD_nn n y) (indicator_nonneg (fun _ _ => hdD_nn n) y)
  have hrU_nn : ∀ n y, 0 ≤ rU n y := fun n y =>
    add_nonneg (htU_nn n y) (indicator_nonneg (fun _ _ => hdU_nn n) y)
  have hrD_bdd : ∀ n y, rD n y ≤ Rseq n + pD := fun n y => by
    have h1 : tD n y ≤ Rseq n := by
      by_cases hy : y ∈ A n
      · simp [tD, hy]; exact hy.1.2
      · simp only [tD, indicator_of_not_mem hy]; dsimp [Rseq]; positivity
    have h2 : I01.indicator (fun _ => dD n) y ≤ pD := by
      by_cases hy : y ∈ I01
      · simp [hy, hdD_le n]
      · simp [hy, hpD]
    exact add_le_add h1 h2
  have hrU_bdd : ∀ n y, rU n y ≤ Rseq n + pU := fun n y => by
    have h1 : tU n y ≤ Rseq n := by
      by_cases hy : y ∈ A n
      · simp [tU, hy]; exact hy.2
      · simp only [tU, indicator_of_not_mem hy]; dsimp [Rseq]; positivity
    have h2 : I01.indicator (fun _ => dU n) y ≤ pU := by
      by_cases hy : y ∈ I01
      · simp [hy, hdU_le n]
      · simp [hy, hpU]
    exact add_le_add h1 h2
  have hr_supp : ∀ n y, y ∉ Icc (-(Rseq n)) (Rseq n) → rD n y = 0 ∧ rU n y = 0 := by
    intro n y hy
    have hyA : y ∉ A n := fun h => hy h.1.1
    have hyI : y ∉ I01 := fun h => by
      apply hy
      have hR1 : (1 : ℝ) ≤ Rseq n := by dsimp [Rseq]; linarith
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [rD, rU, tD, tU, hyA, hyI]
  -- Build AdmissibleProfile for each n
  let prof : ℕ → AdmissibleProfile pD pU := fun n =>
    { rD := rD n
      rU := rU n
      measD := (ρ.measD.indicator (hA_meas n)).add (measurable_const.indicator measurableSet_Icc)
      measU := (ρ.measU.indicator (hA_meas n)).add (measurable_const.indicator measurableSet_Icc)
      nonnegD := hrD_nn n
      nonnegU := hrU_nn n
      intD := (htD_int n).add (integrable_indicator_Icc_const 0 1 (dD n))
      intU := (htU_int n).add (integrable_indicator_Icc_const 0 1 (dU n))
      massD := by
        rw [integral_add (htD_int n) (integrable_indicator_Icc_const 0 1 (dD n)),
          integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
        dsimp only [dD]; ring
      massU := by
        rw [integral_add (htU_int n) (integrable_indicator_Icc_const 0 1 (dU n)),
          integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
        dsimp only [dU]; ring
      cubeD := by
        have hdom : Integrable ((Icc (-(Rseq n)) (Rseq n)).indicator
            (fun _ : ℝ => (Rseq n + pD) ^ 3)) volume :=
          integrable_indicator_Icc_const _ _ _
        refine hdom.mono' (((ρ.measD.indicator (hA_meas n)).add
            (measurable_const.indicator measurableSet_Icc)).pow_const 3).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (hrD_nn n y) 3)]
        by_cases hy : y ∈ Icc (-(Rseq n)) (Rseq n)
        · rw [indicator_of_mem hy]
          exact pow_le_pow_left₀ (hrD_nn n y) (hrD_bdd n y) 3
        · rw [indicator_of_not_mem hy, (hr_supp n y hy).1]
          norm_num
      cubeU := by
        have hdom : Integrable ((Icc (-(Rseq n)) (Rseq n)).indicator
            (fun _ : ℝ => (Rseq n + pU) ^ 3)) volume :=
          integrable_indicator_Icc_const _ _ _
        refine hdom.mono' (((ρ.measU.indicator (hA_meas n)).add
            (measurable_const.indicator measurableSet_Icc)).pow_const 3).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (hrU_nn n y) 3)]
        by_cases hy : y ∈ Icc (-(Rseq n)) (Rseq n)
        · rw [indicator_of_mem hy]
          exact pow_le_pow_left₀ (hrU_nn n y) (hrU_bdd n y) 3
        · rw [indicator_of_not_mem hy, (hr_supp n y hy).2]
          norm_num
      momD := by
        have hdom : Integrable ((Icc (-(Rseq n)) (Rseq n)).indicator
            (fun _ : ℝ => (Rseq n) ^ 2 / 2 * (Rseq n + pD))) volume :=
          integrable_indicator_Icc_const _ _ _
        refine hdom.mono' (((measurable_id.pow_const 2).div_const 2).mul
            ((ρ.measD.indicator (hA_meas n)).add
              (measurable_const.indicator measurableSet_Icc))).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hrD_nn n y))]
        by_cases hy : y ∈ Icc (-(Rseq n)) (Rseq n)
        · rw [indicator_of_mem hy]
          have hysq : y ^ 2 / 2 ≤ (Rseq n) ^ 2 / 2 := by
            have := abs_le.mpr hy
            have hsq : y ^ 2 ≤ (Rseq n) ^ 2 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) this 2
            exact div_le_div_of_nonneg_right hsq (by norm_num)
          exact mul_le_mul hysq (hrD_bdd n y) (hrD_nn n y) (by positivity)
        · rw [indicator_of_not_mem hy, (hr_supp n y hy).1, mul_zero]
      momU := by
        have hdom : Integrable ((Icc (-(Rseq n)) (Rseq n)).indicator
            (fun _ : ℝ => (Rseq n) ^ 2 / 2 * (Rseq n + pU))) volume :=
          integrable_indicator_Icc_const _ _ _
        refine hdom.mono' (((measurable_id.pow_const 2).div_const 2).mul
            ((ρ.measU.indicator (hA_meas n)).add
              (measurable_const.indicator measurableSet_Icc))).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hrU_nn n y))]
        by_cases hy : y ∈ Icc (-(Rseq n)) (Rseq n)
        · rw [indicator_of_mem hy]
          have hysq : y ^ 2 / 2 ≤ (Rseq n) ^ 2 / 2 := by
            have := abs_le.mpr hy
            have hsq : y ^ 2 ≤ (Rseq n) ^ 2 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) this 2
            exact div_le_div_of_nonneg_right hsq (by norm_num)
          exact mul_le_mul hysq (hrU_bdd n y) (hrU_nn n y) (by positivity)
        · rw [indicator_of_not_mem hy, (hr_supp n y hy).2, mul_zero] }
  -- Dominated convergence for profileEnergy t (prof n) → profileEnergy t ρ
  let domD : ℝ → ℝ := fun y => ρ.rD y + I01.indicator (fun _ => pD) y
  let domU : ℝ → ℝ := fun y => ρ.rU y + I01.indicator (fun _ => pU) y
  have hdomD_le : ∀ n y, rD n y ≤ domD y := fun n y => by
    refine add_le_add (htD_le n y) ?_
    by_cases hy : y ∈ I01
    · simp [hy, hdD_le n]
    · simp [hy]
  have hdomU_le : ∀ n y, rU n y ≤ domU y := fun n y => by
    refine add_le_add (htU_le n y) ?_
    by_cases hy : y ∈ I01
    · simp [hy, hdU_le n]
    · simp [hy]
  let C : ℝ := Real.pi ^ 2 / 6 * 4 + (14 / 3 : ℝ) * (max (-t) 0) ^ 2 * 4
  let bound : ℝ → ℝ := fun y =>
    (Real.pi ^ 2 / 6) * (4 * (ρ.rD y ^ 3 + I01.indicator (fun _ => pD ^ 3) y) +
        4 * (ρ.rU y ^ 3 + I01.indicator (fun _ => pU ^ 3) y)) * 4 +
      (14 / 3 : ℝ) * (max (-t) 0) ^ 2 * 2 * (domD y + domU y) +
      (y ^ 2 / 2) * (domD y + domU y)
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun y => ρ.rD y ^ 3 + I01.indicator (fun _ => pD ^ 3) y) volume :=
      ρ.cubeD.add (integrable_indicator_Icc_const 0 1 (pD ^ 3))
    have h2 : Integrable (fun y => ρ.rU y ^ 3 + I01.indicator (fun _ => pU ^ 3) y) volume :=
      ρ.cubeU.add (integrable_indicator_Icc_const 0 1 (pU ^ 3))
    have h3 : Integrable domD volume := ρ.intD.add (integrable_indicator_Icc_const 0 1 pD)
    have h4 : Integrable domU volume := ρ.intU.add (integrable_indicator_Icc_const 0 1 pU)
    have hI01_mom : ∀ c : ℝ, Integrable (fun y => y ^ 2 * I01.indicator (fun _ => c) y) volume := by
      intro c
      have hdom : Integrable (I01.indicator (fun _ : ℝ => |c|)) volume :=
        integrable_indicator_Icc_const 0 1 |c|
      refine hdom.mono'
        ((measurable_id.pow_const 2).mul (measurable_const.indicator measurableSet_Icc)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ I01
      · rw [indicator_of_mem hy, indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg y)]
        have hysq : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
        nlinarith [abs_nonneg c]
      · rw [indicator_of_not_mem hy, indicator_of_not_mem hy, mul_zero, norm_zero]
    have h5 : Integrable (fun y => (y ^ 2 / 2) * (domD y + domU y)) volume := by
      have heq : (fun y => (y ^ 2 / 2) * (domD y + domU y)) =
          fun y => (y ^ 2 / 2 * ρ.rD y + (1 / 2 : ℝ) * (y ^ 2 * I01.indicator (fun _ => pD) y)) +
            (y ^ 2 / 2 * ρ.rU y + (1 / 2 : ℝ) * (y ^ 2 * I01.indicator (fun _ => pU) y)) := by
        funext y; dsimp [domD, domU]; ring
      rw [heq]
      exact (ρ.momD.add ((hI01_mom pD).const_mul _)).add (ρ.momU.add ((hI01_mom pU).const_mul _))
    exact ((((h1.const_mul 4).add (h2.const_mul 4)).const_mul _).mul_const _).add
      ((h3.add h4).const_mul _) |>.add h5
  have henergy_tendsto : Tendsto (fun n => profileEnergy t (prof n)) atTop (𝓝 (profileEnergy t ρ)) := by
    unfold profileEnergy
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      have hbulk := profile_bulk_integrable (prof n) t
      have htrap : Integrable (fun y => (y ^ 2 / 2) * ((prof n).rD y + (prof n).rU y)) volume := by
        have heq : (fun y => (y ^ 2 / 2) * ((prof n).rD y + (prof n).rU y)) =
            fun y => y ^ 2 / 2 * (prof n).rD y + y ^ 2 / 2 * (prof n).rU y := by
          funext y; ring
        rw [heq]
        exact (prof n).momD.add (prof n).momU
      exact (hbulk.add htrap).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun y => ?_
      change ‖quadrantBulk t (rD n y) (rU n y) + (y ^ 2 / 2) * (rD n y + rU n y)‖ ≤ bound y
      have habs := quadrantBulk_abs_bound t (rD n y) (rU n y) (hrD_nn n y) (hrU_nn n y)
      have hsum_cube : (rD n y + rU n y) ^ 3 ≤
          4 * (4 * (ρ.rD y ^ 3 + I01.indicator (fun _ => pD ^ 3) y) +
            4 * (ρ.rU y ^ 3 + I01.indicator (fun _ => pU ^ 3) y)) := by
        have hcub : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
          intro a b ha hb
          have h : 0 ≤ (a + b) * (a - b) ^ 2 := mul_nonneg (add_nonneg ha hb) (sq_nonneg _)
          nlinarith
        have h1 : (rD n y + rU n y) ^ 3 ≤ 4 * (rD n y ^ 3 + rU n y ^ 3) :=
          hcub _ _ (hrD_nn n y) (hrU_nn n y)
        have h2 : rD n y ^ 3 ≤ 4 * (ρ.rD y ^ 3 + I01.indicator (fun _ => pD ^ 3) y) := by
          have hd1 : rD n y ^ 3 ≤ (domD y) ^ 3 := pow_le_pow_left₀ (hrD_nn n y) (hdomD_le n y) 3
          have hd2 : (domD y) ^ 3 ≤ 4 * (ρ.rD y ^ 3 + (I01.indicator (fun _ => pD) y) ^ 3) :=
            hcub _ _ (ρ.nonnegD y) (indicator_nonneg (fun _ _ => hpD) y)
          have hd3 : (I01.indicator (fun _ => pD) y) ^ 3 = I01.indicator (fun _ => pD ^ 3) y := by
            by_cases hy : y ∈ I01 <;> simp [hy]
          rw [hd3] at hd2
          exact hd1.trans hd2
        have h3 : rU n y ^ 3 ≤ 4 * (ρ.rU y ^ 3 + I01.indicator (fun _ => pU ^ 3) y) := by
          have hu1 : rU n y ^ 3 ≤ (domU y) ^ 3 := pow_le_pow_left₀ (hrU_nn n y) (hdomU_le n y) 3
          have hu2 : (domU y) ^ 3 ≤ 4 * (ρ.rU y ^ 3 + (I01.indicator (fun _ => pU) y) ^ 3) :=
            hcub _ _ (ρ.nonnegU y) (indicator_nonneg (fun _ _ => hpU) y)
          have hu3 : (I01.indicator (fun _ => pU) y) ^ 3 = I01.indicator (fun _ => pU ^ 3) y := by
            by_cases hy : y ∈ I01 <;> simp [hy]
          rw [hu3] at hu2
          exact hu1.trans hu2
        linarith
      have hsum_le : rD n y + rU n y ≤ domD y + domU y :=
        add_le_add (hdomD_le n y) (hdomU_le n y)
      have htrap_le : (y ^ 2 / 2) * (rD n y + rU n y) ≤ (y ^ 2 / 2) * (domD y + domU y) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      have htrap_nn : 0 ≤ (y ^ 2 / 2) * (rD n y + rU n y) :=
        mul_nonneg (by positivity) (add_nonneg (hrD_nn n y) (hrU_nn n y))
      rw [Real.norm_eq_abs]
      calc
        |quadrantBulk t (rD n y) (rU n y) + (y ^ 2 / 2) * (rD n y + rU n y)|
            ≤ |quadrantBulk t (rD n y) (rU n y)| + |(y ^ 2 / 2) * (rD n y + rU n y)| :=
          abs_add_le _ _
        _ ≤ ((Real.pi ^ 2 / 6) * (rD n y + rU n y) ^ 3 +
              (28 / 3 : ℝ) * (max (-t) 0) ^ 2 * (rD n y + rU n y)) +
              (y ^ 2 / 2) * (rD n y + rU n y) := by
          rw [abs_of_nonneg htrap_nn]
          exact add_le_add habs le_rfl
        _ ≤ bound y := by
          dsimp only [bound]
          have hc1 : 0 ≤ Real.pi ^ 2 / 6 := by positivity
          have hc2 : 0 ≤ (28 / 3 : ℝ) * (max (-t) 0) ^ 2 := by positivity
          have hm1 : (Real.pi ^ 2 / 6) * (rD n y + rU n y) ^ 3 ≤
              (Real.pi ^ 2 / 6) * (4 * (ρ.rD y ^ 3 + I01.indicator (fun _ => pD ^ 3) y) +
                4 * (ρ.rU y ^ 3 + I01.indicator (fun _ => pU ^ 3) y)) * 4 := by
            have := mul_le_mul_of_nonneg_left hsum_cube hc1
            linarith
          have hm2 : (28 / 3 : ℝ) * (max (-t) 0) ^ 2 * (rD n y + rU n y) ≤
              (14 / 3 : ℝ) * (max (-t) 0) ^ 2 * 2 * (domD y + domU y) := by
            have := mul_le_mul_of_nonneg_left hsum_le hc2
            linarith
          linarith
    · refine Eventually.of_forall fun y => ?_
      have hD_lim : Tendsto (fun n => rD n y) atTop (𝓝 (ρ.rD y)) := by
        have hind : Tendsto (fun n => I01.indicator (fun _ => dD n) y) atTop (𝓝 0) := by
          by_cases hy : y ∈ I01
          · simpa [hy] using hdD_zero
          · simp [hy]
        simpa [rD] using (htD_tendsto y).add hind
      have hU_lim : Tendsto (fun n => rU n y) atTop (𝓝 (ρ.rU y)) := by
        have hind : Tendsto (fun n => I01.indicator (fun _ => dU n) y) atTop (𝓝 0) := by
          by_cases hy : y ∈ I01
          · simpa [hy] using hdU_zero
          · simp [hy]
        simpa [rU] using (htU_tendsto y).add hind
      have hpair : Tendsto (fun n => (rD n y, rU n y)) atTop (𝓝[quadrant] (ρ.rD y, ρ.rU y)) :=
        tendsto_nhdsWithin_iff.2 ⟨hD_lim.prodMk_nhds hU_lim,
          Eventually.of_forall fun n => ⟨hrD_nn n y, hrU_nn n y⟩⟩
      have hbulk_lim : Tendsto (fun n => quadrantBulk t (rD n y) (rU n y)) atTop
          (𝓝 (quadrantBulk t (ρ.rD y) (ρ.rU y))) :=
        ((quadrantBulk_continuousOn t) (ρ.rD y, ρ.rU y) ⟨ρ.nonnegD y, ρ.nonnegU y⟩).tendsto.comp hpair
      have htrap_lim : Tendsto (fun n => (y ^ 2 / 2) * (rD n y + rU n y)) atTop
          (𝓝 ((y ^ 2 / 2) * (ρ.rD y + ρ.rU y))) :=
        (hD_lim.add hU_lim).const_mul _
      exact hbulk_lim.add htrap_lim
  have hev_lt : ∀ᶠ n in atTop, profileEnergy t (prof n) < trappedFunctional t pD pU + ε :=
    henergy_tendsto.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, hn⟩ := hev_lt.exists
  refine ⟨Rseq n, Rseq n + max pD pU, prof n, ?_, ?_, hr_supp n, ?_, hn⟩
  · dsimp [Rseq]; linarith
  · have : 0 ≤ max pD pU := le_max_of_le_left hpD
    dsimp [Rseq]; linarith
  · intro y
    exact ⟨(hrD_bdd n y).trans (add_le_add_left (le_max_left _ _) _),
      (hrU_bdd n y).trans (add_le_add_left (le_max_right _ _) _)⟩

set_option maxHeartbeats 800000 in
/-- Step-profile approximation of `trappedFunctional t pD pU` on a uniform grid of `K ≥ 1`
cells of width `h > 0` inside `[-R, R]`, using the exact cell-maximum trap bound `B_j`. -/
theorem exists_step_approximation {t pD pU ε : ℝ}
    (hpD : 0 ≤ pD) (hpU : 0 ≤ pU) (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : 0 < K) (a0 h : ℝ),
      0 < h ∧
      ∃ (d u : Fin K → ℝ),
        (∀ j, 0 ≤ d j) ∧ (∀ j, 0 ≤ u j) ∧
        h * (∑ j : Fin K, d j) = pD ∧
        h * (∑ j : Fin K, u j) = pU ∧
        (∑ j : Fin K,
          (h * quadrantBulk t (d j) (u j) +
            (1 / 2 : ℝ) * max ((a0 + (j : ℝ) * h) ^ 2) ((a0 + ((j : ℝ) + 1) * h) ^ 2) *
              (h * (d j + u j)))) < trappedFunctional t pD pU + ε := by
  obtain ⟨R, M, ρ, hR1, hM0, hsupp, hbdd, hlt⟩ :=
    exists_bounded_compact_profile_lt (t := t) hpD hpU (half_pos hε)
  have hRpos : 0 < R := by linarith
  -- Choose K large enough so 2 * R^2 * (pD + pU) / K < ε / 2
  obtain ⟨K0, hK0⟩ := exists_nat_gt (4 * R ^ 2 * (pD + pU) / ε)
  let K : ℕ := max K0 1
  have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  let a0 : ℝ := -R
  let h : ℝ := (2 * R) / (K : ℝ)
  have hh : 0 < h := div_pos (by linarith) hKR
  let cell : Fin K → Set ℝ := fun j => Ico (a0 + (j : ℝ) * h) (a0 + ((j : ℝ) + 1) * h)
  have hcell_meas : ∀ j, MeasurableSet (cell j) := fun _ => measurableSet_Ico
  have hcell_vol : ∀ j, volume (cell j) = ENNReal.ofReal h := fun j => by
    dsimp only [cell]
    rw [Real.volume_Ico]
    congr 1; ring
  have hcell_disj : Pairwise fun i j : Fin K => Disjoint (cell i) (cell j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt' | hgt'
    · rw [Set.disjoint_left]
      intro y hyi hyj
      have hle : ((i : ℕ) + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt'
      have : a0 + ((i : ℝ) + 1) * h ≤ a0 + (j : ℝ) * h := by nlinarith
      linarith [hyi.2, hyj.1]
    · rw [Set.disjoint_left]
      intro y hyi hyj
      have hle : ((j : ℕ) + 1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt'
      have : a0 + ((j : ℝ) + 1) * h ≤ a0 + (i : ℝ) * h := by nlinarith
      linarith [hyj.2, hyi.1]
  have hcell_union : (⋃ j : Fin K, cell j) = Ico (-R) R := by
    ext y
    simp only [mem_iUnion, cell, mem_Ico]
    constructor
    · rintro ⟨j, h1, h2⟩
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      have hj1 : ((j : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      have hKh : (K : ℝ) * h = 2 * R := by dsimp [h]; field_simp [hKR.ne']
      have ha0 : a0 = -R := rfl
      exact ⟨by linarith [mul_nonneg hj0 hh.le], by nlinarith⟩
    · rintro ⟨h1, h2⟩
      let idx : ℕ := Nat.floor ((y + R) / h)
      have hq_nn : 0 ≤ (y + R) / h := div_nonneg (by linarith) hh.le
      have hq_lt : (y + R) / h < (K : ℝ) := by
        rw [div_lt_iff₀ hh]
        have hKh : (K : ℝ) * h = 2 * R := by dsimp [h]; field_simp [hKR.ne']
        linarith
      have hidx_lt : idx < K := (Nat.floor_lt hq_nn).2 hq_lt
      refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
      · have hfl : (idx : ℝ) ≤ (y + R) / h := Nat.floor_le hq_nn
        have := (le_div_iff₀ hh).1 hfl
        dsimp [a0]; linarith
      · have hfl : (y + R) / h < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
        have := (div_lt_iff₀ hh).1 hfl
        dsimp [a0]; linarith
  -- Helper: integral over ⋃ cell j equals full integral for functions supported in [-R, R]
  have hint_sum_eq : ∀ {f : ℝ → ℝ}, Integrable f volume →
      (∀ y, y ∉ Icc (-R) R → f y = 0) →
      (∑ j : Fin K, ∫ y in cell j, f y) = ∫ y, f y := by
    intro f hf hfs
    rw [← integral_finset_biUnion (Finset.univ : Finset (Fin K))
      (fun j _ => hcell_meas j)
      (fun i _ j _ hij => hcell_disj hij)
      (fun j _ => hf.integrableOn)]
    have hbi : (⋃ j ∈ (Finset.univ : Finset (Fin K)), cell j) = Ico (-R) R := by
      simpa using hcell_union
    rw [hbi, ← integral_Icc_eq_integral_Ico, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Icc (-R) R
    · simp [hy]
    · simp [hy, hfs y hy]
  let d : Fin K → ℝ := fun j => h⁻¹ * ∫ y in cell j, ρ.rD y
  let u : Fin K → ℝ := fun j => h⁻¹ * ∫ y in cell j, ρ.rU y
  have hd_nn : ∀ j, 0 ≤ d j := fun j =>
    mul_nonneg (inv_nonneg.2 hh.le) (setIntegral_nonneg (hcell_meas j) fun y _ => ρ.nonnegD y)
  have hu_nn : ∀ j, 0 ≤ u j := fun j =>
    mul_nonneg (inv_nonneg.2 hh.le) (setIntegral_nonneg (hcell_meas j) fun y _ => ρ.nonnegU y)
  have hmassD : h * (∑ j : Fin K, d j) = pD := by
    rw [Finset.mul_sum]
    have : ∀ j : Fin K, h * d j = ∫ y in cell j, ρ.rD y := fun j => by
      dsimp [d]; field_simp [hh.ne']
    simp_rw [this]
    rw [hint_sum_eq ρ.intD (fun y hy => (hsupp y hy).1), ρ.massD]
  have hmassU : h * (∑ j : Fin K, u j) = pU := by
    rw [Finset.mul_sum]
    have : ∀ j : Fin K, h * u j = ∫ y in cell j, ρ.rU y := fun j => by
      dsimp [u]; field_simp [hh.ne']
    simp_rw [this]
    rw [hint_sum_eq ρ.intU (fun y hy => (hsupp y hy).2), ρ.massU]
  -- Jensen inequality on each cell
  have hjensen : ∀ j : Fin K,
      h * quadrantBulk t (d j) (u j) ≤ ∫ y in cell j, quadrantBulk t (ρ.rD y) (ρ.rU y) := by
    intro j
    have hvol0 : volume (cell j) ≠ 0 := by
      rw [hcell_vol j]; exact (ENNReal.ofReal_pos.2 hh).ne'
    have hvoltop : volume (cell j) ≠ ⊤ := by
      rw [hcell_vol j]; exact ENNReal.ofReal_ne_top
    have hclosed : IsClosed quadrant := isClosed_Ici.prod isClosed_Ici
    have havg := (quadrantBulk_convexOn t).map_set_average_le
      (quadrantBulk_continuousOn t) hclosed hvol0 hvoltop
      (f := fun y => (ρ.rD y, ρ.rU y))
      (Eventually.of_forall fun y => ⟨ρ.nonnegD y, ρ.nonnegU y⟩)
      (ρ.intD.prodMk ρ.intU).integrableOn
      (profile_bulk_integrable ρ t).integrableOn
    have hvol_real : (volume.real (cell j))⁻¹ = h⁻¹ := by
      rw [Measure.real, hcell_vol j, ENNReal.toReal_ofReal hh.le]
    have hpair_avg : (⨍ y in cell j, (ρ.rD y, ρ.rU y) ∂volume) = (d j, u j) := by
      rw [setAverage_eq, hvol_real]
      have hpair_int : IntegrableOn (fun y => (ρ.rD y, ρ.rU y)) (cell j) volume :=
        (ρ.intD.prodMk ρ.intU).integrableOn
      have hpi : (∫ y in cell j, (ρ.rD y, ρ.rU y)) =
          (∫ y in cell j, ρ.rD y, ∫ y in cell j, ρ.rU y) := by
        apply Prod.ext
        · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hpair_int).symm
        · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hpair_int).symm
      rw [hpi]
      ext <;> simp [d, u, smul_eq_mul]
    rw [hpair_avg, setAverage_eq, hvol_real, smul_eq_mul] at havg
    have := mul_le_mul_of_nonneg_left havg hh.le
    rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
  -- Trap error on each cell
  have htrap_cell : ∀ j : Fin K,
      (1 / 2 : ℝ) * max ((a0 + (j : ℝ) * h) ^ 2) ((a0 + ((j : ℝ) + 1) * h) ^ 2) *
          (h * (d j + u j)) ≤
        (∫ y in cell j, (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) +
          R * h * (h * (d j + u j)) := by
    intro j
    let aj := a0 + (j : ℝ) * h
    let bj := a0 + ((j : ℝ) + 1) * h
    let Bj := max (aj ^ 2) (bj ^ 2)
    have hKh : (K : ℝ) * h = 2 * R := by dsimp [h]; field_simp [hKR.ne']
    have haj_ge : -R ≤ aj := by
      dsimp [aj, a0]; have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _; nlinarith
    have hbj_le : bj ≤ R := by
      dsimp [bj, a0]
      have hj1 : ((j : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      nlinarith
    have hB_diff : ∀ y ∈ cell j, Bj / 2 ≤ y ^ 2 / 2 + R * h := by
      intro y hy
      have hy1 : aj ≤ y := hy.1
      have hy2 : y ≤ bj := hy.2.le
      have h1 : aj ^ 2 - y ^ 2 ≤ 2 * R * h := by
        have hfac : aj ^ 2 - y ^ 2 = (y - aj) * (-(aj + y)) := by ring
        rw [hfac]
        have hya : 0 ≤ y - aj := by linarith
        have hbj_eq : bj = aj + h := by dsimp [aj, bj]; ring
        have hyb : y - aj ≤ h := by linarith
        have hsum : -(aj + y) ≤ 2 * R := by linarith
        have h2R : 0 ≤ 2 * R := by linarith
        exact (mul_le_mul_of_nonneg_left hsum hya).trans
          (mul_le_mul_of_nonneg_right hyb h2R) |>.trans (by rw [mul_comm])
      have h2 : bj ^ 2 - y ^ 2 ≤ 2 * R * h := by
        have hfac : bj ^ 2 - y ^ 2 = (bj - y) * (bj + y) := by ring
        rw [hfac]
        have hya : 0 ≤ bj - y := by linarith
        have hbj_eq : bj = aj + h := by dsimp [aj, bj]; ring
        have hyb : bj - y ≤ h := by linarith
        have hsum : bj + y ≤ 2 * R := by linarith
        have h2R : 0 ≤ 2 * R := by linarith
        exact (mul_le_mul_of_nonneg_left hsum hya).trans
          (mul_le_mul_of_nonneg_right hyb h2R) |>.trans (by rw [mul_comm])
      have hmax : Bj ≤ y ^ 2 + 2 * R * h := by
        dsimp [Bj]; exact max_le (by linarith) (by linarith)
      linarith
    have hmass_cell : h * (d j + u j) = ∫ y in cell j, (ρ.rD y + ρ.rU y) := by
      rw [integral_add ρ.intD.integrableOn ρ.intU.integrableOn]
      dsimp [d, u]; field_simp [hh.ne']
    rw [hmass_cell]
    have htrap_int : IntegrableOn (fun y => (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) (cell j) volume := by
      have heq : (fun y => (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) =
          fun y => y ^ 2 / 2 * ρ.rD y + y ^ 2 / 2 * ρ.rU y := by funext y; ring
      rw [heq]
      exact (ρ.momD.add ρ.momU).integrableOn
    have hsum_int : IntegrableOn (fun y => ρ.rD y + ρ.rU y) (cell j) volume :=
      (ρ.intD.add ρ.intU).integrableOn
    calc
      (1 / 2 : ℝ) * Bj * ∫ y in cell j, (ρ.rD y + ρ.rU y)
          = ∫ y in cell j, (Bj / 2) * (ρ.rD y + ρ.rU y) := by
        rw [integral_const_mul]; ring
      _ ≤ ∫ y in cell j, ((y ^ 2 / 2) * (ρ.rD y + ρ.rU y) + (R * h) * (ρ.rD y + ρ.rU y)) := by
        refine setIntegral_mono_on (hsum_int.const_mul _)
          (htrap_int.add (hsum_int.const_mul _)) (hcell_meas j) fun y hy => ?_
        have hnn : 0 ≤ ρ.rD y + ρ.rU y := add_nonneg (ρ.nonnegD y) (ρ.nonnegU y)
        have hd := hB_diff y hy
        nlinarith
      _ = (∫ y in cell j, (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) +
            R * h * ∫ y in cell j, (ρ.rD y + ρ.rU y) := by
        rw [integral_add htrap_int (hsum_int.const_mul _), integral_const_mul]
  -- Sum over j and compare to profileEnergy t ρ
  refine ⟨K, hKpos, a0, h, hh, d, u, hd_nn, hu_nn, hmassD, hmassU, ?_⟩
  have hbulk_sum : (∑ j : Fin K, h * quadrantBulk t (d j) (u j)) ≤
      ∫ y, quadrantBulk t (ρ.rD y) (ρ.rU y) := by
    calc
      (∑ j : Fin K, h * quadrantBulk t (d j) (u j))
          ≤ ∑ j : Fin K, ∫ y in cell j, quadrantBulk t (ρ.rD y) (ρ.rU y) :=
        Finset.sum_le_sum fun j _ => hjensen j
      _ = ∫ y, quadrantBulk t (ρ.rD y) (ρ.rU y) :=
        hint_sum_eq (profile_bulk_integrable ρ t) fun y hy => by
          rw [(hsupp y hy).1, (hsupp y hy).2]; simp [quadrantBulk]
  have htrap_int_all : Integrable (fun y => (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) volume := by
    have heq : (fun y => (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) =
        fun y => y ^ 2 / 2 * ρ.rD y + y ^ 2 / 2 * ρ.rU y := by funext y; ring
    rw [heq]
    exact ρ.momD.add ρ.momU
  have htrap_sum :
      (∑ j : Fin K, (1 / 2 : ℝ) * max ((a0 + (j : ℝ) * h) ^ 2) ((a0 + ((j : ℝ) + 1) * h) ^ 2) *
          (h * (d j + u j))) ≤
        (∫ y, (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) + R * h * (pD + pU) := by
    calc
      _ ≤ ∑ j : Fin K, ((∫ y in cell j, (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) +
            R * h * (h * (d j + u j))) :=
        Finset.sum_le_sum fun j _ => htrap_cell j
      _ = (∑ j : Fin K, ∫ y in cell j, (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) +
            R * h * (h * (∑ j : Fin K, d j) + h * (∑ j : Fin K, u j)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ = (∫ y, (y ^ 2 / 2) * (ρ.rD y + ρ.rU y)) + R * h * (pD + pU) := by
        rw [hmassD, hmassU, hint_sum_eq htrap_int_all fun y hy => by
          rw [(hsupp y hy).1, (hsupp y hy).2]; ring]
  have herr : R * h * (pD + pU) < ε / 2 := by
    have hK_ge : (K0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left K0 1
    have hgt : 4 * R ^ 2 * (pD + pU) / ε < (K : ℝ) := lt_of_lt_of_le hK0 hK_ge
    have hmul : 4 * R ^ 2 * (pD + pU) < (K : ℝ) * ε := (div_lt_iff₀ hε).1 hgt
    have heq : R * h * (pD + pU) = (2 * R ^ 2 * (pD + pU)) / (K : ℝ) := by
      dsimp [h]; ring
    rw [heq, div_lt_iff₀ hKR]
    linarith
  have hprof_eq : profileEnergy t ρ =
      (∫ y, quadrantBulk t (ρ.rD y) (ρ.rU y)) + ∫ y, (y ^ 2 / 2) * (ρ.rD y + ρ.rU y) :=
    integral_add (profile_bulk_integrable ρ t) htrap_int_all
  rw [Finset.sum_add_distrib]
  linarith

/-! ### Part 2: Singleton cell upper bound and multibox `DirichletCells` assembly -/

set_option maxHeartbeats 1200000 in
/-- Uniform one-particle Dirichlet upper bound on any interval `(a, a + L)`. -/
theorem exists_singleton_upper_const :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (a L B : ℝ), 0 < L → (∀ y ∈ Icc a (a + L), y ^ 2 ≤ B) →
      sInf (singletonValues (Ioo a (a + L))) ≤ C1 / L ^ 2 + (1 / 2 : ℝ) * B := by
  let v : Cartesian 1 → ℂ := CanonicalBoxTrial.trial
  have hv : ContDiff ℝ 1 v := CanonicalBoxTrial.trial_smooth
  have hcv : HasCompactSupport v := CanonicalBoxTrial.trial_compact
  have hiv : tsupport v ⊆ intervalBox (fun _ => Ioo (0 : ℝ) 1) := CanonicalBoxTrial.trial_interior
  have hmv : 0 < ‖stateLinear 1 (fromSmooth hv hcv)‖ ^ 2 := by
    obtain ⟨x, _, hx⟩ := CanonicalBoxTrial.trial_nonzero_in_unit (d := 1)
    have hne : v ≠ 0 := fun h => hx (congrFun h x)
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fromSmooth_state_ne_zero hv hcv hne))
  let C1 : ℝ := (1 / 2 : ℝ) * ‖derivativeLinear 0 (fromSmooth hv hcv)‖ ^ 2 /
    ‖stateLinear 1 (fromSmooth hv hcv)‖ ^ 2
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  refine ⟨C1, hC1_nn, fun a L B hL hB => ?_⟩
  let u : Cartesian 1 → ℂ := push a L v
  have hu : ContDiff ℝ 1 u := smooth_push a L hv
  have hcu : HasCompactSupport u := compact_push a L hL hcv
  have hiu : tsupport u ⊆ intervalBox (fun _ => Ioo a (a + L)) :=
    interior_push a L hL hcv hiv
  have hiu_cc : tsupport u ⊆ intervalBox (fun _ => Icc a (a + L)) :=
    fun _ hx i hi => Ioo_subset_Icc_self (hiu hx i hi)
  have hiv_cc : tsupport v ⊆ intervalBox (fun _ => Icc (0 : ℝ) (0 + 1)) := by
    simpa only [zero_add] using
      (fun _ hx i hi => Ioo_subset_Icc_self (hiv hx i hi) :
        tsupport v ⊆ intervalBox (fun _ => Icc (0 : ℝ) 1))
  have hmass_eq : ‖stateLinear 1 (fromSmooth hu hcu)‖ ^ 2 =
      L * ‖stateLinear 1 (fromSmooth hv hcv)‖ ^ 2 := by
    rw [← boxMass_eq_graph hu hcu a L hiu_cc, ← boxMass_eq_graph hv hcv 0 1 hiv_cc,
      mass_push a L hL v, pow_one]
  have hmu : 0 < ‖stateLinear 1 (fromSmooth hu hcu)‖ ^ 2 := by
    rw [hmass_eq]; exact mul_pos hL hmv
  -- Kinetic scaling for 1D push: ‖∂_0 u‖^2 = L⁻¹ * ‖∂_0 v‖^2
  have hkin_eq : ‖derivativeLinear 0 (fromSmooth hu hcu)‖ ^ 2 =
      L⁻¹ * ‖derivativeLinear 0 (fromSmooth hv hcv)‖ ^ 2 := by
    have hdu_ae : (⇑(derivativeLinear 0 (fromSmooth hu hcu)) : Cartesian 1 → ℂ) =ᵐ[volume]
        partialAt u 0 := fromSmooth_derivative_ae hu hcu 0
    have hdv_ae : (⇑(derivativeLinear 0 (fromSmooth hv hcv)) : Cartesian 1 → ℂ) =ᵐ[volume]
        partialAt v 0 := fromSmooth_derivative_ae hv hcv 0
    have hdu_norm : ‖derivativeLinear 0 (fromSmooth hu hcu)‖ ^ 2 =
        ∫ x : Cartesian 1, ‖partialAt u 0 x‖ ^ 2 := by
      rw [norm_sq_integral]
      exact integral_congr_ae (hdu_ae.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
    have hdv_norm : ‖derivativeLinear 0 (fromSmooth hv hcv)‖ ^ 2 =
        ∫ x : Cartesian 1, ‖partialAt v 0 x‖ ^ 2 := by
      rw [norm_sq_integral]
      exact integral_congr_ae (hdv_ae.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
    rw [hdu_norm, hdv_norm]
    have hpart : ∀ x : Cartesian 1,
        partialAt u 0 x = (L⁻¹ : ℝ) • partialAt v 0 ((affBox a L hL 1).symm x) := by
      intro x
      have hpu : u ∘ affBox a L hL 1 = v := push_pull a L hL v
      have hderiv := CanonicalBoxScaling.partial_pull a L hL (hu.differentiable le_rfl)
        0 ((affBox a L hL 1).symm x)
      rw [hpu, MeasurableEquiv.apply_symm_apply] at hderiv
      rw [hderiv, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    simp_rw [hpart, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), mul_pow,
      integral_const_mul]
    have hcov : (∫ x : Cartesian 1, ‖partialAt v 0 ((affBox a L hL 1).symm x)‖ ^ 2) =
        L * ∫ y : Cartesian 1, ‖partialAt v 0 y‖ ^ 2 := by
      have hmap := CanonicalBoxAffine.map_volume_affBox a L hL 1
      have hmeas : AEStronglyMeasurable
          (fun x : Cartesian 1 => ‖partialAt v 0 ((affBox a L hL 1).symm x)‖ ^ 2)
          (Measure.map (affBox a L hL 1) volume) := by
        rw [hmap]
        have hcont : Continuous (fun y : Cartesian 1 => ‖partialAt v 0 y‖ ^ 2) :=
          (((hv.continuous_fderiv le_rfl).clm_apply continuous_const).norm).pow 2
        have haff : Continuous (affBox a L hL 1).symm := by
          refine continuous_pi fun i => ?_
          have h1 : (fun x : Cartesian 1 => (affBox a L hL 1).symm x i) =
              fun x : Cartesian 1 => (x i - a) / L := by
            funext x
            have h := congrFun (push_pull a L hL (fun y : Cartesian 1 => (y i : ℂ)))
              ((affBox a L hL 1).symm x)
            have h2 := congrArg Complex.re h
            simpa [push] using h2.symm
          rw [h1]
          exact (((continuous_apply (π := fun _ : Fin 1 => ℝ) i).sub continuous_const).div_const L)
        exact (hcont.comp haff).aestronglyMeasurable
      have hint := integral_map (affBox a L hL 1).measurable.aemeasurable hmeas
      simp only [MeasurableEquiv.symm_apply_apply] at hint
      rw [hmap, pow_one, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hL.le),
        smul_eq_mul] at hint
      -- hint : L⁻¹ * ∫ x, ‖∂v (aff⁻¹ x)‖^2 = ∫ y, ‖∂v y‖^2
      rw [← hint, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    rw [hcov]
    field_simp [hL.ne']
    ring
  -- Trap bound: ‖x_0 u‖^2 ≤ B * ‖u‖^2
  have htrap_le : ‖multiplierLinear 0 (fromSmooth hu hcu)‖ ^ 2 ≤
      B * ‖stateLinear 1 (fromSmooth hu hcu)‖ ^ 2 := by
    have hmul_ae := (fromSmooth hu hcu).property.2 0
    have hst_ae := fromSmooth_state_ae hu hcu
    rw [norm_sq_integral, norm_sq_integral, ← integral_const_mul]
    have hint1 : Integrable (fun x : Cartesian 1 => ‖multiplierLinear 0 (fromSmooth hu hcu) x‖ ^ 2) volume :=
      (Lp.memLp _).integrable_norm_pow (by norm_num)
    have hint2 : Integrable (fun x : Cartesian 1 => B * ‖stateLinear 1 (fromSmooth hu hcu) x‖ ^ 2) volume :=
      ((Lp.memLp _).integrable_norm_pow (by norm_num)).const_mul B
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [hmul_ae, hst_ae] with x hmx hsx
    change multiplierLinear 0 (fromSmooth hu hcu) x = x 0 • stateLinear 1 (fromSmooth hu hcu) x at hmx
    change stateLinear 1 (fromSmooth hu hcu) x = u x at hsx
    rw [hmx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hux : u x = 0
    · rw [hsx, hux, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
    · have hmem : x ∈ tsupport u := subset_closure hux
      have hx0 : x 0 ∈ Icc a (a + L) := hiu_cc hmem 0 (mem_univ _)
      exact mul_le_mul_of_nonneg_right (hB (x 0) hx0) (sq_nonneg _)
  -- Put together
  have hmem : CanonicalTensorTrial.oneBody (fromSmooth hu hcu) /
      ‖stateLinear 1 (fromSmooth hu hcu)‖ ^ 2 ∈ singletonValues (Ioo a (a + L)) :=
    ⟨u, hu, hcu, hiu, hmu, rfl⟩
  refine (csInf_le (singletonValues_bddBelow _) hmem).trans ?_
  unfold CanonicalTensorTrial.oneBody
  rw [Fin.sum_univ_one]
  rw [div_le_iff₀ hmu]
  have hkin_calc : (1 / 2 : ℝ) * ‖derivativeLinear 0 (fromSmooth hu hcu)‖ ^ 2 =
      (C1 / L ^ 2) * ‖stateLinear 1 (fromSmooth hu hcu)‖ ^ 2 := by
    rw [hkin_eq, hmass_eq]
    dsimp [C1]
    field_simp [hL.ne', hmv.ne']
    ring
  linarith

/-- Build a `Configuration (D + U)` with exactly `D` spin-down and `U` spin-up particles. -/
def mkConfig (D U : ℕ) : Configuration (D + U) :=
  fun i => if (i : ℕ) < D then false else true

theorem mkConfig_downCount (D U : ℕ) : downCount (mkConfig D U) = D := by
  unfold downCount mkConfig
  have h : (Finset.univ.filter fun i : Fin (D + U) =>
      (if (i : ℕ) < D then false else true) = false) =
      Finset.univ.filter fun i : Fin (D + U) => (i : ℕ) < D := by
    ext i; simp
  rw [h]
  let f : Fin D ↪ Fin (D + U) := ⟨Fin.castAdd U, Fin.castAdd_injective D U⟩
  have hmap : (Finset.univ.filter fun i : Fin (D + U) => (i : ℕ) < D) =
      Finset.univ.map f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem downCount_appendConfiguration {m k : ℕ} (σ : Configuration m) (τ : Configuration k) :
    downCount (appendConfiguration σ τ) = downCount σ + downCount τ := by
  unfold downCount appendConfiguration
  have hcard : ∀ {d : ℕ} (s : Configuration d),
      (Finset.univ.filter fun i : Fin d => s i = false).card =
        ∑ i : Fin d, if s i = false then 1 else 0 := fun s => by
    rw [Finset.sum_boole]; simp
  rw [hcard, hcard, hcard, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [finSumFinEquiv_symm_apply_castAdd]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [finSumFinEquiv_symm_apply_natAdd]

/-- Cell upper-bound energy for a single interval `(a, a + L)` with configuration `σ`. -/
noncomputable def singleCellBound (c a L B : ℝ) : {d : ℕ} → Configuration d → ℝ
  | 0, _ => 0
  | 1, _ => sInf (singletonValues (Ioo a (a + L)))
  | m + 2, σ => cellBound (d := m + 2) L B (dirichletUnit (L * c) σ)

theorem singleCell_dirichletCells (c a L B : ℝ) (hL : 0 < L)
    (hB : ∀ y ∈ Icc a (a + L), y ^ 2 ≤ B) :
    ∀ {d : ℕ} (σ : Configuration d),
      DirichletCells c σ (Ioo a (a + L)) (singleCellBound c a L B σ)
  | 0, σ => DirichletCells.vacant σ (Ioo a (a + L))
  | 1, σ => DirichletCells.singleton a L σ hL
  | _ + 2, σ => DirichletCells.cell a L B σ hL hB

/-- Fold `K` adjacent disjoint intervals `(a0 + j*L, a0 + (j+1)*L)` into a single
`DirichletCells` tree with total count `∑ j, (D j + U j)` and total spin-down count `∑ j, D j`. -/
theorem multibox_dirichletCells (c a0 L : ℝ) (hL : 0 < L) :
    ∀ (k : ℕ) (D U : Fin k → ℕ) (B : Fin k → ℝ),
      (∀ j : Fin k, ∀ y ∈ Icc (a0 + (j : ℝ) * L) (a0 + ((j : ℝ) + 1) * L), y ^ 2 ≤ B j) →
      ∃ (S : Set ℝ) (σ : Configuration (∑ j : Fin k, (D j + U j))),
        S ⊆ Ioo a0 (a0 + (k : ℝ) * L) ∧
        downCount σ = ∑ j : Fin k, D j ∧
        DirichletCells c σ S
          (∑ j : Fin k, singleCellBound c (a0 + (j : ℝ) * L) L (B j) (mkConfig (D j) (U j))) := by
  intro k
  induction k with
  | zero =>
    intro D U B _
    refine ⟨∅, Fin.elim0, empty_subset _, ?_, ?_⟩
    · simp only [downCount, Finset.univ_eq_empty, Finset.sum_empty]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_not_mem fun i _ => Fin.elim0 i)
    · simpa using DirichletCells.vacant Fin.elim0 ∅
  | succ k ih =>
    intro D U B hB
    let D' : Fin k → ℕ := fun j => D j.castSucc
    let U' : Fin k → ℕ := fun j => U j.castSucc
    let B' : Fin k → ℝ := fun j => B j.castSucc
    obtain ⟨S', σ', hS', hdown', hcells'⟩ := ih D' U' B' fun j => hB j.castSucc
    let a_last : ℝ := a0 + (k : ℝ) * L
    let I_last : Set ℝ := Ioo a_last (a_last + L)
    have hB_last : ∀ y ∈ Icc a_last (a_last + L), y ^ 2 ≤ B (Fin.last k) := by
      intro y hy
      have h := hB (Fin.last k) y
      have heq : a0 + ((Fin.last k : ℕ) : ℝ) * L = a_last := rfl
      have heq2 : a0 + (((Fin.last k : ℕ) : ℝ) + 1) * L = a_last + L := by dsimp [a_last]; ring
      rw [heq, heq2] at h
      exact h hy
    have hcell_last : DirichletCells c (mkConfig (D (Fin.last k)) (U (Fin.last k)))
        I_last (singleCellBound c a_last L (B (Fin.last k)) (mkConfig (D (Fin.last k)) (U (Fin.last k)))) :=
      singleCell_dirichletCells c a_last L (B (Fin.last k)) hL hB_last _
    have hdisj : Disjoint S' I_last := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      have h1 := (hS' hy1).2
      have h2 := hy2.1
      dsimp [a_last] at h2
      linarith
    have hsum_eq : (∑ j : Fin (k + 1), (D j + U j)) =
        (∑ j : Fin k, (D' j + U' j)) + (D (Fin.last k) + U (Fin.last k)) :=
      Fin.sum_univ_castSucc _
    have hdown_eq : (∑ j : Fin (k + 1), D j) = (∑ j : Fin k, D' j) + D (Fin.last k) :=
      Fin.sum_univ_castSucc _
    have henergy_eq :
        (∑ j : Fin (k + 1), singleCellBound c (a0 + (j : ℝ) * L) L (B j) (mkConfig (D j) (U j))) =
          (∑ j : Fin k, singleCellBound c (a0 + (j : ℝ) * L) L (B' j) (mkConfig (D' j) (U' j))) +
            singleCellBound c a_last L (B (Fin.last k)) (mkConfig (D (Fin.last k)) (U (Fin.last k))) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    let σ_app := appendConfiguration σ' (mkConfig (D (Fin.last k)) (U (Fin.last k)))
    have hcells_app : DirichletCells c σ_app (S' ∪ I_last)
        ((∑ j : Fin k, singleCellBound c (a0 + (j : ℝ) * L) L (B' j) (mkConfig (D' j) (U' j))) +
          singleCellBound c a_last L (B (Fin.last k)) (mkConfig (D (Fin.last k)) (U (Fin.last k)))) :=
      DirichletCells.append hdisj hcells' hcell_last
    have hsub : S' ∪ I_last ⊆ Ioo a0 (a0 + ((k + 1 : ℕ) : ℝ) * L) := by
      refine union_subset ?_ ?_
      · intro y hy
        have h1 := hS' hy
        refine ⟨h1.1, ?_⟩
        push_cast; linarith [h1.2]
      · intro y hy
        have hy1 : a0 + (k : ℝ) * L < y := hy.1
        have hy2 : y < a0 + (k : ℝ) * L + L := hy.2
        refine ⟨?_, ?_⟩
        · have : 0 ≤ (k : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
          linarith
        · push_cast; linarith
    refine ⟨S' ∪ I_last, σ_app ∘ finCongr hsum_eq, hsub, ?_, ?_⟩
    · have hd : downCount (σ_app ∘ finCongr hsum_eq) = downCount σ_app := by
        have hcard : ∀ {d : ℕ} (s : Configuration d),
            downCount s = ∑ i : Fin d, if s i = false then 1 else 0 := fun s => by
          unfold downCount; rw [Finset.sum_boole]; simp
        rw [hcard, hcard]
        exact Equiv.sum_comp (finCongr hsum_eq) fun i => if σ_app i = false then 1 else 0
      rw [hd, downCount_appendConfiguration, hdown', mkConfig_downCount, hdown_eq]
    · rw [henergy_eq]
      generalize hEq : (∑ j : Fin (k + 1), (D j + U j)) = Ntot at hsum_eq ⊢
      cases hsum_eq
      exact hcells_app

/-- Unified upper bound for `singleCellBound / N^2` in terms of `energy 0 (h * N) t`
that works simultaneously for `d = 0`, `d = 1`, and `d ≥ 2`. -/
theorem singleCellBound_div_le {C1 : ℝ}
    (hC1 : ∀ (a L B : ℝ), 0 < L → (∀ y ∈ Icc a (a + L), y ^ 2 ≤ B) →
      sInf (singletonValues (Ioo a (a + L))) ≤ C1 / L ^ 2 + (1 / 2 : ℝ) * B)
    (hC1_nn : 0 ≤ C1)
    {N : ℕ} (hN : 0 < N) {a h B t : ℝ} (hh : 0 < h)
    (hB : ∀ y ∈ Icc (Real.sqrt N * a) (Real.sqrt N * a + Real.sqrt N * h), y ^ 2 ≤ (N : ℝ) * B) :
    ∀ {d : ℕ} (σ : Configuration d),
      singleCellBound (t * Real.sqrt N) (Real.sqrt N * a) (Real.sqrt N * h) ((N : ℝ) * B) σ /
          (N : ℝ) ^ 2 ≤
        h * (energy 0 (h * (N : ℝ)) t σ / (h * (N : ℝ))) +
          (1 / 2 : ℝ) * B * ((d : ℝ) / (N : ℝ)) +
          C1 / (h ^ 2 * (N : ℝ) ^ 3)
  | 0, σ => by
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hhN : 0 < h * (N : ℝ) := mul_pos hh hNr
    have hC1_term_nn : 0 ≤ C1 / (h ^ 2 * (N : ℝ) ^ 3) := by positivity
    have he0 : energy 0 (h * (N : ℝ)) t σ = 0 := by
      have hne := values_nonempty 0 (h * (N : ℝ)) t hhN σ
      have hval : ∀ E ∈ values 0 (h * (N : ℝ)) t σ, E = 0 := by
        rintro E ⟨u, hd, hc, _, _, hm, rfl⟩
        rw [CanonicalHomogeneousGraph.homogeneous_small t (by omega)]
        unfold CanonicalHomogeneousGraph.kinetic
        simp
      apply le_antisymm
      · obtain ⟨E, hE⟩ := hne
        exact (csInf_le (values_bddBelow 0 (h * (N : ℝ)) t hhN _) hE).trans (hval E hE).le
      · exact le_csInf hne fun E hE => (hval E hE).ge
    simp only [singleCellBound, he0, zero_div, Nat.cast_zero, mul_zero, add_zero, zero_add]
    exact hC1_term_nn
  | 1, σ => by
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
    have hsqN_sq : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
    have hL : 0 < Real.sqrt N * h := mul_pos hsqN hh
    have hhN : 0 < h * (N : ℝ) := mul_pos hh hNr
    have he_nn : 0 ≤ energy 0 (h * (N : ℝ)) t σ := by
      apply le_csInf (values_nonempty 0 (h * (N : ℝ)) t hhN _)
      rintro E ⟨u, hd, hc, _, _, hm, rfl⟩
      rw [CanonicalHomogeneousGraph.homogeneous_small t (by omega)]
      unfold CanonicalHomogeneousGraph.kinetic
      exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hm.le
    have hsing := hC1 _ _ _ hL hB
    have hdiv := div_le_div_of_nonneg_right hsing (sq_nonneg (N : ℝ))
    have hsimp : (C1 / (Real.sqrt N * h) ^ 2 + 1 / 2 * ((N : ℝ) * B)) / (N : ℝ) ^ 2 =
        1 / 2 * B * ((1 : ℝ) / (N : ℝ)) + C1 / (h ^ 2 * (N : ℝ) ^ 3) := by
      rw [mul_pow, hsqN_sq]
      field_simp [hh.ne', hNr.ne']
      ring
    rw [hsimp] at hdiv
    have he_term_nn : 0 ≤ h * (energy 0 (h * (N : ℝ)) t σ / (h * (N : ℝ))) :=
      mul_nonneg hh.le (div_nonneg he_nn hhN.le)
    simp only [singleCellBound, Nat.cast_one]
    linarith
  | m + 2, σ => by
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqN_sq : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
    have hhN : 0 < h * (N : ℝ) := mul_pos hh hNr
    have hC1_term_nn : 0 ≤ C1 / (h ^ 2 * (N : ℝ) ^ 3) := by positivity
    have hLsq : (Real.sqrt N * h) ^ 2 = (N : ℝ) * h ^ 2 := by rw [mul_pow, hsqN_sq]
    have hcoupl : (Real.sqrt N * h) * (t * Real.sqrt N) = (h * (N : ℝ)) * t := by
      calc
        Real.sqrt N * h * (t * Real.sqrt N) = h * (Real.sqrt N) ^ 2 * t := by ring
        _ = h * (N : ℝ) * t := by rw [hsqN_sq]
    have he_eq : energy 0 (h * (N : ℝ)) t σ =
        dirichletUnit ((h * (N : ℝ)) * t) σ / (h * (N : ℝ)) ^ 2 :=
      energy_eq_unit 0 (h * (N : ℝ)) t hhN σ
    simp only [singleCellBound, cellBound]
    rw [hcoupl, hLsq, he_eq]
    have halg :
        (dirichletUnit (h * (N : ℝ) * t) σ / ((N : ℝ) * h ^ 2) +
          1 / 2 * ((m + 2 : ℕ) : ℝ) * ((N : ℝ) * B)) / (N : ℝ) ^ 2 =
        h * (dirichletUnit (h * (N : ℝ) * t) σ / (h * (N : ℝ)) ^ 2 / (h * (N : ℝ))) +
          1 / 2 * B * (((m + 2 : ℕ) : ℝ) / (N : ℝ)) := by
      field_simp [hh.ne', hNr.ne']
      ring
    rw [halg]
    linarith

/-! ### Part 3: Main General Trapped Scaling Upper Bound -/

/-- Integer allocation of `M` particles across `K` cells matching target fractions
`h * d j` summing to `p`. -/
private theorem exists_count_allocation {K : ℕ} (hK : 0 < K) {h p : ℝ} (hh : 0 < h) (hp : 0 ≤ p)
    {d : Fin K → ℝ} (hd_nn : ∀ j, 0 ≤ d j) (hsum : h * (∑ j : Fin K, d j) = p)
    {N M : ℕ → ℕ} (hN : Tendsto (fun k => (N k : ℝ)) atTop atTop)
    (hMN : Tendsto (fun k => (M k : ℝ) / (N k : ℝ)) atTop (𝓝 p)) :
    ∃ D : ℕ → Fin K → ℕ,
      (∀ k, (∑ j : Fin K, D k j) = M k) ∧
      (∀ j : Fin K, Tendsto (fun k => (D k j : ℝ) / (h * (N k : ℝ))) atTop (𝓝 (d j))) := by
  let j0 : Fin K := ⟨0, hK⟩
  by_cases hp0 : p = 0
  · subst hp0
    have hd0 : ∀ j : Fin K, d j = 0 := by
      have hs0 : (∑ j : Fin K, d j) = 0 := by nlinarith
      exact fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd_nn i)).1 hs0 j (Finset.mem_univ j)
    refine ⟨fun k j => if j = j0 then M k else 0, ?_, ?_⟩
    · intro k; simp
    · intro j
      rw [hd0 j]
      by_cases hj : j = j0
      · subst hj
        have : (fun k => ((if j0 = j0 then M k else 0 : ℕ) : ℝ) / (h * (N k : ℝ))) =
            fun k => h⁻¹ * ((M k : ℝ) / (N k : ℝ)) := by
          funext k; simp [div_eq_mul_inv]; ring
        rw [this]
        simpa using hMN.const_mul h⁻¹
      · simp [hj]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    let α : Fin K → ℝ := fun j => h * d j / p
    have hα_nn : ∀ j, 0 ≤ α j := fun j => div_nonneg (mul_nonneg hh.le (hd_nn j)) hp_pos.le
    have hα_sum : (∑ j : Fin K, α j) = 1 := by
      dsimp only [α]
      rw [← Finset.sum_div, ← Finset.mul_sum, hsum, div_self hp_pos.ne']
    let D : ℕ → Fin K → ℕ := fun k j =>
      if j = j0 then M k - ∑ i ∈ Finset.univ.erase j0, Nat.floor (α i * (M k : ℝ))
      else Nat.floor (α j * (M k : ℝ))
    have hle_M : ∀ k, (∑ i ∈ Finset.univ.erase j0, Nat.floor (α i * (M k : ℝ))) ≤ M k := by
      intro k
      have hcast : ((∑ i ∈ Finset.univ.erase j0, Nat.floor (α i * (M k : ℝ)) : ℕ) : ℝ) ≤ (M k : ℝ) := by
        rw [Nat.cast_sum]
        calc
          (∑ i ∈ Finset.univ.erase j0, (Nat.floor (α i * (M k : ℝ)) : ℝ))
              ≤ ∑ i ∈ Finset.univ.erase j0, α i * (M k : ℝ) :=
            Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (hα_nn i) (Nat.cast_nonneg _))
          _ ≤ ∑ i : Fin K, α i * (M k : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hα_nn i) (Nat.cast_nonneg _)
          _ = (∑ i : Fin K, α i) * (M k : ℝ) := (Finset.sum_mul _ _ _).symm
          _ = (M k : ℝ) := by rw [hα_sum, one_mul]
      exact_mod_cast hcast
    have hsum_D : ∀ k, (∑ j : Fin K, D k j) = M k := by
      intro k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have heq : (∑ i ∈ Finset.univ.erase j0, D k i) =
          ∑ i ∈ Finset.univ.erase j0, Nat.floor (α i * (M k : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [D, Finset.ne_of_mem_erase hi]
      rw [heq]
      dsimp only [D]
      simp only [ite_true]
      exact Nat.sub_add_cancel (hle_M k)
    have hlim_ne : ∀ j : Fin K, j ≠ j0 →
        Tendsto (fun k => (D k j : ℝ) / (h * (N k : ℝ))) atTop (𝓝 (d j)) := by
      intro j hj
      have hlim_exact : Tendsto (fun k => α j * (M k : ℝ) / (h * (N k : ℝ))) atTop (𝓝 (d j)) := by
        have heq : (fun k => α j * (M k : ℝ) / (h * (N k : ℝ))) =
            fun k => (α j / h) * ((M k : ℝ) / (N k : ℝ)) := by funext k; ring
        rw [heq]
        have hval : (α j / h) * p = d j := by dsimp [α]; field_simp [hh.ne', hp_pos.ne']; ring
        simpa [hval] using hMN.const_mul (α j / h)
      have hinvN : Tendsto (fun k => (1 : ℝ) / (h * (N k : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hN.const_mul_atTop hh)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using hlim_exact.sub hinvN) hlim_exact ?_ ?_
      · filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
        have hpos : 0 < h * (N k : ℝ) := mul_pos hh hk
        have hfl : α j * (M k : ℝ) - 1 ≤ (Nat.floor (α j * (M k : ℝ)) : ℝ) :=
          (Nat.sub_one_lt_floor _).le
        simp only [D, if_neg hj]
        have hlhs : α j * (M k : ℝ) / (h * (N k : ℝ)) - (N k : ℝ)⁻¹ * h⁻¹ =
            (α j * (M k : ℝ) - 1) / (h * (N k : ℝ)) := by
          field_simp [hh.ne', hk.ne']; ring
        rw [hlhs]
        exact div_le_div_of_nonneg_right hfl hpos.le
      · filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
        have hpos : 0 < h * (N k : ℝ) := mul_pos hh hk
        have hfl : (Nat.floor (α j * (M k : ℝ)) : ℝ) ≤ α j * (M k : ℝ) :=
          Nat.floor_le (mul_nonneg (hα_nn j) (Nat.cast_nonneg _))
        simp only [D, if_neg hj]
        exact div_le_div_of_nonneg_right hfl hpos.le
    refine ⟨D, hsum_D, fun j => ?_⟩
    by_cases hj : j = j0
    · subst hj
      have hsum_all : Tendsto (fun k => (M k : ℝ) / (h * (N k : ℝ))) atTop (𝓝 (p / h)) := by
        have heq : (fun k => (M k : ℝ) / (h * (N k : ℝ))) =
            fun k => h⁻¹ * ((M k : ℝ) / (N k : ℝ)) := by funext k; ring
        rw [heq, div_eq_inv_mul]
        exact hMN.const_mul h⁻¹
      have hrest : Tendsto (fun k => ∑ i ∈ Finset.univ.erase j0, (D k i : ℝ) / (h * (N k : ℝ)))
          atTop (𝓝 (∑ i ∈ Finset.univ.erase j0, d i)) :=
        tendsto_finset_sum _ fun i hi => hlim_ne i (Finset.ne_of_mem_erase hi)
      have htarget : p / h - ∑ i ∈ Finset.univ.erase j0, d i = d j0 := by
        have hs : (∑ j : Fin K, d j) = p / h := (eq_div_iff hh.ne').2 (by linarith)
        rw [← hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        ring
      rw [← htarget]
      refine (hsum_all.sub hrest).congr' ?_
      filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with k _
      rw [← Finset.sum_div, ← sub_div]
      congr 1
      have hs := hsum_D k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hs
      have hcast : (D k j0 : ℝ) + ∑ i ∈ Finset.univ.erase j0, (D k i : ℝ) = (M k : ℝ) := by
        exact_mod_cast hs
      linarith
    · exact hlim_ne j hj

/-- **Main General Trapped Scaling Upper Bound**:
For every coupling `t ∈ ℝ`, polarization `b ∈ [0, 1/2]`, and admissible sequence `(n k, M k)`
with `n k + 2 → ∞` and `spinFraction (n k) (M k) → b`, for every `ε > 0`, eventually
`originalEnergy (n k) (M k) (t * √(n k + 2)) / (n k + 2)^2 < F_t(1/2 - b, 1/2 + b) + ε`. -/
theorem eventually_originalEnergy_scaled_lt
    (t b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (n M : ℕ → ℕ) (hA : ∀ k, 2 * M k ≤ n k + 2)
    (hN : Tendsto (fun k => ((n k + 2 : ℕ) : ℝ)) atTop atTop)
    (hb : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      originalEnergy (n k) (M k) (t * Real.sqrt (n k + 2 : ℝ)) / ((n k + 2 : ℕ) : ℝ) ^ 2 <
        trappedFunctional t (1 / 2 - b) (1 / 2 + b) + ε := by
  let pD : ℝ := 1 / 2 - b
  let pU : ℝ := 1 / 2 + b
  have hpD : 0 ≤ pD := by dsimp [pD]; linarith
  have hpU : 0 ≤ pU := by dsimp [pU]; linarith
  let N : ℕ → ℕ := fun k => n k + 2
  have hMN : Tendsto (fun k => (M k : ℝ) / (N k : ℝ)) atTop (𝓝 pD) := by
    have heq : ∀ k, (M k : ℝ) / (N k : ℝ) = 1 / 2 - spinFraction (n k) (M k) := by
      intro k
      unfold spinFraction
      have hNp : (0 : ℝ) < (N k : ℝ) := by dsimp [N]; positivity
      have hcast : ((n k : ℝ) + 2) = (N k : ℝ) := by dsimp [N]; push_cast; ring
      rw [hcast]
      field_simp [hNp.ne']; ring
    simp_rw [heq]
    exact tendsto_const_nhds.sub hb
  have hUN : Tendsto (fun k => ((N k - M k : ℕ) : ℝ) / (N k : ℝ)) atTop (𝓝 pU) := by
    have heq : ∀ k, ((N k - M k : ℕ) : ℝ) / (N k : ℝ) = 1 - (M k : ℝ) / (N k : ℝ) := by
      intro k
      have hle : M k ≤ N k := by have := hA k; dsimp [N]; omega
      have hNp : (0 : ℝ) < (N k : ℝ) := by dsimp [N]; positivity
      rw [Nat.cast_sub hle, sub_div, div_self hNp.ne']
    simp_rw [heq]
    have : (1 : ℝ) - pD = pU := by dsimp [pD, pU]; ring
    rw [← this]
    exact tendsto_const_nhds.sub hMN
  -- Step 1: get step approximation with error ε / 2
  obtain ⟨K, hK, a0, h, hh, d, u, hd_nn, hu_nn, hsumD, hsumU, hstep_lt⟩ :=
    exists_step_approximation (t := t) hpD hpU (half_pos hε)
  -- Step 2: allocate integer particle counts D k j and U k j
  obtain ⟨D, hDsum, hDlim⟩ := exists_count_allocation hK hh hpD hd_nn hsumD hN hMN
  obtain ⟨U, hUsum, hUlim⟩ := exists_count_allocation hK hh hpU hu_nn hsumU hN hUN
  -- Step 3: get singleton upper constant
  obtain ⟨C1, hC1_nn, hC1⟩ := exists_singleton_upper_const
  let B : Fin K → ℝ := fun j =>
    max ((a0 + (j : ℝ) * h) ^ 2) ((a0 + ((j : ℝ) + 1) * h) ^ 2)
  -- Step 4: finite-N multibox upper bound for every k
  have hfinite : ∀ k,
      originalEnergy (n k) (M k) (t * Real.sqrt (n k + 2 : ℝ)) / ((N k : ℕ) : ℝ) ^ 2 ≤
        ∑ j : Fin K,
          (h * (energy 0 (h * (N k : ℝ)) t (mkConfig (D k j) (U k j)) / (h * (N k : ℝ))) +
            (1 / 2 : ℝ) * B j * (((D k j + U k j : ℕ) : ℝ) / (N k : ℝ)) +
            C1 / (h ^ 2 * (N k : ℝ) ^ 3)) := by
    intro k
    have hNk_pos : 0 < N k := by dsimp [N]; omega
    have hNr_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr hNk_pos
    have hsqN : 0 < Real.sqrt (N k) := Real.sqrt_pos.2 hNr_pos
    have hLk : 0 < Real.sqrt (N k) * h := mul_pos hsqN hh
    have hBk : ∀ j : Fin K, ∀ y ∈ Icc (Real.sqrt (N k) * a0 + (j : ℝ) * (Real.sqrt (N k) * h))
        (Real.sqrt (N k) * a0 + ((j : ℝ) + 1) * (Real.sqrt (N k) * h)),
        y ^ 2 ≤ (N k : ℝ) * B j := by
      intro j y hy
      have hsq := square_le_max_endpoints hy
      have h1 : (Real.sqrt (N k) * a0 + (j : ℝ) * (Real.sqrt (N k) * h)) ^ 2 =
          (N k : ℝ) * (a0 + (j : ℝ) * h) ^ 2 := by
        calc
          _ = (Real.sqrt (N k)) ^ 2 * (a0 + (j : ℝ) * h) ^ 2 := by ring
          _ = (N k : ℝ) * (a0 + (j : ℝ) * h) ^ 2 := by rw [Real.sq_sqrt hNr_pos.le]
      have h2 : (Real.sqrt (N k) * a0 + ((j : ℝ) + 1) * (Real.sqrt (N k) * h)) ^ 2 =
          (N k : ℝ) * (a0 + ((j : ℝ) + 1) * h) ^ 2 := by
        calc
          _ = (Real.sqrt (N k)) ^ 2 * (a0 + ((j : ℝ) + 1) * h) ^ 2 := by ring
          _ = (N k : ℝ) * (a0 + ((j : ℝ) + 1) * h) ^ 2 := by rw [Real.sq_sqrt hNr_pos.le]
      rw [h1, h2, ← mul_max_of_nonneg _ _ hNr_pos.le] at hsq
      exact hsq
    obtain ⟨S, σ, _, hdown, hcells⟩ :=
      multibox_dirichletCells (t * Real.sqrt (n k + 2 : ℝ))
        (Real.sqrt (N k) * a0) (Real.sqrt (N k) * h) hLk K (D k) (U k)
        (fun j => (N k : ℝ) * B j) hBk
    have htot : (∑ j : Fin K, (D k j + U k j)) = n k + 2 := by
      rw [Finset.sum_add_distrib, hDsum k, hUsum k]
      have hle : M k ≤ N k := by have := hA k; dsimp [N]; omega
      exact Nat.add_sub_of_le hle
    have horig_le : originalEnergy (n k) (M k) (t * Real.sqrt (n k + 2 : ℝ)) ≤
        ∑ j : Fin K, singleCellBound (t * Real.sqrt (n k + 2 : ℝ))
          (Real.sqrt (N k) * a0 + (j : ℝ) * (Real.sqrt (N k) * h))
          (Real.sqrt (N k) * h) ((N k : ℝ) * B j) (mkConfig (D k j) (U k j)) := by
      unfold originalEnergy
      let Esum : ℝ := ∑ j : Fin K, singleCellBound (t * Real.sqrt (n k + 2 : ℝ))
        (Real.sqrt (N k) * a0 + (j : ℝ) * (Real.sqrt (N k) * h))
        (Real.sqrt (N k) * h) ((N k : ℝ) * B j) (mkConfig (D k j) (U k j))
      have hcast_n : ∀ {d : ℕ} (hd : d = n k + 2) (σ' : Configuration d),
          downCount σ' = M k →
          DirichletCells (t * Real.sqrt (n k + 2 : ℝ)) σ' S Esum →
          sInf (PhysicalSpinDecomposition.fullQuotients (n := n k)
              (((n k : ℝ) + 2) / 2 - (M k : ℝ)) (t * Real.sqrt (n k + 2 : ℝ))) ≤ Esum := by
        intro d hd σ' hdw hc'
        subst hd
        have hw : weight σ' = ((n k : ℝ) + 2) / 2 - (M k : ℝ) := by
          rw [weight_eq_count σ', hdw]; push_cast; ring
        exact original_spin_le_dirichlet_cells (n k) (M k) (hA k) hw hc'
      exact hcast_n htot σ (hdown.trans (hDsum k)) hcells
    have hdiv := div_le_div_of_nonneg_right horig_le (sq_nonneg (N k : ℝ))
    rw [Finset.sum_div] at hdiv
    refine hdiv.trans (Finset.sum_le_sum fun j _ => ?_)
    have hcastN : (n k + 2 : ℝ) = (N k : ℝ) := by dsimp [N]; push_cast; ring
    have ha_eq : Real.sqrt (N k) * a0 + (j : ℝ) * (Real.sqrt (N k) * h) =
        Real.sqrt (N k) * (a0 + (j : ℝ) * h) := by ring
    rw [hcastN, ha_eq]
    refine singleCellBound_div_le hC1 hC1_nn hNk_pos hh ?_ (mkConfig (D k j) (U k j))
    intro y hy
    apply hBk j y
    have h1 : Real.sqrt (N k) * (a0 + (j : ℝ) * h) =
        Real.sqrt (N k) * a0 + (j : ℝ) * (Real.sqrt (N k) * h) := by ring
    have h2 : Real.sqrt (N k) * (a0 + (j : ℝ) * h) + Real.sqrt (N k) * h =
        Real.sqrt (N k) * a0 + ((j : ℝ) + 1) * (Real.sqrt (N k) * h) := by ring
    rwa [← h1, ← h2]
  -- Step 5: pass to limit as k → ∞ for each cell j using `tendsto_quadrantBulk`
  have hlim_sum : Tendsto (fun k => ∑ j : Fin K,
        (h * (energy 0 (h * (N k : ℝ)) t (mkConfig (D k j) (U k j)) / (h * (N k : ℝ))) +
          (1 / 2 : ℝ) * B j * (((D k j + U k j : ℕ) : ℝ) / (N k : ℝ)) +
          C1 / (h ^ 2 * (N k : ℝ) ^ 3)))
      atTop
      (𝓝 (∑ j : Fin K, (h * quadrantBulk t (d j) (u j) +
        (1 / 2 : ℝ) * B j * (h * (d j + u j))))) := by
    refine tendsto_finset_sum _ fun j _ => ?_
    let Pj : DensityPath (d j) (u j) :=
      { V := fun k => h * (N k : ℝ)
        volume_pos := fun k => mul_pos hh (by dsimp [N]; positivity)
        volume_atTop := hN.const_mul_atTop hh
        N := fun k => D k j + U k j
        spin := fun k => mkConfig (D k j) (U k j)
        down_limit := (hDlim j).congr fun k => by rw [mkConfig_downCount]
        up_limit := (hUlim j).congr fun k => by
          unfold upCount; rw [mkConfig_downCount, Nat.add_sub_cancel_left] }
    have hbulk_j : Tendsto (fun k => h * (energy 0 (h * (N k : ℝ)) t
          (mkConfig (D k j) (U k j)) / (h * (N k : ℝ))))
        atTop (𝓝 (h * quadrantBulk t (d j) (u j))) :=
      (tendsto_quadrantBulk (hd_nn j) (hu_nn j) Pj t).const_mul h
    have htrap_j : Tendsto (fun k => (1 / 2 : ℝ) * B j * (((D k j + U k j : ℕ) : ℝ) / (N k : ℝ)))
        atTop (𝓝 ((1 / 2 : ℝ) * B j * (h * (d j + u j)))) := by
      have htot_j : Tendsto (fun k => (((D k j + U k j : ℕ) : ℝ) / (N k : ℝ)))
          atTop (𝓝 (h * (d j + u j))) := by
        have heq : (fun k => (((D k j + U k j : ℕ) : ℝ) / (N k : ℝ))) =
            fun k => h * ((D k j : ℝ) / (h * (N k : ℝ)) + (U k j : ℝ) / (h * (N k : ℝ))) := by
          funext k; push_cast; field_simp [hh.ne']; ring
        rw [heq]
        exact ((hDlim j).add (hUlim j)).const_mul h
      exact htot_j.const_mul _
    have hC1_j : Tendsto (fun k => C1 / (h ^ 2 * (N k : ℝ) ^ 3)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k => h ^ 2 * (N k : ℝ) ^ 3) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hN).const_mul_atTop (sq_pos_of_pos hh)
      exact tendsto_const_nhds.div_atTop hpow
    simpa only [add_zero] using (hbulk_j.add htrap_j).add hC1_j
  filter_upwards [hlim_sum.eventually (gt_mem_nhds (by linarith : _ < trappedFunctional t pD pU + ε))]
    with k hk
  exact (hfinite k).trans_lt hk

end MaYang.TrappedUpperBound
