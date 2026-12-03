import MaYang.WeakContact
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Construct the physical relative trace from the usual compact-test
definition of the weak first derivative. No Sobolev density is required. -/

open MeasureTheory Filter Set
open scoped Topology

namespace MaYang.WeakContact

private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def cut (n : ℕ) (x : ℝ) : ℝ :=
  bump (x / ((n : ℝ) + 1))

private noncomputable def cutSlope (n : ℕ) (x : ℝ) : ℝ :=
  deriv (bump : ℝ → ℝ) (x / ((n : ℝ)+1)) / ((n : ℝ)+1)

private theorem bump_c1 : ContDiff ℝ 1 (bump : ℝ → ℝ) := bump.contDiff

private theorem cut_deriv (n : ℕ) (x : ℝ) : HasDerivAt (cut n) (cutSlope n x) x := by
  have h := (bump_c1.differentiable (by norm_num) (x / ((n : ℝ)+1))).hasDerivAt
  exact h.comp x ((hasDerivAt_id' x).div_const ((n : ℝ)+1)) |>.congr_deriv (by
    simp [cutSlope, div_eq_mul_inv])

private theorem cut_deriv_cont (n : ℕ) : Continuous (cutSlope n) :=
  ((bump_c1.continuous_deriv le_rfl).comp (continuous_id.div_const _)).div_const _

private theorem cut_compact (n : ℕ) : HasCompactSupport (cut n) := by
  have hp : 0 < (n : ℝ)+1 := by positivity
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2*((n : ℝ)+1)))
  intro x hx
  apply bump.zero_of_le_dist
  have h : 2*((n : ℝ)+1) < |x| := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  change 2 ≤ dist (x / ((n : ℝ)+1)) 0
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp]
  exact (le_div_iff₀ hp).2 h.le

private theorem cut_bound (n : ℕ) (x : ℝ) : |cut n x| ≤ 1 := by
  unfold cut
  rw [abs_of_nonneg bump.nonneg]
  exact bump.le_one

private theorem cutSlope_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, |cutSlope n x| ≤ C := by
  have hcompact : HasCompactSupport (deriv (bump : ℝ → ℝ)) :=
    bump.hasCompactSupport.mono' support_deriv_subset
  have hba := hcompact.bddAbove
  have hba' := hcompact.bddBelow
  obtain ⟨a,b,hab⟩ := bddBelow_bddAbove_iff_subset_Icc.mp ⟨hba',hba⟩
  have hcont := (bump_c1.continuous_deriv le_rfl).abs
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).bddAbove_image hcont.continuousOn
  let D := max 0 C
  have hbound (x : ℝ) : |deriv (bump : ℝ → ℝ) x| ≤ D := by
    by_cases hx : x ∈ Icc a b
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · have hz : deriv (bump : ℝ → ℝ) x = 0 := by
        by_contra h
        exact hx (hab (subset_closure h))
      simp [hz,D]
  refine ⟨D,le_max_left _ _,?_⟩
  intro n x
  have hp : 0 < (n : ℝ)+1 := by positivity
  rw [cutSlope, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact (hbound _).trans (by nlinarith [mul_nonneg (le_max_left (0 : ℝ) C) (Nat.cast_nonneg n)])

private theorem eventually_cut (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, cut n x = 1 ∧ cutSlope n x = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt |x|
  refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
  have hp : 0 < (n : ℝ)+1 := by positivity
  have hxc : x / ((n : ℝ)+1) ∈ Metric.ball (0 : ℝ) bump.rIn := by
    change dist (x / ((n : ℝ)+1)) 0 < 1
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp, one_mul]
    exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  refine ⟨bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hxc),?_⟩
  have h := bump.eventuallyEq_one_of_mem_ball hxc
  have hd : deriv (bump : ℝ → ℝ) (x / ((n : ℝ)+1)) = 0 := by
    rw [Filter.EventuallyEq.deriv_eq h]
    simp
  simp [cutSlope,hd]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Weak derivative on the relative line, using all real compactly
supported C¹ test functions and a vector-valued integral identity. -/
def IsWeakDerivative (u g : ℝ → H) : Prop :=
  ∀ (φ dφ : ℝ → ℝ), (∀ x, HasDerivAt φ (dφ x) x) → Continuous dφ →
    HasCompactSupport φ → (∫ x, φ x • g x) + (∫ x, dφ x • u x) = 0

omit [CompleteSpace H] in
private theorem cutoff_limit {f : ℝ → ℝ} {u : ℝ → H}
    (hf : MemLp f 2 volume) (hu : MemLp u 2 volume) :
    Tendsto (fun n => ∫ x, cut n x • (f x • u x)) atTop
      (𝓝 (∫ x, f x • u x)) := by
  have hi := kernel_pairing_integrable hf hu
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x • u x‖)
  · intro n
    exact (continuous_iff_continuousAt.mpr (fun x => (cut_deriv n x).continuousAt)).aestronglyMeasurable.smul hi.aestronglyMeasurable
  · exact hi.norm
  · intro n
    exact Filter.Eventually.of_forall (fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (cut_bound n x))
  · exact Filter.Eventually.of_forall (fun x => tendsto_const_nhds.congr'
      ((eventually_cut x).mono (fun _ hx => by simp [hx.1])))

omit [CompleteSpace H] in
private theorem cutoff_slope_limit {f : ℝ → ℝ} {u : ℝ → H}
    (hf : MemLp f 2 volume) (hu : MemLp u 2 volume) :
    Tendsto (fun n => ∫ x, cutSlope n x • (f x • u x)) atTop (𝓝 0) := by
  have hi := kernel_pairing_integrable hf hu
  obtain ⟨C,hC,h⟩ := cutSlope_bound
  have hh := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n x => cutSlope n x • (f x • u x)) (f := fun _ => (0 : H))
    (fun x => C * ‖f x • u x‖)
    (fun n => (cut_deriv_cont n).aestronglyMeasurable.smul hi.aestronglyMeasurable)
    (hi.norm.const_mul C)
    (fun n => Filter.Eventually.of_forall (fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h n x) (norm_nonneg _)))
    (Filter.Eventually.of_forall (fun x => tendsto_const_nhds.congr'
      ((eventually_cut x).mono (fun _ hx => by simp [hx.2]))))
  simpa using hh

/-- Compact weak tests extend to any C¹ test whose value and derivative
are both in L². This is a theorem, not a stronger weak-domain assumption. -/
theorem weak_derivative_l2_test {u g : ℝ → H} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (hw : IsWeakDerivative u g)
    {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x) (hdc : Continuous d)
    (hf : MemLp f 2 volume) (hd2 : MemLp d 2 volume) :
    (∫ x, f x • g x) + (∫ x, d x • u x) = 0 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hcc (n : ℕ) : Continuous (cut n) :=
    continuous_iff_continuousAt.mpr (fun x => (cut_deriv n x).continuousAt)
  have hEq (n : ℕ) :
      (∫ x, cut n x • (f x • g x)) +
        ((∫ x, cutSlope n x • (f x • u x)) + (∫ x, cut n x • (d x • u x))) = 0 := by
    have ht := hw (fun x => cut n x * f x)
      (fun x => cutSlope n x * f x + cut n x * d x)
      (fun x => by simpa [add_comm] using (cut_deriv n x).mul (hd x))
      (((cut_deriv_cont n).mul hfc).add ((hcc n).mul hdc))
      ((cut_compact n).mul_right)
    simp_rw [add_smul,mul_smul] at ht
    have hiA : Integrable (fun x => cutSlope n x • (f x • u x)) := by
      have hi := kernel_pairing_integrable hf hu
      obtain ⟨C,_,hC⟩ := cutSlope_bound
      exact (hi.norm.const_mul C).mono'
        ((cut_deriv_cont n).aestronglyMeasurable.smul hi.aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun x => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hC n x) (norm_nonneg _)))
    have hiB : Integrable (fun x => cut n x • (d x • u x)) := by
      have hi := kernel_pairing_integrable hd2 hu
      exact hi.norm.mono' ((hcc n).aestronglyMeasurable.smul hi.aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun x => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (cut_bound n x)))
    rwa [integral_add hiA hiB] at ht
  have ht := (cutoff_limit hf hg).add ((cutoff_slope_limit hf hu).add (cutoff_limit hd2 hu))
  have h0 : Tendsto (fun n => (∫ x, cut n x • (f x • g x)) +
      ((∫ x, cutSlope n x • (f x • u x)) + (∫ x, cut n x • (d x • u x)))) atTop (𝓝 0) := by
    simpa only [hEq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
  simpa using tendsto_nhds_unique ht h0

theorem traceAtScale_eq_of_weak {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    {u g : ℝ → H} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : IsWeakDerivative u g) :
    traceAtScale l u g = traceAtScale m u g := by
  apply traceAtScale_eq_of_difference_test hl hm hu hg
  have h := weak_derivative_l2_test hu hg hw (odd_difference_derivative l m)
    (odd_difference_continuous_derivative l m) ((odd_memLp hl).sub (odd_memLp hm))
    (((even_memLp hl).const_mul (-l)).add ((even_memLp hm).const_mul m))
  rw [add_eq_zero_iff_eq_neg] at h
  rw [h, ← integral_neg]
  congr 1
  funext x
  rw [← neg_smul]
  congr 1
  ring

/-- The weak contact trace is defined on the same a.e. state and weak
derivative as the kinetic form. The choice 1 is immaterial. -/
noncomputable def weakTrace (u g : ℝ → H) : H := traceAtScale 1 u g

theorem weakTrace_bound {l : ℝ} (hl : 0 < l) {u g : ℝ → H}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (hw : IsWeakDerivative u g) :
    ‖weakTrace u g‖^2 ≤ (1/(2*l)) * (∫ x, ‖g x‖^2) +
      (l/2) * (∫ x, ‖u x‖^2) := by
  rw [weakTrace, traceAtScale_eq_of_weak zero_lt_one hl hu hg hw]
  exact traceAtScale_bound hl hu hg

theorem weakTrace_relative_lower {a : ℝ} (ha : 0 < a) {u g : ℝ → H}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (hw : IsWeakDerivative u g) :
    -(a^2/4) * (∫ x, ‖u x‖^2) ≤ (∫ x, ‖g x‖^2) - a * ‖weakTrace u g‖^2 := by
  rw [weakTrace, traceAtScale_eq_of_weak zero_lt_one (half_pos ha) hu hg hw]
  exact relative_lower_at_scale ha hu hg


omit [CompleteSpace H] in
/-- Changing either input on a null set does not alter the trace. -/
theorem weakTrace_congr_ae {u u' g g' : ℝ → H}
    (hu : u =ᵐ[volume] u') (hg : g =ᵐ[volume] g') :
    weakTrace u g = weakTrace u' g' :=
  traceAtScale_congr_ae 1 hu hg

theorem weakTrace_eq_eval_smooth {u g : ℝ → H}
    (hd : ∀ x, HasDerivAt u (g x) x) (hg : Continuous g) (hc : HasCompactSupport u) :
    weakTrace u g = u 0 :=
  traceAtScale_eq_eval_smooth 1 hd hg hc

theorem dimer_is_weak_derivative (a : ℝ) :
    IsWeakDerivative (ContactWitness.profile a) (ContactWitness.slope a) := by
  intro f d hd hdc hc
  have hh := ContactWitness.weak_derivative
    (f := fun x => (f x : ℂ)) (d := fun x => (d x : ℂ))
    (fun x => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hd x))
    (Complex.continuous_ofReal.comp hdc) (hc.comp_left Complex.ofReal_zero) a
  simpa only [Complex.real_smul, mul_comm] using hh

theorem dimer_attains_weak_relative_lower {a : ℝ} (ha : 0 < a) :
    (∫ x, ‖ContactWitness.slope a x‖^2) -
      a * ‖weakTrace (ContactWitness.profile a) (ContactWitness.slope a)‖^2 =
        -(a^2/4) * (∫ x, ‖ContactWitness.profile a x‖^2) := by
  rw [weakTrace, candidate_recovers_dimer zero_lt_one ha]
  simpa only [Complex.normSq_eq_norm_sq] using ContactWitness.profile_saturates_relative_energy ha
end MaYang.WeakContact
