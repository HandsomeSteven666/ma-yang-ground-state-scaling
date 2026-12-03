import MaYang.SlaterGates
import MaYang.CollisionWalls
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Quantitative smooth-chamber estimates on fixed compact coordinate cutoffs. -/
open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology
namespace MaYang.GateEstimate
open ManyBodyCoordinates SlaterGates
variable {N : ℕ}

theorem transition_deriv_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht with h | h
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    rw [hev.deriv_eq]
    exact deriv_const t 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => 1) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      exact Real.smoothTransition.one_of_one_le hx.le
    rw [hev.deriv_eq]
    exact deriv_const t 1

theorem transition_deriv_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (contDiff_one_iff_deriv.1 Real.smoothTransition.contDiff).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
    hcont.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun t => ?_⟩
  by_cases h : t ∈ Icc (0:ℝ) 1
  · exact (hC t h).trans (le_max_right _ _)
  · have ht : t < 0 ∨ 1 < t := by
      simp only [mem_Icc, not_and_or, not_le] at h
      exact h
    simp [transition_deriv_zero ht,le_max_left]

noncomputable def gapCL (i j : Fin N) : Cartesian N →L[ℝ] ℝ :=
  let pj : Cartesian N →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let pi : Cartesian N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  pj - pi

theorem gapCL_apply (i j : Fin N) (x : Cartesian N) : gapCL i j x = x j - x i := rfl

theorem gapCL_bound (i j : Fin N) (v : Cartesian N) : ‖gapCL i j v‖ ≤ 2 * ‖v‖ := by
  rw [gapCL_apply]
  calc
    ‖v j-v i‖ ≤ ‖v j‖+‖v i‖ := norm_sub_le _ _
    _ ≤ ‖v‖+‖v‖ := add_le_add (norm_le_pi_norm v j) (norm_le_pi_norm v i)
    _ = 2*‖v‖ := by ring

noncomputable def gateFactor (ε : ℝ) (p : Fin N × Fin N) (x : Cartesian N) : ℝ :=
  if p.1 < p.2 then Real.smoothTransition (gapCL p.1 p.2 x / ε - 1) else 1

noncomputable def factorLinear (ε : ℝ) (p : Fin N × Fin N) (x : Cartesian N) :
    Cartesian N →L[ℝ] ℝ :=
  if p.1 < p.2 then
    (deriv Real.smoothTransition (gapCL p.1 p.2 x / ε - 1) / ε) • gapCL p.1 p.2
  else 0

theorem factor_derivative (ε : ℝ) (p : Fin N × Fin N) (x : Cartesian N) :
    HasFDerivAt (gateFactor ε p) (factorLinear ε p x) x := by
  by_cases hp : p.1 < p.2
  · rw [show gateFactor ε p = Real.smoothTransition ∘
        (fun z : Cartesian N => gapCL p.1 p.2 z / ε - 1) from by
          funext z
          simp [gateFactor,hp]]
    simp only [factorLinear,if_pos hp]
    have ha : HasFDerivAt (fun z => gapCL p.1 p.2 z / ε - 1)
        (ε⁻¹ • gapCL p.1 p.2) x := by
      let L : Cartesian N →L[ℝ] ℝ := ε⁻¹ • gapCL p.1 p.2
      have h := (L.hasFDerivAt (x := x)).sub_const 1
      simpa [L,ContinuousLinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
    have hg : Differentiable ℝ Real.smoothTransition :=
      (contDiff_one_iff_deriv.1 Real.smoothTransition.contDiff).1
    have h := ((hg _).hasDerivAt).comp_hasFDerivAt x ha
    simpa only [smul_smul,div_eq_mul_inv] using h
  · rw [show gateFactor ε p = (fun _ : Cartesian N => 1) from by
          funext z
          simp [gateFactor,hp]]
    simpa only [factorLinear,if_neg hp] using (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x)

theorem gate_derivative_formula (ε : ℝ) (x v : Cartesian N) :
    fderiv ℝ (gate ε) x v =
      ∑ p : Fin N × Fin N,
        (∏ j ∈ (Finset.univ : Finset (Fin N × Fin N)).erase p, gateFactor ε j x) *
          factorLinear ε p x v := by
  classical
  have heq : gate ε = fun z : Cartesian N => ∏ p : Fin N × Fin N, gateFactor ε p z := by
    funext z
    simp only [gate,gateFactor,gapCL_apply]
  rw [heq]
  rw [(HasFDerivAt.finset_prod (u := Finset.univ) (fun p _ =>
    factor_derivative ε p x)).fderiv,ContinuousLinearMap.sum_apply]
  simp [ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem gate_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ x v : Cartesian N,
      ‖fderiv ℝ (gate ε) x v‖ ≤ (C/ε) * ‖v‖ := by
  obtain ⟨M, hM, hB⟩ := transition_deriv_bounded
  refine ⟨(Fintype.card (Fin N × Fin N) : ℝ)*M*2, by positivity, ?_⟩
  intro ε hε x v
  rw [gate_derivative_formula]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p : Fin N × Fin N, (M/ε)*(2*‖v‖) := by
      apply Finset.sum_le_sum
      intro p _
      have hJ (j : Fin N × Fin N) : 0 ≤ gateFactor ε j x ∧ gateFactor ε j x ≤ 1 := by
        unfold gateFactor
        split
        · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
        · norm_num
      have hP₀ := Finset.prod_nonneg (fun j _ => (hJ j).1)
        (s := (Finset.univ : Finset (Fin N × Fin N)).erase p)
      have hP₁ := Finset.prod_le_one (s := (Finset.univ : Finset (Fin N × Fin N)).erase p)
        (fun j _ => (hJ j).1) (fun j _ => (hJ j).2)
      rw [norm_mul,Real.norm_of_nonneg hP₀]
      refine (mul_le_mul_of_nonneg_right hP₁ (norm_nonneg _)).trans ?_
      rw [one_mul]
      by_cases hp : p.1 < p.2
      · rw [factorLinear,if_pos hp,ContinuousLinearMap.smul_apply,norm_smul,
          norm_div,Real.norm_of_nonneg hε.le]
        exact mul_le_mul (div_le_div_of_nonneg_right (hB _) hε.le)
          (gapCL_bound _ _ _) (norm_nonneg _) (div_nonneg hM hε.le)
      · simp [factorLinear,hp,show 0 ≤ M / ε * (2 * ‖v‖) by positivity]
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem gate_derivative_zero_of_separated {ε : ℝ} (hε : 0 < ε) {x : Cartesian N}
    (h : ∀ i j, i < j → 2*ε < |x j-x i|) (v : Cartesian N) :
    fderiv ℝ (gate ε) x v = 0 := by
  rw [gate_derivative_formula]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p.1 < p.2
  · rw [factorLinear,if_pos hp,ContinuousLinearMap.smul_apply]
    have hsep := h p.1 p.2 hp
    rw [gapCL_apply]
    have hz : (x p.2-x p.1)/ε-1 < 0 ∨ 1 < (x p.2-x p.1)/ε-1 := by
      rcases (lt_abs.mp hsep) with hpos | hneg
      · right
        have := (lt_div_iff₀ hε).2 hpos
        linarith
      · left
        have hh : x p.2-x p.1 < 0 := by linarith
        have := div_neg_of_neg_of_pos hh hε
        linarith
    rw [transition_deriv_zero hz]
    simp
  · simp [factorLinear,hp]


theorem update_merge_norm_le (x : Cartesian N) (i j : Fin N) :
    ‖Function.update x i (x j)‖ ≤ ‖x‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro k
  by_cases hk : k = i
  · subst k
    simpa using (norm_le_pi_norm x j)
  · simpa [Function.update_of_ne hk] using (norm_le_pi_norm x k)

theorem update_merge_sub_norm_le (x : Cartesian N) (i j : Fin N) :
    ‖x - Function.update x i (x j)‖ ≤ |x j-x i| := by
  classical
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg (x j-x i))).2
  intro k
  by_cases hk : k = i
  · subst k
    simp [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm]
  · simp [Pi.sub_apply,Function.update_of_ne hk]

theorem slater_gap_bound (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x : Cartesian N), ‖x‖ ≤ R → ∀ i j : Fin N, i ≠ j →
      ‖SlaterTrial.slater N x‖ ≤ C * |x j-x i| := by
  classical
  let D := SlaterTrial.slater N
  have hC : Continuous (fderiv ℝ D) := (slater_smooth N).continuous_fderiv le_rfl
  obtain ⟨C, hB⟩ := (isCompact_closedBall (0 : Cartesian N) R).exists_bound_of_continuousOn
    hC.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x hx i j hij
  let z := Function.update x i (x j)
  have hz : ‖z‖ ≤ R := (update_merge_norm_le x i j).trans hx
  have hWall : z i = z j := by simp [z,Function.update_of_ne hij.symm]
  have hDz : D z = 0 := SlaterTrial.slater_zero_on_wall hij z hWall
  have hlip := (convex_closedBall (0 : Cartesian N) R).norm_image_sub_le_of_norm_fderiv_le
    (f := D) (C := max 0 C) (fun y _ => (SlaterTrial.slater_differentiable N) y)
    (fun y hy => (hB y hy).trans (le_max_right _ _))
    (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hx)
  rw [hDz,sub_zero] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left (update_merge_sub_norm_le x i j) (le_max_left _ _))

theorem slater_mul_gate_derivative_uniform (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ (x v : Cartesian N), ‖x‖ ≤ R →
      ‖SlaterTrial.slater N x * fderiv ℝ (gate ε) x v‖ ≤ K * ‖v‖ := by
  obtain ⟨C,hC,hD⟩ := slater_gap_bound (N := N) R
  obtain ⟨B,hB,hG⟩ := gate_derivative_bound (N := N)
  refine ⟨2*C*B, by positivity, ?_⟩
  intro ε hε x v hx
  by_cases h : ∀ i j, i < j → 2*ε < |x j-x i|
  · rw [gate_derivative_zero_of_separated hε h v,mul_zero,norm_zero]
    positivity
  · push_neg at h
    obtain ⟨i,j,hij,hsep⟩ := h
    rw [norm_mul]
    have hD' : ‖SlaterTrial.slater N x‖ ≤ C*(2*ε) :=
      (hD x hx i j hij.ne).trans (mul_le_mul_of_nonneg_left hsep hC)
    refine (mul_le_mul hD' (hG ε hε x v) (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring


theorem eventually_gate_derivative_zero {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (ht : Tendsto ε atTop (𝓝 0)) {x : Cartesian N} (hx : Function.Injective x)
    (v : Cartesian N) :
    ∀ᶠ n in atTop, fderiv ℝ (gate (ε n)) x v = 0 := by
  have h2 : Tendsto (fun n => 2 * ε n) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul ht
  have hall : ∀ᶠ n in atTop, ∀ p : Fin N × Fin N, p.1 < p.2 →
      2 * ε n < |x p.2-x p.1| := by
    apply eventually_all.2
    intro p
    by_cases hp : p.1 < p.2
    · have hb : 0 < |x p.2-x p.1| :=
        abs_pos.mpr (sub_ne_zero.mpr (fun he => hp.ne (hx he.symm)))
      filter_upwards [h2.eventually (Iio_mem_nhds hb)] with n hn
      exact fun _ => hn
    · exact Eventually.of_forall (fun _ h => (hp h).elim)
  filter_upwards [hall] with n hn
  exact gate_derivative_zero_of_separated (hε n) (fun i j => hn (i,j)) v

theorem slater_gate_derivative_sq_tendsto (R : ℝ) (v : Cartesian N)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Metric.closedBall (0 : Cartesian N) R,
      (SlaterTrial.slater N x * fderiv ℝ (gate (ε n)) x v)^2) atTop (𝓝 0) := by
  let K := Metric.closedBall (0 : Cartesian N) R
  let μ := (volume : Measure (Cartesian N)).restrict K
  let F (n : ℕ) (x : Cartesian N) :=
    (SlaterTrial.slater N x * fderiv ℝ (gate (ε n)) x v)^2
  have hfinite : IsFiniteMeasure μ := by
    constructor
    rw [show μ univ = (volume : Measure (Cartesian N)) K by
      simp [μ,Measure.restrict_apply]]
    exact (isCompact_closedBall _ _).measure_lt_top
  obtain ⟨B,hB,hbd⟩ := slater_mul_gate_derivative_uniform (N := N) R
  have h :=
    tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
      (f := fun _ => (0 : ℝ)) (fun _ => (B * ‖v‖)^2)
      (fun n => by
        have hd : Continuous (fun x => fderiv ℝ (gate (ε n)) x v) :=
          (gate_smooth (N := N) (ε n)).continuous_fderiv_apply le_rfl |>.comp
            (continuous_id.prodMk continuous_const)
        exact (((slater_smooth N).continuous.mul hd).pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n => by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall]
          with x hx
        have hbx := hbd (ε n) (hε n) x v (mem_closedBall_zero_iff.mp hx)
        change ‖F n x‖ ≤ (B * ‖v‖)^2
        simpa only [F,norm_pow] using pow_le_pow_left₀ (norm_nonneg _) hbx 2)
      (by
        have hinj : ∀ᵐ x ∂μ, Function.Injective x :=
          ae_mono Measure.restrict_le_self (ae_injective_coordinates (I := Fin N))
        filter_upwards [hinj] with x hx
        apply Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [eventually_gate_derivative_zero hε ht hx v] with n hn
        simp [F,hn])
  simpa [F,μ,K] using h


theorem eventually_gate_eq_chamber {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (ht : Tendsto ε atTop (𝓝 0)) (x : Cartesian N) :
    ∀ᶠ n in atTop, gate (ε n) x = (if StrictMono x then 1 else 0) := by
  classical
  by_cases hx : StrictMono x
  · rw [if_pos hx]
    have h2 : Tendsto (fun n => 2 * ε n) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul ht
    have hall : ∀ᶠ n in atTop, ∀ p : Fin N × Fin N, p.1 < p.2 →
        2 * ε n < x p.2-x p.1 := by
      apply eventually_all.2
      intro p
      by_cases hp : p.1 < p.2
      · filter_upwards [h2.eventually (Iio_mem_nhds (sub_pos.mpr (hx hp)))] with n hn
        exact fun _ => hn
      · exact Eventually.of_forall (fun _ h => (hp h).elim)
    filter_upwards [hall] with n hn
    exact gate_one_of_gaps (hε n) (fun i j hij => (hn (i,j) hij).le)
  · rw [if_neg hx]
    unfold StrictMono at hx
    push_neg at hx
    obtain ⟨i,j,hij,hnj⟩ := hx
    exact Eventually.of_forall (fun n => gate_zero_of_gap (hε n) hij (by linarith [hε n]))


theorem gate_fderiv_eq_zero_of_value_zero (ε : ℝ) {x : Cartesian N} (hx : gate ε x = 0) :
    fderiv ℝ (gate ε) x = 0 := by
  have hmin : IsLocalMin (gate ε) x :=
    Eventually.of_forall (fun y => hx ▸ gate_nonneg ε y)
  exact hmin.fderiv_eq_zero


theorem seed_fderiv_eq_zero_of_gate_zero (ε : ℝ) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) {x : Cartesian N} (hx : gate ε x = 0) :
    fderiv ℝ (seed ε cut) x = 0 := by
  let f : Cartesian N → ℝ := fun y => cut y * gate ε y
  have hf : DifferentiableAt ℝ f x :=
    ((hc.mul (gate_smooth ε)).differentiable le_rfl) x
  have hc' : DifferentiableAt ℝ cut x := (hc.differentiable le_rfl) x
  have hg' : DifferentiableAt ℝ (gate (N := N) ε) x :=
    ((gate_smooth ε).differentiable le_rfl) x
  have hdf : fderiv ℝ f x = 0 := by
    change fderiv ℝ (fun y => cut y * gate ε y) x = 0
    rw [fderiv_mul hc' hg',gate_fderiv_eq_zero_of_value_zero ε hx,hx]
    simp
  have hfx : f x = 0 := by simp [f,hx]
  let S := SlaterTrial.slater N
  have hS : DifferentiableAt ℝ S x := SlaterTrial.slater_differentiable N x
  have hs : fderiv ℝ (fun y => f y * S y) x = 0 := by
    rw [fderiv_mul hf hS,hdf,hfx]
    simp
  change fderiv ℝ (Complex.ofRealCLM ∘ (fun y => f y * S y)) x = 0
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hf.mul hS),hs]
  simp

end MaYang.GateEstimate
