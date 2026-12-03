import MaYang.NeumannGrandPotential

/-! Exact trap integral of the continuum Neumann pressure and its
one-cell correction. Only these scalar integrals are asserted here. -/
open MeasureTheory Set
open scoped Interval
namespace MaYang.TrapPressureIntegral
open NeumannGrandPotential

noncomputable def localMu (mu x : ℝ) : ℝ := mu-x^2/2
noncomputable def edge (mu : ℝ) : ℝ := Real.sqrt (2*mu)

theorem localMu_even (mu x : ℝ) : localMu mu (-x) = localMu mu x := by
  simp [localMu]

private theorem endpoint_sin (mu u : ℝ) :
    HasDerivAt (fun t => edge mu*Real.sin t) (edge mu*Real.cos u) u :=
  (Real.hasDerivAt_sin u).const_mul _

private theorem fourth_cos :
    (∫ u in (0:ℝ)..(Real.pi/2), Real.cos u^4) = 3*Real.pi/16 := by
  have h := @integral_cos_pow 0 (Real.pi/2) 2
  norm_num [Real.cos_pi_div_two,Real.sin_pi_div_two] at h
  linarith

theorem pressure_half (mu : ℝ) (hmu : 0 ≤ mu) :
    (∫ x in (0:ℝ)..edge mu, continuumPressure (localMu mu x)) = mu^2/4 := by
  have ht : 0 ≤ edge mu := Real.sqrt_nonneg _
  have hsq : (edge mu)^2 = 2*mu := Real.sq_sqrt (by positivity)
  let g := fun x => continuumPressure (localMu mu x)
  have hg : Continuous g := by unfold g continuumPressure localMu; fun_prop
  have hC : Continuous (fun u => edge mu * Real.cos u) := continuous_const.mul Real.continuous_cos
  have H := intervalIntegral.integral_comp_mul_deriv
    (a:=0) (b:=Real.pi/2) (g:=g) (fun u _ => endpoint_sin mu u) hC.continuousOn hg
  simp only [Real.sin_zero,mul_zero,Real.sin_pi_div_two,mul_one] at H
  change (∫ x in (0:ℝ)..edge mu, g x) = _
  rw [← H]
  have hpolar : (∫ u in (0:ℝ)..(Real.pi/2), (g ∘ (fun t => edge mu*Real.sin t)) u *
      (edge mu*Real.cos u)) = ∫ u in (0:ℝ)..(Real.pi/2),
        (4*mu^2/(3*Real.pi))*Real.cos u^4 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ Real.pi/2)] at hx
    have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc
      ⟨(by linarith [Real.pi_pos,hx.1]),hx.2⟩
    have hm : localMu mu (edge mu*Real.sin x) = mu*(Real.cos x)^2 := by
      unfold localMu
      have hp := Real.sin_sq_add_cos_sq x
      linear_combination -(Real.sin x)^2/2*hsq - mu*hp
    have hedge : edge mu = Real.sqrt 2*Real.sqrt mu := Real.sqrt_mul (by norm_num) mu
    change continuumPressure (localMu mu (edge mu*Real.sin x)) * (edge mu*Real.cos x) = _
    unfold continuumPressure
    rw [hm, max_eq_right (by positivity), Real.sqrt_mul hmu,
      Real.sqrt_sq hcos, hedge]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      rw [← pow_two, Real.sq_sqrt (by norm_num)]
    have hM : Real.sqrt mu * Real.sqrt mu = mu := by
      rw [← pow_two,Real.sq_sqrt hmu]
    have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    calc
      _ = 2*(Real.sqrt 2*Real.sqrt 2)*mu*(Real.sqrt mu*Real.sqrt mu)*(Real.cos x)^4 := by ring
      _ = _ := by rw [h2,hM]; ring
  rw [hpolar, intervalIntegral.integral_const_mul, fourth_cos]
  field_simp
  ring

theorem pressure_full (mu : ℝ) (hmu : 0 ≤ mu) :
    (∫ x in -edge mu..edge mu, continuumPressure (localMu mu x)) = mu^2/2 := by
  let f := fun x => continuumPressure (localMu mu x)
  have hf : Continuous f := by unfold f continuumPressure localMu; fun_prop
  have he (x : ℝ) : f (-x) = f x := congrArg continuumPressure (localMu_even mu x)
  have H := intervalIntegral.integral_comp_neg (f:=f) (a:=0) (b:=edge mu)
  simp only [he,neg_zero] at H
  change (∫ x in -edge mu..edge mu, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-edge mu) 0) (hf.intervalIntegrable 0 (edge mu)), ← H]
  change (∫ x in (0:ℝ)..edge mu, continuumPressure (localMu mu x)) + _ = _
  rw [pressure_half mu hmu]
  ring

theorem correction_full (mu : ℝ) (hmu : 0 ≤ mu) :
    (∫ x in -edge mu..edge mu, max 0 (localMu mu x)) =
      (4*Real.sqrt 2/3)*mu*Real.sqrt mu := by
  let t := edge mu
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hsq : t^2 = 2*mu := Real.sq_sqrt (by positivity)
  change (∫ x in -t..t, max 0 (localMu mu x)) = _
  have H : (∫ x in -t..t, max 0 (localMu mu x)) = ∫ x in -t..t, localMu mu x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (neg_le_self ht)] at hx
    have ha : |x| ≤ t := abs_le.mpr ⟨hx.1,hx.2⟩
    have hs : x^2 ≤ t^2 := by
      rw [← sq_abs x]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ t+|x| by positivity)]
    unfold localMu
    exact max_eq_right (by linarith)
  rw [H]
  unfold localMu
  have hC : IntervalIntegrable (fun x : ℝ => x^2 / 2) volume (-t) t := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hC,
    intervalIntegral.integral_const,intervalIntegral.integral_div,integral_pow]
  have he : t = Real.sqrt 2*Real.sqrt mu := Real.sqrt_mul (by norm_num) mu
  have he2 : (4*Real.sqrt 2/3)*mu*Real.sqrt mu = (4/3:ℝ)*mu*t := by rw [he]; ring
  rw [he2]
  norm_num [smul_eq_mul]
  linear_combination -(t/3)*hsq


noncomputable def trappedBoxPressure (mu L x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (occupied mu (boxCoeff L)),
    positiveLevel (localMu mu x) (boxCoeff L) (k:ℝ)

theorem trappedBoxPressure_continuous (mu L : ℝ) : Continuous (trappedBoxPressure mu L) := by
  unfold trappedBoxPressure
  apply continuous_finset_sum
  intro j _
  unfold positiveLevel localMu
  fun_prop

theorem trappedBoxPressure_eq (mu L x : ℝ) (hL : 0 < L) :
    trappedBoxPressure mu L x =
      ∑ j ∈ Finset.range (occupied (localMu mu x) (boxCoeff L)),
        positiveLevel (localMu mu x) (boxCoeff L) (j:ℝ) := by
  let a := localMu mu x
  let c := boxCoeff L
  have hc : 0 < c := boxCoeff_pos L hL
  have ha : a ≤ mu := by unfold a localMu; linarith [sq_nonneg x]
  have hq : occupied a c ≤ occupied mu c := by
    unfold occupied
    exact Nat.ceil_mono (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ha hc.le))
  have hnil (j : ℕ) (h : occupied a c ≤ j) : positiveLevel a c j = 0 := by
    unfold positiveLevel
    apply max_eq_left
    have hh := (Nat.le_ceil (Real.sqrt (a/c))).trans (show (occupied a c:ℝ) ≤ j by exact_mod_cast h)
    by_cases ha' : 0 ≤ a
    · have hs := Real.sq_sqrt (div_nonneg ha' hc.le)
      have hj : (Real.sqrt (a/c))^2 ≤ (j:ℝ)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (j:ℝ)+Real.sqrt (a/c) by positivity)]
      rw [hs,div_le_iff₀ hc] at hj
      rw [mul_comm] at hj
      linarith
    · linarith [mul_nonneg hc.le (sq_nonneg (j:ℝ))]
  change (∑ j ∈ Finset.range (occupied mu c), positiveLevel a c (j:ℝ)) = _
  rw [← Finset.sum_range_add_sum_Ico (f := fun j => positiveLevel a c (j:ℝ)) hq]
  have he : (∑ j ∈ Finset.Ico (occupied a c) (occupied mu c), positiveLevel a c (j:ℝ)) = 0 :=
    Finset.sum_eq_zero (fun j hj => hnil j (Finset.mem_Ico.mp hj).1)
  rw [he,add_zero]

/-- Integral form of the one-cell correction for the candidate box pressure.
The same number of levels can be used at all positions, so the integrand
is a finite sum of continuous functions. -/
theorem trappedBoxPressure_integrated (mu L : ℝ) (hmu : 0 ≤ mu) (hL : 0 < L) :
    let p := ∫ x in -edge mu..edge mu, trappedBoxPressure mu L x
    L*mu^2/2 ≤ p ∧ p ≤ L*mu^2/2 + (4*Real.sqrt 2/3)*mu*Real.sqrt mu := by
  dsimp only
  have hc : Continuous (fun x => continuumPressure (localMu mu x)) := by
    unfold continuumPressure localMu; fun_prop
  have hc0 : Continuous (fun x => max 0 (localMu mu x)) := by unfold localMu; fun_prop
  have hp := trappedBoxPressure_continuous mu L
  have hlow : Continuous (fun x => L*continuumPressure (localMu mu x)) := continuous_const.mul hc
  have hupp := hlow.add hc0
  have he : -edge mu ≤ edge mu := neg_le_self (Real.sqrt_nonneg _)
  have hl := intervalIntegral.integral_mono_on (μ:=volume) he (hlow.intervalIntegrable _ _)
    (hp.intervalIntegrable _ _) (by
      intro x _
      rw [trappedBoxPressure_eq mu L x hL]
      exact (integrated_box_pressure (localMu mu x) L hL).1)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) he (hp.intervalIntegrable _ _)
    (hupp.intervalIntegrable _ _) (by
      intro x _
      rw [trappedBoxPressure_eq mu L x hL]
      exact (integrated_box_pressure (localMu mu x) L hL).2)
  rw [intervalIntegral.integral_const_mul,pressure_full mu hmu] at hl
  have hI : IntervalIntegrable (fun x => L*continuumPressure (localMu mu x)) volume (-edge mu) (edge mu) :=
    hlow.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hI (hc0.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    pressure_full mu hmu,correction_full mu hmu] at hh
  constructor <;> linarith only [hl,hh]


theorem unit_mu_pressure_normalized (L : ℝ) (hL : 0 < L) :
    let p := ∫ x in (-(edge 1))..(edge 1), trappedBoxPressure 1 L x
    1/2 ≤ p/L ∧ p/L ≤ 1/2 + 4*Real.sqrt 2/(3*L) := by
  dsimp only
  have H := trappedBoxPressure_integrated 1 L (by norm_num) hL
  norm_num at H
  refine ⟨(le_div_iff₀ hL).2 (by linarith only [H.1]), (div_le_iff₀ hL).2 ?_⟩
  have he : (1/2+4*Real.sqrt 2/(3*L))*L = L/2+4*Real.sqrt 2/3 := by
    field_simp
    ring
  rw [he]
  linarith only [H.2]

end MaYang.TrapPressureIntegral
