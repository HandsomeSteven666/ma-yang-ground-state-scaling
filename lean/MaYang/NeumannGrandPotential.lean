import MaYang.Algebra
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Algebra.Order.Floor.Semiring

/-! Exact optimization and quantitative Riemann error for the candidate
spinless Neumann box levels; this is not a proof of the box spectrum. -/
open MeasureTheory Set
open scoped BigOperators Interval
namespace MaYang.NeumannGrandPotential

def positiveLevel (a c x : ℝ) : ℝ := max 0 (a-c*x^2)

def neumannCost (c : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, c*(j:ℝ)^2

noncomputable def occupied (a c : ℝ) : ℕ := ⌈Real.sqrt (a/c)⌉₊

theorem positiveLevel_nonneg (a c x : ℝ) : 0 ≤ positiveLevel a c x := le_max_left _ _

theorem positiveLevel_antitone (a c : ℝ) (hc : 0 ≤ c) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : positiveLevel a c y ≤ positiveLevel a c x := by
  have hsq : x^2 ≤ y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x by linarith)]
  exact max_le_max_left 0 (sub_le_sub_left (mul_le_mul_of_nonneg_left hsq hc) a)

private theorem active_cut (a c : ℝ) (hc : 0 < c) (k : ℕ) :
    k < occupied a c ↔ c*(k:ℝ)^2 < a := by
  unfold occupied
  rw [Nat.lt_ceil]
  constructor
  · intro h
    have hnon : 0 < a/c := (Real.sqrt_pos).mp (lt_of_le_of_lt (Nat.cast_nonneg k) h)
    have hs := Real.sq_sqrt hnon.le
    have hh : (k:ℝ)^2 < a/c := by
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (a/c)+(k:ℝ) by positivity)]
    rw [lt_div_iff₀ hc] at hh
    simpa only [mul_comm] using hh
  · intro h
    have hh : (k:ℝ)^2 < a/c := (lt_div_iff₀ hc).2 (by simpa only [mul_comm] using h)
    have hn : 0 ≤ a/c := (sq_nonneg (k:ℝ)).trans hh.le
    by_contra! H
    have hs := Real.sq_sqrt hn
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ (k:ℝ)+Real.sqrt (a/c) by positivity)]

/-- The finite positive-part sum is exactly the maximum of aN minus
the sampled oscillator-free kinetic cost. -/
theorem attained_grand_potential (a c : ℝ) (hc : 0 < c) :
    let q := occupied a c
    let g := ∑ j ∈ Finset.range q, positiveLevel a c (j:ℝ)
    (∀ n : ℕ, a*n - neumannCost c n ≤ g) ∧ a*q - neumannCost c q = g := by
  dsimp only
  let q := occupied a c
  have hsplit (n : ℕ) : a*n - neumannCost c n =
      ∑ j ∈ Finset.range n, (a-c*(j:ℝ)^2) := by
    rw [neumannCost,Finset.sum_sub_distrib]
    simp [mul_comm]
  have hterm (k : ℕ) (h : q ≤ k) : positiveLevel a c k = 0 := by
    exact max_eq_left (sub_nonpos.mpr (le_of_not_gt (fun hk => (Nat.not_lt_of_ge h) ((active_cut a c hc k).2 hk))))
  constructor
  · intro n
    rw [hsplit n]
    have H : (∑ j ∈ Finset.range n, (a-c*(j:ℝ)^2)) ≤
        ∑ j ∈ Finset.range n, positiveLevel a c (j:ℝ) :=
      Finset.sum_le_sum (fun j _ => le_max_right 0 (a-c*(j:ℝ)^2))
    apply H.trans
    change (∑ j ∈ Finset.range n, positiveLevel a c (j:ℝ)) ≤ _
    rcases le_total n q with h | h
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
        (fun j _ _ => positiveLevel_nonneg a c j)
    · rw [← Finset.sum_range_add_sum_Ico (f := fun j => positiveLevel a c (j:ℝ)) h]
      have he : (∑ j ∈ Finset.Ico q n, positiveLevel a c (j:ℝ)) = 0 :=
        Finset.sum_eq_zero (fun j hj => hterm j (Finset.mem_Ico.mp hj).1)
      rw [he,add_zero]
  · rw [hsplit q]
    apply Finset.sum_congr rfl
    intro j hj
    exact (max_eq_right (sub_nonneg.mpr ((active_cut a c hc j).1 (Finset.mem_range.mp hj)).le)).symm

/-- Unit-step decreasing Riemann bound, including the exact one-cell error. -/
theorem riemann_positiveLevel (a c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (∫ x in (0:ℝ)..(n:ℝ), positiveLevel a c x) ≤
      (∑ j ∈ Finset.range n, positiveLevel a c (j:ℝ)) ∧
    (∑ j ∈ Finset.range n, positiveLevel a c (j:ℝ)) ≤
      (∫ x in (0:ℝ)..(n:ℝ), positiveLevel a c x) +
        positiveLevel a c 0 - positiveLevel a c (n:ℝ) := by
  have hcont : Continuous (positiveLevel a c) := continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))
  have hsum : (∑ j ∈ Finset.range n, ∫ x in (j:ℝ)..((j+1:ℕ):ℝ),
      positiveLevel a c x) = ∫ x in (0:ℝ)..(n:ℝ), positiveLevel a c x := by
    simpa only [Nat.cast_zero] using
      (intervalIntegral.sum_integral_adjacent_intervals (a:=fun k => (k:ℝ)) (n:=n)
        (fun _ _ => hcont.intervalIntegrable _ _))
  have hleft (j : ℕ) : (∫ x in (j:ℝ)..((j+1:ℕ):ℝ), positiveLevel a c x) ≤
      positiveLevel a c (j:ℝ) := by
    have h : (j:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ j)
    have H := intervalIntegral.integral_mono_on (μ:=volume) h (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
      (fun x hx => positiveLevel_antitone a c hc (Nat.cast_nonneg j) hx.1)
    simpa [intervalIntegral.integral_const] using H
  have hright (j : ℕ) : positiveLevel a c ((j+1:ℕ):ℝ) ≤
      ∫ x in (j:ℝ)..((j+1:ℕ):ℝ), positiveLevel a c x := by
    have h : (j:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ j)
    have H := intervalIntegral.integral_mono_on (μ:=volume) h (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
      (fun x hx => positiveLevel_antitone a c hc ((Nat.cast_nonneg j).trans hx.1) hx.2)
    simpa [intervalIntegral.integral_const] using H
  constructor
  · rw [← hsum]
    exact Finset.sum_le_sum (fun j _ => hleft j)
  · have H := Finset.sum_le_sum (s:=Finset.range n) (fun j _ => hright j)
    rw [hsum] at H
    have he : (∑ j ∈ Finset.range n, positiveLevel a c (j:ℝ)) + positiveLevel a c n =
        (∑ j ∈ Finset.range n, positiveLevel a c ((j+1:ℕ):ℝ)) + positiveLevel a c 0 := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ' (fun j : ℕ => positiveLevel a c (j:ℝ)) n]
      simp only [Nat.cast_zero]
    linarith


theorem integral_to_occupied (a c : ℝ) (hc : 0 < c) :
    (∫ x in (0:ℝ)..(occupied a c:ℝ), positiveLevel a c x) =
      (2/3:ℝ) * max 0 a * Real.sqrt (a/c) := by
  let t := Real.sqrt (a/c)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hN : t ≤ (occupied a c:ℝ) := Nat.le_ceil _
  have hcont : Continuous (positiveLevel a c) := continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))
  by_cases ha : a ≤ 0
  · have h0 : occupied a c = 0 := by simp [occupied,Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha hc.le)]
    simp [h0, max_eq_left ha]
  · have ha' : 0 < a := lt_of_not_ge ha
    have hsq : c*t^2 = a := by
      change c*(Real.sqrt (a/c))^2 = a
      rw [Real.sq_sqrt (div_nonneg ha'.le hc.le)]
      field_simp
    have hA : (∫ x in (0:ℝ)..t, positiveLevel a c x) =
        ∫ x in (0:ℝ)..t, (a-c*x^2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ht] at hx
      unfold positiveLevel
      apply max_eq_right
      have hxx : x^2 ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ t+x by linarith [hx.1])]
      apply sub_nonneg.mpr
      calc
        c*x^2 ≤ c*t^2 := mul_le_mul_of_nonneg_left hxx hc.le
        _ = a := hsq
    have hB : (∫ x in t..(occupied a c:ℝ), positiveLevel a c x) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hN] at hx
      unfold positiveLevel
      apply max_eq_left
      have hxx : t^2 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (show 0 ≤ t+x by linarith [hx.1])]
      apply sub_nonpos.mpr
      calc
        a = c*t^2 := hsq.symm
        _ ≤ c*x^2 := mul_le_mul_of_nonneg_left hxx hc.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), hA,hB,add_zero]
    have hC : IntervalIntegrable (fun x : ℝ => c*x^2) volume 0 t :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hC,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow,max_eq_right ha'.le]
    change _ = (2/3:ℝ)*a*t
    simp only [sub_zero, smul_eq_mul, zero_pow (by norm_num : (3:ℕ) ≠ 0)]
    linear_combination -(t/3)*hsq

theorem box_pressure_bound (a c : ℝ) (hc : 0 < c) :
    let q := occupied a c
    let g := ∑ j ∈ Finset.range q, positiveLevel a c (j:ℝ)
    (2/3:ℝ)*max 0 a*Real.sqrt (a/c) ≤ g ∧
      g ≤ (2/3:ℝ)*max 0 a*Real.sqrt (a/c)+max 0 a := by
  dsimp only
  have H := riemann_positiveLevel a c hc.le (occupied a c)
  rw [integral_to_occupied a c hc] at H
  have h0 : positiveLevel a c 0 = max 0 a := by simp [positiveLevel]
  exact ⟨H.1,H.2.trans (by rw [h0]; linarith [positiveLevel_nonneg a c (occupied a c)])⟩


noncomputable def boxCoeff (L : ℝ) : ℝ := Real.pi^2/(2*L^2)

theorem boxCoeff_pos (L : ℝ) (hL : 0 < L) : 0 < boxCoeff L := by
  unfold boxCoeff
  positivity

noncomputable def continuumPressure (a : ℝ) : ℝ :=
  (2*Real.sqrt 2/(3*Real.pi))*max 0 a*Real.sqrt a

theorem integrated_box_pressure (a L : ℝ) (hL : 0 < L) :
    let c := boxCoeff L
    let g := ∑ j ∈ Finset.range (occupied a c), positiveLevel a c (j:ℝ)
    L*continuumPressure a ≤ g ∧ g ≤ L*continuumPressure a + max 0 a := by
  dsimp only
  have H := box_pressure_bound a (boxCoeff L) (boxCoeff_pos L hL)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : a/boxCoeff L = (L*Real.sqrt 2/Real.pi)^2*a := by
    unfold boxCoeff
    field_simp
    linear_combination -(L^2*a)*hs
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at H
  have ht : (2/3:ℝ)*max 0 a*(L*Real.sqrt 2/Real.pi*Real.sqrt a) =
      L*continuumPressure a := by unfold continuumPressure; ring
  simpa only [ht] using H

theorem box_grand_lower (a L : ℝ) (hL : 0 < L) (n : ℕ) :
    a*n - L*continuumPressure a - max 0 a ≤ neumannCost (boxCoeff L) n := by
  have h₁ := (attained_grand_potential a (boxCoeff L) (boxCoeff_pos L hL)).1 n
  have h₂ := (integrated_box_pressure a L hL).2
  linarith


theorem neumannCost_poly (c : ℝ) (n : ℕ) :
    neumannCost c n = c * (n:ℝ) * ((n:ℝ)-1) * (2*(n:ℝ)-1)/6 := by
  induction n with
  | zero => simp [neumannCost]
  | succ n ih =>
    unfold neumannCost at ih ⊢
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem neumann_box_levels (L : ℝ) (n : ℕ) :
    neumannCost (boxCoeff L) n =
      Real.pi^2 * (n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/(12*L^2) := by
  rw [neumannCost_poly]
  unfold boxCoeff
  ring

end MaYang.NeumannGrandPotential
