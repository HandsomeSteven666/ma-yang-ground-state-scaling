import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral

/-! Elementary 1D horizontal contour-shift theorems in `ℂ` with zero custom axioms:
1. `horizontal_shift_holo`: Cauchy-Goursat shift of `∫_ℝ f(x + i y) dx` across a
   pole-free strip `[y₁, y₂]` under uniform `O(1 / (1 + x²))` decay.
2. `partial_fraction_finset`: algebraic partial fraction decomposition of
   `(∏_{p ∈ P} (z - p))⁻¹` for nonempty `P : Finset ℂ`.
3. `horizontal_shift_simple_poles`: horizontal contour shift across finitely many
   simple poles `P` inside `(y₁, y₂)` via the elementary rational subtraction kernel
   `poleKernel p Λ z = (z - p)⁻¹ - (z - p + i Λ)⁻¹` and `Complex.differentiableOn_dslope`. -/

open Set MeasureTheory Filter Complex Real
open scoped BigOperators Topology

namespace MaYang.ContourShift1D

/-! ### Part 1: Elementary real integrals for the pole subtraction kernel -/

theorem integrable_inv_one_add_sq : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := by
  have harctan : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h1 : IntegrableOn (fun x : ℝ => (1 + x ^ 2)⁻¹) (Ioi (0 : ℝ)) volume := by
    have hlim : Tendsto (fun b : ℝ => Real.arctan b - Real.arctan 0) atTop (𝓝 (Real.pi / 2 - 0)) := by
      simpa [Real.arctan_zero] using harctan.sub (tendsto_const_nhds (x := (0 : ℝ)))
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (Real.pi / 2 - 0) 0
      (fun b => ((continuous_const.add (continuous_pow 2)).inv₀ (fun x => by positivity)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_id ?_
    have heq : ∀ b : ℝ, 0 ≤ b →
        (∫ x in (0 : ℝ)..b, ‖(1 + x ^ 2)⁻¹‖) = Real.arctan b - Real.arctan 0 := fun b _ => by
      have hnn : ∀ x : ℝ, ‖(1 + x ^ 2)⁻¹‖ = (1 + x ^ 2)⁻¹ := fun x =>
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))
      simp_rw [hnn]
      exact integral_inv_one_add_sq
    exact hlim.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb; exact (heq b hb).symm)
  have h2 : IntegrableOn (fun x : ℝ => (1 + x ^ 2)⁻¹) (Iic (0 : ℝ)) volume := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
    have hcomp : IntegrableOn (fun x : ℝ => (1 + (-x) ^ 2)⁻¹) ((fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ)) volume := by
      have h1' := hmp.integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding
        (g := (Ioi (0 : ℝ)).indicator (fun x : ℝ => (1 + x ^ 2)⁻¹))
      have hind : Integrable ((Ioi (0 : ℝ)).indicator (fun x : ℝ => (1 + x ^ 2)⁻¹)) volume :=
        h1.integrable_indicator measurableSet_Ioi
      have hind2 : Integrable (fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun y : ℝ => (1 + y ^ 2)⁻¹) (-x)) volume :=
        h1'.mpr hind
      have hcomp_eq : (fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun y : ℝ => (1 + y ^ 2)⁻¹) (-x)) =
          ((fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ)).indicator (fun x : ℝ => (1 + (-x) ^ 2)⁻¹) := by
        funext x
        by_cases hx : -x ∈ Ioi (0 : ℝ)
        · have hx' : x ∈ (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) := hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · have hx' : x ∉ (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) := hx
          rw [Set.indicator_of_not_mem hx, Set.indicator_of_not_mem hx']
      rw [hcomp_eq] at hind2
      exact (integrable_indicator_iff (measurableSet_Ioi.preimage measurable_neg)).mp hind2
    have hset : ((fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
    rw [hset] at hcomp
    have heven : (fun x : ℝ => (1 + (-x) ^ 2)⁻¹) = (fun x : ℝ => (1 + x ^ 2)⁻¹) := by
      funext x; simp
    rw [heven] at hcomp
    exact hcomp.congr_set_ae Iio_ae_eq_Iic.symm
  have hunion : IntegrableOn (fun x : ℝ => (1 + x ^ 2)⁻¹) (Iic 0 ∪ Ioi 0) volume :=
    h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at hunion

theorem integral_univ_inv_one_add_sq : (∫ x : ℝ, (1 + x ^ 2)⁻¹) = Real.pi := by
  have harctan : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hlim : Tendsto (fun R : ℝ => ∫ x in (-R)..R, (1 + x ^ 2)⁻¹) atTop (𝓝 (∫ x : ℝ, (1 + x ^ 2)⁻¹)) :=
    intervalIntegral_tendsto_integral integrable_inv_one_add_sq tendsto_neg_atTop_atBot tendsto_id
  have hlim2 : Tendsto (fun R : ℝ => ∫ x in (-R)..R, (1 + x ^ 2)⁻¹) atTop (𝓝 Real.pi) := by
    have heq : ∀ R : ℝ, (∫ x in (-R)..R, (1 + x ^ 2)⁻¹) = Real.arctan R - Real.arctan (-R) :=
      fun R => integral_inv_one_add_sq
    simp_rw [heq, Real.arctan_neg, sub_neg_eq_add]
    simpa [add_halves] using harctan.add harctan
  exact tendsto_nhds_unique hlim hlim2

theorem integral_div_sq_add_sq {c : ℝ} (hc : 0 < c) :
    (∫ u : ℝ, c / (u ^ 2 + c ^ 2)) = Real.pi := by
  have hchange := Measure.integral_comp_mul_left (fun u : ℝ => c / (u ^ 2 + c ^ 2)) c
  have heq : (fun v : ℝ => c / ((c * v) ^ 2 + c ^ 2)) = fun v => c⁻¹ * (1 + v ^ 2)⁻¹ := by
    funext v
    have hpos : 0 < 1 + v ^ 2 := by positivity
    field_simp [hc.ne', hpos.ne']
    ring
  rw [heq, integral_const_mul, integral_univ_inv_one_add_sq, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hc)] at hchange
  exact mul_left_cancel₀ (inv_ne_zero hc.ne') hchange.symm

theorem integrable_div_sq_add_sq {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun u : ℝ => c / (u ^ 2 + c ^ 2)) volume := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hdom : ∀ u : ℝ, ‖c / (u ^ 2 + c ^ 2)‖ ≤ (|c| / min 1 (c ^ 2)) * (1 + u ^ 2)⁻¹ := by
    intro u
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < u ^ 2 + c ^ 2)]
    have hmin : 0 < min 1 (c ^ 2) := lt_min zero_lt_one hc2
    have hden : min 1 (c ^ 2) * (1 + u ^ 2) ≤ u ^ 2 + c ^ 2 := by
      have h1 : min 1 (c ^ 2) ≤ 1 := min_le_left _ _
      have h2 : min 1 (c ^ 2) ≤ c ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg u]
    have hgoal : |c| / (u ^ 2 + c ^ 2) ≤ |c| / (min 1 (c ^ 2) * (1 + u ^ 2)) :=
      div_le_div_of_nonneg_left (abs_nonneg c) (by positivity) hden
    have heq : |c| / (min 1 (c ^ 2) * (1 + u ^ 2)) = |c| / min 1 (c ^ 2) * (1 + u ^ 2)⁻¹ := by
      field_simp [hmin.ne', ne_of_gt (by positivity : (0 : ℝ) < 1 + u ^ 2)]
    linarith
  exact (integrable_inv_one_add_sq.const_mul (|c| / min 1 (c ^ 2))).mono'
    (Continuous.aestronglyMeasurable (by
      exact continuous_const.div (continuous_pow 2 |>.add continuous_const) fun u => by positivity))
    (Eventually.of_forall hdom)

theorem integrable_odd_diff {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    Integrable (fun u : ℝ => u / (u ^ 2 + b ^ 2) - u / (u ^ 2 + c ^ 2)) volume := by
  have hsub : ∀ u : ℝ, u / (u ^ 2 + b ^ 2) - u / (u ^ 2 + c ^ 2) =
      u * (c ^ 2 - b ^ 2) / ((u ^ 2 + b ^ 2) * (u ^ 2 + c ^ 2)) := fun u => by
    have h1 : u ^ 2 + b ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < u ^ 2 + b ^ 2)
    have h2 : u ^ 2 + c ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < u ^ 2 + c ^ 2)
    field_simp [h1, h2]; ring
  simp_rw [hsub]
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  let m := min 1 (min (b ^ 2) (c ^ 2))
  have hm : 0 < m := lt_min zero_lt_one (lt_min hb2 hc2)
  have hdom : ∀ u : ℝ, ‖u * (c ^ 2 - b ^ 2) / ((u ^ 2 + b ^ 2) * (u ^ 2 + c ^ 2))‖ ≤
      (|c ^ 2 - b ^ 2| / (m * m)) * (1 + u ^ 2)⁻¹ := by
    intro u
    rw [Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (mul_pos (by positivity : 0 < u ^ 2 + b ^ 2) (by positivity : 0 < u ^ 2 + c ^ 2))]
    have h1 : m * (1 + u ^ 2) ≤ u ^ 2 + b ^ 2 := by
      have hm1 : m ≤ 1 := min_le_left _ _
      have hmb : m ≤ b ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith [sq_nonneg u]
    have h2 : m * (1 + u ^ 2) ≤ u ^ 2 + c ^ 2 := by
      have hm1 : m ≤ 1 := min_le_left _ _
      have hmc : m ≤ c ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith [sq_nonneg u]
    have hu_le : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have hprod : m * m * (1 + u ^ 2) ^ 2 ≤ (u ^ 2 + b ^ 2) * (u ^ 2 + c ^ 2) := by
      calc m * m * (1 + u ^ 2) ^ 2 = (m * (1 + u ^ 2)) * (m * (1 + u ^ 2)) := by ring
        _ ≤ (u ^ 2 + b ^ 2) * (u ^ 2 + c ^ 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hgoal : |u| * |c ^ 2 - b ^ 2| / ((u ^ 2 + b ^ 2) * (u ^ 2 + c ^ 2)) ≤
        |c ^ 2 - b ^ 2| / (m * m * (1 + u ^ 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc |u| * |c ^ 2 - b ^ 2| * (m * m * (1 + u ^ 2))
          ≤ (1 + u ^ 2) * |c ^ 2 - b ^ 2| * (m * m * (1 + u ^ 2)) := by gcongr
        _ = |c ^ 2 - b ^ 2| * (m * m * (1 + u ^ 2) ^ 2) := by ring
        _ ≤ |c ^ 2 - b ^ 2| * ((u ^ 2 + b ^ 2) * (u ^ 2 + c ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    have hrhs : |c ^ 2 - b ^ 2| / (m * m * (1 + u ^ 2)) = |c ^ 2 - b ^ 2| / (m * m) * (1 + u ^ 2)⁻¹ := by
      field_simp [hm.ne', ne_of_gt (by positivity : (0 : ℝ) < 1 + u ^ 2)]
    linarith
  exact (integrable_inv_one_add_sq.const_mul (|c ^ 2 - b ^ 2| / (m * m))).mono'
    (Continuous.aestronglyMeasurable (by
      exact (continuous_id.mul continuous_const).div
        ((continuous_pow 2 |>.add continuous_const).mul (continuous_pow 2 |>.add continuous_const))
        fun u => ne_of_gt (mul_pos (by positivity : 0 < u ^ 2 + b ^ 2) (by positivity : 0 < u ^ 2 + c ^ 2))))
    (Eventually.of_forall hdom)

theorem integral_odd_diff {b c : ℝ} :
    (∫ u : ℝ, (u / (u ^ 2 + b ^ 2) - u / (u ^ 2 + c ^ 2))) = 0 := by
  have hneg := MeasureTheory.integral_neg_eq_self
    (fun u : ℝ => u / (u ^ 2 + b ^ 2) - u / (u ^ 2 + c ^ 2)) (μ := volume)
  have hodd : (fun u : ℝ => (-u) / ((-u) ^ 2 + b ^ 2) - (-u) / ((-u) ^ 2 + c ^ 2)) =
      fun u => -(u / (u ^ 2 + b ^ 2) - u / (u ^ 2 + c ^ 2)) := by
    funext u; ring
  rw [hodd, integral_neg] at hneg
  linarith

/-! ### Part 2: The elementary rational pole-subtraction kernel `poleKernel` -/

/-- Simple-pole subtraction kernel `(z - p)⁻¹ - (z - p + i Λ)⁻¹` with residue `1` at `z = p`,
only other pole at `z = p - i Λ`, and `O(1 / |z|²)` decay at infinity. -/
noncomputable def poleKernel (p : ℂ) (Λ : ℝ) (z : ℂ) : ℂ :=
  (z - p)⁻¹ - (z - p + (Λ : ℂ) * I)⁻¹

theorem poleKernel_eq_div {p : ℂ} {Λ : ℝ} {z : ℂ}
    (h1 : z - p ≠ 0) (h2 : z - p + (Λ : ℂ) * I ≠ 0) :
    poleKernel p Λ z = ((Λ : ℂ) * I) / ((z - p) * (z - p + (Λ : ℂ) * I)) := by
  unfold poleKernel
  field_simp [h1, h2]

theorem integral_poleKernel_line (p : ℂ) (Λ y : ℝ)
    (hb : y - p.im ≠ 0) (hc : 0 < y - p.im + Λ) :
    (∫ x : ℝ, poleKernel p Λ ((x : ℂ) + (y : ℂ) * I)) =
      if y < p.im then (2 * Real.pi : ℂ) * I else 0 := by
  set β := y - p.im with hβ_def
  set γ := y - p.im + Λ with hγ_def
  have hγ_ne : γ ≠ 0 := ne_of_gt hc
  have htrans : (∫ x : ℝ, poleKernel p Λ ((x : ℂ) + (y : ℂ) * I)) =
      ∫ u : ℝ, ((u : ℂ) + (β : ℂ) * I)⁻¹ - ((u : ℂ) + (γ : ℂ) * I)⁻¹ := by
    rw [← MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x : ℝ => poleKernel p Λ ((x : ℂ) + (y : ℂ) * I)) p.re]
    congr 1; funext u
    unfold poleKernel
    have h1 : ((u + p.re : ℝ) : ℂ) + (y : ℂ) * I - p = (u : ℂ) + (β : ℂ) * I := by
      apply Complex.ext <;> simp [β]
    have h2 : ((u + p.re : ℝ) : ℂ) + (y : ℂ) * I - p + (Λ : ℂ) * I = (u : ℂ) + (γ : ℂ) * I := by
      apply Complex.ext <;> simp [γ]
    rw [h2, h1]
  rw [htrans]
  have hsplit : ∀ u : ℝ,
      ((u : ℂ) + (β : ℂ) * I)⁻¹ - ((u : ℂ) + (γ : ℂ) * I)⁻¹ =
        ((u / (u ^ 2 + β ^ 2) - u / (u ^ 2 + γ ^ 2) : ℝ) : ℂ) +
          I * (((γ / (u ^ 2 + γ ^ 2) - β / (u ^ 2 + β ^ 2) : ℝ) : ℂ)) := by
    intro u
    have h1 : (u : ℂ) + (β : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; exact hb this
    have h2 : (u : ℂ) + (γ : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; exact hγ_ne this
    have h3 : (u : ℂ) ^ 2 + (β : ℂ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < u ^ 2 + β ^ 2 := by positivity
      exact_mod_cast ne_of_gt this
    have h4 : (u : ℂ) ^ 2 + (γ : ℂ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < u ^ 2 + γ ^ 2 := by positivity
      exact_mod_cast ne_of_gt this
    have hr1 : ((u : ℂ) + (β : ℂ) * I)⁻¹ = ((u : ℂ) - (β : ℂ) * I) / ((u : ℂ) ^ 2 + (β : ℂ) ^ 2) := by
      rw [inv_eq_one_div, div_eq_div_iff h1 h3]
      linear_combination ((β : ℂ) ^ 2) * Complex.I_sq
    have hr2 : ((u : ℂ) + (γ : ℂ) * I)⁻¹ = ((u : ℂ) - (γ : ℂ) * I) / ((u : ℂ) ^ 2 + (γ : ℂ) ^ 2) := by
      rw [inv_eq_one_div, div_eq_div_iff h2 h4]
      linear_combination ((γ : ℂ) ^ 2) * Complex.I_sq
    rw [hr1, hr2]
    push_cast
    ring
  simp_rw [hsplit]
  have hint_re : Integrable (fun u : ℝ => ((u / (u ^ 2 + β ^ 2) - u / (u ^ 2 + γ ^ 2) : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_odd_diff hb hγ_ne)
  have hint_im : Integrable (fun u : ℝ =>
      I * ((γ / (u ^ 2 + γ ^ 2) - β / (u ^ 2 + β ^ 2) : ℝ) : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp ((integrable_div_sq_add_sq hγ_ne).sub (integrable_div_sq_add_sq hb))).const_mul I
  rw [integral_add hint_re hint_im, integral_const_mul]
  have hre0 : (∫ u : ℝ, ((u / (u ^ 2 + β ^ 2) - u / (u ^ 2 + γ ^ 2) : ℝ) : ℂ)) = 0 := by
    have := Complex.ofRealCLM.integral_comp_comm (integrable_odd_diff hb hγ_ne)
    simpa [integral_odd_diff] using this
  have him_val : (∫ u : ℝ, ((γ / (u ^ 2 + γ ^ 2) - β / (u ^ 2 + β ^ 2) : ℝ) : ℂ)) =
      (((∫ u : ℝ, γ / (u ^ 2 + γ ^ 2)) - ∫ u : ℝ, β / (u ^ 2 + β ^ 2) : ℝ) : ℂ) := by
    have hsub_int := (integrable_div_sq_add_sq hγ_ne).sub (integrable_div_sq_add_sq hb)
    have := Complex.ofRealCLM.integral_comp_comm hsub_int
    simpa [integral_sub (integrable_div_sq_add_sq hγ_ne) (integrable_div_sq_add_sq hb)] using this
  rw [hre0, zero_add, him_val, integral_div_sq_add_sq hc]
  by_cases hlt : y < p.im
  · rw [if_pos hlt]
    have hβ_neg : 0 < -β := by dsimp [β]; linarith
    have hneg_int : (∫ u : ℝ, β / (u ^ 2 + β ^ 2)) = -Real.pi := by
      have h1 : (fun u : ℝ => β / (u ^ 2 + β ^ 2)) = fun u => -((-β) / (u ^ 2 + (-β) ^ 2)) := by
        funext u; ring
      rw [h1, integral_neg, integral_div_sq_add_sq hβ_neg]
    rw [hneg_int, sub_neg_eq_add]
    push_cast; ring
  · rw [if_neg hlt]
    have hβ_pos : 0 < β := by
      have hle : p.im ≤ y := not_lt.mp hlt
      have hne : y ≠ p.im := fun h => hb (by dsimp [β]; linarith)
      exact sub_pos.mpr (lt_of_le_of_ne hle hne.symm)
    rw [integral_div_sq_add_sq hβ_pos, sub_self, Complex.ofReal_zero, mul_zero]

/-! ### Part 3: Pole-free horizontal contour shift via Cauchy-Goursat -/

/-- Pole-free horizontal contour shift: if `f : ℂ → ℂ` is holomorphic on an open set
containing the closed horizontal strip `{z | y₁ ≤ z.im ∧ z.im ≤ y₂}` (`y₁ ≤ y₂`) and
satisfies `‖f (x + i y)‖ ≤ C / (1 + x²)` uniformly on the strip, then
`∫_ℝ f(x + i y₁) dx = ∫_ℝ f(x + i y₂) dx`. -/
theorem horizontal_shift_holo {f : ℂ → ℂ} {y₁ y₂ C : ℝ} (hy : y₁ ≤ y₂)
    {U : Set ℂ} (_hU_open : IsOpen U) (hU_strip : {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂} ⊆ U)
    (hf : DifferentiableOn ℂ f U) (_hC : 0 ≤ C)
    (hbound : ∀ x y : ℝ, y₁ ≤ y → y ≤ y₂ → ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + x ^ 2)⁻¹) :
    (∫ x : ℝ, f ((x : ℂ) + (y₁ : ℂ) * I)) = ∫ x : ℝ, f ((x : ℂ) + (y₂ : ℂ) * I) := by
  have hint_line : ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ → Integrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume := by
    intro y hy1 hy2
    have hcont : Continuous fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I) := by
      refine ContinuousOn.comp_continuous hf.continuousOn
        (Complex.continuous_ofReal.add continuous_const) fun x => hU_strip ?_
      simp [hy1, hy2]
    exact (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => hbound x y hy1 hy2)
  have hrect : ∀ R : ℝ, 0 ≤ R →
      (∫ x in (-R)..R, f ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x in (-R)..R, f ((x : ℂ) + (y₂ : ℂ) * I)) =
        I * (∫ y in y₁..y₂, f ((-R : ℝ) + (y : ℂ) * I)) -
          I * (∫ y in y₁..y₂, f ((R : ℝ) + (y : ℂ) * I)) := by
    intro R _
    let z0 : ℂ := (-R : ℝ) + (y₁ : ℂ) * I
    let w0 : ℂ := (R : ℝ) + (y₂ : ℂ) * I
    have hsub : (uIcc z0.re w0.re ×ℂ uIcc z0.im w0.im) ⊆ U := by
      intro ζ hζ
      refine hU_strip ?_
      have him := hζ.2
      simp only [z0, w0, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_add] at him
      rwa [uIcc_of_le hy] at him
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z0 w0 (hf.mono hsub)
    simp only [z0, w0, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hcg
    linear_combination hcg
  have hlhs : Tendsto (fun R : ℝ =>
      (∫ x in (-R)..R, f ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x in (-R)..R, f ((x : ℂ) + (y₂ : ℂ) * I)))
      atTop (𝓝 ((∫ x : ℝ, f ((x : ℂ) + (y₁ : ℂ) * I)) - ∫ x : ℝ, f ((x : ℂ) + (y₂ : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral (hint_line y₁ le_rfl hy) tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral (hint_line y₂ hy le_rfl) tendsto_neg_atTop_atBot tendsto_id)
  have hrhs_side : ∀ s : ℝ, |s| = 1 →
      Tendsto (fun R : ℝ => I * (∫ y in y₁..y₂, f ((s * R : ℝ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    intro s hs
    have hnorm0 : Tendsto (fun R : ℝ => C * (1 + R ^ 2)⁻¹ * |y₂ - y₁|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => (1 + R ^ 2)⁻¹) atTop (𝓝 0) := by
        have hsq : Tendsto (fun R : ℝ => (1 : ℝ) + R ^ 2) atTop atTop :=
          Filter.Tendsto.add_atTop tendsto_const_nhds (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
        exact tendsto_inv_atTop_zero.comp hsq
      simpa using (h1.const_mul C).mul_const |y₂ - y₁|
    refine squeeze_zero_norm' ?_ hnorm0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := C * (1 + R ^ 2)⁻¹)
      (a := y₁) (b := y₂) (f := fun y : ℝ => f ((s * R : ℝ) + (y : ℂ) * I)) (fun y hy_mem => ?_)
    · exact hle
    · rw [uIoc_of_le hy] at hy_mem
      have hb := hbound (s * R) y hy_mem.1.le hy_mem.2
      have hsq : (s * R) ^ 2 = R ^ 2 := by
        rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul]
      rwa [hsq] at hb
  have hrhs : Tendsto (fun R : ℝ =>
      I * (∫ y in y₁..y₂, f ((-R : ℝ) + (y : ℂ) * I)) -
        I * (∫ y in y₁..y₂, f ((R : ℝ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    have h1 := hrhs_side (-1) (by norm_num)
    have h2 := hrhs_side 1 (by norm_num)
    have hsub := h1.sub h2
    simp only [neg_one_mul, one_mul, sub_self] at hsub
    exact hsub
  have heq0 : (∫ x : ℝ, f ((x : ℂ) + (y₁ : ℂ) * I)) - ∫ x : ℝ, f ((x : ℂ) + (y₂ : ℂ) * I) = 0 :=
    tendsto_nhds_unique hlhs (hrhs.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact (hrect R hR).symm))
  exact sub_eq_zero.mp heq0

/-! ### Part 4: Algebraic partial fraction decomposition -/

/-- Partial fraction decomposition for nonempty `P : Finset ℂ`:
`(∏_{p ∈ P} (z - p))⁻¹ = ∑_{p ∈ P} (∏_{q ∈ P.erase p} (p - q))⁻¹ * (z - p)⁻¹`. -/
theorem partial_fraction_finset (P : Finset ℂ) (hP : P.Nonempty) (z : ℂ) (hz : z ∉ P) :
    (∏ p ∈ P, (z - p))⁻¹ =
      ∑ p ∈ P, (∏ q ∈ P.erase p, (p - q))⁻¹ * (z - p)⁻¹ := by
  classical
  induction P using Finset.induction_on generalizing z with
  | empty => exact absurd hP Finset.not_nonempty_empty
  | insert a S ha ih =>
    by_cases hSe : S = ∅
    · subst hSe; simp
    · have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self a S)
      have hzS : z ∉ S := fun h => hz (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert ha, mul_inv, ih hS z hzS, Finset.mul_sum]
      have hsplit : ∀ p ∈ S,
          (z - a)⁻¹ * ((∏ q ∈ S.erase p, (p - q))⁻¹ * (z - p)⁻¹) =
            (∏ q ∈ (insert a S).erase p, (p - q))⁻¹ * (z - p)⁻¹ -
              ((∏ q ∈ S.erase p, (p - q))⁻¹ * (p - a)⁻¹) * (z - a)⁻¹ := by
        intro p hp
        have hpa : p ≠ a := fun h => ha (h ▸ hp)
        have hzp : z ≠ p := fun h => hzS (h ▸ hp)
        have her : (insert a S).erase p = insert a (S.erase p) := by
          ext q; simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hqp, rfl | hqS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hqp, hqS⟩
          · rintro (rfl | ⟨hqp, hqS⟩)
            · exact ⟨hpa.symm, Or.inl rfl⟩
            · exact ⟨hqp, Or.inr hqS⟩
        have ha_nmem : a ∉ S.erase p := fun h => ha (Finset.mem_of_mem_erase h)
        rw [her, Finset.prod_insert ha_nmem, mul_inv]
        have hfrac : (z - a)⁻¹ * (z - p)⁻¹ = (p - a)⁻¹ * ((z - p)⁻¹ - (z - a)⁻¹) := by
          field_simp [sub_ne_zero.mpr hza, sub_ne_zero.mpr hzp, sub_ne_zero.mpr hpa]; ring
        calc (z - a)⁻¹ * ((∏ q ∈ S.erase p, (p - q))⁻¹ * (z - p)⁻¹)
            = (∏ q ∈ S.erase p, (p - q))⁻¹ * ((z - a)⁻¹ * (z - p)⁻¹) := by ring
          _ = (∏ q ∈ S.erase p, (p - q))⁻¹ * ((p - a)⁻¹ * ((z - p)⁻¹ - (z - a)⁻¹)) := by rw [hfrac]
          _ = (p - a)⁻¹ * (∏ q ∈ S.erase p, (p - q))⁻¹ * (z - p)⁻¹ -
                (∏ q ∈ S.erase p, (p - q))⁻¹ * (p - a)⁻¹ * (z - a)⁻¹ := by ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_insert ha, Finset.erase_insert ha]
      have hcoeff_a : -(∑ p ∈ S, (∏ q ∈ S.erase p, (p - q))⁻¹ * (p - a)⁻¹) =
          (∏ p ∈ S, (a - p))⁻¹ := by
        rw [← Finset.sum_neg_distrib, ih hS a ha]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hneg : -(p - a) = a - p := by ring
        calc -((∏ q ∈ S.erase p, (p - q))⁻¹ * (p - a)⁻¹)
            = (∏ q ∈ S.erase p, (p - q))⁻¹ * (-(p - a)⁻¹) := by ring
          _ = (∏ q ∈ S.erase p, (p - q))⁻¹ * (-(p - a))⁻¹ := by rw [inv_neg]
          _ = (∏ q ∈ S.erase p, (p - q))⁻¹ * (a - p)⁻¹ := by rw [hneg]
      rw [sub_eq_add_neg, ← neg_mul, hcoeff_a, add_comm]

/-! ### Part 5: 1D horizontal contour shift with finitely many simple poles -/

/-- Horizontal contour shift across finitely many simple poles `P` strictly inside `(y₁, y₂)`:
`∫_ℝ H(x + i y₂) / ∏_{p ∈ P} (x + i y₂ - p) dx =
  ∫_ℝ H(x + i y₁) / ∏_{p ∈ P} (x + i y₁ - p) dx - 2πi ∑_{p ∈ P} H(p) / ∏_{q ∈ P \ {p}} (p - q)`. -/
theorem horizontal_shift_simple_poles {H : ℂ → ℂ} {y₁ y₂ C : ℝ} (hy : y₁ < y₂)
    (P : Finset ℂ) (hP : ∀ p ∈ P, y₁ < p.im ∧ p.im < y₂)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_strip : {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂} ⊆ U)
    (hH : DifferentiableOn ℂ H U) (hC : 0 ≤ C)
    (hbound : ∀ x y : ℝ, y₁ ≤ y → y ≤ y₂ → ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + x ^ 2)⁻¹) :
    (∫ x : ℝ, H ((x : ℂ) + (y₂ : ℂ) * I) / ∏ p ∈ P, (((x : ℂ) + (y₂ : ℂ) * I) - p)) =
      (∫ x : ℝ, H ((x : ℂ) + (y₁ : ℂ) * I) / ∏ p ∈ P, (((x : ℂ) + (y₁ : ℂ) * I) - p)) -
        (2 * Real.pi * I) * ∑ p ∈ P, H p / ∏ q ∈ P.erase p, (p - q) := by
  classical
  by_cases hPe : P = ∅
  · subst hPe
    simp only [Finset.prod_empty, div_one, Finset.sum_empty, mul_zero, sub_zero]
    exact (horizontal_shift_holo hy.le hU_open hU_strip hH hC hbound).symm
  have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPe
  let Λ : ℝ := y₂ - y₁ + 1
  have hΛ : 0 < Λ := by dsimp [Λ]; linarith
  let c : ℂ → ℂ := fun p => (∏ q ∈ P.erase p, (p - q))⁻¹
  let g : ℂ → ℂ := fun z =>
    ∑ p ∈ P, c p * (dslope H p z + H p * (z - p + (Λ : ℂ) * I)⁻¹)
  let U' : Set ℂ := U ∩ {z : ℂ | y₁ - 1 / 2 < z.im}
  have hU'_open : IsOpen U' :=
    hU_open.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hU'_strip : {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂} ⊆ U' := fun z hz =>
    ⟨hU_strip hz, by show y₁ - 1 / 2 < z.im; linarith [hz.1]⟩
  have hg_diff : DifferentiableOn ℂ g U' := by
    refine DifferentiableOn.sum fun p hp => ?_
    refine DifferentiableOn.mul (differentiableOn_const _) (DifferentiableOn.add ?_ ?_)
    · have hp_mem : U' ∈ 𝓝 p := hU'_open.mem_nhds (hU'_strip ⟨(hP p hp).1.le, (hP p hp).2.le⟩)
      exact (Complex.differentiableOn_dslope hp_mem).mpr (hH.mono inter_subset_left)
    · refine DifferentiableOn.mul (differentiableOn_const _) ?_
      refine DifferentiableOn.inv ((differentiableOn_id.sub (differentiableOn_const _)).add
        (differentiableOn_const _)) fun z hz h0 => ?_
      have him := congrArg Complex.im h0
      simp only [add_im, sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero, zero_im] at him
      have hp_hi := (hP p hp).2
      have hz_lo : y₁ - 1 / 2 < z.im := hz.2
      dsimp [Λ] at him
      linarith
  have hg_bound : ∃ Cg ≥ 0, ∀ x y : ℝ, y₁ ≤ y → y ≤ y₂ →
      ‖g ((x : ℂ) + (y : ℂ) * I)‖ ≤ Cg * (1 + x ^ 2)⁻¹ := by
    have hterm : ∀ p ∈ P, ∃ Cp ≥ 0, ∀ x y : ℝ, y₁ ≤ y → y ≤ y₂ →
        ‖c p * (dslope H p ((x : ℂ) + (y : ℂ) * I) +
          H p * (((x : ℂ) + (y : ℂ) * I) - p + (Λ : ℂ) * I)⁻¹)‖ ≤ Cp * (1 + x ^ 2)⁻¹ := by
      intro p hp
      let f_p : ℂ → ℂ := fun z => c p * (dslope H p z + H p * (z - p + (Λ : ℂ) * I)⁻¹)
      have hf_p_cont : ContinuousOn f_p U' := by
        have hp_mem : U' ∈ 𝓝 p := hU'_open.mem_nhds (hU'_strip ⟨(hP p hp).1.le, (hP p hp).2.le⟩)
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.add
          ((Complex.differentiableOn_dslope hp_mem).mpr (hH.mono inter_subset_left)).continuousOn ?_)
        refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
          fun z hz h0 => ?_
        have him := congrArg Complex.im h0
        simp only [add_im, sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
          add_zero, zero_im] at him
        have hz_lo : y₁ - 1 / 2 < z.im := hz.2
        have hp_hi := (hP p hp).2
        dsimp [Λ] at him; linarith
      let K : Set ℂ := (Icc (p.re - 1) (p.re + 1)) ×ℂ (Icc y₁ y₂)
      have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
      have hK_sub : K ⊆ U' := fun z hz => hU'_strip hz.2
      obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn (hf_p_cont.mono hK_sub)
      let M1 := max M0 0 * (1 + (|p.re| + 1) ^ 2)
      let M2 := ‖c p‖ * (C + ‖H p‖ * Λ * (3 + 2 * p.re ^ 2))
      refine ⟨max M1 M2, le_trans (by positivity : 0 ≤ M1) (le_max_left _ _), fun x y hy1 hy2 => ?_⟩
      by_cases hnear : |x - p.re| ≤ 1
      · have hmem : ((x : ℂ) + (y : ℂ) * I) ∈ K := by
          refine ⟨?_, ?_⟩
          · show ((x : ℂ) + (y : ℂ) * I).re ∈ Icc (p.re - 1) (p.re + 1)
            have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
            rw [hre, mem_Icc]; rw [abs_le] at hnear; constructor <;> linarith
          · show ((x : ℂ) + (y : ℂ) * I).im ∈ Icc y₁ y₂
            have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
            rw [him, mem_Icc]; exact ⟨hy1, hy2⟩
        have h1 : ‖f_p ((x : ℂ) + (y : ℂ) * I)‖ ≤ max M0 0 := (hM0 _ hmem).trans (le_max_left _ _)
        have hx_le : x ^ 2 ≤ (|p.re| + 1) ^ 2 := by
          have : |x| ≤ |p.re| + 1 := by
            calc |x| = |(x - p.re) + p.re| := by ring_nf
              _ ≤ |x - p.re| + |p.re| := abs_add_le _ _
              _ ≤ 1 + |p.re| := by linarith
              _ = |p.re| + 1 := by ring
          nlinarith [sq_abs x, abs_nonneg x, abs_nonneg p.re]
        have hden_pos : 0 < 1 + x ^ 2 := by positivity
        calc ‖f_p ((x : ℂ) + (y : ℂ) * I)‖
            ≤ max M0 0 := h1
          _ = (max M0 0 * (1 + x ^ 2)) * (1 + x ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hden_pos.ne', mul_one]
          _ ≤ M1 * (1 + x ^ 2)⁻¹ := by
              dsimp [M1]
              gcongr
          _ ≤ max M1 M2 * (1 + x ^ 2)⁻¹ := by
              gcongr; exact le_max_left _ _
      · push_neg at hnear
        let z : ℂ := (x : ℂ) + (y : ℂ) * I
        have hre_z : (z - p).re = x - p.re := by simp [z]
        have hzp_ge1 : 1 ≤ ‖z - p‖ := by
          calc (1 : ℝ) ≤ |x - p.re| := hnear.le
            _ = |(z - p).re| := by rw [hre_z]
            _ ≤ ‖z - p‖ := Complex.abs_re_le_norm _
        have hzp_ne : z ≠ p := by
          intro heq
          have : ‖z - p‖ = 0 := by rw [heq, sub_self, norm_zero]
          linarith
        have hzp2_ne : z - p + (Λ : ℂ) * I ≠ 0 := by
          intro h0
          have him := congrArg Complex.im h0
          simp only [z, add_im, sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add, zero_im] at him
          dsimp [Λ] at him; linarith [(hP p hp).2]
        have hident : dslope H p z + H p * (z - p + (Λ : ℂ) * I)⁻¹ =
            H z * (z - p)⁻¹ - H p * poleKernel p Λ z := by
          rw [dslope_of_ne H hzp_ne, slope_def_field, poleKernel]
          ring
        have hnorm_pk : ‖poleKernel p Λ z‖ ≤ Λ * (3 + 2 * p.re ^ 2) * (1 + x ^ 2)⁻¹ := by
          rw [poleKernel_eq_div (sub_ne_zero.mpr hzp_ne) hzp2_ne, norm_div, norm_mul, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ, Complex.norm_I, mul_one]
          have h1 : |x - p.re| ≤ ‖z - p‖ := by
            rw [← hre_z]; exact Complex.abs_re_le_norm _
          have h2 : |x - p.re| ≤ ‖z - p + (Λ : ℂ) * I‖ := by
            have hre2 : (z - p + (Λ : ℂ) * I).re = x - p.re := by simp [z]
            rw [← hre2]; exact Complex.abs_re_le_norm _
          have hsq_ge : (x - p.re) ^ 2 ≤ ‖z - p‖ * ‖z - p + (Λ : ℂ) * I‖ := by
            calc (x - p.re) ^ 2 = |x - p.re| * |x - p.re| := by rw [← sq, sq_abs]
              _ ≤ ‖z - p‖ * ‖z - p + (Λ : ℂ) * I‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
          have hquad : 1 + x ^ 2 ≤ (3 + 2 * p.re ^ 2) * (x - p.re) ^ 2 := by
            have h1' : 1 ≤ (x - p.re) ^ 2 := by nlinarith [sq_abs (x - p.re)]
            have h2' : x ^ 2 ≤ 2 * (x - p.re) ^ 2 + 2 * p.re ^ 2 := by nlinarith [sq_nonneg (x - 2 * p.re)]
            nlinarith [sq_nonneg p.re]
          have hpos_prod : 0 < ‖z - p‖ * ‖z - p + (Λ : ℂ) * I‖ :=
            lt_of_lt_of_le (by nlinarith [sq_abs (x - p.re)] : 0 < (x - p.re) ^ 2) hsq_ge
          have hgoal : Λ / (‖z - p‖ * ‖z - p + (Λ : ℂ) * I‖) ≤ Λ * (3 + 2 * p.re ^ 2) / (1 + x ^ 2) := by
            rw [div_le_div_iff₀ hpos_prod (by positivity)]
            calc Λ * (1 + x ^ 2) ≤ Λ * ((3 + 2 * p.re ^ 2) * (x - p.re) ^ 2) :=
                  mul_le_mul_of_nonneg_left hquad hΛ.le
              _ = Λ * (3 + 2 * p.re ^ 2) * (x - p.re) ^ 2 := by ring
              _ ≤ Λ * (3 + 2 * p.re ^ 2) * (‖z - p‖ * ‖z - p + (Λ : ℂ) * I‖) :=
                  mul_le_mul_of_nonneg_left hsq_ge (by positivity)
          rwa [div_eq_mul_inv] at hgoal
        have hHz : ‖H z * (z - p)⁻¹‖ ≤ C * (1 + x ^ 2)⁻¹ := by
          rw [norm_mul, norm_inv]
          have hinv1 : ‖z - p‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hzp_ge1
          calc ‖H z‖ * ‖z - p‖⁻¹ ≤ (C * (1 + x ^ 2)⁻¹) * 1 :=
                mul_le_mul (hbound x y hy1 hy2) hinv1 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
            _ = C * (1 + x ^ 2)⁻¹ := mul_one _
        calc ‖f_p z‖
            = ‖c p‖ * ‖H z * (z - p)⁻¹ - H p * poleKernel p Λ z‖ := by
                dsimp only [f_p]; rw [hident, norm_mul]
          _ ≤ ‖c p‖ * (‖H z * (z - p)⁻¹‖ + ‖H p‖ * ‖poleKernel p Λ z‖) := by
                gcongr
                calc ‖H z * (z - p)⁻¹ - H p * poleKernel p Λ z‖
                    ≤ ‖H z * (z - p)⁻¹‖ + ‖H p * poleKernel p Λ z‖ := norm_sub_le _ _
                  _ = ‖H z * (z - p)⁻¹‖ + ‖H p‖ * ‖poleKernel p Λ z‖ := by rw [norm_mul (H p)]
          _ ≤ ‖c p‖ * (C * (1 + x ^ 2)⁻¹ + ‖H p‖ * (Λ * (3 + 2 * p.re ^ 2) * (1 + x ^ 2)⁻¹)) := by
                gcongr
          _ = M2 * (1 + x ^ 2)⁻¹ := by dsimp [M2]; ring
          _ ≤ max M1 M2 * (1 + x ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
    choose Cp hCp_nn hCp_le using fun p : P => hterm p.1 p.2
    refine ⟨∑ p ∈ P.attach, Cp p, Finset.sum_nonneg fun p _ => hCp_nn p, fun x y hy1 hy2 => ?_⟩
    rw [Finset.sum_mul]
    have hattach : g ((x : ℂ) + (y : ℂ) * I) =
        ∑ p ∈ P.attach, c p.1 * (dslope H p.1 ((x : ℂ) + (y : ℂ) * I) +
          H p.1 * (((x : ℂ) + (y : ℂ) * I) - p.1 + (Λ : ℂ) * I)⁻¹) := by
      dsimp only [g]
      exact (Finset.sum_attach P fun p => c p * (dslope H p ((x : ℂ) + (y : ℂ) * I) +
        H p * (((x : ℂ) + (y : ℂ) * I) - p + (Λ : ℂ) * I)⁻¹)).symm
    calc ‖g ((x : ℂ) + (y : ℂ) * I)‖
        = ‖∑ p ∈ P.attach, c p.1 * (dslope H p.1 ((x : ℂ) + (y : ℂ) * I) +
            H p.1 * (((x : ℂ) + (y : ℂ) * I) - p.1 + (Λ : ℂ) * I)⁻¹)‖ := congrArg norm hattach
      _ ≤ ∑ p ∈ P.attach, ‖c p.1 * (dslope H p.1 ((x : ℂ) + (y : ℂ) * I) +
            H p.1 * (((x : ℂ) + (y : ℂ) * I) - p.1 + (Λ : ℂ) * I)⁻¹)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ P.attach, Cp p * (1 + x ^ 2)⁻¹ :=
            Finset.sum_le_sum fun p _ => hCp_le p x y hy1 hy2
  obtain ⟨Cg, hCg_nn, hCg⟩ := hg_bound
  have hg_shift := horizontal_shift_holo hy.le hU'_open hU'_strip hg_diff hCg_nn hCg
  have hg_on_line : ∀ (y : ℝ) (hy_out : ∀ p ∈ P, p.im ≠ y) (x : ℝ),
      g ((x : ℂ) + (y : ℂ) * I) =
        H ((x : ℂ) + (y : ℂ) * I) / (∏ p ∈ P, (((x : ℂ) + (y : ℂ) * I) - p)) -
          ∑ p ∈ P, (H p / ∏ q ∈ P.erase p, (p - q)) * poleKernel p Λ ((x : ℂ) + (y : ℂ) * I) := by
    intro y hy_out x
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hzP : z ∉ P := fun hmem => by
      have him : z.im = y := by simp [z]
      exact hy_out z hmem him
    have hpf := partial_fraction_finset P hPne z hzP
    have h1 : H z / (∏ p ∈ P, (z - p)) = ∑ p ∈ P, c p * (H z * (z - p)⁻¹) := by
      rw [div_eq_mul_inv, hpf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by dsimp [c]; ring
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hzp : z ≠ p := fun h => hzP (h ▸ hp)
    rw [dslope_of_ne H hzp, slope_def_field, poleKernel]
    dsimp [c]
    ring
  have hpk_int : ∀ (y : ℝ), y₁ ≤ y → y ≤ y₂ → (∀ p ∈ P, p.im ≠ y) →
      ∀ p ∈ P, Integrable (fun x : ℝ => (H p / ∏ q ∈ P.erase p, (p - q)) *
        poleKernel p Λ ((x : ℂ) + (y : ℂ) * I)) volume := by
    intro y hy1 hy2 hy_out p hp
    have hb : y - p.im ≠ 0 := sub_ne_zero.mpr (hy_out p hp).symm
    have hc : 0 < y - p.im + Λ := by dsimp [Λ]; linarith [(hP p hp).2]
    refine Integrable.const_mul ?_ _
    let δ : ℝ := min |y - p.im| (y - p.im + Λ)
    have hδ : 0 < δ := lt_min (abs_pos.mpr hb) hc
    have hcont : Continuous fun x : ℝ => poleKernel p Λ ((x : ℂ) + (y : ℂ) * I) := by
      unfold poleKernel
      refine Continuous.sub ?_ ?_
      · refine Continuous.inv₀ ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h0 => ?_
        have := congrArg Complex.im h0; simp at this; exact hb this
      · refine Continuous.inv₀ (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).add
          continuous_const) fun x h0 => ?_
        have := congrArg Complex.im h0; simp at this; linarith
    have hdom : ∀ x : ℝ, ‖poleKernel p Λ ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (Λ / δ) * (δ / ((x - p.re) ^ 2 + δ ^ 2)) := by
      intro x
      have hne1 : ((x : ℂ) + (y : ℂ) * I) - p ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; exact hb this
      have hne2 : ((x : ℂ) + (y : ℂ) * I) - p + (Λ : ℂ) * I ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      rw [poleKernel_eq_div hne1 hne2, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hΛ, Complex.norm_I, mul_one]
      have h1 : (x - p.re) ^ 2 + δ ^ 2 ≤ ‖((x : ℂ) + (y : ℂ) * I) - p‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, sub_im, add_im, mul_im, zero_add]
        have hδ1 : δ ≤ |y - p.im| := min_le_left _ _
        nlinarith [sq_abs (y - p.im)]
      have h2 : (x - p.re) ^ 2 + δ ^ 2 ≤ ‖((x : ℂ) + (y : ℂ) * I) - p + (Λ : ℂ) * I‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, add_im, sub_im, mul_im, zero_add]
        have hδ2 : δ ≤ y - p.im + Λ := min_le_right _ _
        nlinarith
      have hprod : (x - p.re) ^ 2 + δ ^ 2 ≤
          ‖((x : ℂ) + (y : ℂ) * I) - p‖ * ‖((x : ℂ) + (y : ℂ) * I) - p + (Λ : ℂ) * I‖ := by
        have hsq : ((x - p.re) ^ 2 + δ ^ 2) ^ 2 ≤
            (‖((x : ℂ) + (y : ℂ) * I) - p‖ * ‖((x : ℂ) + (y : ℂ) * I) - p + (Λ : ℂ) * I‖) ^ 2 := by
          rw [mul_pow, sq ((x - p.re) ^ 2 + δ ^ 2)]
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have halg : Λ / δ * (δ / ((x - p.re) ^ 2 + δ ^ 2)) = Λ / ((x - p.re) ^ 2 + δ ^ 2) := by
        field_simp [hδ.ne']
      rw [halg]
      exact div_le_div_of_nonneg_left hΛ.le (by positivity) hprod
    have hmp_sub : MeasurePreserving (fun x : ℝ => x - p.re) volume volume :=
      measurePreserving_sub_right volume p.re
    have hint_shift : Integrable (fun x : ℝ => (Λ / δ) * (δ / ((x - p.re) ^ 2 + δ ^ 2))) volume :=
      ((hmp_sub.integrable_comp_emb (Homeomorph.subRight p.re).measurableEmbedding).mpr
        (integrable_div_sq_add_sq hδ.ne')).const_mul (Λ / δ)
    exact hint_shift.mono' hcont.aestronglyMeasurable (Eventually.of_forall hdom)
  have hg_int : ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ → Integrable (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume := by
    intro y hy1 hy2
    have hcont : Continuous fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I) :=
      hg_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
        fun x => hU'_strip (by simp [hy1, hy2])
    exact (integrable_inv_one_add_sq.const_mul Cg).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => hCg x y hy1 hy2)
  have hy1_out : ∀ p ∈ P, p.im ≠ y₁ := fun p hp => ne_of_gt (hP p hp).1
  have hy2_out : ∀ p ∈ P, p.im ≠ y₂ := fun p hp => ne_of_lt (hP p hp).2
  have hF_int : ∀ (y : ℝ), y₁ ≤ y → y ≤ y₂ → (∀ p ∈ P, p.im ≠ y) →
      Integrable (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * I) /
        ∏ p ∈ P, (((x : ℂ) + (y : ℂ) * I) - p)) volume := by
    intro y hy1 hy2 hy_out
    have heq : (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * I) / ∏ p ∈ P, (((x : ℂ) + (y : ℂ) * I) - p)) =
        fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I) +
          ∑ p ∈ P, (H p / ∏ q ∈ P.erase p, (p - q)) * poleKernel p Λ ((x : ℂ) + (y : ℂ) * I) := by
      funext x; rw [hg_on_line y hy_out x]; ring
    rw [heq]
    exact (hg_int y hy1 hy2).add (integrable_finset_sum P fun p hp => hpk_int y hy1 hy2 hy_out p hp)
  have hg1 : (∫ x : ℝ, g ((x : ℂ) + (y₁ : ℂ) * I)) =
      (∫ x : ℝ, H ((x : ℂ) + (y₁ : ℂ) * I) / ∏ p ∈ P, (((x : ℂ) + (y₁ : ℂ) * I) - p)) -
        (2 * Real.pi * I) * ∑ p ∈ P, H p / ∏ q ∈ P.erase p, (p - q) := by
    simp_rw [hg_on_line y₁ hy1_out]
    rw [integral_sub (hF_int y₁ le_rfl hy.le hy1_out)
      (integrable_finset_sum P fun p hp => hpk_int y₁ le_rfl hy.le hy1_out p hp)]
    congr 1
    rw [integral_finset_sum P fun p hp => hpk_int y₁ le_rfl hy.le hy1_out p hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_const_mul,
      integral_poleKernel_line p Λ y₁ (sub_ne_zero.mpr (hy1_out p hp).symm)
        (by dsimp [Λ]; linarith [(hP p hp).2]),
      if_pos (hP p hp).1]
    ring
  have hg2 : (∫ x : ℝ, g ((x : ℂ) + (y₂ : ℂ) * I)) =
      ∫ x : ℝ, H ((x : ℂ) + (y₂ : ℂ) * I) / ∏ p ∈ P, (((x : ℂ) + (y₂ : ℂ) * I) - p) := by
    simp_rw [hg_on_line y₂ hy2_out]
    rw [integral_sub (hF_int y₂ hy.le le_rfl hy2_out)
      (integrable_finset_sum P fun p hp => hpk_int y₂ hy.le le_rfl hy2_out p hp)]
    have hsum0 : (∫ x : ℝ, ∑ p ∈ P, (H p / ∏ q ∈ P.erase p, (p - q)) *
        poleKernel p Λ ((x : ℂ) + (y₂ : ℂ) * I)) = 0 := by
      rw [integral_finset_sum P fun p hp => hpk_int y₂ hy.le le_rfl hy2_out p hp]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [integral_const_mul,
        integral_poleKernel_line p Λ y₂ (sub_ne_zero.mpr (hy2_out p hp).symm)
          (by dsimp [Λ]; linarith [(hP p hp).2]),
        if_neg (not_lt.mpr (hP p hp).2.le), mul_zero]
    rw [hsum0, sub_zero]
  rw [← hg2, ← hg_shift, hg1]

end MaYang.ContourShift1D
