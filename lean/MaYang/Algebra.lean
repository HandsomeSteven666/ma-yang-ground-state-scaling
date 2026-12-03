import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite block-label calculations, not a spectral completeness statement. -/

namespace MaYang

section BlockLabels

variable {I K : Type*} [DecidableEq I] [DecidableEq K] [Fintype I] [Fintype K]

omit [DecidableEq K] [Fintype I] [Fintype K] in
/-- A configuration of cluster labels is unchanged by swapping equal labels. -/
theorem comp_swap_eq_of_same_label (label : I → K) {i j : I}
    (h : label i = label j) : label ∘ Equiv.swap i j = label := by
  funext x
  by_cases hx : x = i
  · subst x
    simpa [Function.comp_def] using h.symm
  by_cases hy : x = j
  · subst x
    simpa [Function.comp_def] using h
  simp [Function.comp_def, Equiv.swap_apply_of_ne_of_ne hx hy]

omit [DecidableEq K] [Fintype I] [Fintype K] in
/-- A coordinate in the signed block-label model vanishes if a same-color
transposition fixes that label configuration. -/
theorem coefficient_zero_of_monochromatic_collision
    (color : I → Bool) (v : (I → K) → ℂ)
    (alternating : ∀ p i j, i ≠ j → color i = color j →
      v (p ∘ Equiv.swap i j) = -v p)
    (p : I → K) {i j : I} (hne : i ≠ j)
    (hc : color i = color j) (hp : p i = p j) : v p = 0 := by
  have h := alternating p i j hne hc
  rw [comp_swap_eq_of_same_label p hp] at h
  linear_combination h / 2

def fiber (p : I → K) (k : K) : Finset I :=
  Finset.univ.filter (fun i => p i = k)

def minority (color : I → Bool) : Finset I :=
  Finset.univ.filter (fun i => color i = false)

omit [DecidableEq I] [Fintype K] in
theorem card_fiber_le_two
    (p : I → K) (c : I → Bool)
    (inj : ∀ ⦃i j⦄, p i = p j → c i = c j → i = j) (k : K) :
    (fiber p k).card ≤ 2 := by
  calc
    (fiber p k).card = ((fiber p k).image c).card := by
      symm
      apply Finset.card_image_iff.mpr
      intro i hi j hj hc
      exact inj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hc
    _ ≤ 2 := by
      have h := Finset.card_le_card (Finset.subset_univ ((fiber p k).image c))
      change _ ≤ Fintype.card Bool at h
      simpa using h

theorem doubleton_fibers_le_minority
    (p : I → K) (c : I → Bool)
    (inj : ∀ ⦃i j⦄, p i = p j → c i = c j → i = j) :
    (Finset.univ.filter (fun k => (fiber p k).card = 2)).card ≤ (minority c).card := by
  calc
    _ ≤ ((minority c).image p).card := by
      apply Finset.card_le_card
      intro k hk
      have hcard := (Finset.mem_filter.mp hk).2
      obtain ⟨i, j, hne, hij⟩ := Finset.card_eq_two.mp hcard
      have hi : p i = k := (Finset.mem_filter.mp (show i ∈ fiber p k by simp [hij])).2
      have hj : p j = k := (Finset.mem_filter.mp (show j ∈ fiber p k by simp [hij])).2
      have hcol : c i ≠ c j := fun h => hne (inj (hi.trans hj.symm) h)
      by_cases h : c i = false
      · exact Finset.mem_image.mpr ⟨i, by simp [minority, h], hi⟩
      · have hjc : c j = false := by cases hci : c i <;> cases hcj : c j <;> simp_all
        exact Finset.mem_image.mpr ⟨j, by simp [minority, hjc], hj⟩
    _ ≤ _ := Finset.card_image_le

/-- The full finite block-type exclusion for a nonzero coefficient. -/
theorem surviving_configuration
    (color : I → Bool) (v : (I → K) → ℂ)
    (alternating : ∀ p i j, i ≠ j → color i = color j →
      v (p ∘ Equiv.swap i j) = -v p)
    (p : I → K) (hp : v p ≠ 0) :
    (∀ k, (fiber p k).card ≤ 2) ∧
      (Finset.univ.filter (fun k => (fiber p k).card = 2)).card ≤ (minority color).card := by
  have hinj : ∀ ⦃i j⦄, p i = p j → color i = color j → i = j := by
    intro i j hl hc
    by_contra h
    exact hp (coefficient_zero_of_monochromatic_collision color v alternating p h hc hl)
  exact ⟨fun k => card_fiber_le_two p color hinj k, doubleton_fibers_le_minority p color hinj⟩

end BlockLabels

/-- The energy inequality for a fixed list of singles and pairs. It does not assert
that all physical spectral fibers have this form. -/
theorem cluster_energy_lower (a kinetic : ℝ) (ht : 0 ≤ kinetic)
    (pairs m : ℕ) (hp : pairs ≤ m) :
    -(a ^ 2 * (m : ℝ) / 4) ≤ kinetic - a ^ 2 * (pairs : ℝ) / 4 := by
  have h : (pairs : ℝ) ≤ (m : ℝ) := by exact_mod_cast hp
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  linarith

/-- Abstract algebraic equivalence, with the zero-minority boundary included. -/
theorem sharp_bound_equivalent (T D m : ℝ) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hm : 0 ≤ m) (hzero : m = 0 → D = 0) :
    (∀ a : ℝ, 0 ≤ a → T - a * D ≥ -(a ^ 2 * m / 4)) ↔ D ^ 2 ≤ m * T := by
  by_cases h : m = 0
  · subst m
    have hz := hzero rfl
    simp [hz, hT]
  have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm h)
  constructor
  · intro H
    have H' := H (2 * D / m) (by positivity)
    have heq : (2 * D / m) ^ 2 * m / 4 = D ^ 2 / m := by
      field_simp
      ring
    have heq' : (2 * D / m) * D = 2 * (D ^ 2 / m) := by ring
    rw [heq, heq'] at H'
    exact (div_le_iff₀ hm').mp (by linarith : D ^ 2 / m ≤ T) |>.trans_eq (mul_comm _ _)
  · intro H a ha
    have hsq := sq_nonneg (a * m / 2 - D)
    have hh : 0 ≤ m * (T - a * D + a ^ 2 * m / 4) := by nlinarith
    have hz : 0 ≤ T - a * D + a ^ 2 * m / 4 := nonneg_of_mul_nonneg_right hh hm'
    linarith

/-- The free harmonic-oscillator filling sum, using the original 1/2 convention. -/
theorem oscillator_filling_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 1 / 2)) = (n : ℝ)^2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The finite spin-filling energy after scaling by the number of particles squared.
Here n and m are the two occupation counts. -/
theorem free_scaled_value (n m : ℕ) (h : 0 < n + m) :
    (((n : ℝ)^2 + (m : ℝ)^2) / 2) / ((n : ℝ) + m)^2 =
      1 / 4 + (((n : ℝ) - m) / (2 * ((n : ℝ) + m)))^2 := by
  have hn : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by exact_mod_cast h
  have hne : (n : ℝ) + (m : ℝ) ≠ 0 := ne_of_gt hn
  field_simp
  ring

end MaYang
