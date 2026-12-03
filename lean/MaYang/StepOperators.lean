import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Basic

/-! Rank-two cancellation for the actual strict step/reflection operators.
This module proves pointwise identities, not closed-operator identities. -/

namespace MaYang.StepOperators

variable {X : Type*} [LinearOrder X]

def A (f : X → X → X → ℂ) (x y z : X) : ℂ :=
  if x < y then f y x z else 0

def B (f : X → X → X → ℂ) (x y z : X) : ℂ :=
  if y < z then f x z y else 0

def C (f : X → X → X → ℂ) (x y z : X) : ℂ :=
  if x < z then f z y x else 0

theorem nilpotent_A (f : X → X → X → ℂ) (x y z : X) : A (A f) x y z = 0 := by
  by_cases h : x < y
  · simp [A, h, not_lt_of_ge (le_of_lt h)]
  · simp [A, h]

theorem nilpotent_B (f : X → X → X → ℂ) (x y z : X) : B (B f) x y z = 0 := by
  by_cases h : y < z
  · simp [B, h, not_lt_of_ge (le_of_lt h)]
  · simp [B, h]

theorem nilpotent_C (f : X → X → X → ℂ) (x y z : X) : C (C f) x y z = 0 := by
  by_cases h : x < z
  · simp [C, h, not_lt_of_ge (le_of_lt h)]
  · simp [C, h]

/-- The two oriented three-cycle cancellations in Appendix F.3.1.
Distinct coordinates are the no-collision condition, not any premise on a
wavefunction. -/
theorem mixed_identities (f : X → X → X → ℂ) (x y z : X)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    C (A f) x y z + B (C f) x y z = A (B f) x y z ∧
    A (C f) x y z + C (B f) x y z = B (A f) x y z := by
  rcases lt_or_gt_of_ne hxy with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hyz with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hxz with h₃ | h₃
  all_goals first
  | exact (lt_asymm (lt_trans h₁ h₂) h₃).elim
  | exact (lt_asymm (lt_trans h₂ h₁) h₃).elim
  | simp [A, B, C, h₁, h₂, h₃, not_lt_of_ge (le_of_lt h₁),
          not_lt_of_ge (le_of_lt h₂), not_lt_of_ge (le_of_lt h₃)]

/-- The local contribution to the commutator and to the sum of squares,
after the three nilpotent diagonal terms have been removed. -/
theorem local_cancellations (f : X → X → X → ℂ) (x y z : X)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (A (B f) x y z - B (A f) x y z) +
      (A (C f) x y z - C (A f) x y z) +
      (C (B f) x y z - B (C f) x y z) = 0 ∧
    A (C f) x y z + C (A f) x y z -
      A (B f) x y z - B (A f) x y z +
      B (C f) x y z + C (B f) x y z = 0 := by
  obtain ⟨h₁, h₂⟩ := mixed_identities f x y z hxy hyz hxz
  rw [← h₁, ← h₂]
  constructor <;> ring

/-- The strict-indicator calculus really must discard collision walls:
the first local commutator is not zero at every point. -/
theorem collision_commutator_nonzero :
    let f : ℕ → ℕ → ℕ → ℂ := fun _ _ _ => 1
    (A (B f) 0 0 1 - B (A f) 0 0 1) +
      (A (C f) 0 0 1 - C (A f) 0 0 1) +
      (C (B f) 0 0 1 - B (C f) 0 0 1) = -1 := by
  norm_num [A, B, C]

section Coordinates

variable {I : Type*} [DecidableEq I]

def step (i j : I) (f : (I → X) → ℂ) (x : I → X) : ℂ :=
  if x i < x j then f (x ∘ Equiv.swap i j) else 0

theorem step_square_zero (i j : I) (f : (I → X) → ℂ) (x : I → X) :
    step i j (step i j f) x = 0 := by
  by_cases h : x i < x j
  · simp [step, h, not_lt_of_ge (le_of_lt h)]
  · simp [step, h]

/-- Disjoint transpositions commute, and preserve the other's step flag. -/
theorem step_commute_disjoint {i j l m : I}
    (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m)
    (f : (I → X) → ℂ) (x : I → X) :
    step i j (step l m f) x = step l m (step i j f) x := by
  have hcomp : ((x ∘ Equiv.swap i j) ∘ Equiv.swap l m) =
      ((x ∘ Equiv.swap l m) ∘ Equiv.swap i j) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [Equiv.swap_apply_of_ne_of_ne hil him, Equiv.swap_apply_of_ne_of_ne hjl hjm]
    by_cases hkj : k = j
    · subst k
      simp [Equiv.swap_apply_of_ne_of_ne hil him, Equiv.swap_apply_of_ne_of_ne hjl hjm]
    by_cases hkl : k = l
    · subst k
      simp [Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,
        Equiv.swap_apply_of_ne_of_ne him.symm hjm.symm]
    by_cases hkm : k = m
    · subst k
      simp [Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,
        Equiv.swap_apply_of_ne_of_ne him.symm hjm.symm]
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hkl hkm]
  simp only [step, Function.comp_apply (f := x),
    Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,
    Equiv.swap_apply_of_ne_of_ne him.symm hjm.symm,
    Equiv.swap_apply_of_ne_of_ne hil him, Equiv.swap_apply_of_ne_of_ne hjl hjm]
  rw [hcomp]
  split <;> split <;> simp_all

end Coordinates

end MaYang.StepOperators
