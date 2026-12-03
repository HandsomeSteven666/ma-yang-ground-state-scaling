import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! Algebraic checks for the contact measure convention. These are not a
change-of-variables or Sobolev trace theorem. -/

namespace MaYang.ContactCoordinates

noncomputable def centerRelative (x : ℝ × ℝ) : ℝ × ℝ :=
  ((x.1 + x.2) / 2, x.1 - x.2)

noncomputable def particles (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2 / 2, p.1 - p.2 / 2)

theorem particles_centerRelative (x : ℝ × ℝ) :
    particles (centerRelative x) = x := by
  apply Prod.ext <;> dsimp [particles, centerRelative] <;> ring

theorem centerRelative_particles (p : ℝ × ℝ) :
    centerRelative (particles p) = p := by
  apply Prod.ext <;> dsimp [particles, centerRelative] <;> ring

/-- The absolute determinant of the forward derivative in (center, relative)
coordinates. In particular there is no extra factor in the product measure. -/
theorem contact_jacobian : |(1 / 2 : ℝ) * (-1) - (1 / 2) * 1| = 1 := by
  norm_num

theorem on_collision (c : ℝ) : particles (c, 0) = (c, c) := by
  simp [particles]

/-- For substituted derivatives a=∂c and b=∂r the kinetic coefficient of
the relative derivative is 1, and of the center derivative is 1/4. -/
theorem kinetic_coefficients (a b : ℂ) :
    (Complex.normSq (a / 2 + b) + Complex.normSq (a / 2 - b)) / 2
      = Complex.normSq a / 4 + Complex.normSq b := by
  simp [Complex.normSq_apply, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
  ring

end MaYang.ContactCoordinates
