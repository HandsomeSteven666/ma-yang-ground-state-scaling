import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Sqrt

/-! Polynomial identity supplying the free oscillator pointwise equation.
The pinned Mathlib already contains the probabilists' Hermite polynomials. -/

namespace MaYang.HermitePolynomial
open Polynomial

theorem hermite_differential (n : ℕ) :
    derivative (derivative (hermite n)) =
      X * derivative (hermite n) - (n : ℤ[X]) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : derivative (hermite (n+1)) = (((n+1 : ℕ)) : ℤ[X]) * hermite n := by
      rw [hermite_succ, derivative_sub, derivative_mul, derivative_X, one_mul, ih, Nat.cast_succ]
      ring
    rw [h, derivative_natCast_mul, hermite_succ]
    push_cast
    ring

theorem hermite_lowering (n : ℕ) :
    derivative (hermite (n+1)) = (n+1 : ℤ[X]) * hermite n := by
  rw [hermite_succ, derivative_sub, derivative_mul, derivative_X, one_mul,
    hermite_differential]
  ring

private noncomputable def q (n : ℕ) (x : ℝ) : ℝ :=
  aeval (Real.sqrt 2 * x) (hermite n)

private noncomputable def qd (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * aeval (Real.sqrt 2 * x) (derivative (hermite n))

private noncomputable def qdd (n : ℕ) (x : ℝ) : ℝ :=
  2 * aeval (Real.sqrt 2 * x) (derivative (derivative (hermite n)))

private theorem q_deriv (n : ℕ) (x : ℝ) : HasDerivAt (q n) (qd n x) x := by
  have h := ((hermite n).hasDerivAt_aeval (Real.sqrt 2 * x)).comp x
      ((hasDerivAt_id x).const_mul (Real.sqrt 2))
  convert h using 1
  simp only [qd,mul_one]
  ring

private theorem qd_deriv (n : ℕ) (x : ℝ) : HasDerivAt (qd n) (qdd n x) x := by
  have h := (((derivative (hermite n)).hasDerivAt_aeval (Real.sqrt 2 * x)).comp x
    ((hasDerivAt_id x).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2)
  convert h using 1
  simp only [qdd,mul_one]
  let A : ℝ := aeval (Real.sqrt 2 * x) (derivative (derivative (hermite n)))
  change 2*A = Real.sqrt 2 * (A * Real.sqrt 2)
  calc
    _ = (Real.sqrt 2)^2 * A := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    _ = _ := by ring

private theorem q_ode (n : ℕ) (x : ℝ) : qdd n x = 2*x*qd n x - 2*n*q n x := by
  simp only [q,qd,qdd,hermite_differential,map_sub,map_mul,aeval_X,map_natCast]
  ring

private noncomputable def g (x : ℝ) : ℝ := Real.exp (-(x^2/2))

private theorem g_deriv (x : ℝ) : HasDerivAt g (-x*g x) x := by
  have h := (((hasDerivAt_id x).pow 2).div_const 2).neg.exp
  convert h using 1
  simp [g]
  ring

/-- Unnormalized single-particle mode for the original kinetic factor 1/2
and trap x²/2; no spectral completeness claim. -/
noncomputable def mode (n : ℕ) (x : ℝ) : ℝ := q n x * g x

private theorem mode_d (n : ℕ) (x : ℝ) :
    HasDerivAt (mode n) ((qd n x - x*q n x)*g x) x := by
  convert (q_deriv n x).mul (g_deriv x) using 1
  ring

theorem mode_oscillator (n : ℕ) (x : ℝ) :
    -(1/2 : ℝ) * deriv (deriv (mode n)) x + (x^2/2)*mode n x =
      ((n : ℝ)+1/2) * mode n x := by
  have h₀ : deriv (mode n) = fun y => (qd n y - y*q n y)*g y :=
    funext fun y => (mode_d n y).deriv
  have h₁ := ((qd_deriv n x).sub ((hasDerivAt_id x).mul (q_deriv n x))).mul (g_deriv x)
  simp only [id_eq,one_mul] at h₁
  rw [h₀,h₁.deriv]
  simp only [mode,id_eq,one_mul,q_ode]
  ring

theorem mode_explicit (n : ℕ) (x : ℝ) :
    mode n x = aeval (Real.sqrt 2 * x) (hermite n) * Real.exp (-(x^2/2)) := rfl

end MaYang.HermitePolynomial
