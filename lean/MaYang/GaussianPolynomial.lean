import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Polynomial–Gaussian integrability and differentiation. -/
open MeasureTheory Polynomial
namespace MaYang.GaussianPolynomial

noncomputable def pg (b : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval x * Real.exp (-b * x^2)

theorem pg_integrable {b : ℝ} (hb : 0 < b) (p : ℝ[X]) : Integrable (pg b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : pg b (p+q) = pg b p + pg b q := by
      funext x
      simp [pg,add_mul]
    rw [he]
    exact hp.add hq
  | monomial n a =>
    have hs : -1 < (n:ℝ) := by
      have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith
    have hi := integrable_rpow_mul_exp_neg_mul_sq hb (s := (n:ℝ)) hs
    simp only [Real.rpow_natCast] at hi
    have he : pg b (monomial n a) = fun x => a * (x ^ n * Real.exp (-b * x ^ 2)) := by
      funext x
      simp [pg,Polynomial.eval_monomial,mul_assoc]
    rw [he]
    exact hi.const_mul a

theorem pg_mul (b c : ℝ) (p q : ℝ[X]) (x : ℝ) :
    pg b p x * pg c q x = pg (b+c) (p*q) x := by
  simp only [pg,Polynomial.eval_mul]
  rw [show -(b+c)*x^2 = -b*x^2 + -c*x^2 by ring, Real.exp_add]
  ring

theorem pg_continuous (b : ℝ) (p : ℝ[X]) : Continuous (pg b p) :=
  p.differentiable.continuous.mul (Real.continuous_exp.comp ((continuous_const : Continuous (fun _ : ℝ => -b)).mul (continuous_id.pow 2)))

theorem pg_memLp {b : ℝ} (hb : 0 < b) (p : ℝ[X]) : MemLp (pg b p) 2 volume := by
  apply (memLp_two_iff_integrable_sq (pg_continuous b p).aestronglyMeasurable).2
  simpa only [pow_two,pg_mul] using (pg_integrable (show 0 < b+b by linarith) (p*p))

noncomputable def dp (b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  derivative p - C (2*b) * X * p

theorem pg_hasDerivAt (b : ℝ) (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (pg b p) (pg b (dp b p) x) x := by
  have he := (((hasDerivAt_id x).pow 2).const_mul (-b)).exp
  have hh := (p.hasDerivAt x).mul he
  convert hh using 1
  simp only [pg,dp,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,id_eq,mul_one]
  ring

theorem pg_deriv (b : ℝ) (p : ℝ[X]) : deriv (pg b p) = pg b (dp b p) :=
  funext fun x => (pg_hasDerivAt b p x).deriv

theorem pg_xMul (b : ℝ) (p : ℝ[X]) (x : ℝ) : x * pg b p x = pg b (X*p) x := by
  simp [pg,mul_assoc]

end MaYang.GaussianPolynomial
