import MaYang.RankShiftDrift
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Pointwise integration-by-parts bookkeeping for the drift square. -/
open scoped InnerProductSpace Topology
open Filter
namespace MaYang.RankShiftSquare

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_sq_derivative {f : ℝ → H} {f' : H} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => ‖f t‖^2) (2 * ⟪f', f x⟫_ℝ) x := by
  have h := hf.inner ℝ hf
  simpa only [real_inner_self_eq_norm_sq, real_inner_comm (f x) f', two_mul] using h

theorem square_lower_pointwise {v f' : H} {D B B' : ℝ}
    (hB : D = B' * ‖v‖^2 + B * (2 * ⟪f', v⟫_ℝ)) :
    (B'-B^2)*‖v‖^2 - D ≤ ‖f'‖^2 := by
  rw [hB]
  have h := sq_nonneg ‖f' + B • v‖
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  nlinarith only [h]

omit [InnerProductSpace ℝ H] in
theorem wall_weighted_jump_lower {e Bl Br : ℝ} (h : -(2/e) ≤ Br-Bl) (v : H) :
    -(2/e)*‖v‖^2 ≤ Br*‖v‖^2-Bl*‖v‖^2 := by
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem weighted_drift_hasDerivAt {f : ℝ → H} {B : ℝ → ℝ}
    {x B' : ℝ} {f' : H} (hf : HasDerivAt f f' x) (hB : HasDerivAt B B' x) :
    HasDerivAt (fun t => B t * ‖f t‖^2)
      (B' * ‖f x‖^2 + B x * (2 * ⟪f', f x⟫_ℝ)) x := by
  exact hB.mul (norm_sq_derivative hf)

end MaYang.RankShiftSquare
