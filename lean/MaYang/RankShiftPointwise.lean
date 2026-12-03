import MaYang.RankShiftDrift

/-! Global pointwise and measurable controls, including the arbitrary
totalized definition on collision diagonals. -/
open MeasureTheory
open scoped BigOperators
namespace MaYang.RankShiftPointwise
open RankShiftDrift ManyBodyCoordinates HardCoreDrift
variable {N : ℕ}

theorem cast_rank_sum (x : Cartesian N) (i : Fin N) :
    (rank x i : ℝ) = ∑ j : Fin N, if x j < x i then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp [rank]

theorem measurable_rank (i : Fin N) :
    Measurable (fun x : Cartesian N => (rank x i : ℝ)) := by
  simp_rw [cast_rank_sum]
  classical
  exact Finset.measurable_sum _ (fun j _ => Measurable.ite
    (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
    measurable_const measurable_const)

theorem measurable_shifted (e : ℝ) (i : Fin N) :
    Measurable (fun x : Cartesian N => shifted e x i) := by
  unfold shifted shift
  exact (measurable_pi_apply i).add (measurable_const.mul ((measurable_rank i).sub measurable_const))

theorem measurable_scaled_shifted_drift (e α : ℝ) (i : Fin N) :
    Measurable (fun x : Cartesian N => scaledDrift α (shifted e x) i) := by
  unfold scaledDrift logGap invGap
  exact (measurable_const.mul (measurable_shifted e i)).sub
    (Finset.measurable_sum _ (fun j _ => ((measurable_shifted e i).sub
      (measurable_shifted e j)).inv))

theorem shifted_abs_invGap_le (e : ℝ) (he : 0<e) (x : Cartesian N) (i j : Fin N) :
    |invGap (shifted e x) i j| ≤ e⁻¹ := by
  rcases lt_trichotomy (x i) (x j) with h | h | h
  · have hgap := shifted_gap e he x h
    unfold invGap
    have hn : shifted e x i - shifted e x j ≤ 0 := by linarith
    rw [abs_inv,abs_of_nonpos hn]
    exact (inv_le_inv₀ (by linarith : 0 < -(shifted e x i - shifted e x j)) he).2 (by linarith)
  · have hr : rank x i = rank x j := by unfold rank; rw [h]
    simp [invGap,shifted,shift,h,hr,inv_nonneg.mpr he.le]
  · have hgap := shifted_gap e he x h
    unfold invGap
    have hp : 0 < shifted e x i - shifted e x j := he.trans_le hgap
    rw [abs_inv,abs_of_pos hp]
    exact (inv_le_inv₀ hp he).2 hgap

theorem abs_shift_le (e : ℝ) (he : 0<e) (x : Cartesian N) (i : Fin N) :
    |shift e x i| ≤ e*(N:ℝ) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (Nat.one_le_of_lt i.isLt)
  have hR : (rank x i:ℝ) ≤ N := by exact_mod_cast (rank_lt x i).le
  unfold shift
  rw [abs_mul,abs_of_pos he]
  apply mul_le_mul_of_nonneg_left _ he.le
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (rank x i)],by linarith⟩

theorem abs_scaled_shifted_drift_le (α e : ℝ) (he : 0<e)
    (x : Cartesian N) (i : Fin N) :
    |scaledDrift α (shifted e x) i| ≤ |α| * (|x i|+e*(N:ℝ))+(N:ℝ)*e⁻¹ := by
  unfold scaledDrift logGap
  calc
    _ ≤ |α * shifted e x i| + |∑ j, invGap (shifted e x) i j| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (abs_add_le _ _).trans (add_le_add_left (abs_shift_le e he x i) _)
      · calc
          _ ≤ ∑ j, |invGap (shifted e x) i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin N, e⁻¹ := Finset.sum_le_sum (fun j _ => shifted_abs_invGap_le e he x i j)
          _ = _ := by simp [nsmul_eq_mul]

theorem measurable_scaledDiag (e α : ℝ) (i : Fin N) :
    Measurable (fun x : Cartesian N => scaledDiag α (shifted e x) i) := by
  unfold scaledDiag invGap
  exact measurable_const.add (Finset.measurable_sum _ (fun j _ =>
    (((measurable_shifted e i).sub (measurable_shifted e j)).inv).pow_const _))

theorem abs_scaledDiag_le (e α : ℝ) (he : 0<e) (x : Cartesian N) (i : Fin N) :
    |scaledDiag α (shifted e x) i| ≤ |α| + (N:ℝ)*(e⁻¹)^2 := by
  unfold scaledDiag
  refine (abs_add_le _ _).trans ?_
  have hn : 0 ≤ ∑ j, (invGap (shifted e x) i j)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [abs_of_nonneg hn]
  apply add_le_add_left
  calc
    _ ≤ ∑ _j : Fin N, (e⁻¹)^2 := by
      apply Finset.sum_le_sum
      intro j _
      have H := shifted_abs_invGap_le e he x i j
      rw [← sq_abs (invGap (shifted e x) i j)]
      exact pow_le_pow_left₀ (abs_nonneg _) H _
    _ = _ := by simp [nsmul_eq_mul]

end MaYang.RankShiftPointwise
