import MaYang.MollifierError

/-! Pointwise uniform bounds for a single physical smoothing operator. -/
open MeasureTheory Set Filter
open scoped BigOperators ContDiff
namespace MaYang.MollifierEquicont
open ManyBodyCoordinates PhysicalMollifier MollifierLtwo SmoothShift CartesianWeakGraph
variable {N : ℕ}

private theorem pair_sq_le {v u : Cartesian N → ℂ}
    (hv : MemLp v 2 volume) (hu : MemLp u 2 volume) :
    ‖∫ z, v z * u z‖^2 ≤ (∫ z, ‖v z‖^2) * ∫ z, ‖u z‖^2 := by
  have hv' : MemLp v (ENNReal.ofReal 2) volume := by simpa using hv
  have hu' : MemLp u (ENNReal.ofReal 2) volume := by simpa using hu
  have H := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hv' hu'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at H
  have h := (norm_integral_le_integral_norm (μ := volume) (fun z => v z*u z)).trans
    (by simpa only [norm_mul] using H)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
    (by rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
       Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])

noncomputable def complexKernel (R : ℝ) (z : Cartesian N) : ℂ := (kernel R z : ℂ)

private theorem ck_C1 (R : ℝ) : ContDiff ℝ 1 (complexKernel (N := N) R) :=
  Complex.ofRealCLM.contDiff.comp ((kernel_smooth R).of_le (by norm_num))

private theorem ck_compact {R : ℝ} (hR : R ≠ 0) : HasCompactSupport (complexKernel (N := N) R) :=
  (kernel_compact hR).comp_left (g := Complex.ofReal) (by simp)

private theorem ck_translate_mem {R : ℝ} (hR : R ≠ 0) (x : Cartesian N) :
    MemLp (fun z => complexKernel R (x-z)) 2 volume :=
  ((ck_C1 R).continuous.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
    ((ck_compact hR).comp_homeomorph (Homeomorph.subLeft x))

private theorem smooth_product (R : ℝ) (u : Cartesian N → ℂ) (x : Cartesian N) :
    smooth R u x = ∫ z, complexKernel R (x-z) * u z := by
  rw [smooth_apply_swap]
  simp only [complexKernel,Complex.real_smul]

theorem smooth_point_sq_le {R : ℝ} (hR : R ≠ 0) (u : Ltwo N) (x : Cartesian N) :
    ‖smooth R u x‖^2 ≤ (∫ z : Cartesian N, ‖kernel R z‖^2) * ‖u‖^2 := by
  rw [smooth_product,norm_sq_integral]
  refine (pair_sq_le (ck_translate_mem hR x) (Lp.memLp u)).trans_eq ?_
  rw [integral_sub_left_eq_self (fun z : Cartesian N => ‖complexKernel R z‖^2) volume x]
  simp only [complexKernel,Complex.norm_real]

theorem smooth_difference_sq_le {R : ℝ} (hR : R ≠ 0) (u : Ltwo N) (x y : Cartesian N) :
    ‖smooth R u y-smooth R u x‖^2 ≤
      ((N : ℝ) * ‖y-x‖^2) *
        (∑ i, ∫ z, ‖fderiv ℝ (complexKernel (N := N) R) z (Pi.single i 1)‖^2) * ‖u‖^2 := by
  let v := fun z => complexKernel R (y-z) - complexKernel R (x-z)
  have hx := ck_translate_mem hR x
  have hy := ck_translate_mem hR y
  have hsum : smooth R u y-smooth R u x = ∫ z, v z * u z := by
    rw [smooth_product,smooth_product]
    simp only [v,sub_mul]
    exact (integral_sub (hy.integrable_mul (Lp.memLp u)) (hx.integrable_mul (Lp.memLp u))).symm
  rw [hsum]
  have H := pair_sq_le (show MemLp v 2 volume from hy.sub hx) (Lp.memLp u)
  rw [← norm_sq_integral] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hW (z : Cartesian N) : v z = complexKernel R ((x-z)+(y-x))-complexKernel R (x-z) := by
    have e : y-z = (x-z)+(y-x) := by abel
    simp only [v,← e]
  simp_rw [hW]
  rw [integral_sub_left_eq_self (fun z : Cartesian N => ‖complexKernel R (z+(y-x))-complexKernel R z‖^2) volume x]
  exact compact_energy_shift (ck_C1 R) (ck_compact hR) (y-x)

/-- A single common enlarged box, on actual a.e. classes. -/
theorem smooth_zero_outside_box {R A : ℝ} (hR : 0 < R) (u : Ltwo N)
    (hu : ∀ᵐ z : Cartesian N ∂volume, A < ‖z‖ → u z = 0)
    (x : Cartesian N) (hx : A + 2*R < ‖x‖) : smooth R u x = 0 := by
  rw [smooth_apply_swap]
  calc
    _ = ∫ _ : Cartesian N, (0:ℂ) := by
      apply integral_congr_ae
      filter_upwards [hu] with z hz
      by_cases hk : kernel R (x-z) = 0
      · simp [hk]
      have hn := kernel_norm_le hR hk
      have he := norm_add_le (x-z) z
      rw [sub_add_cancel] at he
      rw [hz (by linarith),smul_zero]
    _ = 0 := integral_zero _ _


theorem smooth_uniform_control {R : ℝ} (hR : R ≠ 0) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      (∀ (u : Ltwo N) (x : Cartesian N), ‖smooth R u x‖ ≤ B * ‖u‖) ∧
      (∀ (u : Ltwo N) (x y : Cartesian N),
        ‖smooth R u y - smooth R u x‖ ≤ L * ‖u‖ * ‖y-x‖) := by
  let B := ∫ z : Cartesian N, ‖kernel R z‖^2
  let L := (N : ℝ) *
    ∑ i, ∫ z, ‖fderiv ℝ (complexKernel (N := N) R) z (Pi.single i 1)‖^2
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hL : 0 ≤ L := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  refine ⟨Real.sqrt B,Real.sqrt L,Real.sqrt_nonneg _,Real.sqrt_nonneg _,?_,?_⟩
  · intro u x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hB]
    exact smooth_point_sq_le hR u x
  · intro u x y
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow,mul_pow,Real.sq_sqrt hL]
    convert smooth_difference_sq_le hR u x y using 1
    dsimp only [L]
    ring

end MaYang.MollifierEquicont
