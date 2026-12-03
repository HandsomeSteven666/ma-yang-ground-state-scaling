import MaYang.MollifierLtwo

/-! Bounded measurable weights on the original Cartesian L² graph. -/
open MeasureTheory Filter
namespace MaYang.BoundedLtwoWeight
open ManyBodyCoordinates MollifierLtwo CartesianWeakGraph
variable {N : ℕ}

private theorem weight_memLp {w : Cartesian N → ℝ} (hw : Measurable w) {C : ℝ}
    (hb : ∀ x, |w x| ≤ C) (u : Ltwo N) :
    MemLp (fun x => w x • u x) 2 volume := by
  apply (Lp.memLp u).of_le_mul (c:=C) (hw.aestronglyMeasurable.smul (Lp.memLp u).aestronglyMeasurable)
  filter_upwards with x
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private noncomputable def weightVector {w : Cartesian N → ℝ} (hw : Measurable w) {C : ℝ}
    (hb : ∀ x, |w x| ≤ C) (u : Ltwo N) : Ltwo N :=
  (weight_memLp hw hb u).toLp _

private theorem weightVector_ae {w : Cartesian N → ℝ} (hw : Measurable w) {C : ℝ}
    (hb : ∀ x, |w x| ≤ C) (u : Ltwo N) :
    (⇑(weightVector hw hb u)) =ᵐ[volume] fun x => w x • u x :=
  (weight_memLp hw hb u).coeFn_toLp

/-- Multiplication by a bounded measurable real scalar is a continuous
linear map on precisely the L² representative used in the physical form. -/
noncomputable def weightCLM {w : Cartesian N → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : 0≤C) (hb : ∀ x, |w x| ≤ C) : Ltwo N →L[ℝ] Ltwo N := by
  let L : Ltwo N →ₗ[ℝ] Ltwo N :=
    { toFun := weightVector hw hb
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [weightVector_ae hw hb (u+v),weightVector_ae hw hb u,
          weightVector_ae hw hb v,Lp.coeFn_add u v,
          Lp.coeFn_add (weightVector hw hb u) (weightVector hw hb v)] with x h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₄ h₅
        rw [h₁,h₅,h₂,h₃,h₄,smul_add]
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [weightVector_ae hw hb (a • u),weightVector_ae hw hb u,
          Lp.coeFn_smul a u,Lp.coeFn_smul a (weightVector hw hb u)] with x h₁ h₂ h₃ h₄
        change weightVector hw hb (a • u) x = (a • weightVector hw hb u) x
        simp only [Pi.smul_apply] at h₃ h₄
        rw [h₁,h₄,h₂,h₃,smul_comm] }
  apply L.mkContinuous C
  intro u
  change ‖weightVector hw hb u‖ ≤ C*‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1
  rw [mul_pow,norm_sq_integral,norm_sq_integral,← integral_const_mul]
  have hInt (v : Ltwo N) : Integrable (fun x => ‖v x‖^2) :=
    (Lp.memLp v).integrable_norm_pow (by norm_num)
  apply integral_mono_ae (hInt _) ((hInt u).const_mul _)
  filter_upwards [weightVector_ae hw hb u] with x hx
  rw [hx,norm_smul,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb x) _) (sq_nonneg _)

theorem weightCLM_ae {w : Cartesian N → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : 0≤C) (hb : ∀ x, |w x| ≤ C) (u : Ltwo N) :
    (⇑(weightCLM hw hC hb u)) =ᵐ[volume] fun x => w x • u x :=
  weightVector_ae hw hb u

/-- Reading the squared norm produces the same weighted integral, not
a redefined energy. -/
theorem weightCLM_norm_sq {w : Cartesian N → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : 0≤C) (hb : ∀ x, |w x| ≤ C) (u : Ltwo N) :
    ‖weightCLM hw hC hb u‖^2 = ∫ x, (w x)^2*‖u x‖^2 := by
  rw [norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [weightCLM_ae hw hC hb u] with x hx
  rw [hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

end MaYang.BoundedLtwoWeight
