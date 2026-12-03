import MaYang.ContactCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Actual Lebesgue change of variables for a collision pair. -/

open MeasureTheory Matrix

namespace MaYang.ContactCoordinates

private noncomputable def collisionMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1 / 2; 1, -1]

private theorem collisionMatrix_det : collisionMatrix.det = -1 := by
  norm_num [collisionMatrix, Matrix.det_fin_two_of]

private theorem collisionMatrix_preserving :
    MeasurePreserving (Matrix.toLin' collisionMatrix) volume volume := by
  refine ⟨(Matrix.toLin' collisionMatrix).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by simp [collisionMatrix_det]),
    collisionMatrix_det]
  simp

/-- The previously defined physical pair coordinates send product Lebesgue
measure to product Lebesgue measure, not just up to a constant. -/
theorem centerRelative_measurePreserving : MeasurePreserving centerRelative volume volume := by
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have h := he.comp (collisionMatrix_preserving.comp (MeasurePreserving.symm e he))
  convert h using 1
  funext x
  apply Prod.ext <;>
    simp [centerRelative, e, Function.comp_def, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, collisionMatrix] <;> ring

/-- Explicit topological equivalence of the two coordinate choices. -/
noncomputable def centerRelativeHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := centerRelative
  invFun := particles
  left_inv := particles_centerRelative
  right_inv := centerRelative_particles
  continuous_toFun := by
    unfold centerRelative
    fun_prop
  continuous_invFun := by
    unfold particles
    fun_prop

noncomputable def centerRelativeEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  centerRelativeHomeomorph.toMeasurableEquiv

theorem particles_measurePreserving : MeasurePreserving particles volume volume :=
  MeasurePreserving.symm centerRelativeEquiv centerRelative_measurePreserving

end MaYang.ContactCoordinates
