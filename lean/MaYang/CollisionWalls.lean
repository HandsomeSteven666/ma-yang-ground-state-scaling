import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The physical finite-dimensional collision walls have Lebesgue measure zero.
This concerns the ambient volume, not the contact measure on a wall. -/

open MeasureTheory

namespace MaYang

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem collision_wall_null (i j : I) (hij : i ≠ j) :
    (volume : Measure (I → ℝ)) {x | x i = x j} = 0 := by
  let L : (I → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j
  have hker : (LinearMap.ker L) ≠ ⊤ := by
    intro h
    let e : I → ℝ := fun k => if k = i then 1 else 0
    have hmem : e ∈ (LinearMap.ker L) := by simp [h]
    have hz := LinearMap.mem_ker.mp hmem
    simp [L, e, hij.symm] at hz
  have hset : {x : I → ℝ | x i = x j} = ((LinearMap.ker L) : Set (I → ℝ)) := by
    ext x
    simp [L, LinearMap.mem_ker, sub_eq_zero]
  rw [hset]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hker

/-- All pointwise distinctness requirements can be used simultaneously
outside one ambient null set. -/
theorem ae_injective_coordinates :
    ∀ᵐ x : I → ℝ ∂volume, Function.Injective x := by
  simp only [Function.Injective, ae_all_iff]
  intro i j
  by_cases h : i = j
  · simp [h]
  · filter_upwards [show ∀ᵐ x : I → ℝ ∂volume, ¬x i = x j from
        ae_iff.mpr (by simpa using collision_wall_null i j h)] with x hx
    exact fun he => (hx he).elim

end MaYang
