import MaYang.CanonicalBoxAffine

/-! The exact dimensionless contact coupling of the smooth homogeneous box form. -/
open MeasureTheory Set Function
open scoped BigOperators ContDiff
namespace MaYang.CanonicalBoxScaling
open ManyBodyCoordinates CanonicalIntervalMeasures CanonicalBoxAffine CartesianContactSum
  WallPermutation RankShiftSmoothIntegrable PairAccounting CanonicalBoxLowerLift
  PhysicalSpin FermionicSector

variable {d n : ℕ}

noncomputable def boxIntegral (a L : ℝ) (f : Cartesian d → ℝ) : ℝ :=
  ∫ x in intervalBox (fun _ : Fin d => Icc a (a+L)), f x

noncomputable def wallIntegral (a L : ℝ) (p : Pair n) (f : Cartesian n × ℝ → ℝ) : ℝ :=
  ∫ w in intervalWall (fun _ : Fin (n+2) => Icc a (a+L)) p, f w

theorem box_integral_pull (a L : ℝ) (hL : 0 < L) (f : Cartesian d → ℝ) :
    boxIntegral 0 1 (f ∘ affBox a L hL d) = L⁻¹^d * boxIntegral a L f := by
  unfold boxIntegral
  simp only [zero_add, Function.comp_apply]
  rw [← integral_map_equiv (affBox a L hL d), map_box,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le)]
  rfl

theorem wall_integral_pull (a L : ℝ) (hL : 0 < L) {p : Pair n} (hp : p.2 ≠ p.1)
    (f : Cartesian n × ℝ → ℝ) :
    wallIntegral 0 1 p (f ∘ affWall a L hL n) = L⁻¹^(n+1) * wallIntegral a L p f := by
  unfold wallIntegral
  simp only [zero_add, Function.comp_apply]
  rw [← integral_map_equiv (affWall a L hL n), map_wall a L hL hp,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le)]
  rfl

theorem affBox_derivative (a L : ℝ) (hL : 0 < L) (x : Cartesian d) :
    HasFDerivAt (affBox a L hL d) (L • ContinuousLinearMap.id ℝ (Cartesian d)) x := by
  have he : (⇑(affBox a L hL d) : Cartesian d → Cartesian d) =
      (fun q : Cartesian d => L • q + fun _ : Fin d => a) := by
    funext q i
    exact affine_apply a L hL (q i)
  rw [he]
  exact ((hasFDerivAt_id x).const_smul L).add_const _

theorem partial_pull (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hu : Differentiable ℝ u) (i : Fin d) (x : Cartesian d) :
    partialAt (u ∘ affBox a L hL d) i x =
      L • partialAt u i (affBox a L hL d x) := by
  unfold partialAt
  rw [((hu (affBox a L hL d x)).hasFDerivAt.comp x
    (affBox_derivative a L hL x)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul]

theorem antisym_pull (a L : ℝ) (hL : 0 < L) {s : Configuration d} {u : Cartesian d → ℂ}
    (hu : blockAntisym s u) : blockAntisym s (u ∘ affBox a L hL d) := by
  intro i j hij hs x
  have h : affBox a L hL d (permCoordinates (Equiv.swap i j) x) =
      permCoordinates (Equiv.swap i j) (affBox a L hL d x) := by
    funext k
    simp only [affBox_apply, permCoordinates_apply]
  simpa only [Function.comp_apply, h] using hu i j hij hs (affBox a L hL d x)

noncomputable def boxMass (a L : ℝ) (u : Cartesian d → ℂ) : ℝ :=
  boxIntegral a L fun x => ‖u x‖^2

noncomputable def boxKinetic (a L : ℝ) (u : Cartesian d → ℂ) : ℝ :=
  (1/2 : ℝ) * ∑ i : Fin d, boxIntegral a L fun x => ‖partialAt u i x‖^2

noncomputable def boxContact (a L : ℝ) (u : Cartesian (n+2) → ℂ) : ℝ :=
  ∑ p ∈ pairIndices (Fin (n+2)), wallIntegral a L p fun w => ‖u (wallPoint p w)‖^2

noncomputable def boxEnergy (a L c : ℝ) (u : Cartesian (n+2) → ℂ) : ℝ :=
  boxKinetic a L u + c * boxContact a L u

theorem mass_pull (a L : ℝ) (hL : 0 < L) (u : Cartesian d → ℂ) :
    boxMass 0 1 (u ∘ affBox a L hL d) = L⁻¹^d * boxMass a L u :=
  box_integral_pull a L hL (fun x => ‖u x‖^2)

theorem kinetic_pull (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hu : Differentiable ℝ u) :
    boxKinetic 0 1 (u ∘ affBox a L hL d) = (L⁻¹^d * L^2) * boxKinetic a L u := by
  have hi (i : Fin d) :
      boxIntegral 0 1 (fun x => ‖partialAt (u ∘ affBox a L hL d) i x‖^2) =
      (L⁻¹^d * L^2) * boxIntegral a L (fun x => ‖partialAt u i x‖^2) := by
    simp_rw [partial_pull a L hL hu, norm_smul, Real.norm_eq_abs, abs_of_pos hL, mul_pow]
    unfold boxIntegral
    rw [integral_const_mul]
    have h := box_integral_pull a L hL (fun x => ‖partialAt u i x‖^2)
    unfold boxIntegral at h
    simp only [Function.comp_apply] at h
    rw [h]
    ring
  simp_rw [boxKinetic, hi, ← Finset.mul_sum]
  ring

theorem contact_pull (a L : ℝ) (hL : 0 < L) (u : Cartesian (n+2) → ℂ) :
    boxContact 0 1 (u ∘ affBox a L hL (n+2)) = L⁻¹^(n+1) * boxContact a L u := by
  unfold boxContact
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hne : p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2.ne'
  have h := wall_integral_pull a L hL hne (fun w => ‖u (wallPoint p w)‖^2)
  have hfun : ((fun w => ‖u (wallPoint p w)‖^2) ∘ affWall a L hL n) =
      (fun w => ‖u (affBox a L hL (n+2) (wallPoint p w))‖^2) := by
    funext w
    simp only [Function.comp_apply,wallPoint_aff a L hL hne]
  rw [hfun] at h
  exact h

theorem energy_pull (a L c : ℝ) (hL : 0 < L) {u : Cartesian (n+2) → ℂ}
    (hu : Differentiable ℝ u) :
    boxEnergy 0 1 (L*c) (u ∘ affBox a L hL (n+2)) =
      (L⁻¹^(n+2) * L^2) * boxEnergy a L c u := by
  rw [boxEnergy, kinetic_pull a L hL hu, contact_pull a L hL, boxEnergy]
  have hid : L⁻¹^(n+2) * L^2 = L * L⁻¹^(n+1) := by
    rw [show n+2 = (n+1)+1 by omega, pow_succ, pow_two]
    field_simp [hL.ne']; ring
  rw [hid]
  ring

end MaYang.CanonicalBoxScaling
