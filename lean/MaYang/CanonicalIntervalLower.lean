import MaYang.CanonicalBoxScaling

/-! Transfer genuine canonical block bounds to all translated half-open cells. -/
open MeasureTheory Set Function
open scoped BigOperators ContDiff
namespace MaYang.CanonicalIntervalLower
open ManyBodyCoordinates CanonicalCellPartition CanonicalCellProduct CanonicalIntervalMeasures
  CanonicalBoxAffine CanonicalBoxScaling CanonicalBoxLowerLift CanonicalCellCounting
  CartesianContactSum WallPermutation PairAccounting PhysicalSpin
  SmoothTrappedTrial TrappedGraphLinear CartesianTraceLinear

variable {d n : ℕ}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

noncomputable def boxHomeomorph (a L : ℝ) (hL : 0 < L) (d : ℕ) :
    Cartesian d ≃ₜ Cartesian d :=
  Homeomorph.piCongrRight fun _ : Fin d =>
    (Homeomorph.mulLeft₀ L hL.ne').trans (Homeomorph.addRight a)

theorem affBox_eq_homeomorph (a L : ℝ) (hL : 0 < L) (d : ℕ) :
    (⇑(affBox a L hL d) : Cartesian d → Cartesian d) = ⇑(boxHomeomorph a L hL d) := by
  funext x i
  rfl

theorem affBox_smooth (a L : ℝ) (hL : 0 < L) (d : ℕ) : ContDiff ℝ 1 (affBox a L hL d) := by
  have he : (⇑(affBox a L hL d) : Cartesian d → Cartesian d) =
      (fun x : Cartesian d => L • x + fun _ : Fin d => a) := by
    funext x i
    exact affine_apply a L hL (x i)
  rw [he]
  exact (contDiff_id.const_smul L).add contDiff_const

theorem pull_compact (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hu : HasCompactSupport u) : HasCompactSupport (u ∘ affBox a L hL d) := by
  rw [affBox_eq_homeomorph a L hL d]
  apply HasCompactSupport.of_support_subset_isCompact ((boxHomeomorph a L hL d).isCompact_preimage.mpr hu)
  rw [support_comp_eq_preimage]
  exact preimage_mono (subset_closure : support u ⊆ tsupport u)

theorem pull_lower (a L c B : ℝ) (hL : 0 < L) (s : Configuration (n+2))
    (hu : ∀ u : Cartesian (n+2) → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
      blockAntisym s u → B * boxMass 0 1 u ≤ boxEnergy 0 1 (L*c) u)
    {u : Cartesian (n+2) → ℂ} (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : blockAntisym s u) :
    (B / L^2) * boxMass a L u ≤ boxEnergy a L c u := by
  have h := hu _ (hd.comp (affBox_smooth a L hL _)) (pull_compact a L hL hc)
    (antisym_pull a L hL hs)
  rw [mass_pull a L hL, energy_pull a L c hL (hd.differentiable le_rfl)] at h
  have h₀ : 0 < L⁻¹^(n+2) := pow_pos (inv_pos.mpr hL) _
  have hB : B * (L⁻¹^(n+2) * boxMass a L u) =
      L⁻¹^(n+2) * (B * boxMass a L u) := by ring
  rw [hB, mul_assoc] at h
  have h := (mul_le_mul_left h₀).mp h
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hL)]
  simpa only [mul_comm (boxEnergy a L c u)] using h

variable (label : ℝ → κ) (j : κ) (a L : ℝ)

theorem cell_halfopen (h : CanonicalCellProduct.fiber label j = Ico a (a+L)) :
    (volume : Measure (Cartesian d)).restrict (cell label (fun _ : Fin d => j)) =
      volume.restrict (intervalBox (fun _ : Fin d => Icc a (a+L))) := by
  rw [cell_eq_pi]
  simp only [h]
  exact box_Ico_Icc (fun _ => a) (fun _ => a+L)

theorem cellwall_halfopen (h : CanonicalCellProduct.fiber label j = Ico a (a+L))
    {p : Pair n} (hp : p.2 ≠ p.1) :
    (volume : Measure (Cartesian n × ℝ)).restrict (wallCell label p (fun _ : Fin (n+2) => j)) =
      volume.restrict (intervalWall (fun _ : Fin (n+2) => Icc a (a+L)) p) := by
  have he : wallCell label p (fun _ : Fin (n+2) => j) =
      intervalWall (fun _ : Fin (n+2) => Ico a (a+L)) p := by
    unfold wallCell intervalWall
    rw [cell_eq_pi]
    simp only [h,intervalBox]
  exact he ▸ wall_Ico_Icc (fun _ => a) (fun _ => a+L) hp

theorem actual_smooth_mass (h : CanonicalCellProduct.fiber label j = Ico a (a+L))
    {u : Cartesian (n+2) → ℂ} (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    bulkSquare label (fun _ : Fin (n+2) => j) (stateLinear (n+2) (fromSmooth hd hc)) =
      boxMass a L u := by
  rw [bulkSquare_congr_ae (fromSmooth_state_ae hd hc), cell_halfopen label j a L h]
  rfl

theorem actual_smooth_kinetic (h : CanonicalCellProduct.fiber label j = Ico a (a+L))
    {u : Cartesian (n+2) → ℂ} (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (1/2 : ℝ) * (∑ i : Fin (n+2), bulkSquare label (fun _ : Fin (n+2) => j)
      (derivativeLinear i (fromSmooth hd hc))) = boxKinetic a L u := by
  unfold boxKinetic boxIntegral
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [bulkSquare_congr_ae (fromSmooth_derivative_ae hd hc i), cell_halfopen label j a L h]
  rfl

theorem actual_smooth_contact (h : CanonicalCellProduct.fiber label j = Ico a (a+L))
    {u : Cartesian (n+2) → ℂ} (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∑ p ∈ pairIndices (Fin (n+2)), wallSquare label (fun _ : Fin (n+2) => j) p
      (fromSmooth hd hc)) = boxContact a L u := by
  unfold boxContact wallIntegral
  apply Finset.sum_congr rfl
  intro p hp
  rw [wallSquare_fromSmooth _ _ hd hc hp,
    cellwall_halfopen label j a L h (Finset.mem_filter.mp hp).2.ne']

theorem canonical_halfopen_lower_from_unit (hcell : CanonicalCellProduct.fiber label j = Ico a (a+L))
    (c B : ℝ) (hL : 0 < L) (s : Configuration (n+2))
    (hunit : ∀ u : Cartesian (n+2) → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
      blockAntisym s u → B * boxMass 0 1 u ≤ boxEnergy 0 1 (L*c) u)
    {u : Cartesian (n+2) → ℂ} (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : blockAntisym s u) :
    (B / L^2) * bulkSquare label (fun _ : Fin (n+2) => j)
        (stateLinear (n+2) (fromSmooth hd hc)) ≤
      (1/2 : ℝ) * (∑ i : Fin (n+2), bulkSquare label (fun _ : Fin (n+2) => j)
          (derivativeLinear i (fromSmooth hd hc))) +
      c * (∑ p ∈ pairIndices (Fin (n+2)), wallSquare label (fun _ : Fin (n+2) => j)
          p (fromSmooth hd hc)) := by
  rw [actual_smooth_mass label j a L hcell hd hc,
    actual_smooth_kinetic label j a L hcell hd hc,
    actual_smooth_contact label j a L hcell hd hc]
  exact pull_lower a L c B hL s hunit hd hc hs


end MaYang.CanonicalIntervalLower
