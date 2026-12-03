import MaYang.CanonicalBoxTrace

/-! Finite homogeneous-box lower bounds for the true normalized contact measure.
The bound is not the sharp minority-pair energy or a thermodynamic estimate. -/
open Set MeasureTheory Filter Function
open scoped BigOperators ContDiff
namespace MaYang.CanonicalBoxStability
open ManyBodyCoordinates CartesianContactSum WallPermutation CanonicalBoxScaling
  CanonicalBoxTrace RankShiftSmoothIntegrable PairAccounting
  CanonicalBoxLowerLift PhysicalSpin

variable {n d : ℕ}

theorem square_box_nonneg (a L : ℝ) (f : Cartesian d → ℂ) :
    0 ≤ boxIntegral a L (fun x => ‖f x‖^2) :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem boxMass_nonneg (a L : ℝ) (u : Cartesian d → ℂ) :
    0 ≤ boxMass a L u := square_box_nonneg a L u

theorem boxKinetic_nonneg (a L : ℝ) (u : Cartesian d → ℂ) :
    0 ≤ boxKinetic a L u := by
  unfold boxKinetic
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => square_box_nonneg a L _)

theorem boxContact_nonneg (a L : ℝ) (u : Cartesian (n+2) → ℂ) :
    0 ≤ boxContact a L u := by
  unfold boxContact wallIntegral
  exact Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => sq_nonneg _)

noncomputable def pairs (n : ℕ) : ℝ := ((pairIndices (Fin (n+2))).card : ℝ)

theorem pairs_nonneg (n : ℕ) : 0 ≤ pairs n := by unfold pairs; positivity

theorem coordinate_le_boxKinetic (a L : ℝ) (u : Cartesian d → ℂ) (i : Fin d) :
    boxIntegral a L (fun x => ‖partialAt u i x‖^2) ≤ 2 * boxKinetic a L u := by
  unfold boxKinetic
  rw [← mul_assoc, show (2:ℝ)*(1/2)=1 by norm_num, one_mul]
  exact Finset.single_le_sum (fun _ _ => square_box_nonneg a L _) (Finset.mem_univ _)

theorem contact_unit_le {u : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (η : ℝ) (hη : 0 < η) :
    boxContact 0 1 u ≤ pairs n * ((1+η⁻¹)*boxMass 0 1 u + 2*η*boxKinetic 0 1 u) := by
  let B := (1+η⁻¹)*boxMass 0 1 u + 2*η*boxKinetic 0 1 u
  have hB : (∑ _ ∈ pairIndices (Fin (n+2)), B) = pairs n * B := by
    simp [pairs, nsmul_eq_mul]
  rw [← hB]
  apply Finset.sum_le_sum
  intro p hp
  have hne : p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2.ne'
  have h := mul_le_mul_of_nonneg_left (coordinate_le_boxKinetic 0 1 u p.1) hη.le
  have hh := add_le_add_left h ((1+η⁻¹)*boxMass 0 1 u)
  exact (pair_unit_trace hne hu η hη).trans (hh.trans_eq (by ring))

theorem boxEnergy_unit_coercive (c : ℝ) {u : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) :
    (1/2:ℝ) * boxKinetic 0 1 u - (|c| * pairs n) * (5 + 4*(|c| * pairs n)) *
      boxMass 0 1 u ≤ boxEnergy 0 1 c u := by
  let a := |c| * pairs n
  have ha : 0 ≤ a := mul_nonneg (abs_nonneg _) (pairs_nonneg _)
  let η := (4*(1+a))⁻¹
  have hη : 0 < η := inv_pos.mpr (by positivity)
  let M := boxMass 0 1 u
  let T := boxKinetic 0 1 u
  let D := boxContact 0 1 u
  have hD : 0 ≤ D := boxContact_nonneg 0 1 u
  have hT : 0 ≤ T := boxKinetic_nonneg 0 1 u
  have hη' : 1 + η⁻¹ = 5+4*a := by dsimp [η]; rw [inv_inv]; ring
  have hsmall : 2*a*η ≤ (1/2:ℝ) := by
    dsimp [η]
    rw [← div_eq_mul_inv, div_le_iff₀ (show (0:ℝ)<4*(1+a) by positivity)]
    linarith
  have hcontact := mul_le_mul_of_nonneg_left (contact_unit_le hu η hη) (abs_nonneg c)
  have hh : |c| * D ≤ a*(5+4*a)*M + (1/2:ℝ)*T := by
    calc
      _ ≤ a*((1+η⁻¹)*M + 2*η*T) := by simpa only [a,D,M,T,mul_assoc] using hcontact
      _ = a*(5+4*a)*M+(2*a*η)*T := by rw [hη']; ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hsmall hT) _
  have hcc := mul_le_mul_of_nonneg_right (neg_abs_le c) hD
  change (1/2:ℝ)*T-a*(5+4*a)*M ≤ T+c*D
  linarith only [hcc,hh]

theorem boxEnergy_unit_stable (c : ℝ) {u : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) :
    -((|c| * pairs n) * (5 + 4*(|c| * pairs n))) * boxMass 0 1 u ≤ boxEnergy 0 1 c u := by
  have hp := mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) (boxKinetic_nonneg 0 1 u)
  have hh := boxEnergy_unit_coercive c hu
  linarith only [hp,hh]

noncomputable def neumannValues (a L c : ℝ) (s : Configuration (n+2)) : Set ℝ :=
  {v | ∃ u : Cartesian (n+2) → ℂ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
    blockAntisym s u ∧ 0 < boxMass a L u ∧ v = boxEnergy a L c u / boxMass a L u}

theorem neumannValues_unit_bddBelow (c : ℝ) (s : Configuration (n+2)) :
    BddBelow (neumannValues 0 1 c s) := by
  refine ⟨-((|c| * pairs n) * (5 + 4*(|c| * pairs n))),?_⟩
  rintro _ ⟨u,hu,_,_,hm,rfl⟩
  exact (le_div_iff₀ hm).2 (boxEnergy_unit_stable c hu)

end MaYang.CanonicalBoxStability
