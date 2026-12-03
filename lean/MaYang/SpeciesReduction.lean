import MaYang.SpinOrbitComponent
import MaYang.WallPermutation

/-! The original full spin infimum equals the scalar two-species
antisymmetric Rayleigh infimum, with no discarded contacts. -/
open Filter MeasureTheory Set
open scoped BigOperators
namespace MaYang.SpeciesReduction
open ManyBodyCoordinates CartesianWeakGraph CartesianFormComplete FermionicSector PhysicalSpin
  TrappedGraphLinear PhysicalLadderEnergy WallPermutation SpinOrbitComponent WeightInfimum
variable {n : ℕ}
local notation "C" => Configuration (n+2)
local notation "G" => D n

noncomputable def orbitSize (σ₀ : C) : ℕ := by
  classical
  exact (Finset.univ.filter fun σ : C => weight σ = weight σ₀).card

theorem orbitSize_pos (σ₀ : C) : 0 < orbitSize σ₀ := by
  classical
  apply Finset.card_pos.mpr
  exact ⟨σ₀,by simp⟩

theorem sum_orbit (σ₀ : C) (f : C → ℝ) (a : ℝ)
    (h : ∀ σ, weight σ = weight σ₀ → f σ = a)
    (h0 : ∀ σ, weight σ ≠ weight σ₀ → f σ = 0) :
    (∑ σ, f σ) = (orbitSize σ₀ : ℝ)*a := by
  classical
  calc
    _ = ∑ σ : C, if weight σ = weight σ₀ then a else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      by_cases H : weight σ = weight σ₀
      · simp [H,h σ H]
      · simp [H,h0 σ H]
    _ = _ := by rw [← Finset.sum_filter]; simp [orbitSize,nsmul_eq_mul]

theorem extend_mass {σ₀ : C} {u : G} (hu : u ∈ scalarSector σ₀) :
    totalMass (extend σ₀ u) = (orbitSize σ₀ : ℝ)*‖stateLinear (n+2) u‖^2 := by
  unfold totalMass states
  apply sum_orbit
  · intro σ h
    rw [extend_component_norm hu h]
  · intro σ h
    rw [extend_off u h,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem extend_energy {σ₀ : C} {u : G} (hu : u ∈ scalarSector σ₀) (c : ℝ) :
    shiftedEnergy c (extend σ₀ u) = (orbitSize σ₀ : ℝ)*shifted c u.val := by
  unfold shiftedEnergy
  apply sum_orbit
  · intro σ h
    obtain ⟨τ,rfl⟩ := exists_rep h
    rw [extend_orbit hu,shifted_signedAct]
  · intro σ h
    rw [extend_off u h,shifted_components]
    simp

theorem extend_rayleigh {σ₀ : C} {u : G} (hu : u ∈ scalarSector σ₀) (c : ℝ) :
    rayleigh c (extend σ₀ u) = shifted c u.val/‖stateLinear (n+2) u‖^2 -
      (CartesianContactSum.shift n c+1) := by
  unfold rayleigh
  rw [extend_mass hu,extend_energy hu,
    mul_div_mul_left _ _ (show (orbitSize σ₀:ℝ) ≠ 0 by exact_mod_cast (orbitSize_pos σ₀).ne')]

def scalarQuotients (σ₀ : C) (c : ℝ) : Set ℝ :=
  {e | ∃ u : G, u ∈ scalarSector σ₀ ∧ 0 < ‖stateLinear (n+2) u‖^2 ∧
    e = shifted c u.val / ‖stateLinear (n+2) u‖^2 - (CartesianContactSum.shift n c+1)}

theorem weightQuotients_eq_scalar (σ₀ : C) (c : ℝ) :
    weightQuotients (n := n) (weight σ₀) c = scalarQuotients σ₀ c := by
  ext e
  constructor
  · rintro ⟨p,hA,hZ,hM,rfl⟩
    have h := restrict_scalar (σ₀ := σ₀) hA
    have he := restrict_extend (σ₀ := σ₀) hA (SpinWeightDensity.zero_off_weight_of_spinZ _ hZ)
    rw [← he] at hM ⊢
    rw [extend_mass h] at hM
    have hcard : 0 < (orbitSize σ₀:ℝ) := by exact_mod_cast orbitSize_pos σ₀
    have hh : 0 < ‖stateLinear (n+2) (p σ₀)‖^2 := (mul_pos_iff_of_pos_left hcard).1 hM
    exact ⟨p σ₀,h,hh,extend_rayleigh h c⟩
  · rintro ⟨u,hu,hm,rfl⟩
    refine ⟨extend σ₀ u,extend_fermionic hu,
      ModulusSpin.spinZ_eq_of_zero_off_weight _ _ (fun σ h => extend_off u h),?_,
      (extend_rayleigh hu c).symm⟩
    rw [extend_mass hu]
    exact mul_pos (by exact_mod_cast orbitSize_pos σ₀) hm

theorem finite_contact_spin_scalar_eq (n M : ℕ) (hM : 2*M ≤ n+2) (c : ℝ)
    (σ₀ : Configuration (n+2)) (hσ : weight σ₀ = (n+2:ℝ)/2-(M:ℝ)) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) =
      sInf (scalarQuotients σ₀ c) := by
  rw [finite_contact_weight_full_spin_eq n M hM c,← hσ,weightQuotients_eq_scalar]

end MaYang.SpeciesReduction
