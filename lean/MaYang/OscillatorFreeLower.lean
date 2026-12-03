import MaYang.OscillatorBessel
import MaYang.PauliCoefficients
import MaYang.PolarizedEnergy

/-! Sharp zero-coupling lower bound in the original full total-spin sector. -/
open MeasureTheory
open scoped BigOperators
namespace MaYang.OscillatorFreeLower
open CartesianWeakGraph TrappedGraphLinear PhysicalSpin PhysicalLadderEnergy
open FermionicSector PhysicalSpinDecomposition GatedRayleigh HardCoreGraph RepulsivePenalty PolarizedEnergy
open HermiteTensorComplete OscillatorBessel PauliCoefficients SpinWeights
variable {n : ℕ}

noncomputable def freeBound (n M : ℕ) : ℝ :=
  (((n+2-M : ℕ):ℝ)^2+(M:ℝ)^2)/2

theorem scalar_free_lower (p : Configuration (n+2) → D n) (hp : states p ∈ antisymmetric)
    (M : ℕ) (hZ : spinZ (states p) = (((n+2:ℝ)/2-M) • states p))
    (σ : Configuration (n+2)) :
    2*freeBound n M * ‖(p σ).val.1‖^2 ≤ ‖energySlots (p σ)‖^2 := by
  by_cases hσ : downCount σ = M
  · let A (a : Fin (n+2) → ℕ) := ‖@inner ℂ (Ltwo (n+2)) _ (complexMode a) (p σ).val.1‖^2
    have hs : Summable A :=
      complexMode_orthonormal.inner_products_summable (p σ).val.1
    have ht : Summable (fun a => (2*level a)*A a) :=
      energySlots_summable (p σ)
    have hL (a : Fin (n+2) → ℕ) : (2*freeBound n M)*A a ≤ (2*level a)*A a := by
      by_cases h : @inner ℂ (Ltwo (n+2)) _ (complexMode a) (p σ).val.1 = 0
      · simp [A,h]
      have H := nonzero_coefficient_filling_bound (states p) hp σ a h
      rw [hσ] at H
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num))
        (sq_nonneg _)
    have H := (hs.mul_left (2*freeBound n M)).tsum_le_tsum hL ht
    rw [tsum_mul_left] at H
    have hP : (∑' a, A a) = ‖(p σ).val.1‖^2 := (complexMode_parseval _).symm
    rw [hP] at H
    exact H.trans (energySlots_tsum_le (p σ))
  · rw [absent_component_of_downCount_ne M p hZ σ hσ]
    simp

theorem rayleigh_zero_lower (p : Configuration (n+2) → D n) (M : ℕ)
    (hp : jointSector ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) p)
    (hm : 0 < totalMass p) : freeBound n M ≤ rayleigh 0 p := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => scalar_free_lower p hp.1 M hp.2.1 σ)
  simp_rw [energySlots_norm,Finset.sum_add_distrib,← Finset.mul_sum] at H
  rw [rayleigh_eq_oscillator_penalty 0 p hm,zero_mul,add_zero,oscillator,le_div_iff₀ hm]
  rw [kinetic_eq_norm,trap_eq_norm]
  change 2*freeBound n M*totalMass p ≤ _ at H
  have he : (∑ σ, ∑ i, ‖derivativeLinear i (p σ)‖^2) +
      (∑ σ, ∑ i, ‖multiplierLinear i (p σ)‖^2) =
      (∑ σ, ∑ i, ‖(p σ).val.2.1 i‖^2) + (∑ σ, ∑ i, ‖(p σ).val.2.2 i‖^2) := rfl
  linarith

theorem full_energy_zero_lower (n M : ℕ) (hM : 2*M ≤ n+2) :
    freeBound n M ≤ sInf (fullQuotients (n:=n) ((n+2:ℝ)/2-M) 0) := by
  have hm : (0:ℝ) ≤ (n+2:ℝ)/2-M := by
    have H : (2:ℝ)*M ≤ (n:ℝ)+2 := by exact_mod_cast hM
    linarith
  have hn := quotients_nonempty n M hM 0
  rw [full_top_infimum _ _ M hm rfl hn]
  apply le_csInf hn
  rintro _ ⟨u,hu,hMass,rfl⟩
  exact rayleigh_zero_lower u M hu hMass

end MaYang.OscillatorFreeLower
