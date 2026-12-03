import MaYang.SpinAlgebra

/-! Transfer of the spin ladder factors through real-linear energy maps. -/
open scoped BigOperators
namespace MaYang.SpinEnergyTransport
open PhysicalSpin SpinAlgebra

variable {N : ℕ} {H K : Type*}
variable [AddCommGroup H] [Module ℝ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem map_raise (D : H →ₗ[ℝ] K) (u : Configuration N → H) :
    (fun σ => D (spinRaise u σ)) = spinRaise (fun σ => D (u σ)) := by
  funext σ
  simp only [spinRaise,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases h : σ i <;> simp [h]

theorem map_lower (D : H →ₗ[ℝ] K) (u : Configuration N → H) :
    (fun σ => D (spinLower u σ)) = spinLower (fun σ => D (u σ)) := by
  funext σ
  simp only [spinLower,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases h : σ i <;> simp [h]

theorem map_Z (D : H →ₗ[ℝ] K) (u : Configuration N → H) :
    (fun σ => D (spinZ u σ)) = spinZ (fun σ => D (u σ)) := by
  funext σ
  simp [spinZ]

theorem map_casimir (D : H →ₗ[ℝ] K) (u : Configuration N → H) :
    (fun σ => D (spinCasimir u σ)) = spinCasimir (fun σ => D (u σ)) := by
  simp only [spinCasimir, Pi.add_apply, map_add]
  calc
    _ = (fun σ => D (spinLower (spinRaise u) σ)) +
          (fun σ => D (spinZ (spinZ u) σ)) + fun σ => D (spinZ u σ) := rfl
    _ = _ := by rw [map_lower,map_Z D (spinZ u),map_raise,map_Z]

theorem mapped_eigen (D : H →ₗ[ℝ] K) (J m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    spinZ (fun σ => D (u σ)) = m • (fun σ => D (u σ)) ∧
    spinCasimir (fun σ => D (u σ)) = (J*(J+1)) • (fun σ => D (u σ)) := by
  constructor
  · rw [← map_Z,hm]
    simp
    rfl
  · rw [← map_casimir,hc]
    simp
    rfl

theorem raised_mapped_energy (D : H →ₗ[ℝ] K) (J m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    (∑ σ, ‖D (spinRaise u σ)‖^2) =
      (J*(J+1)-m*(m+1)) * ∑ σ, ‖D (u σ)‖^2 := by
  have h := mapped_eigen D J m u hm hc
  have he := raised_norm_sq J m (fun σ => D (u σ)) h.1 h.2
  rwa [← map_raise] at he

theorem lowered_mapped_energy (D : H →ₗ[ℝ] K) (J m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    (∑ σ, ‖D (spinLower u σ)‖^2) =
      (J*(J+1)-m*(m-1)) * ∑ σ, ‖D (u σ)‖^2 := by
  have h := mapped_eigen D J m u hm hc
  have he := lowered_norm_sq J m (fun σ => D (u σ)) h.1 h.2
  rwa [← map_lower] at he

end MaYang.SpinEnergyTransport
