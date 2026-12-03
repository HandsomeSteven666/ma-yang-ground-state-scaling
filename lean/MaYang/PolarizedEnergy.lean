import MaYang.SameSpinTrace

/-! Exact full-spin polarization on the original trapped Hamiltonian. -/
open MeasureTheory Set
namespace MaYang.PolarizedEnergy
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear PhysicalSpin SpinWeights
open PhysicalLadderEnergy PhysicalSpinDecomposition FermionicSector GatedRayleigh
open CartesianContactSum CartesianTraceLinear HardCoreGraph RepulsiveLimit RepulsivePenalty
open SameSpinTrace
variable {n : ℕ}

theorem absent_component_of_weight_ne (J : ℝ) (p : Configuration (n+2) → D n)
    (h : spinZ (states p) = J • states p) (σ : Configuration (n+2)) (hσ : weight σ ≠ J) :
    p σ = 0 := by
  have he : weight σ • states p σ = J • states p σ := congrFun h σ
  have hz : (weight σ - J) • states p σ = 0 := by
    rw [sub_smul,he,sub_self]
  have hs : states p σ = 0 := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hσ)
  exact stateLinear_injective (n+2) (hs.trans (map_zero _).symm)

theorem absent_component_of_downCount_ne (M : ℕ) (p : Configuration (n+2) → D n)
    (h : spinZ (states p) = (((n+2:ℝ)/2-M) • states p))
    (σ : Configuration (n+2)) (hσ : downCount σ ≠ M) :
    p σ = 0 := by
  apply absent_component_of_weight_ne _ p h σ
  rw [weight_eq_count,Nat.cast_add,Nat.cast_ofNat]
  intro he
  apply hσ
  have hh : (downCount σ : ℝ) = M := by linarith
  exact_mod_cast hh

theorem weight_lt_of_down (σ : Configuration (n+2)) {i : Fin (n+2)} (hi : σ i = false) :
    weight σ < (n+2:ℝ)/2 := by
  have hp : 0 < downCount σ := Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hr : 0 < (downCount σ : ℝ) := by exact_mod_cast hp
  rw [weight_eq_count, Nat.cast_add,Nat.cast_ofNat]
  linarith

theorem full_polarized_zeroContact (p : Configuration (n+2) → D n)
    (hp : jointSector ((n+2:ℝ)/2) ((n+2:ℝ)/2) p) : zeroContact p := by
  apply zeroContact_of_unordered
  intro σ q hq
  by_cases he : σ q.1 = σ q.2
  · exact same_spin_traceLinear_zero p hp.1 σ q hq he
  · have hdown : ∃ i : Fin (n+2), σ i = false := by
      cases h₁ : σ q.1
      · exact ⟨q.1,h₁⟩
      cases h₂ : σ q.2
      · exact ⟨q.2,h₂⟩
      · exact (he (h₁.trans h₂.symm)).elim
    obtain ⟨i,hi⟩ := hdown
    rw [absent_component_of_weight_ne _ p hp.2.1 σ (weight_lt_of_down σ hi).ne, map_zero]

theorem polarized_top_energy (n : ℕ) (c : ℝ) :
    sInf (quotients (n:=n) ((n+2:ℝ)/2) ((n+2:ℝ)/2) c) = (n+2:ℝ)^2/2 := by
  apply le_antisymm
  · simpa using top_infimum_le_oscillator n 0 (by omega) c
  have hn : (quotients (n:=n) ((n+2:ℝ)/2) ((n+2:ℝ)/2) c).Nonempty := by
    simpa using quotients_nonempty n 0 (by omega) c
  apply le_csInf hn
  rintro e ⟨p,hp,hm,rfl⟩
  have hs := (top_sector_iff _ p).1 hp
  have hf : p ∈ physicalGraph (n+2) ((n+2:ℝ)/2) := ⟨hs.2,hs.1⟩
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    rayleigh_lower_physical_zeroContact c _ hf hm (full_polarized_zeroContact p hp)

theorem polarized_full_energy (n : ℕ) (c : ℝ) :
    sInf (fullQuotients (n:=n) ((n+2:ℝ)/2) c) = (n+2:ℝ)^2/2 := by
  have hn : (quotients (n:=n) ((n+2:ℝ)/2) ((n+2:ℝ)/2) c).Nonempty := by
    simpa using quotients_nonempty n 0 (by omega) c
  rw [full_top_infimum _ _ 0 (by positivity) (by simp) hn,polarized_top_energy]

end MaYang.PolarizedEnergy
