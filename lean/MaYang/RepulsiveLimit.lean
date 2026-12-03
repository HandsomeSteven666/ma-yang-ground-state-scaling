import MaYang.TraceOrientation
import MaYang.RepulsiveCompact

/-! The original fixed-particle-number energy converges to the hard-core
threshold as the repulsion goes to positive infinity. -/
open MeasureTheory Filter Set
open scoped Topology
namespace MaYang.RepulsiveLimit
open CartesianContactSum CartesianTraceLinear ManyBodyCoordinates SpectatorProjection
open TrappedTrace TraceOrientation PhysicalSpin PhysicalLadderEnergy PhysicalSpinDecomposition
open HardCoreGraph RepulsivePenalty RepulsiveCompact GatedRayleigh SlaterCutoff FermionicSector
variable {n : ℕ}

theorem zeroContact_of_unordered {p : Configuration (n+2) → D n}
    (h : ∀ σ q, q ∈ PairAccounting.pairIndices (Fin (n+2)) → traceLinear q (p σ) = 0) :
    zeroContact p := by
  have hsorted (σ : Configuration (n+2)) (i : Fin (n+2)) (j : Fin (n+1))
      (hij : i < i.succAbove j) :
      cartesianTrace i j (p σ).val.1
        (fun x => (1/2:ℝ) • ((p σ).val.2.1 i x - (p σ).val.2.1 (i.succAbove j) x))
        =ᵐ[volume] 0 := by
    let q : Pair n := (i,i.succAbove j)
    have hq : q ∈ PairAccounting.pairIndices (Fin (n+2)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩
    have hj : secondIndex q = j := Fin.succAbove_right_injective (secondIndex_spec hq)
    have H := traceLinear_eq_cartesian_ae q (p σ)
    rw [h σ q hq, hj] at H
    exact H.symm.trans (Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian n × ℝ)))
  intro σ i j
  let k := i.succAbove j
  rcases lt_or_gt_of_ne (Fin.ne_succAbove i j) with hlt | hgt
  · exact hsorted σ i j hlt
  · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (show i ≠ k from Fin.ne_succAbove i j)
    have H := hsorted σ k l (by rw [hl]; exact hgt)
    simp only [hl] at H
    have HH := zero_trace_flip k i l j hl rfl _ _ H
    simpa only [← smul_neg, neg_sub] using HH

theorem repulsive_fixed_number_sup (n M : ℕ) (hM : 2*M ≤ n+2) :
    let J := (n+2:ℝ)/2-M
    (⨆ k : ℕ, sInf (quotients (n:=n) J J (radius k))) = (n+2:ℝ)^2/2 := by
  dsimp only
  let J : ℝ := (n+2:ℝ)/2-M
  let E (k : ℕ) := sInf (quotients (n:=n) J J (radius k))
  have hE (k : ℕ) : E k ≤ (n+2:ℝ)^2/2 :=
    (repulsive_infimum_bounds n M hM (radius_pos k).le).2
  apply le_antisymm (ciSup_le hE)
  obtain ⟨p,hS,hm,hO,hZ⟩ := repulsive_actual_unordered n M hM
  have hs := (top_sector_iff J p).1 hS
  have hp : p ∈ physicalGraph (n+2) J := ⟨hs.2,hs.1⟩
  have hMass : 0 < totalMass p := by rw [hm]; exact zero_lt_one
  have hL := rayleigh_lower_physical_zeroContact 0 J hp hMass (zeroContact_of_unordered hZ)
  rw [rayleigh_eq_oscillator_penalty 0 p hMass,zero_mul,add_zero] at hL
  simpa only [Nat.cast_add,Nat.cast_ofNat] using hL.trans hO

theorem repulsive_fixed_number_tendsto (n M : ℕ) (hM : 2*M ≤ n+2) :
    let J := (n+2:ℝ)/2-M
    Tendsto (fun c : ℝ => sInf (quotients (n:=n) J J c)) atTop (𝓝 ((n+2:ℝ)^2/2)) := by
  dsimp only
  let J : ℝ := (n+2:ℝ)/2-M
  let E (c : ℝ) := sInf (quotients (n:=n) J J c)
  let C (c : ℝ) := E (max c 0)
  have hmono : Monotone C := by
    intro a b hab
    exact repulsive_infimum_monotone n M hM (le_max_right a 0) (max_le_max_right 0 hab)
  have hC (c : ℝ) : C c ≤ (n+2:ℝ)^2/2 :=
    (repulsive_infimum_bounds n M hM (le_max_right c 0)).2
  have hAbove : BddAbove (range C) := ⟨_, by rintro _ ⟨c,rfl⟩; exact hC c⟩
  have hsup : (⨆ c : ℝ, C c) = (n+2:ℝ)^2/2 := by
    apply le_antisymm (ciSup_le hC)
    rw [← repulsive_fixed_number_sup n M hM]
    apply ciSup_le
    intro k
    have h := le_ciSup hAbove (radius k)
    simpa only [C,E,max_eq_left (radius_pos k).le] using h
  have hlim := tendsto_atTop_ciSup hmono hAbove
  rw [hsup] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
  change E (max c 0) = E c
  rw [max_eq_left hc]

/-- The same statement in the original full Casimir eigenspace, without
requiring a fixed magnetic weight in the theorem's domain. -/
theorem repulsive_full_fixed_number_tendsto (n M : ℕ) (hM : 2*M ≤ n+2) :
    let J := (n+2:ℝ)/2-M
    Tendsto (fun c : ℝ => sInf (fullQuotients (n:=n) J c)) atTop (𝓝 ((n+2:ℝ)^2/2)) := by
  dsimp only
  have hJ : 0 ≤ (n+2:ℝ)/2-M := by
    have h : (2:ℝ)*(M:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hM
    linarith
  simp_rw [full_top_infimum _ _ M hJ rfl (quotients_nonempty n M hM _)]
  exact repulsive_fixed_number_tendsto n M hM

end MaYang.RepulsiveLimit
