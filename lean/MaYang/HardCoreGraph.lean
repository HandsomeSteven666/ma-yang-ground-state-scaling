import MaYang.SmoothGraphCore
import MaYang.HardCoreRayleigh

/-! Extension of the hard-core lower bound to the physical form domain. -/
open MeasureTheory Set
open scoped BigOperators Topology
namespace MaYang.HardCoreGraph
open ManyBodyCoordinates PhysicalLadderEnergy PhysicalSpin TrappedGraphLinear
open GatedRayleigh SmoothGraphCore FermionicSector MollifierLtwo
open SpectatorProjection CartesianTraceLinear CartesianContactSum
variable {n : ℕ}

theorem kinetic_eq_norm (p : Configuration (n+2) → D n) :
    kineticIntegral p = ∑ σ, ∑ i : Fin (n+2), ‖derivativeLinear i (p σ)‖ ^ 2 := by
  unfold kineticIntegral
  have hi (σ : Configuration (n+2)) (i : Fin (n+2)) :
      Integrable (fun x => ‖derivativeLinear i (p σ) x‖ ^ 2) volume :=
    (Lp.memLp (derivativeLinear i (p σ))).integrable_norm_pow (by norm_num)
  rw [integral_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun i _ => hi σ i))]
  simp_rw [integral_finset_sum _ (fun i _ => hi _ i), norm_sq_integral]

theorem trap_eq_norm (p : Configuration (n+2) → D n) :
    trapIntegral p = ∑ σ, ∑ i : Fin (n+2), ‖multiplierLinear i (p σ)‖ ^ 2 := by
  have hi (σ : Configuration (n+2)) (i : Fin (n+2)) :
      Integrable (fun x => ‖multiplierLinear i (p σ) x‖ ^ 2) volume :=
    (Lp.memLp (multiplierLinear i (p σ))).integrable_norm_pow (by norm_num)
  unfold trapIntegral
  rw [← show (∫ x, ∑ σ, ∑ i : Fin (n+2), ‖multiplierLinear i (p σ) x‖ ^ 2) =
      (∫ x, PacketNorm.trapWeight x * ∑ σ, ‖stateLinear (n+2) (p σ) x‖ ^ 2) from ?_]
  · rw [integral_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun i _ => hi σ i))]
    simp_rw [integral_finset_sum _ (fun i _ => hi _ i), norm_sq_integral]
  · apply integral_congr_ae
    have he : ∀ᵐ x : Cartesian (n+2) ∂volume, ∀ σ i,
        multiplierLinear i (p σ) x = x i • stateLinear (n+2) (p σ) x :=
      ae_all_iff.mpr (fun σ => ae_all_iff.mpr (fun i => (p σ).property.2 i))
    filter_upwards [he] with x hx
    simp only [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      PacketNorm.trapWeight, Finset.mul_sum, Finset.sum_mul]

theorem mass_continuous : Continuous (massIntegral (n:=n)) := by
  rw [show massIntegral (n:=n) = totalMass from funext (fun p => (totalMass_eq_integral p).symm)]
  unfold totalMass states
  exact continuous_finset_sum _ fun σ _ =>
    ((continuous_fst.comp (continuous_subtype_val.comp (continuous_apply σ))).norm).pow 2

theorem kinetic_continuous : Continuous (kineticIntegral (n:=n)) := by
  rw [show kineticIntegral (n:=n) = _ from funext kinetic_eq_norm]
  exact continuous_finset_sum _ fun σ _ => continuous_finset_sum _ fun i _ =>
    (((continuous_apply i).comp (continuous_fst.comp
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_apply σ))))).norm).pow 2

theorem trap_continuous : Continuous (trapIntegral (n:=n)) := by
  rw [show trapIntegral (n:=n) = _ from funext trap_eq_norm]
  exact continuous_finset_sum _ fun σ _ => continuous_finset_sum _ fun i _ =>
    (((continuous_apply i).comp (continuous_snd.comp
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_apply σ))))).norm).pow 2

theorem quadratic_lower_of_closure {p : Configuration (n+2) → D n}
    (hp : p ∈ closure (smoothWallFree (n+2))) :
    ((n+2 : ℕ) : ℝ)^2 * massIntegral p ≤ kineticIntegral p + trapIntegral p := by
  have hclose : IsClosed {q : Configuration (n+2) → D n |
      ((n+2 : ℕ) : ℝ)^2 * massIntegral q ≤ kineticIntegral q + trapIntegral q} :=
    isClosed_le (continuous_const.mul mass_continuous)
      (kinetic_continuous.add trap_continuous)
  refine closure_minimal ?_ hclose hp
  intro q hq
  obtain ⟨u,hs,hc,hi,rfl⟩ := hq
  exact HardCoreRayleigh.quadratic_lower_wall_free hs hc hi

/-- At fixed particle number, zero actual coincidence trace forces a physical
    spin packet's full form energy to be at least the fermionized threshold. -/
theorem rayleigh_lower_physical_zeroContact (c J : ℝ)
    {p : Configuration (n+2) → D n} (hp : p ∈ physicalGraph (n+2) J)
    (hm : 0 < totalMass p)
    (hz : ∀ σ (i : Fin (n+2)) (j : Fin (n+1)),
      cartesianTrace i j (p σ).val.1
        (fun x => (1/2:ℝ) • ((p σ).val.2.1 i x - (p σ).val.2.1 (i.succAbove j) x))
        =ᵐ[volume] 0) :
    ((n+2 : ℕ) : ℝ)^2 / 2 ≤ rayleigh c p := by
  have hq := quadratic_lower_of_closure (zeroContact_mem_closure_smoothWallFree J hp hz)
  have he : ∀ σ q, q ∈ PairAccounting.pairIndices (Fin (n+2)) →
      traceLinear q (p σ) = 0 := by
    intro σ q hqp
    have H := hz σ q.1 (secondIndex q)
    rw [secondIndex_spec hqp] at H
    apply Lp.ext
    exact (traceLinear_eq_cartesian_ae q (p σ)).trans
      (H.trans (Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian n × ℝ))).symm)
  have hMp : 0 < massIntegral p := (totalMass_eq_integral p) ▸ hm
  rw [rayleigh_eq_integrals_of_trace_zero c p hm he,le_div_iff₀ hMp]
  nlinarith


/-- Zero contact on every actual ordered coincidence hyperplane. -/
def zeroContact (p : Configuration (n+2) → D n) : Prop :=
  ∀ σ (i : Fin (n+2)) (j : Fin (n+1)),
    cartesianTrace i j (p σ).val.1
      (fun x => (1/2:ℝ) • ((p σ).val.2.1 i x - (p σ).val.2.1 (i.succAbove j) x))
      =ᵐ[volume] 0

/-- The zero-contact Rayleigh values of genuine fixed-N highest-spin packets. -/
def hardCoreQuotients (J c : ℝ) : Set ℝ :=
  {e | ∃ p : Configuration (n+2) → D n,
    p ∈ physicalGraph (n+2) J ∧ 0 < totalMass p ∧ zeroContact p ∧ rayleigh c p = e}

/-- Exact unconstrained-in-shape, zero-contact infimum at fixed N and
    physical admissible total spin, without asserting that finite-coupling
    infima converge. -/
theorem hardCoreInfimum_eq (n M : ℕ) (hM : 2*M ≤ n+2) (c : ℝ) :
    sInf (hardCoreQuotients (n:=n) ((n+2:ℝ)/2-M) c) = (n+2:ℝ)^2/2 := by
  classical
  let J : ℝ := (n+2:ℝ)/2-M
  let Q := hardCoreQuotients (n:=n) J c
  let E : ℝ := (n+2:ℝ)^2/2
  have hL : ∀ e ∈ Q, E ≤ e := by
    rintro e ⟨p,hp,hm,hz,rfl⟩
    simpa [E, Nat.cast_add] using rayleigh_lower_physical_zeroContact c J hp hm hz
  have hA (δ : ℝ) (hδ : 0 < δ) : ∃ e ∈ Q, e < E+δ := by
    obtain ⟨p,hp,hm,hz,hE⟩ := top_zeroContact_lt_oscillator_add n M hM c δ hδ
    have h := (PhysicalSpinDecomposition.top_sector_iff J p).1 hp
    have hg : p ∈ physicalGraph (n+2) J := ⟨h.2,h.1⟩
    exact ⟨rayleigh c p, ⟨p,hg,hm,hz,rfl⟩, hE⟩
  have hQ : Q.Nonempty := by
    obtain ⟨e,he,_⟩ := hA 1 zero_lt_one
    exact ⟨e,he⟩
  have hb : BddBelow Q := ⟨E,hL⟩
  change sInf Q = E
  apply le_antisymm _ (le_csInf hQ hL)
  by_contra! h
  obtain ⟨e,he,hE⟩ := hA (sInf Q-E) (sub_pos.mpr h)
  have hh := csInf_le hb he
  linarith

end MaYang.HardCoreGraph
