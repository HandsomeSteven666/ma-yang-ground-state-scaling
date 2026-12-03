import MaYang.TrappedTrace
import MaYang.TrappedCompact

/-! Actual normalized near minimizers have a fixed-spin strong-state limit
with bounded energy and zero unordered contact. -/
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace MaYang.RepulsiveCompact
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear
open CartesianContactSum CartesianTraceLinear TrappedHilbert TrappedTrace TrappedCompact
open PhysicalSpin PhysicalLadderEnergy PhysicalSpinDecomposition FermionicSector
open RepulsivePenalty HardCoreGraph
variable {n : ℕ}

theorem graph_mass_normalized {p : Configuration (n+2) → D n} (hp : totalMass p = 1) :
    ‖liftGraph p‖^2 = 1 + 2 * oscillator p := by
  change ‖(liftGraph p).val‖^2 = _
  rw [ambient_norm_sq, oscillator, hp,div_one,kinetic_eq_norm,trap_eq_norm]
  simp_rw [decode_lift, Finset.sum_add_distrib]
  change totalMass p + _ + _ = _
  rw [hp]
  simp only [derivativeLinear, multiplierLinear, LinearMap.coe_mk, AddHom.coe_mk]
  ring

theorem graph_energy_normalized {p : Configuration (n+2) → D n} (hp : totalMass p = 1) :
    ‖graphEnergyCLM (n+2) (Configuration (n+2)) (liftGraph p)‖^2 = 2 * oscillator p := by
  change ‖energyCLM (n+2) (Configuration (n+2)) (liftGraph p).val‖^2 = _
  rw [energy_norm_sq, oscillator,hp,div_one,kinetic_eq_norm,trap_eq_norm]
  simp_rw [decode_lift, Finset.sum_add_distrib]
  simp only [derivativeLinear, multiplierLinear, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private theorem graph_energy_lower (z : graph (n+2) (Configuration (n+2)))
    (h : totalMass (lowerGraph z) = 1) :
    ‖graphEnergyCLM (n+2) (Configuration (n+2)) z‖^2 = 2 * oscillator (lowerGraph z) := by
  have he : liftGraph (lowerGraph z) = z := by
    apply Subtype.ext
    change (decode _ _).symm (fun a => (decode _ _ z.val a)) = _
    exact (decode _ _).symm_apply_apply _
  rw [← graph_energy_normalized h,he]

theorem repulsive_compact_unordered (J B : ℝ) (hB : 0 ≤ B)
    (u : ℕ → Configuration (n+2) → D n)
    (hM : ∀ k, totalMass (u k) = 1)
    (hS : ∀ k, jointSector J J (u k))
    (hBnd : ∀ k, oscillator (u k) ≤ B)
    {b : ℕ → ℝ} {L : ℝ} (hb : Tendsto b atTop (𝓝 L))
    (hu : ∀ k, oscillator (u k) ≤ b k)
    (hZ : ∀ σ q, q ∈ PairAccounting.pairIndices (Fin (n+2)) →
        Tendsto (fun k => ‖traceLinear q (u k σ)‖) atTop (𝓝 0)) :
    ∃ p : Configuration (n+2) → D n, jointSector J J p ∧ totalMass p = 1 ∧
      oscillator p ≤ L ∧ ∀ σ q, q ∈ PairAccounting.pairIndices (Fin (n+2)) →
        traceLinear q (p σ) = 0 := by
  let h (k : ℕ) := liftGraph (u k)
  have hn (k : ℕ) : ‖h k‖^2 ≤ 1 + 2*B := by rw [graph_mass_normalized (hM k)]; linarith [hBnd k]
  have hE (k : ℕ) : ‖graphEnergyCLM (n+2) (Configuration (n+2)) (h k)‖^2 ≤ 2*B := by
    rw [graph_energy_normalized (hM k)]
    linarith [hBnd k]
  have hsNorm (k : ℕ) (a : Configuration (n+2)) : ‖(u k a).val.1‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
    rw [one_pow,← hM k]
    exact Finset.single_le_sum (f := fun a => ‖(u k a).val.1‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ a)
  have hc (k : ℕ) (a : Configuration (n+2)) :
      (∑ i, ‖(u k a).val.2.1 i‖^2) + ∑ i, ‖(u k a).val.2.2 i‖^2 ≤ 2*B := by
    refine le_trans ?_ (hE k)
    change _ ≤ ‖energyCLM (n+2) (Configuration (n+2)) (h k).val‖^2
    rw [energy_norm_sq]
    simp_rw [h,decode_lift]
    exact Finset.single_le_sum (f := fun a : Configuration (n+2) =>
        (∑ i, ‖(u k a).val.2.1 i‖^2) + ∑ i, ‖(u k a).val.2.2 i‖^2) (fun j _ => add_nonneg
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (Finset.mem_univ a)
  obtain ⟨v,f,hf,hv⟩ := trapped_spin_subseq (N := n+2) zero_le_one
    (show 0 ≤ 2*B by positivity) u hsNorm
    (fun k a => (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans (hc k a))
    (fun k a => (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans (hc k a))
  have hl (k : ℕ) : graphStatesCLM (n+2) (Configuration (n+2)) (h k) = states (u k) :=
    states_lift (u k)
  have hv' : Tendsto (fun k => graphStatesCLM (n+2) (Configuration (n+2)) (h (f k))) atTop (𝓝 v) := by
    simpa only [hl] using hv
  have hh (k : ℕ) : ‖h (f k)‖ ≤ Real.sqrt (1+2*B) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    exact hn (f k)
  have hb' : Tendsto (fun k => 2*b (f k)) atTop (𝓝 (2*L)) :=
    tendsto_const_nhds.mul (hb.comp hf.tendsto_atTop)
  have hU (k : ℕ) : ‖graphEnergyCLM (n+2) (Configuration (n+2)) (h (f k))‖^2 ≤ 2*b (f k) := by
    rw [graph_energy_normalized (hM (f k))]
    linarith [hu (f k)]
  obtain ⟨z,hz,hzs,hze⟩ := exists_graph_convex_limit (fun k => h (f k)) hh hv' hb' hU
  let p := lowerGraph z
  have hp : states p = v := hzs
  have hi : Tendsto (fun k => states (u (f k))) atTop (𝓝 (states p)) := by
    rw [hp]
    exact hv
  have hmF : Continuous (fun v : Configuration (n+2) → Ltwo (n+2) => ∑ a, ‖v a‖^2) :=
    continuous_finset_sum _ (fun _ _ => (continuous_apply _).norm.pow _)
  have hmT := hmF.continuousAt.tendsto.comp hi
  change Tendsto (fun k => totalMass (u (f k))) atTop (𝓝 (totalMass p)) at hmT
  have hmP : totalMass p = 1 := by
    simp_rw [hM] at hmT
    exact tendsto_nhds_unique hmT tendsto_const_nhds
  have hSP : jointSector J J p := by
    apply (top_sector_iff J p).2
    refine ⟨(antisymmetric_closed _).mem_of_tendsto hi (Eventually.of_forall ?_),
      (highestWeight_closed J).mem_of_tendsto hi (Eventually.of_forall ?_)⟩
    · intro k; exact ((top_sector_iff J _).1 (hS (f k))).1
    · intro k; exact ((top_sector_iff J _).1 (hS (f k))).2
  refine ⟨p,hSP,hmP,?_,?_⟩
  · rw [graph_energy_lower z hmP] at hze
    linarith
  · intro a q hq
    have hne : q.2 ≠ q.1 := ((Finset.mem_filter.mp hq).2 : q.1 < q.2).ne'
    apply trace_of_mem_all_tail hz a q hne
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [h,lower_lift] using (hZ a q hq).comp hf.tendsto_atTop

open GatedRayleigh SlaterCutoff

/-- Compactness of true normalized fixed-N repulsive near minimizers at
unbounded couplings. The limiting energy is the supremum of the original
finite-coupling infima, not a substituted model. -/
theorem repulsive_actual_unordered (n M : ℕ) (hM : 2*M ≤ n+2) :
    let J := (n+2:ℝ)/2-M
    let L := ⨆ k : ℕ, sInf (quotients (n:=n) J J (radius k))
    ∃ p : Configuration (n+2) → D n, jointSector J J p ∧ totalMass p = 1 ∧
      oscillator p ≤ L ∧ ∀ σ q, q ∈ PairAccounting.pairIndices (Fin (n+2)) →
        traceLinear q (p σ) = 0 := by
  dsimp only
  let J : ℝ := (n+2:ℝ)/2-M
  let E (k : ℕ) := sInf (quotients (n:=n) J J (radius k))
  obtain ⟨u,hu,htrace⟩ := repulsive_minimizing_packets n M hM
  have hmono : Monotone E := by
    intro a b hab
    apply repulsive_infimum_monotone n M hM (radius_pos a).le
    unfold radius
    exact add_le_add_right (Nat.cast_le.mpr hab) _
  have hAbove : BddAbove (range E) := by
    refine ⟨(n+2:ℝ)^2/2,?_⟩
    rintro _ ⟨k,rfl⟩
    exact (repulsive_infimum_bounds n M hM (radius_pos k).le).2
  have hlim : Tendsto (fun k => E k + (radius k)⁻¹) atTop (𝓝 (⨆ k, E k)) := by
    simpa only [add_zero] using (tendsto_atTop_ciSup hmono hAbove).add radius_inverse_tendsto
  refine repulsive_compact_unordered J ((n+2:ℝ)^2/2+1) (by positivity) u
    (fun k => (hu k).2.1) (fun k => (hu k).1) (fun k => (hu k).2.2.2) hlim ?_ htrace
  intro k
  rw [← add_zero (oscillator (u k))]
  have hm : 0 < totalMass (u k) := by rw [(hu k).2.1]; norm_num
  apply le_trans (add_le_add_left
    (mul_nonneg (radius_pos k).le (penalty_nonneg (u k) hm)) _)
  rw [← rayleigh_eq_oscillator_penalty _ _ hm]
  exact (hu k).2.2.1.le

end MaYang.RepulsiveCompact
