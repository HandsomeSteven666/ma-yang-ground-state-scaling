import MaYang.ChamberIntegral

/-! At fixed compact cutoff the gated state tends to the ordered-chamber restriction
in mass, trap, and each directional kinetic integral. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace MaYang.GateLimit
open ManyBodyCoordinates SlaterGates GateEstimate ChamberIntegral
variable {N : ℕ}

theorem seed_eq_smul_cutoff (ε : ℝ) (cut : Cartesian N → ℝ) :
    seed ε cut = fun x => gate ε x • cutoffSlater cut x := by
  ext x
  simp only [seed, cutoffSlater, Complex.real_smul]
  push_cast
  ring

theorem seed_derivative_formula (ε : ℝ) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (x v : Cartesian N) :
    fderiv ℝ (seed ε cut) x v =
      gate ε x • fderiv ℝ (cutoffSlater cut) x v +
       fderiv ℝ (gate ε) x v • cutoffSlater cut x := by
  rw [seed_eq_smul_cutoff, fderiv_smul
    ((gate_smooth ε).differentiable le_rfl x)
    ((cutoffSlater_smooth hc).differentiable le_rfl x)]
  rfl

theorem cutoff_tsupport {cut : Cartesian N → ℝ} :
    tsupport (cutoffSlater cut) ⊆ tsupport cut := by
  apply closure_mono
  intro x hx hn
  exact hx (by simp [cutoffSlater, hn])

theorem seed_tsupport (ε : ℝ) {cut : Cartesian N → ℝ} :
    tsupport (seed ε cut) ⊆ tsupport cut := by
  apply closure_mono
  intro x hx hn
  exact hx (by simp [seed, hn])

theorem weighted_chamber_tendsto (R : ℝ) {w : Cartesian N → ℝ} (hw : Continuous w)
    {U : ℕ → Cartesian N → ℂ} {u : Cartesian N → ℂ} (hcont : ∀ n, Continuous (U n))
    (hzero : ∀ n x, R < ‖x‖ → U n x = 0) (huzero : ∀ x, R < ‖x‖ → u x = 0)
    (hbound : ∃ C, 0 ≤ C ∧ ∀ n x, ‖x‖ ≤ R → ‖U n x‖ ≤ C)
    (hlim : ∀ᵐ x ∂(volume : Measure (Cartesian N)), ∀ᶠ n in atTop,
      U n x = (ordered N).indicator u x) :
    Tendsto (fun n => ∫ x, w x * ‖U n x‖ ^ 2) atTop
      (𝓝 (∫ x in ordered N, w x * ‖u x‖ ^ 2)) := by
  let K := Metric.closedBall (0 : Cartesian N) R
  let μ := (volume : Measure (Cartesian N)).restrict K
  have hfinite : IsFiniteMeasure μ := by
    constructor
    rw [show μ univ = (volume : Measure (Cartesian N)) K by simp [μ,Measure.restrict_apply]]
    exact (isCompact_closedBall _ _).measure_lt_top
  obtain ⟨C,hC,hC'⟩ := hbound
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Cartesian N) R).exists_bound_of_continuousOn
    hw.continuousOn
  have hd := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => w x * ‖U n x‖ ^ 2)
    (f := (ordered N).indicator (fun x => w x * ‖u x‖ ^ 2)) (fun _ => max B 0 * C ^ 2)
    (fun n => (hw.mul ((hcont n).norm.pow 2)).aestronglyMeasurable)
    (integrable_const _)
    (fun n => by
      filter_upwards [ae_restrict_mem (μ := volume) (s := K) measurableSet_closedBall] with x hx
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (norm_nonneg _)]
      exact mul_le_mul ((hB x hx).trans (le_max_left _ _))
        (pow_le_pow_left₀ (norm_nonneg _) (hC' n x (mem_closedBall_zero_iff.mp hx)) 2)
        (by positivity) (le_max_right _ _))
    (by
      filter_upwards [ae_mono Measure.restrict_le_self hlim] with x hx
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [hx] with n hn
      by_cases hm : x ∈ ordered N
      · rw [hn,indicator_of_mem hm,indicator_of_mem hm]
      · rw [hn,indicator_of_not_mem hm,indicator_of_not_mem hm]
        simp)
  have hU (n : ℕ) : (∫ x, w x * ‖U n x‖ ^ 2 ∂μ) = ∫ x, w x * ‖U n x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hzero n x (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h)))]
      simp)
  have hu : (∫ x, (ordered N).indicator (fun x => w x * ‖u x‖ ^ 2) x ∂μ) =
      ∫ x in ordered N, w x * ‖u x‖ ^ 2 := by
    rw [show μ = volume.restrict K from rfl, setIntegral_eq_integral_of_forall_compl_eq_zero,
      integral_indicator (measurableSet_ordered N)]
    intro x hx
    have hz := huzero x (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h)))
    by_cases hm : x ∈ ordered N
    · simp [indicator_of_mem hm, hz]
    · exact indicator_of_not_mem hm _
  simpa only [hU, hu] using hd


theorem exists_tsupport_ball {cut : Cartesian N → ℝ} (hcc : HasCompactSupport cut) :
    ∃ R, tsupport cut ⊆ Metric.closedBall (0 : Cartesian N) R := by
  obtain ⟨R, _, hR⟩ := hcc.exists_pos_le_norm
  refine ⟨R, closure_minimal ?_ Metric.isClosed_closedBall⟩
  intro x hx
  exact mem_closedBall_zero_iff.mpr (le_of_not_ge (fun h => hx (hR x h)))

theorem weighted_seed_tendsto {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    {w : Cartesian N → ℝ} (hw : Continuous w)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w x * ‖seed (ε n) cut x‖ ^ 2) atTop
      (𝓝 (∫ x in ordered N, w x * ‖cutoffSlater cut x‖ ^ 2)) := by
  classical
  obtain ⟨R,hR⟩ := exists_tsupport_ball hcc
  apply weighted_chamber_tendsto R hw (fun n => (seed_smooth (ε n) hc).continuous)
  · intro n x hx
    by_contra hn
    exact (not_le_of_gt hx) (mem_closedBall_zero_iff.mp (hR
      (seed_tsupport _ (subset_closure hn))))
  · intro x hx
    by_contra hn
    exact (not_le_of_gt hx) (mem_closedBall_zero_iff.mp (hR
      (cutoff_tsupport (subset_closure hn))))
  · obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Cartesian N) R).exists_bound_of_continuousOn
      (cutoffSlater_smooth hc).continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun n x hx => ?_⟩
    rw [seed_eq_smul_cutoff, norm_smul, Real.norm_of_nonneg (gate_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (gate_le_one _ _)).trans
      ((hC x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _))
  · apply Eventually.of_forall
    intro x
    filter_upwards [eventually_gate_eq_chamber hε ht x] with n hn
    rw [seed_eq_smul_cutoff]
    dsimp only
    rw [hn]
    by_cases hm : StrictMono x
    · simp [hm, indicator_of_mem (show x ∈ ordered N from hm)]
    · simp [hm, indicator_of_not_mem (show x ∉ ordered N from hm)]

theorem weighted_seed_derivative_tendsto {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    {w : Cartesian N → ℝ} (hw : Continuous w) (v : Cartesian N)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w x * ‖fderiv ℝ (seed (ε n) cut) x v‖ ^ 2) atTop
      (𝓝 (∫ x in ordered N, w x * ‖fderiv ℝ (cutoffSlater cut) x v‖ ^ 2)) := by
  classical
  obtain ⟨R,hR⟩ := exists_tsupport_ball hcc
  have contEval (f : Cartesian N → ℂ) (hf : ContDiff ℝ 1 f) :
      Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  apply weighted_chamber_tendsto R hw (fun n => contEval _ (seed_smooth (ε n) hc))
  · intro n x hx
    rw [fderiv_of_not_mem_tsupport ℝ (fun hm =>
      (not_le_of_gt hx) (mem_closedBall_zero_iff.mp (hR (seed_tsupport (ε n) hm))))]
    rfl
  · intro x hx
    rw [fderiv_of_not_mem_tsupport ℝ (fun hm =>
      (not_le_of_gt hx) (mem_closedBall_zero_iff.mp (hR (cutoff_tsupport hm))))]
    rfl
  · obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : Cartesian N) R).exists_bound_of_continuousOn
      (contEval _ (cutoffSlater_smooth hc)).continuousOn
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Cartesian N) R).exists_bound_of_continuousOn
      hc.continuous.continuousOn
    obtain ⟨K,hK,hK'⟩ := slater_mul_gate_derivative_uniform (N := N) R
    refine ⟨max A 0 + max B 0 * (K * ‖v‖), by positivity, fun n x hx => ?_⟩
    rw [seed_derivative_formula _ hc]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_smul, Real.norm_of_nonneg (gate_nonneg _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (gate_le_one _ _)).trans
        ((hA x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _))
    · have hnorm : ‖fderiv ℝ (gate (ε n)) x v • cutoffSlater cut x‖ =
          ‖cut x‖ * ‖SlaterTrial.slater N x * fderiv ℝ (gate (ε n)) x v‖ := by
        rw [norm_smul, cutoffSlater, Complex.norm_real, norm_mul, norm_mul]
        ring
      rw [hnorm]
      exact mul_le_mul ((hB x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _))
        (hK' _ (hε n) x v hx) (norm_nonneg _) (le_max_right _ _)
  · filter_upwards [MaYang.ae_injective_coordinates (I := Fin N)] with x hx
    filter_upwards [eventually_gate_eq_chamber hε ht x,
      eventually_gate_derivative_zero hε ht hx v] with n hn hd
    rw [seed_derivative_formula _ hc,hn,hd]
    by_cases hm : StrictMono x
    · simp [hm, indicator_of_mem (show x ∈ ordered N from hm)]
    · simp [hm, indicator_of_not_mem (show x ∉ ordered N from hm)]


open FermionicSector PacketNorm

theorem symmetric_weight_seed_tendsto {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    (hcut : ∀ τ x, cut (permCoordinates τ x) = cut x)
    {w : Cartesian N → ℝ} (hw : Continuous w)
    (hwperm : ∀ τ x, w (permCoordinates τ x) = w x)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
      ∫ x, w x * ‖seed (ε n) cut x‖ ^ 2) atTop
      (𝓝 (∫ x, w x * ‖cutoffSlater cut x‖ ^ 2)) := by
  have hs : HasCompactSupport (cutoffSlater cut) :=
    hcc.of_isClosed_subset isClosed_closure cutoff_tsupport
  have hq : Integrable (fun x => w x * ‖cutoffSlater cut x‖ ^ 2) volume :=
    (hw.mul ((cutoffSlater_smooth hc).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left
  have heq := integral_ordered_mul _ hq (fun τ x => by
    rw [hwperm, cutoffSlater_mass_permute cut hcut])
  rw [← heq]
  exact tendsto_const_nhds.mul (weighted_seed_tendsto hc hcc hw hε ht)

theorem symmetric_kinetic_seed_tendsto {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    (hcut : ∀ τ x, cut (permCoordinates τ x) = cut x)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
      ∫ x, ∑ k : Fin N, ‖fderiv ℝ (seed (ε n) cut) x (Pi.single k 1)‖ ^ 2) atTop
      (𝓝 (∫ x, ∑ k : Fin N, ‖fderiv ℝ (cutoffSlater cut) x (Pi.single k 1)‖ ^ 2)) := by
  classical
  have ker (f : Cartesian N → ℂ) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
      (k : Fin N) :
      Integrable (fun x => ‖fderiv ℝ f x (Pi.single k 1)‖ ^ 2)
        (volume : Measure (Cartesian N)) :=
    (((hf.continuous_fderiv_apply le_rfl).comp
      (continuous_id.prodMk continuous_const)).norm.pow 2).integrable_of_hasCompactSupport
        ((hs.fderiv_apply ℝ (Pi.single k 1)).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hs : HasCompactSupport (cutoffSlater cut) :=
    hcc.of_isClosed_subset isClosed_closure cutoff_tsupport
  have hq := ker _ (cutoffSlater_smooth hc) hs
  have heq := integral_ordered_mul _
    (integrable_finset_sum _ (fun k _ => hq k)) (cutoffSlater_kinetic_permute cut hc hcut)
  rw [← heq]
  apply tendsto_const_nhds.mul
  simp_rw [integral_finset_sum _ (fun k _ =>
    ker _ (seed_smooth _ hc) (seed_compact _ hcc) k)]
  rw [integral_finset_sum _ (fun k _ => (hq k).integrableOn)]
  exact tendsto_finset_sum _ (fun k _ => by
    simpa only [one_mul] using weighted_seed_derivative_tendsto hc hcc
      (w := fun _ => 1) continuous_const (Pi.single k 1) hε ht)


open PhysicalSpin TrappedGraphLinear

theorem gatedGraph_mass_tendsto {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    (hcut : ∀ τ x, cut (permCoordinates τ x) = cut x)
    (v : Configuration N → ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ∑ σ : Configuration N,
      ‖stateLinear N (gatedGraph (ε n) hc hcc v σ) x‖ ^ 2) atTop
      (𝓝 ((∑ σ, v σ ^ 2) * ∫ x, ‖cutoffSlater cut x‖ ^ 2)) := by
  have heq (n : ℕ) := integral_congr_ae (gatedGraph_mass_density_ae (ε n) hc hcc v)
  simp_rw [heq, packet_seed_mass_integral (hε _) hc hcc v]
  apply tendsto_const_nhds.mul
  simpa only [one_mul] using symmetric_weight_seed_tendsto hc hcc hcut
    (w := fun _ => 1) continuous_const (fun _ _ => rfl) hε ht

theorem gatedGraph_trap_tendsto {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    (hcut : ∀ τ x, cut (permCoordinates τ x) = cut x)
    (v : Configuration N → ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, trapWeight x * ∑ σ : Configuration N,
      ‖stateLinear N (gatedGraph (ε n) hc hcc v σ) x‖ ^ 2) atTop
      (𝓝 ((∑ σ, v σ ^ 2) * ∫ x, trapWeight x * ‖cutoffSlater cut x‖ ^ 2)) := by
  have heq (n : ℕ) :
      (∫ x, trapWeight x * ∑ σ : Configuration N,
        ‖stateLinear N (gatedGraph (ε n) hc hcc v σ) x‖ ^ 2) =
      ∫ x, trapWeight x * ∑ σ : Configuration N, ‖SmoothChamber.packet (seed (ε n) cut) v σ x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [gatedGraph_mass_density_ae (ε n) hc hcc v] with x hx
    exact congrArg (trapWeight x * ·) hx
  simp_rw [heq, packet_seed_trap_integral (hε _) hc hcc v]
  apply tendsto_const_nhds.mul
  exact symmetric_weight_seed_tendsto hc hcc hcut
    (continuous_finset_sum _ (fun k _ => (continuous_apply k).pow 2)) trapWeight_perm hε ht

theorem gatedGraph_kinetic_tendsto {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    (hcut : ∀ τ x, cut (permCoordinates τ x) = cut x)
    (v : Configuration N → ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ∑ σ : Configuration N, ∑ k : Fin N,
      ‖derivativeLinear k (gatedGraph (ε n) hc hcc v σ) x‖ ^ 2) atTop
      (𝓝 ((∑ σ, v σ ^ 2) *
        ∫ x, ∑ k : Fin N, ‖fderiv ℝ (cutoffSlater cut) x (Pi.single k 1)‖ ^ 2)) := by
  have heq (n : ℕ) := integral_congr_ae (gatedGraph_kinetic_density_ae (ε n) hc hcc v)
  simp_rw [heq, packet_seed_kinetic_integral (hε _) hc hcc v]
  apply tendsto_const_nhds.mul
  exact symmetric_kinetic_seed_tendsto hc hcc hcut hε ht

end MaYang.GateLimit
