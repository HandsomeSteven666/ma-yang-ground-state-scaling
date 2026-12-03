import MaYang.IMSPartition
import MaYang.TrappedVariational
import MaYang.CanonicalBulkFiniteLower
import MaYang.CanonicalCellCounting
import MaYang.SpinWeightDensity
import MaYang.WeakAttractiveScaling

/-! General trapped scaling lower bound (Sections 5, 7, 8, 9 of the scaling-limit proof).
Using the shifted 1D C¹ IMS partition of unity from `IMSPartition`, finite Dirichlet
box lower bounds from `CanonicalBulkFiniteLower`, elementary 1D Poincaré for singletons,
and the exact scaling invariance + joint continuity of `trappedFunctional` from
`TrappedVariational`, we prove:
  liminf_k E_{N_k, J_k}(t * √N_k) / N_k^2 ≥ F_t(1/2 - b, 1/2 + b)
for all signed couplings `t ∈ ℝ` and all admissible spin sequences `J_k / N_k → b`. -/

open Set MeasureTheory Filter Function
open scoped BigOperators ContDiff Topology

namespace MaYang.TrappedLowerBound

open ManyBodyCoordinates PhysicalSpin SpinWeights FermionicSector
  SmoothTrappedTrial TrappedGraphLinear CartesianWeakGraph CartesianContactSum CartesianTraceLinear
  PhysicalLadderEnergy PhysicalSpinDecomposition SpinSmoothDensity SpinWeightDensity
  RankShiftSmoothIntegrable MollifierLtwo MinoritySlices BlockCoordinates
  CanonicalIntervalMeasures CanonicalBoxLowerLift CanonicalWallSlices WallPermutation
  CanonicalCellCounting CanonicalHomogeneousDirichlet CanonicalClosedQuadrantBulk
  CanonicalBulkUniform CanonicalBulkFiniteLower CanonicalBulkRationalRay
  DirichletSineUpper TrappedVariational IMSPartition PolarizedRepulsiveScaling
  RepulsivePenalty

private theorem lp_norm_sq_integral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp [inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]

/-! ### Part 1: Step-profile lower bound for a cell assignment -/

private theorem integrable_indicator_Ico_const (a b c : ℝ) :
    Integrable ((Ico a b).indicator (fun _ : ℝ => c)) volume :=
  (integrableOn_const.mpr (Or.inr measure_Ico_lt_top)).integrable_indicator measurableSet_Ico

private theorem integrable_indicator_Ico_sq_mul (a b c : ℝ) :
    Integrable (fun y : ℝ => y ^ 2 / 2 * (Ico a b).indicator (fun _ : ℝ => c) y) volume := by
  let M : ℝ := max (a ^ 2) (b ^ 2) / 2 * |c|
  have hdom : Integrable ((Ico a b).indicator (fun _ : ℝ => M)) volume :=
    integrable_indicator_Ico_const a b M
  refine hdom.mono'
    (((measurable_id.pow_const 2).div_const 2).mul
      (measurable_const.indicator measurableSet_Ico)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ico a b
  · rw [indicator_of_mem hy, indicator_of_mem hy, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / 2)]
    have hy2 : y ^ 2 ≤ max (a ^ 2) (b ^ 2) :=
      CanonicalTwoDirichlet.square_le_max_endpoints ⟨hy.1, hy.2.le⟩
    have hy2' : y ^ 2 / 2 ≤ max (a ^ 2) (b ^ 2) / 2 :=
      div_le_div_of_nonneg_right hy2 (by norm_num)
    exact mul_le_mul_of_nonneg_right hy2' (abs_nonneg c)
  · rw [indicator_of_not_mem hy, indicator_of_not_mem hy, mul_zero, norm_zero]

/-- For any finite cell assignment `k : Fin N → ℤ` into a finite window `F`, the piecewise
constant profile assigning density `(D_m/(δN), U_m/(δN))` to each shifted base cell
`J_m = [(m+s)δ, (m+s+1)δ)` is admissible with total mass `(M/N, (N-M)/N)`, hence its
scaled energy bounds `scaledTrappedFunctional` from above. -/
theorem step_profile_scaled_ge
    {N M : ℕ} (hN : 0 < N) {σ : Configuration N} (hM : downCount σ = M)
    {F : Finset ℤ} {k : Fin N → ℤ} (hkF : ∀ i, k i ∈ F)
    {u ε η δ s : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) (hδ : 0 < δ) :
    let D : ℤ → ℕ := fun m => ((Finset.univ.filter fun i : Fin N => k i = m).filter fun i => σ i = false).card
    let U : ℤ → ℕ := fun m => ((Finset.univ.filter fun i : Fin N => k i = m).filter fun i => σ i = true).card
    let J : ℤ → Set ℝ := fun m => Ico (((m : ℝ) + s) * δ) (((m : ℝ) + s + 1) * δ)
    scaledTrappedFunctional u (1 + 2 * ε) (1 - η) ((M : ℝ) / (N : ℝ)) (((N - M : ℕ) : ℝ) / (N : ℝ)) ≤
      ∑ m ∈ F,
        (δ * (1 + 2 * ε) *
            quadrantBulk u (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))
              (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε)) +
          (1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ))) *
            (∫ y in J m, y ^ 2 / 2)) := by
  intro D U J
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδN : 0 < δ * (N : ℝ) := mul_pos hδ hNr
  have ha_pos : 0 < 1 + 2 * ε := by linarith
  have hc_pos : 0 < 1 - η := by linarith
  have hJ_meas : ∀ m : ℤ, MeasurableSet (J m) := fun _ => measurableSet_Ico
  have hJ_vol : ∀ m : ℤ, volume.real (J m) = δ := fun m => by
    dsimp only [J]
    rw [Measure.real, Real.volume_Ico, show ((m : ℝ) + s + 1) * δ - ((m : ℝ) + s) * δ = δ by ring,
      ENNReal.toReal_ofReal hδ.le]
  have hJ_disj : Set.PairwiseDisjoint (F : Set ℤ) J := by
    intro m1 _ m2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    have h1a : ((m1 : ℝ) + s) * δ ≤ y := hy1.1
    have h1b : y < ((m1 : ℝ) + s + 1) * δ := hy1.2
    have h2a : ((m2 : ℝ) + s) * δ ≤ y := hy2.1
    have h2b : y < ((m2 : ℝ) + s + 1) * δ := hy2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m1 : ℝ) + 1 ≤ (m2 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      nlinarith
    · have : (m2 : ℝ) + 1 ≤ (m1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  have hD_sum : (∑ m ∈ F, D m) = M := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i : Fin N => σ i = false)
      (t := F) (g := k) (fun i _ => hkF i) (f := fun _ => (1 : ℕ))
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hfib
    rw [← hM, downCount, ← hfib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    dsimp only [D]; congr 1; ext i; simp [and_comm]
  have hU_sum : (∑ m ∈ F, U m) = N - M := by
    have hup : (Finset.univ.filter fun i : Fin N => σ i = true).card = N - M := by
      have htot := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin N)))
        (p := fun i => σ i = false)
      have hcompl : (Finset.univ.filter fun i : Fin N => ¬ σ i = false) =
          Finset.univ.filter fun i : Fin N => σ i = true := by
        ext i; cases σ i <;> simp
      rw [hcompl, Finset.card_univ, Fintype.card_fin] at htot
      have hd : (Finset.univ.filter fun i : Fin N => σ i = false).card = M := hM
      omega
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i : Fin N => σ i = true)
      (t := F) (g := k) (fun i _ => hkF i) (f := fun _ => (1 : ℕ))
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hfib
    rw [← hup, ← hfib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    dsimp only [U]; congr 1; ext i; simp [and_comm]
  let rD : ℝ → ℝ := fun y => ∑ m ∈ F, (J m).indicator (fun _ => (D m : ℝ) / (δ * (N : ℝ))) y
  let rU : ℝ → ℝ := fun y => ∑ m ∈ F, (J m).indicator (fun _ => (U m : ℝ) / (δ * (N : ℝ))) y
  have hrD_nn : ∀ y, 0 ≤ rD y := fun y =>
    Finset.sum_nonneg fun m _ => indicator_nonneg (fun _ _ => by positivity) y
  have hrU_nn : ∀ y, 0 ≤ rU y := fun y =>
    Finset.sum_nonneg fun m _ => indicator_nonneg (fun _ _ => by positivity) y
  have hrD_on : ∀ m ∈ F, ∀ y ∈ J m, rD y = (D m : ℝ) / (δ * (N : ℝ)) := by
    intro m hm y hy
    dsimp only [rD]
    rw [Finset.sum_eq_single m]
    · simp [hy]
    · intro m' hm' hne
      have hnot : y ∉ J m' := Set.disjoint_left.1 (hJ_disj hm hm' hne.symm) hy
      simp [hnot]
    · intro hnot; exact absurd hm hnot
  have hrU_on : ∀ m ∈ F, ∀ y ∈ J m, rU y = (U m : ℝ) / (δ * (N : ℝ)) := by
    intro m hm y hy
    dsimp only [rU]
    rw [Finset.sum_eq_single m]
    · simp [hy]
    · intro m' hm' hne
      have hnot : y ∉ J m' := Set.disjoint_left.1 (hJ_disj hm hm' hne.symm) hy
      simp [hnot]
    · intro hnot; exact absurd hm hnot
  have hr_out : ∀ y, y ∉ (⋃ m ∈ F, J m) → rD y = 0 ∧ rU y = 0 := by
    intro y hy
    simp only [mem_iUnion, not_exists] at hy
    constructor
    · exact Finset.sum_eq_zero fun m hm => indicator_of_not_mem (hy m hm) _
    · exact Finset.sum_eq_zero fun m hm => indicator_of_not_mem (hy m hm) _
  have hcube_int : ∀ (f : ℤ → ℝ),
      Integrable (fun y => (∑ m ∈ F, (J m).indicator (fun _ => f m) y) ^ 3) volume := by
    intro f
    have heq : (fun y => (∑ m ∈ F, (J m).indicator (fun _ => f m) y) ^ 3) =
        fun y => ∑ m ∈ F, (J m).indicator (fun _ => (f m) ^ 3) y := by
      funext y
      by_cases hy : ∃ m ∈ F, y ∈ J m
      · obtain ⟨m, hm, hym⟩ := hy
        rw [Finset.sum_eq_single m (fun m' hm' hne => by
              simp [Set.disjoint_left.1 (hJ_disj hm hm' hne.symm) hym]) (fun h => absurd hm h),
          Finset.sum_eq_single m (fun m' hm' hne => by
              simp [Set.disjoint_left.1 (hJ_disj hm hm' hne.symm) hym]) (fun h => absurd hm h)]
        simp [hym]
      · push_neg at hy
        rw [Finset.sum_eq_zero fun m hm => indicator_of_not_mem (hy m hm) _,
          Finset.sum_eq_zero fun m hm => indicator_of_not_mem (hy m hm) _,
          zero_pow (by norm_num)]
    rw [heq]
    exact integrable_finset_sum F fun m _ => integrable_indicator_Ico_const _ _ _
  let ρ : AdmissibleProfile ((M : ℝ) / (N : ℝ)) (((N - M : ℕ) : ℝ) / (N : ℝ)) :=
    { rD := rD
      rU := rU
      measD := Finset.measurable_sum F fun m _ => measurable_const.indicator (hJ_meas m)
      measU := Finset.measurable_sum F fun m _ => measurable_const.indicator (hJ_meas m)
      nonnegD := hrD_nn
      nonnegU := hrU_nn
      intD := integrable_finset_sum F fun m _ => integrable_indicator_Ico_const _ _ _
      intU := integrable_finset_sum F fun m _ => integrable_indicator_Ico_const _ _ _
      massD := by
        dsimp only [rD]
        rw [integral_finset_sum F fun m _ => integrable_indicator_Ico_const _ _ _]
        have hterm : ∀ m ∈ F,
            (∫ y : ℝ, (J m).indicator (fun _ => (D m : ℝ) / (δ * (N : ℝ))) y) =
              (D m : ℝ) / (N : ℝ) := fun m _ => by
          rw [integral_indicator (hJ_meas m), setIntegral_const, smul_eq_mul, hJ_vol m]
          field_simp [hδ.ne', hNr.ne']; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
        congr 1; exact_mod_cast hD_sum
      massU := by
        dsimp only [rU]
        rw [integral_finset_sum F fun m _ => integrable_indicator_Ico_const _ _ _]
        have hterm : ∀ m ∈ F,
            (∫ y : ℝ, (J m).indicator (fun _ => (U m : ℝ) / (δ * (N : ℝ))) y) =
              (U m : ℝ) / (N : ℝ) := fun m _ => by
          rw [integral_indicator (hJ_meas m), setIntegral_const, smul_eq_mul, hJ_vol m]
          field_simp [hδ.ne', hNr.ne']; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
        congr 1; exact_mod_cast hU_sum
      cubeD := hcube_int fun m => (D m : ℝ) / (δ * (N : ℝ))
      cubeU := hcube_int fun m => (U m : ℝ) / (δ * (N : ℝ))
      momD := by
        have heq : (fun y => y ^ 2 / 2 * rD y) =
            fun y => ∑ m ∈ F, y ^ 2 / 2 * (J m).indicator (fun _ => (D m : ℝ) / (δ * (N : ℝ))) y := by
          funext y; dsimp only [rD]; rw [Finset.mul_sum]
        rw [heq]
        exact integrable_finset_sum F fun m _ => integrable_indicator_Ico_sq_mul _ _ _
      momU := by
        have heq : (fun y => y ^ 2 / 2 * rU y) =
            fun y => ∑ m ∈ F, y ^ 2 / 2 * (J m).indicator (fun _ => (U m : ℝ) / (δ * (N : ℝ))) y := by
          funext y; dsimp only [rU]; rw [Finset.mul_sum]
        rw [heq]
        exact integrable_finset_sum F fun m _ => integrable_indicator_Ico_sq_mul _ _ _ }
  have henergy_eq :
      scaledProfileEnergy u (1 + 2 * ε) (1 - η) ρ =
        ∑ m ∈ F,
          (δ * (1 + 2 * ε) *
              quadrantBulk u (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))
                (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε)) +
            (1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ))) *
              (∫ y in J m, y ^ 2 / 2)) := by
    unfold scaledProfileEnergy
    have hbulk_int : Integrable (fun y => (1 + 2 * ε) * quadrantBulk u (ρ.rD y / (1 + 2 * ε))
        (ρ.rU y / (1 + 2 * ε))) volume := by
      have heq : (fun y => (1 + 2 * ε) * quadrantBulk u (ρ.rD y / (1 + 2 * ε))
            (ρ.rU y / (1 + 2 * ε))) =
          fun y => ∑ m ∈ F, (J m).indicator (fun _ =>
            (1 + 2 * ε) * quadrantBulk u (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))
              (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))) y := by
        funext y
        by_cases hy : ∃ m ∈ F, y ∈ J m
        · obtain ⟨m, hm, hym⟩ := hy
          rw [Finset.sum_eq_single m (fun m' hm' hne => by
                simp [Set.disjoint_left.1 (hJ_disj hm hm' hne.symm) hym]) (fun h => absurd hm h),
            indicator_of_mem hym]
          change (1 + 2 * ε) * quadrantBulk u (rD y / (1 + 2 * ε)) (rU y / (1 + 2 * ε)) = _
          rw [hrD_on m hm y hym, hrU_on m hm y hym]
        · push_neg at hy
          rw [Finset.sum_eq_zero fun m hm => indicator_of_not_mem (hy m hm) _]
          have h0 := hr_out y (by simpa using hy)
          change (1 + 2 * ε) * quadrantBulk u (rD y / (1 + 2 * ε)) (rU y / (1 + 2 * ε)) = 0
          rw [h0.1, h0.2, zero_div]
          simp [quadrantBulk]
      rw [heq]
      exact integrable_finset_sum F fun m _ => integrable_indicator_Ico_const _ _ _
    have htrap_int : Integrable (fun y => (1 - η) * (y ^ 2 / 2 * (ρ.rD y + ρ.rU y))) volume := by
      have heq : (fun y => (1 - η) * (y ^ 2 / 2 * (ρ.rD y + ρ.rU y))) =
          fun y => (1 - η) * (y ^ 2 / 2 * ρ.rD y + y ^ 2 / 2 * ρ.rU y) := by funext y; ring
      rw [heq]
      exact (ρ.momD.add ρ.momU).const_mul (1 - η)
    have htot_int : Integrable (fun y =>
        (1 + 2 * ε) * quadrantBulk u (ρ.rD y / (1 + 2 * ε)) (ρ.rU y / (1 + 2 * ε)) +
          (1 - η) * (y ^ 2 / 2 * (ρ.rD y + ρ.rU y))) volume :=
      hbulk_int.add htrap_int
    have hsupp_zero : ∀ y, y ∉ (⋃ m ∈ F, J m) →
        (1 + 2 * ε) * quadrantBulk u (ρ.rD y / (1 + 2 * ε)) (ρ.rU y / (1 + 2 * ε)) +
          (1 - η) * (y ^ 2 / 2 * (ρ.rD y + ρ.rU y)) = 0 := by
      intro y hy
      have h0 := hr_out y hy
      change (1 + 2 * ε) * quadrantBulk u (rD y / (1 + 2 * ε)) (rU y / (1 + 2 * ε)) +
        (1 - η) * (y ^ 2 / 2 * (rD y + rU y)) = 0
      rw [h0.1, h0.2, zero_div, add_zero, mul_zero, mul_zero, add_zero]
      simp [quadrantBulk]
    have hrestrict : (∫ y : ℝ, (1 + 2 * ε) * quadrantBulk u (ρ.rD y / (1 + 2 * ε))
          (ρ.rU y / (1 + 2 * ε)) + (1 - η) * (y ^ 2 / 2 * (ρ.rD y + ρ.rU y))) =
        ∫ y in (⋃ m ∈ F, J m), ((1 + 2 * ε) * quadrantBulk u (ρ.rD y / (1 + 2 * ε))
          (ρ.rU y / (1 + 2 * ε)) + (1 - η) * (y ^ 2 / 2 * (ρ.rD y + ρ.rU y))) := by
      rw [← integral_indicator (Finset.measurableSet_biUnion F fun m _ => hJ_meas m)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ ⋃ m ∈ F, J m
      · simp [hy]
      · simp [hy, hsupp_zero y hy]
    rw [hrestrict, integral_finset_biUnion F (fun m _ => hJ_meas m) hJ_disj
      (fun m _ => htot_int.integrableOn)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hcongr : EqOn (fun y => (1 + 2 * ε) * quadrantBulk u (ρ.rD y / (1 + 2 * ε))
          (ρ.rU y / (1 + 2 * ε)) + (1 - η) * (y ^ 2 / 2 * (ρ.rD y + ρ.rU y)))
        (fun y => (1 + 2 * ε) * quadrantBulk u (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))
          (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε)) +
          ((1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ)))) * (y ^ 2 / 2)) (J m) := by
      intro y hy
      change (1 + 2 * ε) * quadrantBulk u (rD y / (1 + 2 * ε)) (rU y / (1 + 2 * ε)) +
        (1 - η) * (y ^ 2 / 2 * (rD y + rU y)) = _
      rw [hrD_on m hm y hy, hrU_on m hm y hy]
      ring
    rw [setIntegral_congr_fun (hJ_meas m) hcongr]
    have h1 : IntegrableOn (fun _ : ℝ => (1 + 2 * ε) * quadrantBulk u
        (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))
        (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))) (J m) volume :=
      integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
    have h2 : IntegrableOn (fun y : ℝ =>
        ((1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ)))) * (y ^ 2 / 2)) (J m) volume := by
      have hsq : IntegrableOn (fun y : ℝ => y ^ 2 / 2) (J m) volume :=
        ((continuous_id.pow 2).div_const 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
      exact hsq.const_mul _
    rw [integral_add h1 h2, setIntegral_const, smul_eq_mul, hJ_vol m, integral_const_mul]
    ring
  rw [← henergy_eq]
  have hbb : BddBelow (range fun r : AdmissibleProfile ((M : ℝ) / (N : ℝ))
      (((N - M : ℕ) : ℝ) / (N : ℝ)) => scaledProfileEnergy u (1 + 2 * ε) (1 - η) r) := by
    refine ⟨-(28 / 3 : ℝ) * (max (-u) 0) ^ 2 * ((M : ℝ) / (N : ℝ) + ((N - M : ℕ) : ℝ) / (N : ℝ)), ?_⟩
    rintro _ ⟨r, rfl⟩
    unfold scaledProfileEnergy
    have hpt : ∀ y : ℝ,
        -((28 / 3 : ℝ) * (max (-u) 0) ^ 2) * (r.rD y + r.rU y) ≤
          (1 + 2 * ε) * quadrantBulk u (r.rD y / (1 + 2 * ε)) (r.rU y / (1 + 2 * ε)) +
            (1 - η) * (y ^ 2 / 2 * (r.rD y + r.rU y)) := by
      intro y
      have hst := quadrantBulk_stability_lower u (r.rD y / (1 + 2 * ε)) (r.rU y / (1 + 2 * ε))
        (1 / 2 : ℝ) (div_nonneg (r.nonnegD y) ha_pos.le) (div_nonneg (r.nonnegU y) ha_pos.le)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hmul := mul_le_mul_of_nonneg_left hst ha_pos.le
      have htrap_nn : 0 ≤ (1 - η) * (y ^ 2 / 2 * (r.rD y + r.rU y)) :=
        mul_nonneg hc_pos.le (mul_nonneg (by positivity) (add_nonneg (r.nonnegD y) (r.nonnegU y)))
      have hmin : min (r.rD y / (1 + 2 * ε)) (r.rU y / (1 + 2 * ε)) ≤ (r.rD y + r.rU y) / (1 + 2 * ε) := by
        have h1 : min (r.rD y / (1 + 2 * ε)) (r.rU y / (1 + 2 * ε)) ≤ r.rD y / (1 + 2 * ε) := min_le_left _ _
        have h2 : 0 ≤ r.rU y / (1 + 2 * ε) := div_nonneg (r.nonnegU y) ha_pos.le
        rw [add_div]; linarith
      have hcube_nn : 0 ≤ (1 + 2 * ε) * ((1 - 1 / 2 : ℝ) * (Real.pi ^ 2 / 6 *
          ((r.rD y / (1 + 2 * ε)) ^ 3 + (r.rU y / (1 + 2 * ε)) ^ 3))) := by
        have h1 := pow_nonneg (div_nonneg (r.nonnegD y) ha_pos.le) 3
        have h2 := pow_nonneg (div_nonneg (r.nonnegU y) ha_pos.le) 3
        positivity
      have hcoef : (1 + 2 * ε) * ((14 / 3 : ℝ) * (max (-u) 0) ^ 2 / (1 / 2) *
            min (r.rD y / (1 + 2 * ε)) (r.rU y / (1 + 2 * ε))) ≤
          (28 / 3 : ℝ) * (max (-u) 0) ^ 2 * (r.rD y + r.rU y) := by
        calc
          _ ≤ (1 + 2 * ε) * ((14 / 3 : ℝ) * (max (-u) 0) ^ 2 / (1 / 2) *
                ((r.rD y + r.rU y) / (1 + 2 * ε))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin (by positivity)) ha_pos.le
          _ = (28 / 3 : ℝ) * (max (-u) 0) ^ 2 * (r.rD y + r.rU y) := by
            field_simp [ha_pos.ne']; ring
      linarith
    have hint_l : Integrable (fun y => -((28 / 3 : ℝ) * (max (-u) 0) ^ 2) * (r.rD y + r.rU y)) volume :=
      (r.intD.add r.intU).const_mul _
    have hint_r : Integrable (fun y =>
        (1 + 2 * ε) * quadrantBulk u (r.rD y / (1 + 2 * ε)) (r.rU y / (1 + 2 * ε)) +
          (1 - η) * (y ^ 2 / 2 * (r.rD y + r.rU y))) volume := by
      have hb_int : Integrable (fun y => (1 + 2 * ε) * quadrantBulk u (r.rD y / (1 + 2 * ε))
          (r.rU y / (1 + 2 * ε))) volume := by
        have hdom : Integrable (fun y => (1 + 2 * ε) * ((Real.pi ^ 2 / 6) *
              (4 * ((r.rD y / (1 + 2 * ε)) ^ 3 + (r.rU y / (1 + 2 * ε)) ^ 3)) +
              (28 / 3 : ℝ) * (max (-u) 0) ^ 2 * (r.rD y / (1 + 2 * ε) + r.rU y / (1 + 2 * ε)))) volume := by
          have h1 : Integrable (fun y => (r.rD y / (1 + 2 * ε)) ^ 3) volume := by
            have : (fun y => (r.rD y / (1 + 2 * ε)) ^ 3) = fun y => r.rD y ^ 3 * ((1 + 2 * ε) ^ 3)⁻¹ := by
              funext y; rw [div_pow, div_eq_mul_inv]
            rw [this]; exact r.cubeD.mul_const _
          have h2 : Integrable (fun y => (r.rU y / (1 + 2 * ε)) ^ 3) volume := by
            have : (fun y => (r.rU y / (1 + 2 * ε)) ^ 3) = fun y => r.rU y ^ 3 * ((1 + 2 * ε) ^ 3)⁻¹ := by
              funext y; rw [div_pow, div_eq_mul_inv]
            rw [this]; exact r.cubeU.mul_const _
          exact (((((h1.add h2).const_mul 4).const_mul _).add
            (((r.intD.div_const _).add (r.intU.div_const _)).const_mul _))).const_mul _
        refine hdom.mono' ?_ (Eventually.of_forall fun y => ?_)
        · have hc : Continuous (fun p : quadrant => quadrantBulk u p.1.1 p.1.2) :=
            continuousOn_iff_continuous_restrict.mp (quadrantBulk_continuousOn u)
          have hm : Measurable (fun y : ℝ => (⟨(r.rD y / (1 + 2 * ε), r.rU y / (1 + 2 * ε)),
              div_nonneg (r.nonnegD y) ha_pos.le, div_nonneg (r.nonnegU y) ha_pos.le⟩ : quadrant)) :=
            ((r.measD.div_const _).prodMk (r.measU.div_const _)).subtype_mk
          exact ((hc.measurable.comp hm).const_mul (1 + 2 * ε)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos]
          refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
          have habs := quadrantBulk_abs_bound u (r.rD y / (1 + 2 * ε)) (r.rU y / (1 + 2 * ε))
            (div_nonneg (r.nonnegD y) ha_pos.le) (div_nonneg (r.nonnegU y) ha_pos.le)
          have hcub : (r.rD y / (1 + 2 * ε) + r.rU y / (1 + 2 * ε)) ^ 3 ≤
              4 * ((r.rD y / (1 + 2 * ε)) ^ 3 + (r.rU y / (1 + 2 * ε)) ^ 3) := by
            have h0 := add_nonneg (div_nonneg (r.nonnegD y) ha_pos.le) (div_nonneg (r.nonnegU y) ha_pos.le)
            have hsq := mul_nonneg h0 (sq_nonneg (r.rD y / (1 + 2 * ε) - r.rU y / (1 + 2 * ε)))
            nlinarith
          have hc1 : 0 ≤ Real.pi ^ 2 / 6 := by positivity
          linarith [mul_le_mul_of_nonneg_left hcub hc1]
      have ht_int : Integrable (fun y => (1 - η) * (y ^ 2 / 2 * (r.rD y + r.rU y))) volume := by
        have heq : (fun y => (1 - η) * (y ^ 2 / 2 * (r.rD y + r.rU y))) =
            fun y => (1 - η) * (y ^ 2 / 2 * r.rD y + y ^ 2 / 2 * r.rU y) := by funext y; ring
        rw [heq]; exact (r.momD.add r.momU).const_mul (1 - η)
      exact hb_int.add ht_int
    have hmono := integral_mono hint_l hint_r hpt
    rw [integral_const_mul, integral_add r.intD r.intU, r.massD, r.massU] at hmono
    linarith
  exact csInf_le hbb ⟨ρ, rfl⟩

/-! ### Part 2: Single-cell Dirichlet slice lower bound -/

set_option maxHeartbeats 1200000 in
/-- For a compactly supported `C¹` function `ψ` that is same-spin antisymmetric on `S`
and whose support in coordinates `i ∈ S` lies inside `(a, a + L)`, the kinetic + internal
contact energy of `S` is bounded below by `L * quadrantBulk c (D_S / L) (U_S / L) * ‖ψ‖₂²`. -/
theorem cell_slice_lower {n : ℕ} {σ : Configuration (n + 2)}
    {ψ : Cartesian (n + 2) → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcomp : HasCompactSupport ψ)
    (S : Finset (Fin (n + 2)))
    (hantiS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → σ i = σ j →
      ∀ x, ψ (permCoordinates (Equiv.swap i j) x) = -ψ x)
    {a L c : ℝ} (hL : 0 < L)
    (hsupp : tsupport ψ ⊆ {x | ∀ i ∈ S, x i ∈ Ioo a (a + L)}) :
    let DS := (S.filter fun i => σ i = false).card
    let US := (S.filter fun i => σ i = true).card
    L * quadrantBulk c ((DS : ℝ) / L) ((US : ℝ) / L) * (∫ x : Cartesian (n + 2), ‖ψ x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∑ i ∈ S, ∫ x : Cartesian (n + 2), ‖partialAt ψ i x‖ ^ 2) +
        c * (∑ p ∈ (PairAccounting.pairIndices (Fin (n + 2))).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S),
          ∫ w : Cartesian n × ℝ, ‖ψ (wallPoint p w)‖ ^ 2) := by
  intro DS US
  have hcard_split : DS + US = S.card := by
    have htot := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun i => σ i = false)
    have hcompl : (S.filter fun i => ¬ σ i = false) = S.filter fun i => σ i = true := by
      ext i; cases σ i <;> simp
    rw [hcompl] at htot; exact htot
  have hmass_int : Integrable (fun x : Cartesian (n + 2) => ‖ψ x‖ ^ 2) volume :=
    (hψ.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hcomp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hpart_int : ∀ i : Fin (n + 2), Integrable (fun x : Cartesian (n + 2) => ‖partialAt ψ i x‖ ^ 2) volume := by
    intro i
    have hcont : Continuous (partialAt ψ i) :=
      (hψ.continuous_fderiv le_rfl).clm_apply continuous_const
    exact (hcont.norm.pow 2).integrable_of_hasCompactSupport
      ((hcomp.fderiv_apply ℝ (Pi.single i 1)).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  cases hS : S.card with
  | zero =>
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hS
    have hDS0 : DS = 0 := by omega
    have hUS0 : US = 0 := by omega
    rw [hDS0, hUS0, hS_empty]
    simp [quadrantBulk]
  | succ d1 =>
    cases d1 with
    | zero =>
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hS
      have hpair_empty : ((PairAccounting.pairIndices (Fin (n + 2))).filter
          (fun p => p.1 ∈ S ∧ p.2 ∈ S)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp ⟨h1, h2⟩
        rw [hi0, Finset.mem_singleton] at h1 h2
        have hlt := (Finset.mem_filter.mp hp).2
        omega
      rw [hpair_empty, Finset.sum_empty, mul_zero, add_zero]
      have hqb_sing : L * quadrantBulk c ((DS : ℝ) / L) ((US : ℝ) / L) = Real.pi ^ 2 / (6 * L ^ 2) := by
        have hcases : (DS = 1 ∧ US = 0) ∨ (DS = 0 ∧ US = 1) := by omega
        rcases hcases with ⟨hD1, hU0⟩ | ⟨hD0, hU1⟩
        · rw [hD1, hU0]
          simp only [Nat.cast_one, Nat.cast_zero, zero_div, quadrantBulk,
            if_neg (div_ne_zero one_ne_zero hL.ne'), if_true, polarizedConstant_eq]
          field_simp [hL.ne']; ring
        · rw [hD0, hU1]
          simp only [Nat.cast_one, Nat.cast_zero, zero_div, quadrantBulk, if_true, polarizedConstant_eq]
          field_simp [hL.ne']; ring
      rw [hqb_sing, hi0, Finset.sum_singleton]
      have hSc : Sᶜ.card = n + 1 := by
        have := Finset.card_add_card_compl S
        rw [Fintype.card_fin] at this; omega
      let e : Fin 1 ⊕ Fin (n + 1) ≃ Fin (n + 2) := orderedSplit S hS hSc
      have he0 : e (.inl 0) = i0 := by
        have hm : e (.inl 0) ∈ S := orderedSplit_left_mem S hS hSc 0
        exact Finset.mem_singleton.1 (hi0 ▸ hm)
      have hjm := join_volume e
      have hmass_fub : (∫ x : Cartesian (n + 2), ‖ψ x‖ ^ 2) =
          ∫ y : Cartesian (n + 1), ∫ x : Cartesian 1, ‖slice e ψ y x‖ ^ 2 := by
        rw [← hjm.integral_comp (joinMeas e).measurableEmbedding (fun x => ‖ψ x‖ ^ 2)]
        have hint_comp := (hjm.integrable_comp_emb (joinMeas e).measurableEmbedding).2 hmass_int
        exact integral_prod_symm (fun p => ‖ψ (joinMeas e p)‖ ^ 2) hint_comp
      have hpart_fub : (∫ x : Cartesian (n + 2), ‖partialAt ψ i0 x‖ ^ 2) =
          ∫ y : Cartesian (n + 1), ∫ x : Cartesian 1, ‖partialAt (slice e ψ y) 0 x‖ ^ 2 := by
        rw [← hjm.integral_comp (joinMeas e).measurableEmbedding (fun x => ‖partialAt ψ i0 x‖ ^ 2)]
        have hint_comp := (hjm.integrable_comp_emb (joinMeas e).measurableEmbedding).2 (hpart_int i0)
        rw [integral_prod_symm (fun p => ‖partialAt ψ i0 (joinMeas e p)‖ ^ 2) hint_comp]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change ‖partialAt ψ i0 (join e (x, y))‖ ^ 2 = ‖partialAt (slice e ψ y) 0 x‖ ^ 2
        rw [slice_partial e hψ y x 0, he0]
      rw [hmass_fub, hpart_fub, ← integral_const_mul, ← integral_const_mul]
      have hmass_y_int : Integrable (fun y : Cartesian (n + 1) =>
          (Real.pi ^ 2 / (6 * L ^ 2)) * ∫ x : Cartesian 1, ‖slice e ψ y x‖ ^ 2) volume :=
        (((hjm.integrable_comp_emb (joinMeas e).measurableEmbedding).2 hmass_int).integral_prod_right).const_mul _
      have hpart_y_int : Integrable (fun y : Cartesian (n + 1) =>
          (1 / 2 : ℝ) * ∫ x : Cartesian 1, ‖partialAt (slice e ψ y) 0 x‖ ^ 2) volume := by
        have h1 := ((hjm.integrable_comp_emb (joinMeas e).measurableEmbedding).2 (hpart_int i0)).integral_prod_right
        refine (h1.congr (Eventually.of_forall fun y => ?_)).const_mul _
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change ‖partialAt ψ i0 (join e (x, y))‖ ^ 2 = ‖partialAt (slice e ψ y) 0 x‖ ^ 2
        rw [slice_partial e hψ y x 0, he0]
      refine integral_mono hmass_y_int hpart_y_int fun y => ?_
      let eq1 : Cartesian 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hmp1 : MeasurePreserving eq1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
      let f : ℝ → ℂ := fun t => slice e ψ y (fun _ => t)
      have hf_diff : ContDiff ℝ 1 f :=
        (slice_smooth e hψ y).comp (contDiff_pi.mpr fun _ => contDiff_id)
      have hf_supp : tsupport f ⊆ Ioo a (a + L) := by
        have hcont_mk : Continuous (fun t : ℝ => join e (fun _ : Fin 1 => t, y)) :=
          (join e).continuous.comp ((continuous_pi fun _ => continuous_id).prodMk continuous_const)
        have hcl : tsupport f ⊆ (fun t : ℝ => join e (fun _ : Fin 1 => t, y)) ⁻¹' tsupport ψ :=
          closure_minimal (fun t ht => subset_closure ht) (isClosed_closure.preimage hcont_mk)
        intro t ht
        have hm := hsupp (hcl ht) i0 (by rw [hi0]; exact Finset.mem_singleton_self _)
        have heval : join e (fun _ : Fin 1 => t, y) i0 = t := by
          rw [← he0, join_left]
        change join e (fun _ : Fin 1 => t, y) i0 ∈ Ioo a (a + L) at hm
        rwa [heval] at hm
      have hf_deriv : ∀ t : ℝ, deriv f t = partialAt (slice e ψ y) 0 (fun _ => t) := by
        intro t
        have hlin : HasDerivAt (fun s : ℝ => (fun _ : Fin 1 => s)) (Pi.single 0 1) t := by
          rw [hasDerivAt_pi]
          intro j
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          simpa using hasDerivAt_id t
        have hcomp_d := ((slice_smooth e hψ y).differentiable le_rfl (fun _ => t)).hasFDerivAt.comp_hasDerivAt t hlin
        exact hcomp_d.deriv
      have h1_mass : (∫ x : Cartesian 1, ‖slice e ψ y x‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 := by
        rw [← hmp1.integral_comp eq1.measurableEmbedding (fun t => ‖f t‖ ^ 2)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hx : (fun _ : Fin 1 => eq1 x) = x := by funext j; rw [Subsingleton.elim j 0]; rfl
        simp [f, hx]
      have h1_deriv : (∫ x : Cartesian 1, ‖partialAt (slice e ψ y) 0 x‖ ^ 2) =
          ∫ t : ℝ, ‖deriv f t‖ ^ 2 := by
        rw [← hmp1.integral_comp eq1.measurableEmbedding (fun t => ‖deriv f t‖ ^ 2)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hx : (fun _ : Fin 1 => eq1 x) = x := by funext j; rw [Subsingleton.elim j 0]; rfl
        simp [hf_deriv, hx]
      rw [h1_mass, h1_deriv]
      exact dirichlet_poincare_1d hL hf_diff hf_supp
    | succ r =>
      have hSc : Sᶜ.card = n - r := by
        have := Finset.card_add_card_compl S
        rw [Fintype.card_fin] at this; omega
      let e : Fin (r + 2) ⊕ Fin (n - r) ≃ Fin (n + 2) := orderedSplit S hS hSc
      let σS : Configuration (r + 2) := fun i => σ (e (.inl i))
      have hDS_eq : downCount σS = DS := by
        unfold downCount
        refine Finset.card_bij (fun i _ => e (.inl i)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σS] at hi ⊢
          exact ⟨orderedSplit_left_mem S hS hSc i, hi⟩
        · intro i _ j _ hij
          exact Sum.inl.inj (e.injective hij)
        · intro v hv
          simp only [Finset.mem_filter] at hv
          obtain ⟨i, rfl⟩ := orderedSplit_left_surj S hS hSc hv.1
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv.2⟩, rfl⟩
      have hUS_eq : upCount σS = US := by
        unfold upCount
        rw [hDS_eq]; omega
      have hbox_dens : boxDensities L σS = ((DS : ℝ) / L, (US : ℝ) / L) := by
        simp [boxDensities, hDS_eq, hUS_eq]
      have hdir_lo : L * quadrantBulk c ((DS : ℝ) / L) ((US : ℝ) / L) ≤ energy a L c σS := by
        have h := finite_dirichlet_lower (by omega : 2 ≤ r + 2) σS a L c hL
        rwa [hbox_dens] at h
      have hjm := join_volume e
      have hmass_fub : (∫ x : Cartesian (n + 2), ‖ψ x‖ ^ 2) =
          ∫ y : Cartesian (n - r), ∫ x : Cartesian (r + 2), ‖slice e ψ y x‖ ^ 2 := by
        rw [← hjm.integral_comp (joinMeas e).measurableEmbedding (fun x => ‖ψ x‖ ^ 2)]
        exact integral_prod_symm _ ((hjm.integrable_comp_emb (joinMeas e).measurableEmbedding).2 hmass_int)
      have hkin_sum : (∑ i ∈ S, ∫ x : Cartesian (n + 2), ‖partialAt ψ i x‖ ^ 2) =
          ∫ y : Cartesian (n - r), ∑ i : Fin (r + 2),
            ∫ x : Cartesian (r + 2), ‖partialAt (slice e ψ y) i x‖ ^ 2 := by
        have hbij : (∑ i ∈ S, ∫ x : Cartesian (n + 2), ‖partialAt ψ i x‖ ^ 2) =
            ∑ i : Fin (r + 2), ∫ x : Cartesian (n + 2), ‖partialAt ψ (e (.inl i)) x‖ ^ 2 := by
          symm
          refine Finset.sum_bij (fun i _ => e (.inl i))
            (fun i _ => orderedSplit_left_mem S hS hSc i)
            (fun i _ j _ hij => Sum.inl.inj (e.injective hij))
            (fun v hv => by obtain ⟨i, rfl⟩ := orderedSplit_left_surj S hS hSc hv; exact ⟨i, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij]
        have hterm : ∀ i : Fin (r + 2),
            (∫ x : Cartesian (n + 2), ‖partialAt ψ (e (.inl i)) x‖ ^ 2) =
              ∫ y : Cartesian (n - r), ∫ x : Cartesian (r + 2), ‖partialAt (slice e ψ y) i x‖ ^ 2 := by
          intro i
          rw [← hjm.integral_comp (joinMeas e).measurableEmbedding (fun x => ‖partialAt ψ (e (.inl i)) x‖ ^ 2)]
          rw [integral_prod_symm (fun p => ‖partialAt ψ (e (.inl i)) (joinMeas e p)‖ ^ 2)
            ((hjm.integrable_comp_emb (joinMeas e).measurableEmbedding).2 (hpart_int _))]
          refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => ?_))
          change ‖partialAt ψ (e (.inl i)) (join e (x, y))‖ ^ 2 = ‖partialAt (slice e ψ y) i x‖ ^ 2
          rw [slice_partial e hψ y x i]
        simp_rw [hterm]
        rw [← integral_finset_sum]
        intro i _
        have h1 := ((hjm.integrable_comp_emb (joinMeas e).measurableEmbedding).2 (hpart_int (e (.inl i)))).integral_prod_right
        refine h1.congr (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => ?_))
        change ‖partialAt ψ (e (.inl i)) (join e (x, y))‖ ^ 2 = ‖partialAt (slice e ψ y) i x‖ ^ 2
        rw [slice_partial e hψ y x i]
      have hwall_int : ∀ p ∈ PairAccounting.pairIndices (Fin (n + 2)),
          Integrable (fun w : Cartesian n × ℝ => ‖ψ (wallPoint p w)‖ ^ 2) volume := by
        intro p hp
        have hlp : MemLp (fun w => ψ (wallPoint p w)) 2 volume :=
          MemLp.ae_eq (fromSmooth_trace_eval_ae hψ hcomp p hp)
            (Lp.memLp (traceLinear p (fromSmooth hψ hcomp)))
        exact (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
      have hcont_sum :
          (∑ p ∈ (PairAccounting.pairIndices (Fin (n + 2))).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S),
              ∫ w : Cartesian n × ℝ, ‖ψ (wallPoint p w)‖ ^ 2) =
            ∫ y : Cartesian (n - r), ∑ p ∈ PairAccounting.pairIndices (Fin (r + 2)),
              ∫ w : Cartesian r × ℝ, ‖slice e ψ y (wallPoint p w)‖ ^ 2 := by
        have hmono := orderedSplit_left_mono S hS hSc
        have hbij :
            (∑ p ∈ (PairAccounting.pairIndices (Fin (n + 2))).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S),
                ∫ w : Cartesian n × ℝ, ‖ψ (wallPoint p w)‖ ^ 2) =
              ∑ p ∈ PairAccounting.pairIndices (Fin (r + 2)),
                ∫ w : Cartesian n × ℝ, ‖ψ (wallPoint (liftedPair e p) w)‖ ^ 2 := by
          symm
          refine Finset.sum_bij (fun p _ => liftedPair e p) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro p hp
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hmono (Finset.mem_filter.mp hp).2⟩,
              orderedSplit_left_mem S hS hSc p.1, orderedSplit_left_mem S hS hSc p.2⟩
          · intro p _ q _ hpq
            exact Prod.ext
              (Sum.inl.inj (e.injective (congrArg Prod.fst hpq)))
              (Sum.inl.inj (e.injective (congrArg Prod.snd hpq)))
          · intro q hq
            rw [Finset.mem_filter] at hq
            obtain ⟨i, hi⟩ := orderedSplit_left_surj S hS hSc hq.2.1
            obtain ⟨j, hj⟩ := orderedSplit_left_surj S hS hSc hq.2.2
            have hij : i < j := by
              have hlt := (Finset.mem_filter.mp hq.1).2
              rw [← hi, ← hj] at hlt
              exact hmono.lt_iff_lt.1 hlt
            refine ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩, ?_⟩
            exact Prod.ext hi hj
        rw [hbij]
        have hterm : ∀ p ∈ PairAccounting.pairIndices (Fin (r + 2)),
            (∫ w : Cartesian n × ℝ, ‖ψ (wallPoint (liftedPair e p) w)‖ ^ 2) =
              ∫ y : Cartesian (n - r), ∫ w : Cartesian r × ℝ, ‖slice e ψ y (wallPoint p w)‖ ^ 2 := by
          intro p hp
          have hpne : p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2.ne'
          have hlq : liftedPair e p ∈ PairAccounting.pairIndices (Fin (n + 2)) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hmono (Finset.mem_filter.mp hp).2⟩
          have hwv := wallJoin_volume e p hpne
          rw [← hwv.integral_comp (wallJoin e p hpne).measurableEmbedding
            (fun w => ‖ψ (wallPoint (liftedPair e p) w)‖ ^ 2)]
          rw [integral_prod_symm (fun z => ‖ψ (wallPoint (liftedPair e p) (wallJoin e p hpne z))‖ ^ 2)
            ((hwv.integrable_comp_emb (wallJoin e p hpne).measurableEmbedding).2 (hwall_int _ hlq))]
          refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun w => ?_))
          change ‖ψ (wallPoint (liftedPair e p) (wallJoin e p hpne (w, y)))‖ ^ 2 = _
          rw [wallPoint_wallJoin]; rfl
        rw [Finset.sum_congr rfl hterm, ← integral_finset_sum]
        intro p hp
        have hpne : p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2.ne'
        have hlq : liftedPair e p ∈ PairAccounting.pairIndices (Fin (n + 2)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hmono (Finset.mem_filter.mp hp).2⟩
        have hwv := wallJoin_volume e p hpne
        have h1 := ((hwv.integrable_comp_emb (wallJoin e p hpne).measurableEmbedding).2
          (hwall_int _ hlq)).integral_prod_right
        refine h1.congr (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun w => ?_))
        change ‖ψ (wallPoint (liftedPair e p) (wallJoin e p hpne (w, y)))‖ ^ 2 = _
        rw [wallPoint_wallJoin]; rfl
      have hmass_y_int : Integrable (fun y : Cartesian (n - r) =>
          L * quadrantBulk c ((DS : ℝ) / L) ((US : ℝ) / L) *
            ∫ x : Cartesian (r + 2), ‖slice e ψ y x‖ ^ 2) volume :=
        (((hjm.integrable_comp_emb (joinMeas e).measurableEmbedding).2 hmass_int).integral_prod_right).const_mul _
      have hkin_y_int : Integrable (fun y : Cartesian (n - r) =>
          (1 / 2 : ℝ) * ∑ i : Fin (r + 2), ∫ x : Cartesian (r + 2), ‖partialAt (slice e ψ y) i x‖ ^ 2) volume := by
        refine (integrable_finset_sum Finset.univ fun i _ => ?_).const_mul _
        have h1 := ((hjm.integrable_comp_emb (joinMeas e).measurableEmbedding).2 (hpart_int (e (.inl i)))).integral_prod_right
        refine h1.congr (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => ?_))
        change ‖partialAt ψ (e (.inl i)) (join e (x, y))‖ ^ 2 = ‖partialAt (slice e ψ y) i x‖ ^ 2
        rw [slice_partial e hψ y x i]
      have hcont_y_int : Integrable (fun y : Cartesian (n - r) =>
          c * ∑ p ∈ PairAccounting.pairIndices (Fin (r + 2)),
            ∫ w : Cartesian r × ℝ, ‖slice e ψ y (wallPoint p w)‖ ^ 2) volume := by
        refine (integrable_finset_sum _ fun p hp => ?_).const_mul _
        have hpne : p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2.ne'
        have hlq : liftedPair e p ∈ PairAccounting.pairIndices (Fin (n + 2)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (orderedSplit_left_mono S hS hSc) (Finset.mem_filter.mp hp).2⟩
        have hwv := wallJoin_volume e p hpne
        have h1 := ((hwv.integrable_comp_emb (wallJoin e p hpne).measurableEmbedding).2
          (hwall_int _ hlq)).integral_prod_right
        refine h1.congr (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun w => ?_))
        change ‖ψ (wallPoint (liftedPair e p) (wallJoin e p hpne (w, y)))‖ ^ 2 = _
        rw [wallPoint_wallJoin]; rfl
      rw [hmass_fub, hkin_sum, hcont_sum, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_add hkin_y_int hcont_y_int]
      refine integral_mono hmass_y_int (hkin_y_int.add hcont_y_int) fun y => ?_
      let g : Cartesian (r + 2) → ℂ := slice e ψ y
      have hg_diff : ContDiff ℝ 1 g := slice_smooth e hψ y
      have hg_comp : HasCompactSupport g := slice_compact e hcomp y
      have hg_supp : tsupport g ⊆ intervalBox (fun _ : Fin (r + 2) => Ioo a (a + L)) := by
        have hcont_j : Continuous (fun x : Cartesian (r + 2) => join e (x, y)) :=
          (join e).continuous.comp (continuous_id.prodMk continuous_const)
        have hcl : tsupport g ⊆ (fun x => join e (x, y)) ⁻¹' tsupport ψ :=
          closure_minimal (fun x hx => subset_closure hx) (isClosed_closure.preimage hcont_j)
        intro x hx i _
        have hm := hsupp (hcl hx) (e (.inl i)) (orderedSplit_left_mem S hS hSc i)
        simpa only [join_left] using hm
      have hg_anti : blockAntisym σS g := by
        intro i j hij hs x
        have hne : e (.inl i) ≠ e (.inl j) := fun h => hij (Sum.inl.inj (e.injective h))
        change ψ (join e (permCoordinates (Equiv.swap i j) x, y)) = -ψ (join e (x, y))
        rw [join_swap_left]
        exact hantiS (e (.inl i)) (orderedSplit_left_mem S hS hSc i)
          (e (.inl j)) (orderedSplit_left_mem S hS hSc j) hne hs (join e (x, y))
      have hgm_eq : ‖stateLinear (r + 2) (fromSmooth hg_diff hg_comp)‖ ^ 2 =
          ∫ x : Cartesian (r + 2), ‖g x‖ ^ 2 := by
        rw [norm_sq_integral]
        exact integral_congr_ae ((fromSmooth_state_ae hg_diff hg_comp).mono
          fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
      have hghom_eq : CanonicalHomogeneousGraph.homogeneous c (fromSmooth hg_diff hg_comp) =
          (1 / 2 : ℝ) * (∑ i : Fin (r + 2), ∫ x : Cartesian (r + 2), ‖partialAt g i x‖ ^ 2) +
            c * (∑ p ∈ PairAccounting.pairIndices (Fin (r + 2)),
              ∫ w : Cartesian r × ℝ, ‖g (wallPoint p w)‖ ^ 2) := by
        rw [CanonicalHomogeneousGraph.homogeneous_components]
        dsimp only [CanonicalHomogeneousGraph.kinetic, CanonicalTensorEnergy.contactsGraph]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_sq_integral]
          exact integral_congr_ae ((fromSmooth_derivative_ae hg_diff hg_comp i).mono
            fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
        · congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [lp_norm_sq_integral]
          exact integral_congr_ae ((fromSmooth_trace_eval_ae hg_diff hg_comp p hp).mono
            fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
      by_cases hgm0 : 0 < ‖stateLinear (r + 2) (fromSmooth hg_diff hg_comp)‖ ^ 2
      · have hval_mem : CanonicalHomogeneousGraph.homogeneous c (fromSmooth hg_diff hg_comp) /
            ‖stateLinear (r + 2) (fromSmooth hg_diff hg_comp)‖ ^ 2 ∈ values a L c σS :=
          ⟨g, hg_diff, hg_comp, hg_supp, hg_anti, hgm0, rfl⟩
        have hle := csInf_le (values_bddBelow a L c hL σS) hval_mem
        have hmul := (le_div_iff₀ hgm0).1 (hdir_lo.trans hle)
        rwa [hgm_eq, hghom_eq] at hmul
      · have hst0 : stateLinear (r + 2) (fromSmooth hg_diff hg_comp) = 0 := by
          have : ‖stateLinear (r + 2) (fromSmooth hg_diff hg_comp)‖ ^ 2 = 0 :=
            le_antisymm (not_lt.1 hgm0) (sq_nonneg _)
          exact norm_eq_zero.1 (sq_eq_zero_iff.1 this)
        have hg0 : g = 0 := by
          by_cases h0 : g = 0
          · exact h0
          · exact False.elim (fromSmooth_state_ne_zero hg_diff hg_comp h0 hst0)
        have hzero_all : ∀ x, g x = 0 := fun x => congrFun hg0 x
        have hpart0 : ∀ i x, partialAt g i x = 0 := fun i x => by
          unfold partialAt; rw [hg0]; simp
        change L * quadrantBulk c ((DS : ℝ) / L) ((US : ℝ) / L) * (∫ x : Cartesian (r + 2), ‖g x‖ ^ 2) ≤
          (1 / 2 : ℝ) * (∑ i : Fin (r + 2), ∫ x : Cartesian (r + 2), ‖partialAt g i x‖ ^ 2) +
            c * (∑ p ∈ PairAccounting.pairIndices (Fin (r + 2)),
              ∫ w : Cartesian r × ℝ, ‖g (wallPoint p w)‖ ^ 2)
        simp [hzero_all, hpart0]

/-! ### Part 3: Smooth IMS Localization Lower Bound -/

/-- Elementary quadratic-separation trap inequality:
`z^2 / 2 ≥ (1 - η) * (y^2 / 2) - d^2 / (2 * η)` whenever `|z - y| ≤ d`. -/
private theorem trap_quadratic_lower {z y η d : ℝ} (hη : 0 < η) (hd : |z - y| ≤ d) :
    (1 - η) * (y ^ 2 / 2) - d ^ 2 / (2 * η) ≤ z ^ 2 / 2 := by
  have hsq : (z - y) ^ 2 ≤ d ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (z - y)) hd 2
    rwa [sq_abs] at this
  have h1 : 0 ≤ (η * y + (z - y)) ^ 2 := sq_nonneg _
  have hid : η * z ^ 2 - η * (1 - η) * y ^ 2 + (z - y) ^ 2 =
      (η * y + (z - y)) ^ 2 + η * (z - y) ^ 2 := by ring
  have hpos : 0 ≤ η * (z - y) ^ 2 := mul_nonneg hη.le (sq_nonneg _)
  have hcomb : η * (1 - η) * y ^ 2 - d ^ 2 ≤ η * z ^ 2 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : 0 ≤ 2 * η)
  have hl : (η * (1 - η) * y ^ 2 - d ^ 2) / (2 * η) = (1 - η) * (y ^ 2 / 2) - d ^ 2 / (2 * η) := by
    field_simp [hη.ne']; ring
  have hr : (η * z ^ 2) / (2 * η) = z ^ 2 / 2 := by field_simp [hη.ne']; ring
  rwa [hl, hr] at hdiv

/-- Exact finite-sum product factorization over `Fintype.piFinset (fun _ : Fin N => F)`. -/
private theorem piFinset_sum_prod {N : ℕ} (F : Finset ℤ) (g : Fin N → ℤ → ℝ) :
    (∑ k ∈ Fintype.piFinset (fun _ : Fin N => F), ∏ i : Fin N, g i (k i)) =
      ∏ i : Fin N, ∑ j ∈ F, g i j := by
  have h1 : (∏ i : Fin N, ∑ j : F, g i j.1) = ∑ f : (Fin N → F), ∏ i : Fin N, g i (f i).1 :=
    Fintype.prod_sum fun i (j : F) => g i j.1
  have h2 : (∏ i : Fin N, ∑ j ∈ F, g i j) = ∏ i : Fin N, ∑ j : F, g i j.1 :=
    Finset.prod_congr rfl fun i _ => (Finset.sum_coe_sort F (g i)).symm
  rw [h2, h1]
  symm
  refine Finset.sum_bij (fun (f : Fin N → F) _ i => (f i).1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro f _
    exact Fintype.mem_piFinset.2 fun i => (f i).2
  · intro f1 _ f2 _ hf
    funext i
    exact Subtype.ext (congrFun hf i)
  · intro k hk
    exact ⟨fun i => ⟨k i, (Fintype.mem_piFinset.mp hk) i⟩, Finset.mem_univ _, rfl⟩

set_option maxHeartbeats 1800000 in
/-- Exact IMS + shifted-cell Dirichlet lower bound for any compactly supported `C¹` state
`ψ` satisfying `blockAntisym σ ψ` with `downCount σ = M`. -/
theorem ims_localization_lower
    {n M : ℕ} {σ : Configuration (n + 2)} (hM : downCount σ = M)
    {t ε η δ : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (hη : 0 < η) (hη1 : η < 1) (hδ : 0 < δ)
    {ψ : Cartesian (n + 2) → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcomp : HasCompactSupport ψ)
    (hanti : blockAntisym σ ψ) :
    let N : ℕ := n + 2
    let q : ℝ := quarticFactor ε
    let E0 : ℝ :=
      scaledTrappedFunctional (t / q) (1 + 2 * ε) (1 - η)
        ((M : ℝ) / (N : ℝ)) (((N - M : ℕ) : ℝ) / (N : ℝ)) -
      Real.pi ^ 4 / (4 * ε ^ 2 * δ ^ 2 * (N : ℝ) ^ 2) -
      (1 + ε) ^ 2 * δ ^ 2 / (2 * η)
    ((N : ℝ) ^ 2 * E0) * (∫ x : Cartesian N, ‖ψ x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
      (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψ x‖ ^ 2) +
      (t * Real.sqrt N) * (∑ p ∈ PairAccounting.pairIndices (Fin N),
        ∫ w : Cartesian n × ℝ, ‖ψ (wallPoint p w)‖ ^ 2) := by
  intro N q E0
  have hNpos : 0 < N := by dsimp [N]; omega
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
  have hsqN_sq : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
  have hq_bounds := quarticFactor_bounds hε hε4
  have hq_pos : 0 < q := by dsimp [q]; linarith [hq_bounds.1]
  let ℓ : ℝ := δ * Real.sqrt N
  have hℓ : 0 < ℓ := mul_pos hδ hsqN
  let L : ℝ := (1 + 2 * ε) * ℓ
  have hL : 0 < L := mul_pos (by linarith) hℓ
  let c : ℝ := t * Real.sqrt N / q
  -- Choose finite window F = Icc (-RF) RF covering tsupport ψ with margin ≥ 4
  obtain ⟨R0, hR0⟩ := hcomp.isBounded.subset_closedBall (0 : Cartesian N)
  obtain ⟨R, hR⟩ := exists_nat_gt (max R0 0 / ℓ)
  let RF : ℤ := (R : ℤ) + 4
  let F : Finset ℤ := Finset.Icc (-RF) RF
  let Kset : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N => F
  have hsupp_R : ∀ x ∈ tsupport ψ, ∀ i : Fin N, |x i| < (R : ℝ) * ℓ := by
    intro x hx i
    have hmem : x ∈ Metric.closedBall (0 : Cartesian N) R0 := hR0 hx
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    have hle : |x i| ≤ max R0 0 := hi.trans (hmem.trans (le_max_left _ _))
    have hlt : max R0 0 < (R : ℝ) * ℓ := (div_lt_iff₀ hℓ).1 hR
    exact lt_of_le_of_lt hle hlt
  have hwin_F : ∀ s ∈ Ico (0 : ℝ) 1, ∀ x ∈ tsupport ψ, ∀ i : Fin N,
      (∀ v : ℝ, |v - (x i / ℓ - s)| < 1 / 4 → ⌊v + ε / 2⌋ ∈ F ∧ ⌊v + ε / 2⌋ - 1 ∈ F) ∧
      |x i / ℓ| + 3 ≤ (RF : ℝ) := by
    intro s hs x hx i
    have hxi : |x i / ℓ| < (R : ℝ) := by
      rw [abs_div, abs_of_pos hℓ]
      exact (div_lt_iff₀ hℓ).2 (hsupp_R x hx i)
    have hxi_bounds : -(R : ℝ) < x i / ℓ ∧ x i / ℓ < (R : ℝ) := abs_lt.mp hxi
    constructor
    · intro v hv
      have hv_bounds : -(R : ℝ) - 5 / 4 < v ∧ v < (R : ℝ) + 1 / 4 := by
        have := abs_lt.mp hv
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hfl_le : (⌊v + ε / 2⌋ : ℝ) ≤ v + ε / 2 := Int.floor_le _
      have hfl_lt : v + ε / 2 < (⌊v + ε / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hhi : (⌊v + ε / 2⌋ : ℝ) ≤ (RF : ℝ) := by dsimp [RF]; push_cast; linarith
      have hlo : (-(RF : ℤ) : ℝ) ≤ (⌊v + ε / 2⌋ : ℝ) - 1 := by dsimp [RF]; push_cast; linarith
      have hlo1 : ((-RF : ℤ) : ℝ) ≤ (⌊v + ε / 2⌋ : ℝ) := by push_cast at hlo ⊢; linarith
      have hlo2 : ((-RF : ℤ) : ℝ) ≤ ((⌊v + ε / 2⌋ - 1 : ℤ) : ℝ) := by push_cast at hlo ⊢; linarith
      have hhi2 : ((⌊v + ε / 2⌋ - 1 : ℤ) : ℝ) ≤ (RF : ℝ) := by push_cast; linarith
      exact ⟨Finset.mem_Icc.2 ⟨by exact_mod_cast hlo1, by exact_mod_cast hhi⟩,
        Finset.mem_Icc.2 ⟨by exact_mod_cast hlo2, by exact_mod_cast hhi2⟩⟩
    · dsimp [RF]; push_cast; linarith
  -- Define localized wavefunctions ψloc s k x
  let χs : ℝ → ℤ → ℝ → ℝ := fun s j z => chi ε (z / ℓ - s - (j : ℝ))
  let χs' : ℝ → ℤ → ℝ → ℝ := fun s j z => chiDeriv ε (z / ℓ - s - (j : ℝ)) * ℓ⁻¹
  have hχ_deriv : ∀ s j z, HasDerivAt (χs s j) (χs' s j z) z := by
    intro s j z
    have h1 : HasDerivAt (fun y : ℝ => y / ℓ - s - (j : ℝ)) ℓ⁻¹ z := by
      have := (((hasDerivAt_id z).div_const ℓ).sub_const s).sub_const (j : ℝ)
      simpa [one_div] using this
    exact (hasDerivAt_chi ε (z / ℓ - s - (j : ℝ))).comp z h1
  let ψloc : ℝ → (Fin N → ℤ) → Cartesian N → ℂ := fun s k x =>
    (∏ i : Fin N, ((χs s (k i) (x i) : ℝ) : ℂ)) * ψ x
  have hψloc_diff : ∀ s k, ContDiff ℝ 1 (ψloc s k) := by
    intro s k
    have hprod : ContDiff ℝ 1 (fun x : Cartesian N => ∏ i : Fin N, ((χs s (k i) (x i) : ℝ) : ℂ)) := by
      have hgen : ∀ (S : Finset (Fin N)),
          ContDiff ℝ 1 (fun x : Cartesian N => ∏ i ∈ S, ((χs s (k i) (x i) : ℝ) : ℂ)) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Cartesian N => (1 : ℂ)))
        | cons a s' ha ih =>
          have heq : (fun x : Cartesian N => ∏ i ∈ Finset.cons a s' ha, ((χs s (k i) (x i) : ℝ) : ℂ)) =
              fun x => ((χs s (k a) (x a) : ℝ) : ℂ) * ∏ i ∈ s', ((χs s (k i) (x i) : ℝ) : ℂ) := by
            funext x; exact Finset.prod_cons ha
          rw [heq]
          have harg : ContDiff ℝ 1 (fun x : Cartesian N => x a / ℓ - s - (k a : ℝ)) :=
            ((((contDiff_pi.mp contDiff_id) a).div_const ℓ).sub contDiff_const).sub contDiff_const
          exact ((Complex.ofRealCLM.contDiff.of_le le_top).comp ((contDiff_chi ε).comp harg)).mul ih
      exact hgen Finset.univ
    exact hprod.mul hψ
  have hψloc_comp : ∀ s k, HasCompactSupport (ψloc s k) := fun s k => hcomp.mul_left
  -- Partial derivative of ψloc s k along coordinate i
  have hψloc_partial : ∀ s k (i : Fin N) (x : Cartesian N),
      partialAt (ψloc s k) i x =
        (∏ r ∈ Finset.univ.erase i, ((χs s (k r) (x r) : ℝ) : ℂ)) *
          (((χs' s (k i) (x i) : ℝ) : ℂ) * ψ x + ((χs s (k i) (x i) : ℝ) : ℂ) * partialAt ψ i x) := by
    intro s k i x
    let ei : Cartesian N := Pi.single i (1 : ℝ)
    let γ : ℝ → Cartesian N := fun u j => x j + u * ei j
    have hγ_d : HasDerivAt γ ei 0 := by
      rw [hasDerivAt_pi]
      intro j
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (ei j)).const_add (x j)
      simpa only [one_mul, γ] using h
    have hγ0 : γ 0 = x := by funext j; simp [γ]
    have hcomp_lhs : HasDerivAt (fun u => ψloc s k (γ u)) (partialAt (ψloc s k) i x) 0 := by
      have hfd : HasFDerivAt (ψloc s k) (fderiv ℝ (ψloc s k) x) (γ 0) := by
        rw [hγ0]; exact ((hψloc_diff s k).differentiable le_rfl x).hasFDerivAt
      simpa [partialAt, ei] using hfd.comp_hasDerivAt 0 hγ_d
    have hcomp_ψ : HasDerivAt (fun u => ψ (γ u)) (partialAt ψ i x) 0 := by
      have hfd : HasFDerivAt ψ (fderiv ℝ ψ x) (γ 0) := by
        rw [hγ0]; exact (hψ.differentiable le_rfl x).hasFDerivAt
      simpa [partialAt, ei] using hfd.comp_hasDerivAt 0 hγ_d
    let Cprod : ℂ := ∏ r ∈ Finset.univ.erase i, ((χs s (k r) (x r) : ℝ) : ℂ)
    have hγ_eq : (fun u => ψloc s k (γ u)) =
        fun u => Cprod * (((χs s (k i) (x i + u) : ℝ) : ℂ) * ψ (γ u)) := by
      funext u
      dsimp only [ψloc, Cprod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hsame : ∀ r ∈ Finset.univ.erase i, γ u r = x r := fun r hr => by
        dsimp [γ, ei]; rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hr), mul_zero, add_zero]
      have hi_val : γ u i = x i + u := by dsimp [γ, ei]; rw [Pi.single_eq_same, mul_one]
      rw [hi_val, Finset.prod_congr rfl fun r hr => by rw [hsame r hr]]
      ring
    have hχ_comp : HasDerivAt (fun u : ℝ => ((χs s (k i) (x i + u) : ℝ) : ℂ))
        ((χs' s (k i) (x i) : ℝ) : ℂ) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => x i + u) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
      have h2 := (hχ_deriv s (k i) (x i + 0)).comp 0 h1
      simp only [add_zero, mul_one] at h2
      simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h2
    have hcomp_rhs : HasDerivAt (fun u => ψloc s k (γ u))
        (Cprod * (((χs' s (k i) (x i) : ℝ) : ℂ) * ψ x + ((χs s (k i) (x i) : ℝ) : ℂ) * partialAt ψ i x)) 0 := by
      rw [hγ_eq]
      have hm := hχ_comp.mul hcomp_ψ
      simp only [add_zero, hγ0] at hm
      exact hm.const_mul Cprod
    exact hcomp_lhs.unique hcomp_rhs
  -- Integrability facts
  have hmass_int : Integrable (fun x : Cartesian N => ‖ψ x‖ ^ 2) volume :=
    (hψ.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hcomp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hpart_int : ∀ i : Fin N, Integrable (fun x : Cartesian N => ‖partialAt ψ i x‖ ^ 2) volume := by
    intro i
    have hcont : Continuous (partialAt ψ i) :=
      (hψ.continuous_fderiv le_rfl).clm_apply continuous_const
    exact (hcont.norm.pow 2).integrable_of_hasCompactSupport
      ((hcomp.fderiv_apply ℝ (Pi.single i 1)).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hloc_mass_int : ∀ s k, Integrable (fun x : Cartesian N => ‖ψloc s k x‖ ^ 2) volume :=
    fun s k => ((hψloc_diff s k).continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((hψloc_comp s k).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hloc_part_int : ∀ s k (i : Fin N),
      Integrable (fun x : Cartesian N => ‖partialAt (ψloc s k) i x‖ ^ 2) volume := by
    intro s k i
    have hcont : Continuous (partialAt (ψloc s k) i) :=
      ((hψloc_diff s k).continuous_fderiv le_rfl).clm_apply continuous_const
    exact (hcont.norm.pow 2).integrable_of_hasCompactSupport
      (((hψloc_comp s k).fderiv_apply ℝ (Pi.single i 1)).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have htrap_int : ∀ i : Fin N, Integrable (fun x : Cartesian N => (x i) ^ 2 * ‖ψ x‖ ^ 2) volume := by
    intro i
    exact (((continuous_apply i).pow 2).mul (hψ.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hcomp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp) |>.mul_left)
  have hloc_trap_int : ∀ s k (i : Fin N),
      Integrable (fun x : Cartesian N => (x i) ^ 2 * ‖ψloc s k x‖ ^ 2) volume := by
    intro s k i
    exact (((continuous_apply i).pow 2).mul ((hψloc_diff s k).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (((hψloc_comp s k).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left)
  -- Helper: pointwise partition-of-unity sum for fixed s ∈ [0, 1) and x ∈ tsupport ψ
  have hsum_chi_sq : ∀ s ∈ Ico (0 : ℝ) 1, ∀ x ∈ tsupport ψ, ∀ i : Fin N,
      (∑ j ∈ F, (χs s j (x i)) ^ 2) = 1 := by
    intro s hs x hx i
    have hw := (hwin_F s hs x hx i).1 (x i / ℓ - s) (by simp)
    exact chi_sq_sum_eq_one hε hε4 hw.1 hw.2
  have hsum_chi_prod : ∀ s ∈ Ico (0 : ℝ) 1, ∀ x ∈ tsupport ψ,
      (∑ k ∈ Kset, ∏ i : Fin N, (χs s (k i) (x i)) ^ 2) = 1 := by
    intro s hs x hx
    dsimp only [Kset]
    rw [piFinset_sum_prod F (fun i j => (χs s j (x i)) ^ 2)]
    exact Finset.prod_eq_one fun i _ => hsum_chi_sq s hs x hx i
  -- Identity 1: Mass conservation for every s ∈ [0, 1)
  have hmass_eq : ∀ s ∈ Ico (0 : ℝ) 1,
      (∑ k ∈ Kset, ∫ x : Cartesian N, ‖ψloc s k x‖ ^ 2) = ∫ x : Cartesian N, ‖ψ x‖ ^ 2 := by
    intro s hs
    rw [← integral_finset_sum Kset fun k _ => hloc_mass_int s k]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hnorm : ∀ k, ‖ψloc s k x‖ ^ 2 = (∏ i : Fin N, (χs s (k i) (x i)) ^ 2) * ‖ψ x‖ ^ 2 := by
      intro k
      dsimp only [ψloc]
      rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm, ← Finset.sum_mul]
    by_cases hx : x ∈ tsupport ψ
    · rw [hsum_chi_prod s hs x hx, one_mul]
    · have h0 : ψ x = 0 := by
        by_cases hz : ψ x = 0
        · exact hz
        · exact False.elim (hx (subset_closure (Function.mem_support.2 hz)))
      rw [h0, norm_zero, zero_pow (by norm_num), mul_zero]
  -- Identity 2: Exact IMS kinetic bound for every s ∈ [0, 1)
  have hims_kin : ∀ s ∈ Ico (0 : ℝ) 1,
      (1 / 2 : ℝ) * (∑ k ∈ Kset, ∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt (ψloc s k) i x‖ ^ 2) ≤
        (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
          (Real.pi ^ 4 * (N : ℝ) / (4 * ε ^ 2 * ℓ ^ 2)) * ∫ x : Cartesian N, ‖ψ x‖ ^ 2 := by
    intro s hs
    rw [Finset.sum_comm]
    have hper_i : ∀ i : Fin N,
        (∑ k ∈ Kset, ∫ x : Cartesian N, ‖partialAt (ψloc s k) i x‖ ^ 2) ≤
          (∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
            (Real.pi ^ 4 / (2 * ε ^ 2 * ℓ ^ 2)) * ∫ x : Cartesian N, ‖ψ x‖ ^ 2 := by
      intro i
      rw [← integral_finset_sum Kset fun k _ => hloc_part_int s k i, ← integral_const_mul,
        ← integral_add (hpart_int i) (hmass_int.const_mul _)]
      refine integral_mono (integrable_finset_sum Kset fun k _ => hloc_part_int s k i)
        ((hpart_int i).add (hmass_int.const_mul _)) fun x => ?_
      by_cases hx : x ∈ tsupport ψ
      · -- Expand ‖∂_i ψloc s k x‖^2 using hψloc_partial
        have hexp : ∀ k : Fin N → ℤ,
            ‖partialAt (ψloc s k) i x‖ ^ 2 =
              (∏ r ∈ Finset.univ.erase i, (χs s (k r) (x r)) ^ 2) *
                ((χs' s (k i) (x i)) ^ 2 * ‖ψ x‖ ^ 2 +
                  (χs s (k i) (x i)) ^ 2 * ‖partialAt ψ i x‖ ^ 2 +
                  2 * (χs s (k i) (x i) * χs' s (k i) (x i)) *
                    (starRingEnd ℂ (ψ x) * partialAt ψ i x).re) := by
          intro k
          rw [hψloc_partial s k i x, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
          have hprod : (∏ r ∈ Finset.univ.erase i, ‖((χs s (k r) (x r) : ℝ) : ℂ)‖ ^ 2) =
              ∏ r ∈ Finset.univ.erase i, (χs s (k r) (x r)) ^ 2 :=
            Finset.prod_congr rfl fun r _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [hprod]
          congr 1
          -- ‖a * z1 + b * z2‖^2 = a^2 ‖z1‖^2 + b^2 ‖z2‖^2 + 2 a b Re(conj z1 * z2)
          let a : ℝ := χs' s (k i) (x i)
          let b : ℝ := χs s (k i) (x i)
          let z1 : ℂ := ψ x
          let z2 : ℂ := partialAt ψ i x
          have hns : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z => (Complex.normSq_eq_norm_sq z).symm
          rw [hns, hns, hns]
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
          ring
        simp_rw [hexp]
        -- Factor the sum over k ∈ Kset into k i and k on erase i
        have hfactor : ∀ (g : ℤ → ℝ),
            (∑ k ∈ Kset, (∏ r ∈ Finset.univ.erase i, (χs s (k r) (x r)) ^ 2) * g (k i)) =
              (∑ j ∈ F, g j) := by
          intro g
          let f : Fin N → ℤ → ℝ := fun r j => if r = i then g j else (χs s j (x r)) ^ 2
          have hterm : ∀ k : Fin N → ℤ,
              (∏ r ∈ Finset.univ.erase i, (χs s (k r) (x r)) ^ 2) * g (k i) =
                ∏ r : Fin N, f r (k r) := by
            intro k
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
            congr 1
            · simp [f]
            · refine Finset.prod_congr rfl fun r hr => by simp [f, Finset.ne_of_mem_erase hr]
          simp_rw [hterm]
          dsimp only [Kset]
          rw [piFinset_sum_prod F f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hrest : (∏ r ∈ Finset.univ.erase i, ∑ j ∈ F, f r j) = 1 :=
            Finset.prod_eq_one fun r hr => by
              simp only [f, if_neg (Finset.ne_of_mem_erase hr)]
              exact hsum_chi_sq s hs x hx r
          rw [hrest, mul_one]
          simp [f]
        rw [hfactor (fun j => (χs' s j (x i)) ^ 2 * ‖ψ x‖ ^ 2 +
            (χs s j (x i)) ^ 2 * ‖partialAt ψ i x‖ ^ 2 +
            2 * (χs s j (x i) * χs' s j (x i)) * (starRingEnd ℂ (ψ x) * partialAt ψ i x).re)]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          ← Finset.sum_mul]
        rw [hsum_chi_sq s hs x hx i, one_mul]
        have hcross0 : (∑ j ∈ F, 2 * (χs s j (x i) * χs' s j (x i))) = 0 := by
          have heq : (∑ j ∈ F, 2 * (χs s j (x i) * χs' s j (x i))) =
              (2 * ℓ⁻¹) * ∑ j ∈ F, chi ε (x i / ℓ - s - (j : ℝ)) * chiDeriv ε (x i / ℓ - s - (j : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp [χs, χs']; ring
          rw [heq, chi_mul_chiDeriv_sum_eq_zero hε hε4 (hwin_F s hs x hx i).1, mul_zero]
        rw [hcross0, zero_mul, add_zero]
        have hder_le : (∑ j ∈ F, (χs' s j (x i)) ^ 2) ≤ Real.pi ^ 4 / (2 * ε ^ 2 * ℓ ^ 2) := by
          have heq : (∑ j ∈ F, (χs' s j (x i)) ^ 2) =
              ℓ⁻¹ ^ 2 * ∑ j ∈ F, (chiDeriv ε (x i / ℓ - s - (j : ℝ))) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp [χs']; ring
          rw [heq]
          have hb := chiDeriv_sq_sum_le hε hε4 F (u := x i / ℓ - s)
          calc
            ℓ⁻¹ ^ 2 * ∑ j ∈ F, (chiDeriv ε (x i / ℓ - s - (j : ℝ))) ^ 2
                ≤ ℓ⁻¹ ^ 2 * (Real.pi ^ 4 / (2 * ε ^ 2)) :=
              mul_le_mul_of_nonneg_left hb (sq_nonneg _)
            _ = Real.pi ^ 4 / (2 * ε ^ 2 * ℓ ^ 2) := by field_simp [hℓ.ne', hε.ne']; ring
        have hmul_le := mul_le_mul_of_nonneg_right hder_le (sq_nonneg ‖ψ x‖)
        linarith
      · -- Outside tsupport ψ, ψ x = 0 and partialAt ψ i x = 0 and partialAt (ψloc s k) i x = 0
        have hopen : (tsupport ψ)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
        have hψ0 : ψ =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen] with y hy
          by_cases hz : ψ y = 0
          · exact hz
          · exact False.elim (hy (subset_closure (Function.mem_support.2 hz)))
        have hψx0 : ψ x = 0 := hψ0.self_of_nhds
        have hpx0 : partialAt ψ i x = 0 := by
          unfold partialAt
          rw [hψ0.fderiv_eq]; simp
        have hloc0 : ∀ k, partialAt (ψloc s k) i x = 0 := fun k => by
          rw [hψloc_partial s k i x, hψx0, hpx0]; simp
        simp [hψx0, hpx0, hloc0]
    calc
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ k ∈ Kset, ∫ x : Cartesian N, ‖partialAt (ψloc s k) i x‖ ^ 2
          ≤ (1 / 2 : ℝ) * ∑ i : Fin N, ((∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
              (Real.pi ^ 4 / (2 * ε ^ 2 * ℓ ^ 2)) * ∫ x : Cartesian N, ‖ψ x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper_i i) (by norm_num)
      _ = (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
            (Real.pi ^ 4 * (N : ℝ) / (4 * ε ^ 2 * ℓ ^ 2)) * ∫ x : Cartesian N, ‖ψ x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  -- Identity 3: Trap lower bound for fixed s ∈ [0, 1) and k ∈ Kset
  have htrap_k : ∀ s ∈ Ico (0 : ℝ) 1, ∀ k ∈ Kset,
      let J : ℤ → Set ℝ := fun m => Ico (((m : ℝ) + s) * δ) (((m : ℝ) + s + 1) * δ)
      let D : ℤ → ℕ := fun m => ((Finset.univ.filter fun i : Fin N => k i = m).filter fun i => σ i = false).card
      let U : ℤ → ℕ := fun m => ((Finset.univ.filter fun i : Fin N => k i = m).filter fun i => σ i = true).card
      ((N : ℝ) ^ 2 * ((∑ m ∈ F, (1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ))) *
            (∫ y in J m, y ^ 2 / 2)) - (1 + ε) ^ 2 * δ ^ 2 / (2 * η))) *
          (∫ x : Cartesian N, ‖ψloc s k x‖ ^ 2) ≤
        (1 / 2 : ℝ) * ∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψloc s k x‖ ^ 2 := by
    intro s hs k hk J D U
    have hkF : ∀ i : Fin N, k i ∈ F := fun i => (Fintype.mem_piFinset.mp hk) i
    have hpt : ∀ x : Cartesian N,
        ((N : ℝ) ^ 2 * ((∑ m ∈ F, (1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ))) *
              (∫ y in J m, y ^ 2 / 2)) - (1 + ε) ^ 2 * δ ^ 2 / (2 * η))) * ‖ψloc s k x‖ ^ 2 ≤
          (1 / 2 : ℝ) * ∑ i : Fin N, (x i) ^ 2 * ‖ψloc s k x‖ ^ 2 := by
      intro x
      by_cases hx0 : ψloc s k x = 0
      · simp [hx0]
      · -- For every i, χs s (k i) (x i) ≠ 0, so x i / ℓ - s - k i ∈ (-ε, 1 + ε)
        have hxi_cell : ∀ i : Fin N,
            (1 - η) * (δ⁻¹ * ∫ y in J (k i), y ^ 2 / 2) - (1 + ε) ^ 2 * δ ^ 2 / (2 * η) ≤
              (x i / Real.sqrt N) ^ 2 / 2 := by
          intro i
          have hχne : χs s (k i) (x i) ≠ 0 := by
            intro h0
            apply hx0
            dsimp only [ψloc]
            have hp0 : (∏ r : Fin N, ((χs s (k r) (x r) : ℝ) : ℂ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
            rw [hp0, zero_mul]
          have hmem : x i / ℓ - s - (k i : ℝ) ∈ Ioo (-ε) (1 + ε) :=
            tsupport_chi_subset hε (subset_closure (Function.mem_support.2 hχne))
          have hdist : ∀ y ∈ J (k i), |x i / Real.sqrt N - y| ≤ (1 + ε) * δ := by
            intro y hy
            dsimp only [J, mem_Ico] at hy
            have hx_div : x i / Real.sqrt N = (x i / ℓ) * δ := by
              dsimp [ℓ]; field_simp [hδ.ne', hsqN.ne']; ring
            rw [hx_div, abs_le]
            constructor <;> nlinarith [hmem.1, hmem.2, hy.1, hy.2]
          have havg : (∫ y in J (k i), ((1 - η) * (y ^ 2 / 2) - (1 + ε) ^ 2 * δ ^ 2 / (2 * η))) ≤
              ∫ _ in J (k i), (x i / Real.sqrt N) ^ 2 / 2 := by
            have hsq_int : IntegrableOn (fun y : ℝ => y ^ 2 / 2) (J (k i)) volume :=
              ((continuous_id.pow 2).div_const 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
            refine setIntegral_mono_on
              ((hsq_int.const_mul (1 - η)).sub (integrableOn_const.mpr (Or.inr measure_Ico_lt_top)))
              (integrableOn_const.mpr (Or.inr measure_Ico_lt_top)) measurableSet_Ico fun y hy => ?_
            have hq := trap_quadratic_lower hη (hdist y hy)
            rwa [mul_pow] at hq
          have hJvol : volume.real (J (k i)) = δ := by
            dsimp only [J]
            rw [Measure.real, Real.volume_Ico,
              show ((k i : ℝ) + s + 1) * δ - ((k i : ℝ) + s) * δ = δ by ring,
              ENNReal.toReal_ofReal hδ.le]
          have hsq_int : IntegrableOn (fun y : ℝ => y ^ 2 / 2) (J (k i)) volume :=
            ((continuous_id.pow 2).div_const 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
          rw [integral_sub (hsq_int.const_mul (1 - η)) (integrableOn_const.mpr (Or.inr measure_Ico_lt_top)),
            integral_const_mul, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
            hJvol] at havg
          have hdiv := mul_le_mul_of_nonneg_left havg (inv_nonneg.2 hδ.le)
          have hl : δ⁻¹ * ((1 - η) * (∫ y in J (k i), y ^ 2 / 2) - δ * ((1 + ε) ^ 2 * δ ^ 2 / (2 * η))) =
              (1 - η) * (δ⁻¹ * ∫ y in J (k i), y ^ 2 / 2) - (1 + ε) ^ 2 * δ ^ 2 / (2 * η) := by
            field_simp [hδ.ne']
          have hr : δ⁻¹ * (δ * ((x i / Real.sqrt N) ^ 2 / 2)) = (x i / Real.sqrt N) ^ 2 / 2 := by
            field_simp [hδ.ne']
          rwa [hl, hr] at hdiv
        have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hxi_cell i
        -- Rewrite LHS sum over i into fiberwise sum over m ∈ F
        have hfib_sum : (∑ i : Fin N, (1 - η) * (δ⁻¹ * ∫ y in J (k i), y ^ 2 / 2)) =
            (N : ℝ) * ∑ m ∈ F, (1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ))) *
              (∫ y in J m, y ^ 2 / 2) := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := F) (g := k) (fun i _ => hkF i),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hcard_m : ((Finset.univ.filter fun i : Fin N => k i = m).card : ℝ) = (D m : ℝ) + (U m : ℝ) := by
            have htot := Finset.filter_card_add_filter_neg_card_eq_card
              (s := Finset.univ.filter fun i : Fin N => k i = m) (p := fun i => σ i = false)
            have hcompl : ((Finset.univ.filter fun i : Fin N => k i = m).filter fun i => ¬ σ i = false) =
                (Finset.univ.filter fun i : Fin N => k i = m).filter fun i => σ i = true := by
              ext i; cases σ i <;> simp
            rw [hcompl] at htot
            exact_mod_cast htot.symm
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]]
          rw [Finset.sum_const, nsmul_eq_mul, hcard_m]
          field_simp [hδ.ne', hNr.ne']; ring
        rw [Finset.sum_sub_distrib, hfib_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum_i
        have hmulN := mul_le_mul_of_nonneg_left hsum_i hNr.le
        have hrhs : (N : ℝ) * ∑ i : Fin N, (x i / Real.sqrt N) ^ 2 / 2 =
            (1 / 2 : ℝ) * ∑ i : Fin N, (x i) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [div_pow, hsqN_sq]; field_simp [hNr.ne']; ring
        rw [hrhs] at hmulN
        have hlhs : (N : ℝ) * ((N : ℝ) * (∑ m ∈ F, (1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ))) *
              (∫ y in J m, y ^ 2 / 2)) - (N : ℝ) * ((1 + ε) ^ 2 * δ ^ 2 / (2 * η))) =
            (N : ℝ) ^ 2 * ((∑ m ∈ F, (1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ))) *
              (∫ y in J m, y ^ 2 / 2)) - (1 + ε) ^ 2 * δ ^ 2 / (2 * η)) := by ring
        rw [hlhs] at hmulN
        have hfin := mul_le_mul_of_nonneg_right hmulN (sq_nonneg ‖ψloc s k x‖)
        refine hfin.trans_eq ?_
        rw [mul_assoc, Finset.sum_mul]
    rw [← integral_const_mul, ← integral_finset_sum Finset.univ fun i _ => hloc_trap_int s k i,
      ← integral_const_mul]
    exact integral_mono ((hloc_mass_int s k).const_mul _)
      ((integrable_finset_sum Finset.univ fun i _ => hloc_trap_int s k i).const_mul _) hpt
  -- Combine cell_slice_lower + trap_k + step_profile_scaled_ge for fixed s ∈ [0, 1) and k ∈ Kset
  have hper_sk : ∀ s ∈ Ico (0 : ℝ) 1, ∀ k ∈ Kset,
      ((N : ℝ) ^ 2 * (scaledTrappedFunctional (t / q) (1 + 2 * ε) (1 - η)
          ((M : ℝ) / (N : ℝ)) (((N - M : ℕ) : ℝ) / (N : ℝ)) -
        (1 + ε) ^ 2 * δ ^ 2 / (2 * η))) * (∫ x : Cartesian N, ‖ψloc s k x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt (ψloc s k) i x‖ ^ 2) +
      (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψloc s k x‖ ^ 2) +
      c * (∑ m ∈ F, ∑ p ∈ (PairAccounting.pairIndices (Fin N)).filter
          (fun p => k p.1 = m ∧ k p.2 = m), ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2) := by
    intro s hs k hk
    have hkF : ∀ i : Fin N, k i ∈ F := fun i => (Fintype.mem_piFinset.mp hk) i
    let S : ℤ → Finset (Fin N) := fun m => Finset.univ.filter fun i : Fin N => k i = m
    let D : ℤ → ℕ := fun m => ((S m).filter fun i => σ i = false).card
    let U : ℤ → ℕ := fun m => ((S m).filter fun i => σ i = true).card
    let J : ℤ → Set ℝ := fun m => Ico (((m : ℝ) + s) * δ) (((m : ℝ) + s + 1) * δ)
    -- Apply cell_slice_lower for each m ∈ F
    have hcell_m : ∀ m ∈ F,
        ((N : ℝ) ^ 2 * (δ * (1 + 2 * ε) *
            quadrantBulk (t / q) (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))
              (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε)))) * (∫ x : Cartesian N, ‖ψloc s k x‖ ^ 2) ≤
          (1 / 2 : ℝ) * (∑ i ∈ S m, ∫ x : Cartesian N, ‖partialAt (ψloc s k) i x‖ ^ 2) +
            c * (∑ p ∈ (PairAccounting.pairIndices (Fin N)).filter (fun p => p.1 ∈ S m ∧ p.2 ∈ S m),
              ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2) := by
      intro m _
      let am : ℝ := ((m : ℝ) + s - ε) * ℓ
      have hscale : L * quadrantBulk c ((D m : ℝ) / L) ((U m : ℝ) / L) =
          (N : ℝ) ^ 2 * (δ * (1 + 2 * ε) *
            quadrantBulk (t / q) (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))
              (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))) := by
        have hD_eq : (D m : ℝ) / L = Real.sqrt N * (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε)) := by
          dsimp [L, ℓ]
          have h12 : (1 + 2 * ε) ≠ 0 := by linarith
          field_simp [hδ.ne', hsqN.ne', h12, hNr.ne']
          ring_nf; rw [hsqN_sq]; ring
        have hU_eq : (U m : ℝ) / L = Real.sqrt N * (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε)) := by
          dsimp [L, ℓ]
          have h12 : (1 + 2 * ε) ≠ 0 := by linarith
          field_simp [hδ.ne', hsqN.ne', h12, hNr.ne']
          ring_nf; rw [hsqN_sq]; ring
        have hc_eq : c / Real.sqrt N = t / q := by
          dsimp [c]; field_simp [hsqN.ne', hq_pos.ne']; ring
        rw [hD_eq, hU_eq, quadrantBulk_scale c _ _ (Real.sqrt N) (by positivity) (by positivity) hsqN,
          hc_eq]
        dsimp [L, ℓ]
        have hN4 : (Real.sqrt N) * (Real.sqrt N) ^ 3 = (N : ℝ) ^ 2 := by
          calc
            Real.sqrt N * (Real.sqrt N) ^ 3 = ((Real.sqrt N) ^ 2) ^ 2 := by ring
            _ = (N : ℝ) ^ 2 := by rw [hsqN_sq]
        calc
          (1 + 2 * ε) * (δ * Real.sqrt N) * ((Real.sqrt N) ^ 3 *
              quadrantBulk (t / q) ((D m : ℝ) / (δ * (N : ℝ)) / (1 + 2 * ε))
                ((U m : ℝ) / (δ * (N : ℝ)) / (1 + 2 * ε)))
              = (Real.sqrt N * (Real.sqrt N) ^ 3) * (δ * (1 + 2 * ε) *
                  quadrantBulk (t / q) ((D m : ℝ) / (δ * (N : ℝ)) / (1 + 2 * ε))
                    ((U m : ℝ) / (δ * (N : ℝ)) / (1 + 2 * ε))) := by ring
          _ = _ := by rw [hN4]
      rw [← hscale]
      refine cell_slice_lower (a := am) (hψloc_diff s k) (hψloc_comp s k) (S m) ?_ hL ?_
      · intro i hi j hj hij hσ x
        have hki : k i = m := (Finset.mem_filter.mp hi).2
        have hkj : k j = m := (Finset.mem_filter.mp hj).2
        dsimp only [ψloc]
        rw [hanti i j hij hσ x]
        have hprod_eq : (∏ r : Fin N, ((χs s (k r) (permCoordinates (Equiv.swap i j) x r) : ℝ) : ℂ)) =
            ∏ r : Fin N, ((χs s (k r) (x r) : ℝ) : ℂ) := by
          have h1 := Equiv.prod_comp (Equiv.swap i j) (fun r : Fin N => ((χs s (k r) (x r) : ℝ) : ℂ))
          rw [← h1]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [permCoordinates_apply, Equiv.symm_swap]
          have hkr : k (Equiv.swap i j r) = k r := by
            by_cases hri : r = i
            · subst hri; simp [hki, hkj]
            · by_cases hrj : r = j
              · subst hrj; simp [hki, hkj]
              · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
          rw [hkr]
        rw [hprod_eq, mul_neg]
      · -- Support in S m lies inside Ioo am (am + L)
        have hcl : tsupport (ψloc s k) ⊆ {x | ∀ i ∈ S m, x i ∈ Icc (am + (ε / 2) * ℓ) (am + L - (ε / 2) * ℓ)} := by
          refine closure_minimal ?_ ?_
          · intro x hx i hi
            have hki : k i = m := (Finset.mem_filter.mp hi).2
            have hχne : χs s m (x i) ≠ 0 := by
              intro h0
              apply hx
              dsimp only [ψloc]
              have hp0 : (∏ r : Fin N, ((χs s (k r) (x r) : ℝ) : ℂ)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hki, h0])
              rw [hp0, zero_mul]
            have hmem : x i / ℓ - s - (m : ℝ) ∈ Icc (-(ε / 2)) (1 + ε / 2) := by
              by_contra hnot
              rw [mem_Icc, not_and_or] at hnot
              rcases hnot with h1 | h2
              · exact hχne (chi_eq_zero_of_le hε (by linarith))
              · exact hχne (chi_eq_zero_of_ge hε (by linarith))
            have hlo : (-(ε / 2)) * ℓ ≤ (x i / ℓ - s - (m : ℝ)) * ℓ :=
              mul_le_mul_of_nonneg_right hmem.1 hℓ.le
            have hhi : (x i / ℓ - s - (m : ℝ)) * ℓ ≤ (1 + ε / 2) * ℓ :=
              mul_le_mul_of_nonneg_right hmem.2 hℓ.le
            have hmul : (x i / ℓ - s - (m : ℝ)) * ℓ = x i - (s + (m : ℝ)) * ℓ := by
              field_simp [hℓ.ne']; ring
            rw [hmul] at hlo hhi
            exact ⟨by dsimp [am]; linarith, by dsimp [am, L]; linarith⟩
          · have : {x : Cartesian N | ∀ i ∈ S m, x i ∈ Icc (am + (ε / 2) * ℓ) (am + L - (ε / 2) * ℓ)} =
                ⋂ i ∈ S m, (fun x : Cartesian N => x i) ⁻¹' Icc (am + (ε / 2) * ℓ) (am + L - (ε / 2) * ℓ) := by
              ext x; simp
            rw [this]
            exact isClosed_biInter fun i _ => isClosed_Icc.preimage (continuous_apply i)
        intro x hx i hi
        have h := hcl hx i hi
        exact ⟨by linarith [h.1, mul_pos (half_pos hε) hℓ], by linarith [h.2, mul_pos (half_pos hε) hℓ]⟩
    have hsum_cells := Finset.sum_le_sum hcell_m
    rw [← Finset.sum_mul, Finset.sum_add_distrib] at hsum_cells
    have hsum_cells_rhs :
        (∑ m ∈ F, (1 / 2 : ℝ) * ∑ i ∈ S m, ∫ x : Cartesian N, ‖partialAt (ψloc s k) i x‖ ^ 2) +
          (∑ m ∈ F, c * ∑ p ∈ (PairAccounting.pairIndices (Fin N)).filter (fun p => p.1 ∈ S m ∧ p.2 ∈ S m),
            ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2) =
        (1 / 2 : ℝ) * (∑ m ∈ F, ∑ i ∈ S m, ∫ x : Cartesian N, ‖partialAt (ψloc s k) i x‖ ^ 2) +
          c * (∑ m ∈ F, ∑ p ∈ (PairAccounting.pairIndices (Fin N)).filter (fun p => p.1 ∈ S m ∧ p.2 ∈ S m),
            ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum_cells_rhs] at hsum_cells
    have hkin_fib : (∑ m ∈ F, ∑ i ∈ S m, ∫ x : Cartesian N, ‖partialAt (ψloc s k) i x‖ ^ 2) =
        ∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt (ψloc s k) i x‖ ^ 2 :=
      Finset.sum_fiberwise_of_maps_to (fun i _ => hkF i) _
    have hpair_eq : ∀ m ∈ F,
        (PairAccounting.pairIndices (Fin N)).filter (fun p => p.1 ∈ S m ∧ p.2 ∈ S m) =
          (PairAccounting.pairIndices (Fin N)).filter (fun p => k p.1 = m ∧ k p.2 = m) := fun m _ => by
      ext p; simp [S]
    have hpair_sum_eq :
        (∑ m ∈ F, ∑ p ∈ (PairAccounting.pairIndices (Fin N)).filter (fun p => p.1 ∈ S m ∧ p.2 ∈ S m),
            ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2) =
          ∑ m ∈ F, ∑ p ∈ (PairAccounting.pairIndices (Fin N)).filter (fun p => k p.1 = m ∧ k p.2 = m),
            ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2 :=
      Finset.sum_congr rfl fun m hm => by rw [hpair_eq m hm]
    have hsum_cells' :
        (∑ m ∈ F, (N : ℝ) ^ 2 * (δ * (1 + 2 * ε) *
            quadrantBulk (t / q) ((D m : ℝ) / (δ * (N : ℝ)) / (1 + 2 * ε))
              ((U m : ℝ) / (δ * (N : ℝ)) / (1 + 2 * ε)))) * (∫ x : Cartesian N, ‖ψloc s k x‖ ^ 2) ≤
          (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt (ψloc s k) i x‖ ^ 2) +
            c * (∑ m ∈ F, ∑ p ∈ (PairAccounting.pairIndices (Fin N)).filter (fun p => k p.1 = m ∧ k p.2 = m),
              ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2) := by
      rw [← hkin_fib, ← hpair_sum_eq]
      exact hsum_cells
    have htr := htrap_k s hs k hk
    have hstep := step_profile_scaled_ge hNpos hM hkF (u := t / q) hε hη hη1 hδ (s := s)
    have hstep_mul := mul_le_mul_of_nonneg_left hstep (sq_nonneg (N : ℝ))
    have hmass_nn : 0 ≤ ∫ x : Cartesian N, ‖ψloc s k x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hcomb_lhs :
        ((N : ℝ) ^ 2 * (scaledTrappedFunctional (t / q) (1 + 2 * ε) (1 - η)
            ((M : ℝ) / (N : ℝ)) (((N - M : ℕ) : ℝ) / (N : ℝ)) -
          (1 + ε) ^ 2 * δ ^ 2 / (2 * η))) ≤
        (∑ m ∈ F, (N : ℝ) ^ 2 * (δ * (1 + 2 * ε) *
            quadrantBulk (t / q) (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))
              (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε)))) +
        (N : ℝ) ^ 2 * ((∑ m ∈ F, (1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ))) *
            (∫ y in J m, y ^ 2 / 2)) - (1 + ε) ^ 2 * δ ^ 2 / (2 * η)) := by
      rw [← Finset.mul_sum]
      have h1 : (N : ℝ) ^ 2 * (∑ m ∈ F, (δ * (1 + 2 * ε) *
              quadrantBulk (t / q) (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))
                (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε)) +
            (1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ))) * (∫ y in J m, y ^ 2 / 2))) =
          (N : ℝ) ^ 2 * (∑ m ∈ F, δ * (1 + 2 * ε) *
              quadrantBulk (t / q) (((D m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))
                (((U m : ℝ) / (δ * (N : ℝ))) / (1 + 2 * ε))) +
          (N : ℝ) ^ 2 * (∑ m ∈ F, (1 - η) * (((D m : ℝ) + (U m : ℝ)) / (δ * (N : ℝ))) *
              (∫ y in J m, y ^ 2 / 2)) := by
        rw [Finset.sum_add_distrib, mul_add]
      linarith
    have hmul_mass := mul_le_mul_of_nonneg_right hcomb_lhs hmass_nn
    rw [add_mul] at hmul_mass
    linarith
  -- Sum hper_sk over k ∈ Kset for each fixed s ∈ [0, 1)
  have htrap_sum_eq : ∀ s ∈ Ico (0 : ℝ) 1,
      (∑ k ∈ Kset, ∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψloc s k x‖ ^ 2) =
        ∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψ x‖ ^ 2 := by
    intro s hs
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_finset_sum Kset fun k _ => hloc_trap_int s k i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hnorm : ∀ k, (x i) ^ 2 * ‖ψloc s k x‖ ^ 2 =
        (∏ r : Fin N, (χs s (k r) (x r)) ^ 2) * ((x i) ^ 2 * ‖ψ x‖ ^ 2) := by
      intro k
      dsimp only [ψloc]
      rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
      simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hnorm, ← Finset.sum_mul]
    by_cases hx : x ∈ tsupport ψ
    · rw [hsum_chi_prod s hs x hx, one_mul]
    · have h0 : ψ x = 0 := by
        by_cases hz : ψ x = 0
        · exact hz
        · exact False.elim (hx (subset_closure (Function.mem_support.2 hz)))
      rw [h0, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
  have hper_s : ∀ s ∈ Ico (0 : ℝ) 1,
      ((N : ℝ) ^ 2 * E0) * (∫ x : Cartesian N, ‖ψ x‖ ^ 2) ≤
        (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψ x‖ ^ 2) +
        c * (∑ p ∈ PairAccounting.pairIndices (Fin N),
          ∫ w : Cartesian n × ℝ,
            (∑ m ∈ F, (χs s m (w.2)) ^ 4) * ‖ψ (wallPoint p w)‖ ^ 2) := by
    intro s hs
    have hsum_k := Finset.sum_le_sum fun k hk => hper_sk s hs k hk
    rw [← Finset.mul_sum, hmass_eq s hs, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, htrap_sum_eq s hs] at hsum_k
    -- Rewrite the contact sum over k, m, p
    have hcont_s :
        (∑ k ∈ Kset, ∑ m ∈ F, ∑ p ∈ (PairAccounting.pairIndices (Fin N)).filter
            (fun p => k p.1 = m ∧ k p.2 = m), ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2) =
          ∑ p ∈ PairAccounting.pairIndices (Fin N),
            ∫ w : Cartesian n × ℝ, (∑ m ∈ F, (χs s m w.2) ^ 4) * ‖ψ (wallPoint p w)‖ ^ 2 := by
      have hwall_loc_int : ∀ k, ∀ p ∈ PairAccounting.pairIndices (Fin N),
          Integrable (fun w : Cartesian n × ℝ => ‖ψloc s k (wallPoint p w)‖ ^ 2) volume := by
        intro k p hp
        have hlp : MemLp (fun w => ψloc s k (wallPoint p w)) 2 volume :=
          MemLp.ae_eq (fromSmooth_trace_eval_ae (hψloc_diff s k) (hψloc_comp s k) p hp)
            (Lp.memLp (traceLinear p (fromSmooth (hψloc_diff s k) (hψloc_comp s k))))
        exact (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
      -- Swap sums: ∑_k ∑_m ∑_{p : k p.1 = m ∧ k p.2 = m} = ∑_p ∑_m ∑_{k : k p.1 = m ∧ k p.2 = m}
      have hswap :
          (∑ k ∈ Kset, ∑ m ∈ F, ∑ p ∈ (PairAccounting.pairIndices (Fin N)).filter
              (fun p => k p.1 = m ∧ k p.2 = m), ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2) =
            ∑ p ∈ PairAccounting.pairIndices (Fin N),
              ∑ k ∈ Kset, if k p.1 = k p.2 then ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2 else 0 := by
        have hinner : ∀ k ∈ Kset,
            (∑ m ∈ F, ∑ p ∈ (PairAccounting.pairIndices (Fin N)).filter
                (fun p => k p.1 = m ∧ k p.2 = m), ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2) =
              ∑ p ∈ PairAccounting.pairIndices (Fin N),
                if k p.1 = k p.2 then ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2 else 0 := by
          intro k hk
          have hkF : ∀ i, k i ∈ F := fun i => (Fintype.mem_piFinset.mp hk) i
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases heq : k p.1 = k p.2
          · rw [if_pos heq, Finset.sum_eq_single (k p.1)]
            · simp [heq]
            · intro m _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd (hkF p.1) hnot
          · rw [if_neg heq]
            exact Finset.sum_eq_zero fun m _ => by
              rw [if_neg]; rintro ⟨h1, h2⟩; exact heq (h1.trans h2.symm)
        rw [Finset.sum_congr rfl fun k hk => hinner k hk]
        exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
      have hint_ite : ∀ k ∈ Kset, Integrable (fun w : Cartesian n × ℝ =>
          if k p.1 = k p.2 then ‖ψloc s k (wallPoint p w)‖ ^ 2 else 0) volume := by
        intro k _
        split_ifs
        · exact hwall_loc_int k p hp
        · exact integrable_zero _ _ _
      have hite_int : ∀ k ∈ Kset,
          (if k p.1 = k p.2 then ∫ w : Cartesian n × ℝ, ‖ψloc s k (wallPoint p w)‖ ^ 2 else 0) =
            ∫ w : Cartesian n × ℝ, if k p.1 = k p.2 then ‖ψloc s k (wallPoint p w)‖ ^ 2 else 0 := by
        intro k _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hite_int, ← integral_finset_sum Kset hint_ite]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      let x := wallPoint p w
      have hx1 : x p.1 = w.2 := wallPoint_first p w
      have hx2 : x p.2 = w.2 := wallPoint_second p hpne.symm w
      by_cases hx : x ∈ tsupport ψ
      · have hsum_eq : (∑ k ∈ Kset, if k p.1 = k p.2 then ‖ψloc s k x‖ ^ 2 else 0) =
            (∑ m ∈ F, (χs s m w.2) ^ 4) * ‖ψ x‖ ^ 2 := by
          have h1 : (∑ k ∈ Kset, if k p.1 = k p.2 then ‖ψloc s k x‖ ^ 2 else 0) =
              ∑ k ∈ Kset, (∑ m ∈ F, (∏ r : Fin N, if r = p.1 ∨ r = p.2 then
                  (if k r = m then (χs s m w.2) ^ 2 else 0) else (χs s (k r) (x r)) ^ 2)) *
                ‖ψ x‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hnorm_k : ‖ψloc s k x‖ ^ 2 = (∏ r : Fin N, (χs s (k r) (x r)) ^ 2) * ‖ψ x‖ ^ 2 := by
              dsimp only [ψloc]
              rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
              simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
            by_cases hkeq : k p.1 = k p.2
            · rw [if_pos hkeq, hnorm_k]
              congr 1
              rw [Finset.sum_eq_single (k p.1)]
              · refine Finset.prod_congr rfl fun r _ => ?_
                by_cases hr1 : r = p.1
                · subst hr1; simp [hx1]
                · by_cases hr2 : r = p.2
                  · subst hr2; simp [hkeq, hx2]
                  · simp [hr1, hr2]
              · intro m _ hne
                exact Finset.prod_eq_zero (Finset.mem_univ p.1) (by simp [Ne.symm hne])
              · intro hnot; exact absurd ((Fintype.mem_piFinset.mp hk) p.1) hnot
            · rw [if_neg hkeq]
              symm
              rw [mul_eq_zero]; left
              refine Finset.sum_eq_zero fun m _ => ?_
              by_cases hm1 : k p.1 = m
              · have hm2 : k p.2 ≠ m := fun h => hkeq (hm1.trans h.symm)
                exact Finset.prod_eq_zero (Finset.mem_univ p.2) (by simp [hm2])
              · exact Finset.prod_eq_zero (Finset.mem_univ p.1) (by simp [hm1])
          rw [h1, ← Finset.sum_mul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun m hm => ?_
          dsimp only [Kset]
          rw [piFinset_sum_prod F (fun r j => if r = p.1 ∨ r = p.2 then
              (if j = m then (χs s m w.2) ^ 2 else 0) else (χs s j (x r)) ^ 2)]
          have hprod_eval : ∀ r : Fin N,
              (∑ j ∈ F, if r = p.1 ∨ r = p.2 then
                  (if j = m then (χs s m w.2) ^ 2 else 0) else (χs s j (x r)) ^ 2) =
                if r = p.1 ∨ r = p.2 then (χs s m w.2) ^ 2 else 1 := by
            intro r
            split_ifs with hr
            · simp [hm]
            · exact hsum_chi_sq s hs x hx r
          simp_rw [hprod_eval]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hpne.symm, Finset.mem_univ p.2⟩)]
          have hrest : (∏ r ∈ (Finset.univ.erase p.1).erase p.2,
              if r = p.1 ∨ r = p.2 then (χs s m w.2) ^ 2 else 1) = 1 :=
            Finset.prod_eq_one fun r hr => by
              have h1 := Finset.ne_of_mem_erase hr
              have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
              simp [h1, h2]
          rw [hrest, mul_one]
          simp only [true_or, or_true, ite_true]
          ring
        exact hsum_eq
      · have h0 : ψ x = 0 := by
          by_cases hz : ψ x = 0
          · exact hz
          · exact False.elim (hx (subset_closure (Function.mem_support.2 hz)))
        simp [ψloc, x, h0]
    rw [hcont_s] at hsum_k
    have hkin_s := hims_kin s hs
    have herr_eq : Real.pi ^ 4 * (N : ℝ) / (4 * ε ^ 2 * ℓ ^ 2) =
        (N : ℝ) ^ 2 * (Real.pi ^ 4 / (4 * ε ^ 2 * δ ^ 2 * (N : ℝ) ^ 2)) := by
      dsimp [ℓ]; rw [mul_pow, hsqN_sq]; field_simp [hε.ne', hδ.ne', hNr.ne']; ring
    rw [herr_eq] at hkin_s
    have hE0_expand : ((N : ℝ) ^ 2 * E0) =
        (N : ℝ) ^ 2 * (scaledTrappedFunctional (t / q) (1 + 2 * ε) (1 - η)
            ((M : ℝ) / (N : ℝ)) (((N - M : ℕ) : ℝ) / (N : ℝ)) -
          (1 + ε) ^ 2 * δ ^ 2 / (2 * η)) -
        (N : ℝ) ^ 2 * (Real.pi ^ 4 / (4 * ε ^ 2 * δ ^ 2 * (N : ℝ) ^ 2)) := by
      dsimp [E0]; ring
    rw [hE0_expand, sub_mul]
    linarith
  -- Integrate hper_s over s ∈ Ico (0 : ℝ) 1
  have hwall_int : ∀ p ∈ PairAccounting.pairIndices (Fin N),
      Integrable (fun w : Cartesian n × ℝ => ‖ψ (wallPoint p w)‖ ^ 2) volume := by
    intro p hp
    have hlp : MemLp (fun w => ψ (wallPoint p w)) 2 volume :=
      MemLp.ae_eq (fromSmooth_trace_eval_ae hψ hcomp p hp)
        (Lp.memLp (traceLinear p (fromSmooth hψ hcomp)))
    exact (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
  have hprod_int : ∀ p ∈ PairAccounting.pairIndices (Fin N),
      Integrable (fun sw : ℝ × (Cartesian n × ℝ) =>
        (∑ m ∈ F, (χs sw.1 m sw.2.2) ^ 4) * ‖ψ (wallPoint p sw.2)‖ ^ 2)
        ((volume.restrict (Ico (0 : ℝ) 1)).prod volume) := by
    intro p hp
    have hcont_s : Continuous (fun sw : ℝ × (Cartesian n × ℝ) =>
        (∑ m ∈ F, (χs sw.1 m sw.2.2) ^ 4) * ‖ψ (wallPoint p sw.2)‖ ^ 2) := by
      have h1 : Continuous (fun sw : ℝ × (Cartesian n × ℝ) => ∑ m ∈ F, (χs sw.1 m sw.2.2) ^ 4) :=
        continuous_finset_sum F fun m _ =>
          ((contDiff_chi ε).continuous.comp
            (((continuous_snd.comp continuous_snd).div_const ℓ).sub continuous_fst |>.sub continuous_const)).pow 4
      have h2 : Continuous (fun sw : ℝ × (Cartesian n × ℝ) => ‖ψ (wallPoint p sw.2)‖ ^ 2) := by
        have hwp : Continuous (wallPoint p) := by
          refine continuous_pi fun i => ?_
          have hc : Continuous (fun w : Cartesian n × ℝ =>
              (toRelativeHomeomorph p.1 (secondIndex p)).symm (w, 0) i) :=
            (continuous_apply i).comp ((toRelativeHomeomorph p.1 (secondIndex p)).symm.continuous.comp
              (continuous_id.prodMk continuous_const))
          exact hc
        exact ((hψ.continuous.comp (hwp.comp continuous_snd)).norm).pow 2
      exact h1.mul h2
    have hdom : Integrable (fun sw : ℝ × (Cartesian n × ℝ) =>
        ((F.card : ℝ) * 1) * ‖ψ (wallPoint p sw.2)‖ ^ 2)
        ((volume.restrict (Ico (0 : ℝ) 1)).prod volume) := by
      have h1 : Integrable (fun _ : ℝ => (F.card : ℝ) * 1) (volume.restrict (Ico (0 : ℝ) 1)) :=
        integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
      exact h1.mul_prod (hwall_int p hp)
    refine hdom.mono' hcont_s.aestronglyMeasurable (Eventually.of_forall fun sw => ?_)
    have hnn : 0 ≤ (∑ m ∈ F, (χs sw.1 m sw.2.2) ^ 4) * ‖ψ (wallPoint p sw.2)‖ ^ 2 :=
      mul_nonneg (Finset.sum_nonneg fun m _ => pow_nonneg (chi_nonneg _) 4) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc
      ∑ m ∈ F, (χs sw.1 m sw.2.2) ^ 4 ≤ ∑ _ ∈ F, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => by
          have h0 := chi_nonneg (ε := ε) (sw.2.2 / ℓ - sw.1 - (m : ℝ))
          have h1 := chi_le_one (ε := ε) (sw.2.2 / ℓ - sw.1 - (m : ℝ))
          have h2 : (χs sw.1 m sw.2.2) ^ 2 ≤ 1 := by dsimp [χs]; nlinarith
          have h4 : (χs sw.1 m sw.2.2) ^ 4 ≤ 1 := by
            have : (χs sw.1 m sw.2.2) ^ 4 = ((χs sw.1 m sw.2.2) ^ 2) ^ 2 := by ring
            rw [this]; nlinarith
          exact h4
      _ = (F.card : ℝ) * 1 := by simp [nsmul_eq_mul]
  have hcont_avg : ∀ p ∈ PairAccounting.pairIndices (Fin N),
      (∫ s in Ico (0 : ℝ) 1, ∫ w : Cartesian n × ℝ,
          (∑ m ∈ F, (χs s m w.2) ^ 4) * ‖ψ (wallPoint p w)‖ ^ 2) =
        q * ∫ w : Cartesian n × ℝ, ‖ψ (wallPoint p w)‖ ^ 2 := by
    intro p hp
    rw [integral_integral_swap (hprod_int p hp), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_mul_const]
    by_cases hx : wallPoint p w ∈ tsupport ψ
    · have hRF_le : |w.2 / ℓ| + 3 ≤ (RF : ℝ) := by
        have h := (hwin_F 0 ⟨le_rfl, zero_lt_one⟩ (wallPoint p w) hx p.1).2
        rwa [wallPoint_first] at h
      have havg := quartic_shift_average hε hε4 hRF_le
      dsimp only [χs, F, q]
      rw [havg]
    · have h0 : ψ (wallPoint p w) = 0 := by
        by_cases hz : ψ (wallPoint p w) = 0
        · exact hz
        · exact False.elim (hx (subset_closure (Function.mem_support.2 hz)))
      rw [h0, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
  -- Integrate the inequality hper_s over s ∈ Ico 0 1
  have hvol01 : volume.real (Ico (0 : ℝ) 1) = 1 := by
    rw [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have hrhs_int : IntegrableOn (fun s : ℝ =>
      (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
      (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψ x‖ ^ 2) +
      c * (∑ p ∈ PairAccounting.pairIndices (Fin N),
        ∫ w : Cartesian n × ℝ, (∑ m ∈ F, (χs s m w.2) ^ 4) * ‖ψ (wallPoint p w)‖ ^ 2))
      (Ico (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun _ : ℝ =>
        (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψ x‖ ^ 2)) (Ico (0 : ℝ) 1) volume :=
      integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
    have h2 : IntegrableOn (fun s : ℝ =>
        c * ∑ p ∈ PairAccounting.pairIndices (Fin N),
          ∫ w : Cartesian n × ℝ, (∑ m ∈ F, (χs s m w.2) ^ 4) * ‖ψ (wallPoint p w)‖ ^ 2)
        (Ico (0 : ℝ) 1) volume :=
      (integrable_finset_sum _ fun p hp => (hprod_int p hp).integral_prod_left).const_mul c
    exact h1.add h2
  have hint_ineq := setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_Ico_lt_top))
    hrhs_int measurableSet_Ico hper_s
  rw [setIntegral_const, smul_eq_mul, hvol01, one_mul] at hint_ineq
  have hrhs_eval :
      (∫ s in Ico (0 : ℝ) 1,
        ((1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψ x‖ ^ 2) +
        c * (∑ p ∈ PairAccounting.pairIndices (Fin N),
          ∫ w : Cartesian n × ℝ, (∑ m ∈ F, (χs s m w.2) ^ 4) * ‖ψ (wallPoint p w)‖ ^ 2))) =
      (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
      (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψ x‖ ^ 2) +
      (t * Real.sqrt N) * (∑ p ∈ PairAccounting.pairIndices (Fin N),
        ∫ w : Cartesian n × ℝ, ‖ψ (wallPoint p w)‖ ^ 2) := by
    have h1 : IntegrableOn (fun _ : ℝ =>
        (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt ψ i x‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖ψ x‖ ^ 2)) (Ico (0 : ℝ) 1) volume :=
      integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
    have h2 : IntegrableOn (fun s : ℝ =>
        c * ∑ p ∈ PairAccounting.pairIndices (Fin N),
          ∫ w : Cartesian n × ℝ, (∑ m ∈ F, (χs s m w.2) ^ 4) * ‖ψ (wallPoint p w)‖ ^ 2)
        (Ico (0 : ℝ) 1) volume :=
      (integrable_finset_sum _ fun p hp => (hprod_int p hp).integral_prod_left).const_mul c
    rw [integral_add h1 h2, setIntegral_const, smul_eq_mul, hvol01, one_mul,
      integral_const_mul, integral_finset_sum _ fun p hp => (hprod_int p hp).integral_prod_left,
      Finset.sum_congr rfl hcont_avg, ← Finset.mul_sum, ← mul_assoc]
    have hcq : c * q = t * Real.sqrt N := by dsimp [c]; field_simp [hq_pos.ne']
    rw [hcq]
  rwa [hrhs_eval] at hint_ineq

/-! ### Part 4: Lift from Smooth Core to `originalEnergy` -/

/-- Finite-`N` trapped lower bound on the exact physical spin-sector energy `originalEnergy`. -/
theorem originalEnergy_scaled_ge
    (n M : ℕ) (hA : 2 * M ≤ n + 2) (t : ℝ)
    {ε η δ : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (hη : 0 < η) (hη1 : η < 1) (hδ : 0 < δ) :
    let N : ℕ := n + 2
    scaledTrappedFunctional (t / quarticFactor ε) (1 + 2 * ε) (1 - η)
        ((M : ℝ) / (N : ℝ)) (((N - M : ℕ) : ℝ) / (N : ℝ)) -
      Real.pi ^ 4 / (4 * ε ^ 2 * δ ^ 2 * (N : ℝ) ^ 2) -
      (1 + ε) ^ 2 * δ ^ 2 / (2 * η) ≤
    originalEnergy n M (t * Real.sqrt (n + 2 : ℝ)) / ((N : ℕ) : ℝ) ^ 2 := by
  intro N
  have hNpos : 0 < N := by dsimp [N]; omega
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let E0 : ℝ :=
    scaledTrappedFunctional (t / quarticFactor ε) (1 + 2 * ε) (1 - η)
        ((M : ℝ) / (N : ℝ)) (((N - M : ℕ) : ℝ) / (N : ℝ)) -
      Real.pi ^ 4 / (4 * ε ^ 2 * δ ^ 2 * (N : ℝ) ^ 2) -
      (1 + ε) ^ 2 * δ ^ 2 / (2 * η)
  let J : ℝ := ((n : ℝ) + 2) / 2 - (M : ℝ)
  let c : ℝ := t * Real.sqrt (n + 2 : ℝ)
  have hcastN : ((n : ℝ) + 2) = (N : ℝ) := by dsimp [N]; push_cast; ring
  have hne_w : (WeightInfimum.weightQuotients (n := n) J c).Nonempty := by
    obtain ⟨e, ⟨u, ⟨hferm, hspinZ, _⟩, hm, rfl⟩⟩ := quotients_nonempty n M hA c
    exact ⟨rayleigh c u, u, hferm, hspinZ, hm, rfl⟩
  rw [le_div_iff₀ (sq_pos_of_pos hNr)]
  unfold originalEnergy
  rw [WeightInfimum.finite_contact_weight_full_spin_eq n M hA c]
  apply le_csInf hne_w
  rintro e ⟨p, hferm, hspinZ, hm, rfl⟩
  obtain ⟨seq, hseq_mem, _, hseq_pos, hseq_lim⟩ :=
    exists_weightCore_rayleigh_approximation J c hferm hspinZ hm
  refine ge_of_tendsto hseq_lim ?_
  filter_upwards [hseq_pos] with k hkpos
  obtain ⟨f, hd, hc, hpoint, hzero, hseq_eq⟩ := hseq_mem k
  rw [rayleigh_eq_original c (seq k) hkpos, le_div_iff₀ hkpos]
  have hsum_ineq :
      (E0 * (N : ℝ) ^ 2) * totalMass (seq k) ≤
        ∑ σ : Configuration N, form c (seq k σ).val.1 (fun i => ⇑((seq k σ).val.2.1 i)) := by
    unfold totalMass states
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hw : weight σ = J
    · have hdown : downCount σ = M := by
        have h1 := weight_eq_count σ
        have h2 : (N : ℝ) / 2 - (downCount σ : ℝ) = ((n : ℝ) + 2) / 2 - (M : ℝ) := h1.symm.trans hw
        rw [hcastN] at h2
        have h3 : (downCount σ : ℝ) = (M : ℝ) := by linarith
        exact_mod_cast h3
      have hanti : blockAntisym σ (f σ) := by
        intro i j hij hσ x
        let τ : Equiv.Perm (Fin N) := Equiv.swap i j
        have hfix : σ ∘ τ.symm = σ := by
          funext a
          rw [Function.comp_apply, Equiv.symm_swap]
          by_cases ha : a = i
          · subst ha; simp [τ, hσ]
          · by_cases hb : a = j
            · subst hb; simp [τ, hσ]
            · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
        have hsgn : exchangeSign τ = -1 := by
          unfold exchangeSign τ
          rw [Equiv.Perm.sign_swap hij]; norm_num
        have h := hpoint τ σ x
        rw [hfix, hsgn, neg_one_smul] at h
        exact h
      have hims := ims_localization_lower (t := t) hdown hε hε4 hη hη1 hδ (hd σ) (hc σ) hanti
      -- Match integrals in hims with stateLinear norm sq and form c
      have hstate_eq : ‖stateLinear N (seq k σ)‖ ^ 2 = ∫ x : Cartesian N, ‖f σ x‖ ^ 2 := by
        rw [hseq_eq, norm_sq_integral]
        exact integral_congr_ae ((fromSmooth_state_ae (hd σ) (hc σ)).mono
          fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
      have hform_eq : form c (seq k σ).val.1 (fun i => ⇑((seq k σ).val.2.1 i)) =
          (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt (f σ) i x‖ ^ 2) +
          (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖f σ x‖ ^ 2) +
          c * (∑ p ∈ PairAccounting.pairIndices (Fin N),
            ∫ w : Cartesian n × ℝ, ‖f σ (wallPoint p w)‖ ^ 2) := by
        unfold form contacts
        rw [CartesianFormComplete.kinetic_graph (seq k σ).val,
          CartesianFormComplete.trap_graph (seq k σ).property]
        simp_rw [← traceLinear_norm_sq, hseq_eq]
        congr 1
        · congr 1
          · congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_sq_integral]
            exact integral_congr_ae ((fromSmooth_derivative_ae (hd σ) (hc σ) i).mono
              fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
          · congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_sq_integral]
            have hmul := (fromSmooth (hd σ) (hc σ)).property.2 i
            have hst := fromSmooth_state_ae (hd σ) (hc σ)
            refine integral_congr_ae ?_
            filter_upwards [hmul, hst] with x hmx hsx
            rw [hmx]
            change ‖x i • ((stateLinear (n + 2)) (fromSmooth (hd σ) (hc σ))) x‖ ^ 2 = _
            rw [hsx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        · congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [lp_norm_sq_integral]
          exact integral_congr_ae ((fromSmooth_trace_eval_ae (hd σ) (hc σ) p hp).mono
            fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
      change (E0 * (N : ℝ) ^ 2) * ‖stateLinear N (seq k σ)‖ ^ 2 ≤ _
      rw [hstate_eq, hform_eq]
      have hc_eq : c = t * Real.sqrt N := by dsimp [c]; rw [hcastN]
      rw [hc_eq, mul_comm E0 ((N : ℝ) ^ 2)]
      exact hims
    · have h0 : seq k σ = 0 := by
        rw [hseq_eq]
        exact zero_fromSmooth (hd σ) (hc σ) (hzero σ hw)
      rw [h0]
      change (E0 * (N : ℝ) ^ 2) * ‖stateLinear N (0 : trappedSubmodule N)‖ ^ 2 ≤
        form c (0 : trappedSubmodule N).val.1 (fun i => ⇑((0 : trappedSubmodule N).val.2.1 i))
      rw [map_zero, norm_zero, zero_pow (by norm_num), mul_zero]
      unfold form contacts
      rw [CartesianFormComplete.kinetic_graph (0 : trappedSubmodule N).val,
        CartesianFormComplete.trap_graph (0 : trappedSubmodule N).property]
      have hz1 : ∀ i : Fin N, ‖((0 : trappedSubmodule N).val.2.1 i)‖ ^ 2 = 0 := fun i => by
        change ‖(0 : Ltwo N)‖ ^ 2 = 0; simp
      have hz2 : ∀ i : Fin N, ‖((0 : trappedSubmodule N).val.2.2 i)‖ ^ 2 = 0 := fun i => by
        change ‖(0 : Ltwo N)‖ ^ 2 = 0; simp
      have hz3 : ∀ p : Pair n, pairContact (0 : trappedSubmodule N).val.1
          (fun i => ⇑((0 : trappedSubmodule N).val.2.1 i)) p = 0 := fun p => by
        rw [← traceLinear_norm_sq p (0 : trappedSubmodule N), map_zero, norm_zero, zero_pow (by norm_num)]
      rw [Finset.sum_eq_zero (fun p _ => hz3 p)]
      simp [hz1, hz2]
  exact hsum_ineq

/-! ### Part 5: Main General Trapped Scaling Lower Bound -/

/-- **Main General Trapped Scaling Lower Bound**:
For every coupling `t ∈ ℝ`, polarization `b ∈ [0, 1/2]`, and admissible sequence `(n k, M k)`
with `n k + 2 → ∞` and `spinFraction (n k) (M k) → b`, for every `γ > 0`, eventually
`trappedFunctional t (1/2 - b) (1/2 + b) - γ < originalEnergy (n k) (M k) (t * √(n k + 2)) / (n k + 2)^2`. -/
theorem eventually_originalEnergy_scaled_gt
    (t b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (n M : ℕ → ℕ) (hA : ∀ k, 2 * M k ≤ n k + 2)
    (hN : Tendsto (fun k => ((n k + 2 : ℕ) : ℝ)) atTop atTop)
    (hb : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 b))
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ k in atTop,
      trappedFunctional t (1 / 2 - b) (1 / 2 + b) - γ <
        originalEnergy (n k) (M k) (t * Real.sqrt (n k + 2 : ℝ)) / ((n k + 2 : ℕ) : ℝ) ^ 2 := by
  let pD : ℝ := 1 / 2 - b
  let pU : ℝ := 1 / 2 + b
  have hpD : 0 ≤ pD := by dsimp [pD]; linarith
  have hpU : 0 ≤ pU := by dsimp [pU]; linarith
  let N : ℕ → ℕ := fun k => n k + 2
  have hMN : Tendsto (fun k => (M k : ℝ) / (N k : ℝ)) atTop (𝓝 pD) := by
    have heq : ∀ k, (M k : ℝ) / (N k : ℝ) = 1 / 2 - spinFraction (n k) (M k) := by
      intro k
      unfold spinFraction
      have hNp : (0 : ℝ) < (N k : ℝ) := by dsimp [N]; positivity
      have hcast : ((n k : ℝ) + 2) = (N k : ℝ) := by dsimp [N]; push_cast; ring
      rw [hcast]; field_simp [hNp.ne']; ring
    simp_rw [heq]
    exact tendsto_const_nhds.sub hb
  have hUN : Tendsto (fun k => ((N k - M k : ℕ) : ℝ) / (N k : ℝ)) atTop (𝓝 pU) := by
    have heq : ∀ k, ((N k - M k : ℕ) : ℝ) / (N k : ℝ) = 1 - (M k : ℝ) / (N k : ℝ) := by
      intro k
      have hle : M k ≤ N k := by have := hA k; dsimp [N]; omega
      have hNp : (0 : ℝ) < (N k : ℝ) := by dsimp [N]; positivity
      rw [Nat.cast_sub hle, sub_div, div_self hNp.ne']
    simp_rw [heq]
    have : (1 : ℝ) - pD = pU := by dsimp [pD, pU]; ring
    rw [← this]
    exact tendsto_const_nhds.sub hMN
  -- Choose ε ∈ (0, 1/4) and η ∈ (0, 1) using joint continuity of trappedFunctional
  let F0 : ℝ := trappedFunctional t pD pU
  -- First get radius r0 > 0 around (t, pD, pU) where |F(u, x, y) - F0| < γ / 6
  have hcont := (trappedFunctional_continuousOn (t, pD, pU) ⟨mem_univ _, hpD, hpU⟩)
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨r0, hr0, hF_close⟩ := hcont (γ / 6) (by linarith)
  -- Choose a small common parameter s0 ∈ (0, 1/8) for ε = s0, η = s0 so that:
  -- (a) √(1 - s0) / (1 + 2*s0) is close to 1 (error on |F0| + γ/6 is < γ/6)
  -- (b) |√(1 + 2*s0) * (√√(1 - s0))⁻¹ * (t / quarticFactor s0) - t| < r0
  have hlim_pref : Tendsto (fun s : ℝ => Real.sqrt (1 - s) / (1 + 2 * s)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun s : ℝ => Real.sqrt (1 - s) / (1 + 2 * s)) 0 := by
      refine ContinuousAt.div ?_ ?_ (by norm_num)
      · exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt
      · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
    simpa using hc.continuousWithinAt.tendsto
  have hlim_q : Tendsto quarticFactor (𝓝[>] 0) (𝓝 1) := by
    have h1sub : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun s : ℝ => (1 : ℝ) - s) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using hc.continuousWithinAt.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1sub tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      exact (quarticFactor_bounds hs.1 hs.2).1
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      exact (quarticFactor_bounds hs.1 hs.2).2
  have hlim_u : Tendsto (fun s : ℝ => Real.sqrt (1 + 2 * s) * (Real.sqrt (Real.sqrt (1 - s)))⁻¹ *
      (t / quarticFactor s)) (𝓝[>] 0) (𝓝 t) := by
    have h1 : Tendsto (fun s : ℝ => Real.sqrt (1 + 2 * s)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun s : ℝ => Real.sqrt (1 + 2 * s)) 0 :=
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
      simpa using hc.continuousWithinAt.tendsto
    have h2 : Tendsto (fun s : ℝ => (Real.sqrt (Real.sqrt (1 - s)))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun s : ℝ => (Real.sqrt (Real.sqrt (1 - s)))⁻¹) 0 := by
        refine ((Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
          (continuous_const.sub continuous_id))).continuousAt).inv₀ (by norm_num)
      simpa using hc.continuousWithinAt.tendsto
    have h3 : Tendsto (fun s : ℝ => t / quarticFactor s) (𝓝[>] 0) (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).div hlim_q one_ne_zero
    simpa using (h1.mul h2).mul h3
  have hev_s : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s ∈ Ioo (0 : ℝ) (1 / 4) ∧
      |Real.sqrt (1 - s) / (1 + 2 * s) - 1| * (|F0| + γ / 6) < γ / 6 ∧
      |Real.sqrt (1 + 2 * s) * (Real.sqrt (Real.sqrt (1 - s)))⁻¹ * (t / quarticFactor s) - t| < r0 := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |Real.sqrt (1 - s) / (1 + 2 * s) - 1| * (|F0| + γ / 6) < γ / 6 := by
      have hpos : 0 < |F0| + γ / 6 := by positivity
      have hlt := hlim_pref.eventually (Metric.ball_mem_nhds (1 : ℝ) (div_pos (by linarith : 0 < γ / 6) hpos))
      filter_upwards [hlt] with s hs
      rw [Real.dist_eq] at hs
      exact (lt_div_iff₀ hpos).1 hs
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        |Real.sqrt (1 + 2 * s) * (Real.sqrt (Real.sqrt (1 - s)))⁻¹ * (t / quarticFactor s) - t| < r0 := by
      filter_upwards [hlim_u.eventually (Metric.ball_mem_nhds t hr0)] with s hs
      simpa [Metric.mem_ball, Real.dist_eq] using hs
    exact h1.and (h2.and h3)
  obtain ⟨s0, hs0_mem, hs0_pref, hs0_u⟩ := hev_s.exists
  have hε : 0 < s0 := hs0_mem.1
  have hε4 : s0 < 1 / 4 := hs0_mem.2
  have hη : 0 < s0 := hε
  have hη1 : s0 < 1 := by linarith
  -- Choose δ > 0 so (1 + s0)^2 * δ^2 / (2 * s0) < γ / 3
  let δ : ℝ := Real.sqrt (s0 * γ / (3 * (1 + s0) ^ 2))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ_err : (1 + s0) ^ 2 * δ ^ 2 / (2 * s0) < γ / 3 := by
    have hsq : δ ^ 2 = s0 * γ / (3 * (1 + s0) ^ 2) := Real.sq_sqrt (by positivity)
    rw [hsq]
    have halg : (1 + s0) ^ 2 * (s0 * γ / (3 * (1 + s0) ^ 2)) / (2 * s0) = γ / 6 := by
      have h1 : (1 + s0) ^ 2 ≠ 0 := by positivity
      field_simp [h1, hε.ne']; ring
    linarith
  -- Eventually: |M k / N k - pD| < r0, |(N k - M k)/N k - pU| < r0, and kinetic error < γ / 3
  have hev_M : ∀ᶠ k in atTop, |(M k : ℝ) / (N k : ℝ) - pD| < r0 := by
    filter_upwards [hMN.eventually (Metric.ball_mem_nhds pD hr0)] with k hk
    simpa [Metric.mem_ball, Real.dist_eq] using hk
  have hev_U : ∀ᶠ k in atTop, |((N k - M k : ℕ) : ℝ) / (N k : ℝ) - pU| < r0 := by
    filter_upwards [hUN.eventually (Metric.ball_mem_nhds pU hr0)] with k hk
    simpa [Metric.mem_ball, Real.dist_eq] using hk
  have hev_kin : ∀ᶠ k in atTop, Real.pi ^ 4 / (4 * s0 ^ 2 * δ ^ 2 * ((N k : ℕ) : ℝ) ^ 2) < γ / 3 := by
    have hlim_kin : Tendsto (fun k => Real.pi ^ 4 / (4 * s0 ^ 2 * δ ^ 2 * ((N k : ℕ) : ℝ) ^ 2))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun k => 4 * s0 ^ 2 * δ ^ 2 * ((N k : ℕ) : ℝ) ^ 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hN).const_mul_atTop (by positivity)
      exact tendsto_const_nhds.div_atTop hpow
    exact hlim_kin.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev_M, hev_U, hev_kin] with k hkM hkU hkKin
  have hge := originalEnergy_scaled_ge (n k) (M k) (hA k) t hε hε4 hη hη1 hδ
  have hsc := scaledTrappedFunctional_eq (u := t / quarticFactor s0)
    (a := 1 + 2 * s0) (c := 1 - s0) (by linarith) (by linarith)
    (pD := (M k : ℝ) / (N k : ℝ)) (pU := ((N k - M k : ℕ) : ℝ) / (N k : ℝ))
    (by positivity) (by positivity)
  let u0 : ℝ := Real.sqrt (1 + 2 * s0) * (Real.sqrt (Real.sqrt (1 - s0)))⁻¹ * (t / quarticFactor s0)
  have hdist : dist (u0, (M k : ℝ) / (N k : ℝ), ((N k - M k : ℕ) : ℝ) / (N k : ℝ)) (t, pD, pU) < r0 := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [Real.dist_eq] using hs0_u, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hkM, by simpa [Real.dist_eq] using hkU⟩
  have hF_diff : |trappedFunctional u0 ((M k : ℝ) / (N k : ℝ)) (((N k - M k : ℕ) : ℝ) / (N k : ℝ)) - F0| < γ / 6 := by
    have h := hF_close ⟨mem_univ _, by positivity, by positivity⟩ hdist
    simpa [Real.dist_eq, F0] using h
  have hF_abs : |trappedFunctional u0 ((M k : ℝ) / (N k : ℝ)) (((N k - M k : ℕ) : ℝ) / (N k : ℝ))| ≤ |F0| + γ / 6 := by
    have h1 := abs_sub_abs_le_abs_sub
      (trappedFunctional u0 ((M k : ℝ) / (N k : ℝ)) (((N k - M k : ℕ) : ℝ) / (N k : ℝ))) F0
    linarith
  have hpref_diff :
      |(Real.sqrt (1 - s0) / (1 + 2 * s0)) *
          trappedFunctional u0 ((M k : ℝ) / (N k : ℝ)) (((N k - M k : ℕ) : ℝ) / (N k : ℝ)) - F0| < γ / 3 := by
    let Fk := trappedFunctional u0 ((M k : ℝ) / (N k : ℝ)) (((N k - M k : ℕ) : ℝ) / (N k : ℝ))
    let P := Real.sqrt (1 - s0) / (1 + 2 * s0)
    have hsplit : P * Fk - F0 = (P - 1) * Fk + (Fk - F0) := by ring
    rw [hsplit]
    calc
      |(P - 1) * Fk + (Fk - F0)| ≤ |(P - 1) * Fk| + |Fk - F0| := abs_add_le _ _
      _ = |P - 1| * |Fk| + |Fk - F0| := by rw [abs_mul]
      _ ≤ |P - 1| * (|F0| + γ / 6) + |Fk - F0| :=
        add_le_add (mul_le_mul_of_nonneg_left hF_abs (abs_nonneg _)) le_rfl
      _ < γ / 6 + γ / 6 := add_lt_add hs0_pref hF_diff
      _ = γ / 3 := by ring
  have hsc_gt : F0 - γ / 3 <
      scaledTrappedFunctional (t / quarticFactor s0) (1 + 2 * s0) (1 - s0)
        ((M k : ℝ) / (N k : ℝ)) (((N k - M k : ℕ) : ℝ) / (N k : ℝ)) := by
    rw [hsc]
    have := (abs_lt.mp hpref_diff).1
    linarith
  dsimp only [F0, N] at hsc_gt hge hkKin ⊢
  linarith

end MaYang.TrappedLowerBound

