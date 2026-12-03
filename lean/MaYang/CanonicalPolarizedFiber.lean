import MaYang.CanonicalPolarizedBulk

/-! A free variational lower bound by retaining the majority-spin
Dirichlet problem in each fixed spectator slice. -/
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators
namespace MaYang.CanonicalPolarizedFiber
open ManyBodyCoordinates PhysicalSpin SpinWeights FermionicSector CartesianWeakGraph TrappedGraphLinear SmoothTrappedTrial
  CanonicalBoxLowerLift CanonicalTensorSpin CanonicalIntervalMeasures CanonicalCellPartition
  CanonicalWallSlices CanonicalHomogeneousGraph CanonicalHomogeneousDirichlet MinoritySlices
  CanonicalFreeBulkLower CanonicalPolarizedBulk AttractiveStability CanonicalBulkInterior
  CanonicalBulkMinority CanonicalBulkRationalRay
variable {d m k n : ℕ}

private theorem bulkSquare_unit (label : ℝ → Unit) (a : Fin d → Unit) (v : Ltwo d) :
    bulkSquare label a v = ‖v‖^2 := by
  classical
  have hl : label = fun _ => () := funext fun _ => Subsingleton.elim _ _
  rw [bulkSquare_sum (label := label) (hl ▸ measurable_const) v]
  exact (Finset.sum_eq_single (s := Finset.univ) (f := fun b => bulkSquare label b v)
    a (fun b _ h => (h (Subsingleton.elim b a)).elim)
    (fun ha => (ha (Finset.mem_univ _)).elim)).symm

theorem slice_interior (e : Fin m ⊕ Fin k ≃ Fin d)
    {u : Cartesian d → ℂ} {x L : ℝ}
    (hi : tsupport u ⊆ intervalBox (fun _ => Ioo x (x+L))) (y : Cartesian k) :
    tsupport (slice e u y) ⊆ intervalBox (fun _ => Ioo x (x+L)) := by
  have hc : Continuous (fun z : Cartesian m => join e (z,y)) :=
    (join e).continuous.comp (continuous_id.prodMk continuous_const)
  have hsub : tsupport (slice e u y) ⊆ (fun z : Cartesian m => join e (z,y)) ⁻¹' tsupport u :=
    closure_minimal (fun _ hz => subset_closure hz) (isClosed_closure.preimage hc)
  intro z hz i hi'
  simpa only [join_left] using hi (hsub hz) (e (.inl i)) (Set.mem_univ _)

theorem slice_pol_antisym (e : Fin m ⊕ Fin k ≃ Fin d) (σ : Configuration d)
    {u : Cartesian d → ℂ} (hu : blockAntisym σ u)
    (hl : ∀ i, σ (e (.inl i)) = true) (y : Cartesian k) : blockAntisym (pol m) (slice e u y) := by
  intro i j hij _ z
  unfold MinoritySlices.slice
  rw [← join_swap_left]
  exact hu _ _ (fun h => hij (Sum.inl.inj (e.injective h))) ((hl i).trans (hl j).symm) _

theorem energy_mul_mass_le_kinetic {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (σ : Configuration d) (x L : ℝ) (hL : 0 < L)
    (hi : tsupport u ⊆ intervalBox (fun _ => Ioo x (x+L))) (hs : blockAntisym σ u) :
    energy x L 0 σ * ‖stateLinear d (fromSmooth hd hc)‖^2 ≤ kinetic (fromSmooth hd hc) := by
  by_cases hm : 0 < ‖stateLinear d (fromSmooth hd hc)‖^2
  · have hE := csInf_le (values_bddBelow x L 0 hL σ)
      (show _ / ‖stateLinear d (fromSmooth hd hc)‖^2 ∈ values x L 0 σ from
        ⟨u,hd,hc,hi,hs,hm,rfl⟩)
    rw [homogeneous_zero_eq_kinetic] at hE
    exact (le_div_iff₀ hm).mp hE
  · rw [le_antisymm (le_of_not_gt hm) (sq_nonneg _),mul_zero]
    unfold kinetic
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (Finset.sum_nonneg fun i _ => sq_nonneg _)

set_option maxHeartbeats 1300000 in
theorem kinetic_fiber_lower {u : Cartesian (n+2) → ℂ}
    (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2))
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (σ : Configuration (n+2))
    (hs : blockAntisym σ u) (hl : ∀ i, σ (e (.inl i)) = true)
    (x L : ℝ) (hL : 0 < L)
    (hi : tsupport u ⊆ intervalBox (fun _ => Ioo x (x+L))) :
    energy x L 0 (pol (m+2)) * ‖stateLinear (n+2) (fromSmooth hd hc)‖^2 ≤
      kinetic (fromSmooth hd hc) := by
  let label : ℝ → Unit := fun _ => ()
  let a : Fin (n+2) → Unit := fun _ => ()
  let E := energy x L 0 (pol (m+2))
  have hM := sliced_state_integrable e label a hd hc
  have hK := sliced_derivative_integrable e label a hd hc
  have h := integral_mono_ae (hM.const_mul E)
    ((integrable_finset_sum Finset.univ (fun i _ => hK i)).const_mul (1/2:ℝ))
    (Eventually.of_forall fun y => by
      simp only [bulkSquare_unit]
      exact energy_mul_mass_le_kinetic (slice_smooth e hd y) (slice_compact e hc y)
        (pol (m+2)) x L hL (slice_interior e hi y) (slice_pol_antisym e σ hs hl y))
  rw [integral_const_mul,integral_const_mul,integral_finset_sum Finset.univ (fun i _ => hK i),
    ← bulkSquare_state_slice_fubini e label a hd hc] at h
  simp_rw [← bulkSquare_derivative_slice_fubini e label a hd hc, bulkSquare_unit] at h
  apply h.trans
  unfold kinetic
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem majority_free_lower (x L : ℝ) (hL : 0 < L) (σ : Configuration d)
    (hu : 2 ≤ upCount σ) : energy x L 0 (pol (upCount σ)) ≤ energy x L 0 σ := by
  rcases d with _ | _ | n
  · change 2 ≤ 0-downCount σ at hu; omega
  · change 2 ≤ 1-downCount σ at hu; omega
  let m := upCount σ - 2
  have hm : m+2 = upCount σ := by dsimp [m]; omega
  obtain ⟨e,hl,_⟩ := spin_partition σ rfl (show n+2-downCount σ=m+2 from hm.symm)
  apply le_csInf (values_nonempty x L 0 hL σ)
  rintro E ⟨u,hd,hc,hi,hs,hM,rfl⟩
  apply (le_div_iff₀ hM).2
  rw [homogeneous_zero_eq_kinetic,← hm]
  exact kinetic_fiber_lower e hd hc σ hs hl x L hL hi

theorem tendsto_dilute_free {U : ℝ} (P : DensityPath 0 U) (hU : 0 < U) :
    Tendsto (P.normalized 0) atTop (𝓝 (U^3*polarizedConstant)) := by
  have hcnt := index_atTop_of_ratio P.volume_atTop P.up_limit hU
  have hpol := polarized_arbitrary_tendsto 0 (fun _ => 0) P.V
    (fun j => upCount (P.spin j)) P.volume_pos hcnt P.up_limit
  apply tendsto_order.2
  refine ⟨?_,fun z hz => dilute_eventual_upper P hU 0 hz⟩
  intro z hz
  filter_upwards [hpol.eventually (lt_mem_nhds hz),
    hcnt.eventually (eventually_ge_atTop (2:ℕ))] with j hj hN
  exact hj.trans_le (div_le_div_of_nonneg_right
    (majority_free_lower 0 (P.V j) (P.volume_pos j) (P.spin j) hN) (P.volume_pos j).le)

theorem tendsto_dilute {U : ℝ} (P : DensityPath 0 U) (hU : 0 < U) (c : ℝ) :
    Tendsto (P.normalized c) atTop (𝓝 (U^3*polarizedConstant)) := by
  have hfree := tendsto_dilute_free P hU
  by_cases hc : 0 ≤ c
  · apply tendsto_order.2
    refine ⟨?_,fun z hz => dilute_eventual_upper P hU c hz⟩
    intro z hz
    exact (hfree.eventually (lt_mem_nhds hz)).mono fun j hj => hj.trans_le
      (div_le_div_of_nonneg_right
        (energy_mono_coupling 0 (P.V j) (P.volume_pos j) (P.spin j) hc) (P.volume_pos j).le)
  · have hcnt := index_atTop_of_ratio P.volume_atTop P.up_limit hU
    have hN : ∀ᶠ j in atTop, 2 ≤ P.N j := by
      filter_upwards [hcnt.eventually (eventually_ge_atTop (2:ℕ))] with j hj
      exact hj.trans (Nat.sub_le _ _)
    have h := tendsto_attractive_of_free_dilute P hN (min_eq_left hU.le)
      (neg_pos.mpr (lt_of_not_ge hc)) hfree
    simpa only [neg_neg] using h

end MaYang.CanonicalPolarizedFiber
