import MaYang.CanonicalDirichletPush

/-! Whole-space identities for an interior cell trial; no boundary extension
terms and no false (pointwise) evaluation of a generic L² representative. -/
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalDirichletWhole
open ManyBodyCoordinates CanonicalIntervalMeasures CanonicalBoxScaling
  CanonicalBoxLowerLift CartesianContactSum WallPermutation SmoothTrappedTrial
  CartesianTraceLinear TrappedGraphLinear PairAccounting RankShiftSmoothIntegrable

variable {d n : ℕ}

private theorem lp_norm_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : Lp ℂ 2 μ) {f : X → ℂ} (hf : (⇑v : X → ℂ) =ᵐ[μ] f) :
    ‖v‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ v,L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp [hx,inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]

theorem zero_outside_box {I : Fin d → Set ℝ} {u : Cartesian d → ℂ}
    (hi : tsupport u ⊆ intervalBox I) (x : Cartesian d) (hx : x ∉ intervalBox I) :
    u x = 0 := by
  by_contra h
  exact hx (hi (subset_closure h))

theorem boxMass_eq_graph {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (a L : ℝ)
    (hi : tsupport u ⊆ intervalBox (fun _ : Fin d => Icc a (a+L))) :
    boxMass a L u = ‖stateLinear d (fromSmooth hd hc)‖^2 := by
  unfold boxMass boxIntegral
  rw [lp_norm_ae _ (fromSmooth_state_ae hd hc)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [zero_outside_box hi x hx]

theorem boxKinetic_eq_graph {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (a L : ℝ)
    (hi : tsupport u ⊆ intervalBox (fun _ : Fin d => Icc a (a+L))) :
    boxKinetic a L u = (1/2 : ℝ) * ∑ i : Fin d, ‖derivativeLinear i (fromSmooth hd hc)‖^2 := by
  unfold boxKinetic boxIntegral
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [lp_norm_ae _ (fromSmooth_derivative_ae hd hc i)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [partialAt,fderiv_of_not_mem_tsupport ℝ (fun hh => hx (hi hh))]

theorem boxContact_eq_graph {u : Cartesian (n+2) → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (a L : ℝ)
    (hi : tsupport u ⊆ intervalBox (fun _ : Fin (n+2) => Icc a (a+L))) :
    boxContact a L u = ∑ p ∈ pairIndices (Fin (n+2)), ‖traceLinear p (fromSmooth hd hc)‖^2 := by
  unfold boxContact wallIntegral
  apply Finset.sum_congr rfl
  intro p hp
  have he : (⇑(traceLinear p (fromSmooth hd hc)) : Cartesian n × ℝ → ℂ) =ᵐ[volume]
      fun w => u (wallPoint p w) := fromSmooth_trace_eval_ae hd hc p hp
  rw [lp_norm_ae _ he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  simp [zero_outside_box hi _ hw]

theorem cross_wall_zero {I : Fin (n+2) → Set ℝ} {u : Cartesian (n+2) → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hi : tsupport u ⊆ intervalBox I) {p : Pair n}
    (hp : p ∈ pairIndices (Fin (n+2))) (hne : Disjoint (I p.1) (I p.2)) :
    traceLinear p (fromSmooth hd hc) = 0 := by
  apply Lp.ext
  have he : (⇑(traceLinear p (fromSmooth hd hc)) : Cartesian n × ℝ → ℂ) =ᵐ[volume]
      fun w => u (wallPoint p w) := fromSmooth_trace_eval_ae hd hc p hp
  have hn : p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2.ne'
  filter_upwards [he,Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian n × ℝ))] with w h h₀
  rw [h,h₀]
  apply zero_outside_box hi
  intro hbox
  have h₁ := hbox p.1 (mem_univ _)
  have h₂ := hbox p.2 (mem_univ _)
  rw [wallPoint_first] at h₁
  rw [wallPoint_second p hn] at h₂
  exact (Set.disjoint_left.mp hne) h₁ h₂

theorem multiplier_graph_bound {I : Fin d → Set ℝ} {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hi : tsupport u ⊆ intervalBox I) (i : Fin d)
    (B : ℝ) (hB : ∀ y ∈ I i, y^2 ≤ B) :
    ‖multiplierLinear i (fromSmooth hd hc)‖^2 ≤
      B * ‖stateLinear d (fromSmooth hd hc)‖^2 := by
  let v := fromSmooth hd hc
  have hmul : (⇑(multiplierLinear i v) : Cartesian d → ℂ) =ᵐ[volume]
      fun x => x i • u x := by
    filter_upwards [v.property.2 i,fromSmooth_state_ae hd hc] with x h₁ h₂
    change multiplierLinear i v x = x i • stateLinear d v x at h₁
    exact h₁.trans (congrArg (x i • ·) h₂)
  rw [lp_norm_ae _ hmul, lp_norm_ae _ (fromSmooth_state_ae hd hc), ← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  · have h := (memLp_two_iff_integrable_sq_norm (Lp.memLp (stateLinear d v)).aestronglyMeasurable).1
       (Lp.memLp (stateLinear d v))
    refine (h.congr ?_).const_mul B
    exact (fromSmooth_state_ae hd hc).mono fun x hx => by dsimp only [v]; rw [hx]
  · apply Filter.Eventually.of_forall
    intro x
    by_cases h : x ∈ intervalBox I
    · change ‖x i • u x‖^2 ≤ B * ‖u x‖^2
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      exact mul_le_mul_of_nonneg_right (hB _ (h i (mem_univ _))) (sq_nonneg _)
    · simp [zero_outside_box hi x h]

open PhysicalLadderEnergy CartesianFormComplete

set_option maxHeartbeats 1500000 in
theorem trapped_box_bound {u : Cartesian (n+2) → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (a L c B : ℝ)
    (hi : tsupport u ⊆ intervalBox (fun _ : Fin (n+2) => Icc a (a+L)))
    (hB : ∀ y ∈ Icc a (a+L), y^2 ≤ B) :
    let v := fromSmooth hd hc
    shifted c v.val - (shift n c + 1) * ‖stateLinear (n+2) v‖^2 ≤
      boxEnergy a L c u + ((1/2 : ℝ) * (n+2) * B) * boxMass a L u := by
  dsimp only
  rw [shifted_components,add_sub_cancel_right,boxEnergy,
    boxKinetic_eq_graph hd hc a L hi,boxContact_eq_graph hd hc a L hi,
    boxMass_eq_graph hd hc a L hi]
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    multiplier_graph_bound hd hc hi i B hB
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  have hh : (1/2 : ℝ) * (∑ k : Fin (n+2), ‖multiplierLinear k (fromSmooth hd hc)‖^2) ≤
      1/2 * ((n+2 : ℕ) * (B * ‖stateLinear (n+2) (fromSmooth hd hc)‖^2)) :=
    mul_le_mul_of_nonneg_left hm (by norm_num)
  calc
    _ ≤ (1/2 : ℝ) * (∑ k : Fin (n+2), ‖derivativeLinear k (fromSmooth hd hc)‖^2) +
      1/2 * ((n+2 : ℕ) * (B * ‖stateLinear (n+2) (fromSmooth hd hc)‖^2)) +
      c * ∑ p ∈ pairIndices (Fin (n+2)), ‖traceLinear p (fromSmooth hd hc)‖^2 :=
      add_le_add_right (add_le_add_left hh _) _
    _ = _ := by push_cast; ring

end MaYang.CanonicalDirichletWhole
