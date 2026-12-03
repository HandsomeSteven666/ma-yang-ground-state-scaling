import MaYang.CanonicalDirichletWhole
import MaYang.CanonicalIntervalMeasures
import MaYang.CanonicalCellProduct

/-! Smooth products of two physical coordinate blocks without a Jacobian. -/
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalTensorTrial
open ManyBodyCoordinates MinoritySlices FermionicSector SmoothTrappedTrial
  TrappedGraphLinear CanonicalIntervalMeasures RankShiftSmoothIntegrable
variable {m k N : ℕ}

noncomputable def tensor (e : Fin m ⊕ Fin k ≃ Fin N)
    (u : Cartesian m → ℂ) (v : Cartesian k → ℂ) : Cartesian N → ℂ :=
  fun z => u ((join e).symm z).1 * v ((join e).symm z).2

@[simp] theorem tensor_join (e : Fin m ⊕ Fin k ≃ Fin N)
    (u : Cartesian m → ℂ) (v : Cartesian k → ℂ) (x : Cartesian m) (y : Cartesian k) :
    tensor e u v (join e (x,y)) = u x * v y := by
  simp [tensor]

theorem tensor_diff (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) : ContDiff ℝ 1 (tensor e u v) :=
  ((hu.comp contDiff_fst).mul (hv.comp contDiff_snd)).comp (join e).symm.contDiff

theorem tensor_support (e : Fin m ⊕ Fin k ≃ Fin N)
    (u : Cartesian m → ℂ) (v : Cartesian k → ℂ) :
    tsupport (tensor e u v) ⊆ (join e).symm ⁻¹' (tsupport u ×ˢ tsupport v) := by
  apply closure_minimal _ ((isClosed_closure.prod isClosed_closure).preimage (join e).symm.continuous)
  intro z hz
  change tensor e u v z ≠ 0 at hz
  exact ⟨subset_closure (fun h => hz (by simp [tensor,h])),
    subset_closure (fun h => hz (by simp [tensor,h]))⟩

theorem tensor_compact (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : HasCompactSupport u) (hv : HasCompactSupport v) :
    HasCompactSupport (tensor e u v) := by
  have hk : IsCompact ((join e) '' (tsupport u ×ˢ tsupport v)) :=
    (hu.prod hv).image (join e).continuous
  apply hk.of_isClosed_subset isClosed_closure
  intro z hz
  exact ⟨(join e).symm z,tensor_support e u v hz,(join e).apply_symm_apply z⟩

theorem tensor_support_box (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ} {I J : Set ℝ}
    (hu : tsupport u ⊆ intervalBox (fun _ => I))
    (hv : tsupport v ⊆ intervalBox (fun _ => J)) :
    tsupport (tensor e u v) ⊆ intervalBox (fun i => Sum.elim (fun _ : Fin m => I) (fun _ : Fin k => J) (e.symm i)) := by
  intro z hz i _
  have h := tensor_support e u v hz
  obtain ⟨a,rfl⟩ := e.surjective i
  have h₀ := join_apply e ((join e).symm z) a
  rw [(join e).apply_symm_apply] at h₀
  change z (e a) ∈ Sum.elim (fun _ : Fin m => I) (fun _ : Fin k => J) (e.symm (e a))
  rw [Equiv.symm_apply_apply,h₀]
  cases a with
  | inl j => exact hu h.1 j (mem_univ _)
  | inr j => exact hv h.2 j (mem_univ _)

theorem integral_split (e : Fin m ⊕ Fin k ≃ Fin N) (F : Cartesian N → ℝ) :
    (∫ z, F z) = ∫ p : Cartesian m × Cartesian k, F (join e p) := by
  simpa only [joinMeas_eq,Measure.volume_eq_prod] using
    ((join_volume e).integral_comp (joinMeas e).measurableEmbedding F).symm

theorem tensor_mass (e : Fin m ⊕ Fin k ≃ Fin N)
    (u : Cartesian m → ℂ) (v : Cartesian k → ℂ) :
    (∫ z, ‖tensor e u v z‖^2) = (∫ x, ‖u x‖^2) * ∫ y, ‖v y‖^2 := by
  rw [integral_split e]
  simp only [tensor,ContinuousLinearEquiv.symm_apply_apply,norm_mul,mul_pow]
  rw [Measure.volume_eq_prod]
  exact integral_prod_mul (fun x => ‖u x‖^2) (fun y => ‖v y‖^2)

theorem tensor_partial_left (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (i : Fin m) (x : Cartesian m) (y : Cartesian k) :
    partialAt (tensor e u v) (e (.inl i)) (join e (x,y)) = partialAt u i x * v y := by
  rw [← slice_partial e (tensor_diff e hu hv) y x i]
  have he : slice e (tensor e u v) y = fun z => u z * v y := by
    funext z; exact tensor_join e u v z y
  rw [he]
  unfold partialAt
  rw [((hu.differentiable le_rfl x).hasFDerivAt.mul_const (v y)).fderiv]
  simp [ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm]

theorem join_single_right (e : Fin m ⊕ Fin k ≃ Fin N) (i : Fin k) :
    join e (0,Pi.single i 1) = Pi.single (e (.inr i)) 1 := by
  classical
  funext r
  obtain ⟨r,rfl⟩ := e.surjective r
  cases r with
  | inl j =>
    have hh : e (.inl j) ≠ e (.inr i) := fun he => Sum.inl_ne_inr (e.injective he)
    simp [Pi.single_eq_of_ne hh]
  | inr j =>
    by_cases h : i=j
    · subst j; simp
    · have hh : e (.inr i) ≠ e (.inr j) := fun he => h (Sum.inr.inj (e.injective he))
      simp [Pi.single_eq_of_ne (Ne.symm h),Pi.single_eq_of_ne hh.symm]

theorem tensor_partial_right (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (i : Fin k) (x : Cartesian m) (y : Cartesian k) :
    partialAt (tensor e u v) (e (.inr i)) (join e (x,y)) = u x * partialAt v i y := by
  let L := (0 : Cartesian k →L[ℝ] Cartesian m).prod (ContinuousLinearMap.id ℝ (Cartesian k))
  have hd : HasFDerivAt (fun t : Cartesian k => (x,t)) L y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hj := (join e).toContinuousLinearMap.hasFDerivAt.comp y hd
  have hf := (((tensor_diff e hu hv).differentiable le_rfl
    (join e (x,y))).hasFDerivAt).comp y hj
  have he : (fun z => tensor e u v (join e (x,z))) = fun z => u x * v z := by
    funext z; exact tensor_join e u v x z
  have h := hf.fderiv
  change fderiv ℝ (fun z => tensor e u v (join e (x,z))) y = _ at h
  rw [he,((hv.differentiable le_rfl y).hasFDerivAt.const_mul (u x)).fderiv] at h
  have h' := congrArg (fun (D : Cartesian k →L[ℝ] ℂ) => D (Pi.single i 1)) h
  change (u x • fderiv ℝ v y) (Pi.single i 1) =
    fderiv ℝ (tensor e u v) (join e (x,y)) (join e (0,Pi.single i 1)) at h'
  rw [join_single_right] at h'
  simpa [partialAt,ContinuousLinearMap.smul_apply,smul_eq_mul] using h'.symm

private theorem lp_sq_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : Lp ℂ 2 μ) {f : X → ℂ} (hf : (⇑v : X → ℂ) =ᵐ[μ] f) :
    ‖v‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ v,L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp [hx,inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]

theorem tensor_graph_mass (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) :
    ‖stateLinear N (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 =
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * ‖stateLinear k (fromSmooth hv hcv)‖^2 := by
  rw [lp_sq_ae _ (fromSmooth_state_ae (tensor_diff e hu hv) (tensor_compact e hcu hcv)),
      lp_sq_ae _ (fromSmooth_state_ae hu hcu),lp_sq_ae _ (fromSmooth_state_ae hv hcv),
      tensor_mass]

theorem tensor_graph_derivative_left (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) (i : Fin m) :
    ‖derivativeLinear (e (.inl i))
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 =
      ‖derivativeLinear i (fromSmooth hu hcu)‖^2 * ‖stateLinear k (fromSmooth hv hcv)‖^2 := by
  rw [lp_sq_ae _ (fromSmooth_derivative_ae (tensor_diff e hu hv) (tensor_compact e hcu hcv) _),
      lp_sq_ae _ (fromSmooth_derivative_ae hu hcu _),lp_sq_ae _ (fromSmooth_state_ae hv hcv),
      integral_split e,Measure.volume_eq_prod]
  change (∫ p : Cartesian m × Cartesian k,
    ‖partialAt (tensor e u v) (e (.inl i)) (join e p)‖^2 ∂_) =
      (∫ x, ‖partialAt u i x‖^2) * ∫ y, ‖v y‖^2
  calc
    _ = ∫ p : Cartesian m × Cartesian k, ‖partialAt u i p.1‖^2 * ‖v p.2‖^2 ∂_ := by
      apply integral_congr_ae
      filter_upwards [] with p
      rcases p with ⟨x,y⟩
      rw [tensor_partial_left e hu hv, norm_mul, mul_pow]
    _ = _ := integral_prod_mul (fun x => ‖partialAt u i x‖^2) (fun y => ‖v y‖^2)

theorem tensor_graph_derivative_right (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) (i : Fin k) :
    ‖derivativeLinear (e (.inr i))
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 =
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * ‖derivativeLinear i (fromSmooth hv hcv)‖^2 := by
  rw [lp_sq_ae _ (fromSmooth_derivative_ae (tensor_diff e hu hv) (tensor_compact e hcu hcv) _),
      lp_sq_ae _ (fromSmooth_state_ae hu hcu),lp_sq_ae _ (fromSmooth_derivative_ae hv hcv _),
      integral_split e,Measure.volume_eq_prod]
  change (∫ p : Cartesian m × Cartesian k,
    ‖partialAt (tensor e u v) (e (.inr i)) (join e p)‖^2 ∂_) =
      (∫ x, ‖u x‖^2) * ∫ y, ‖partialAt v i y‖^2
  calc
    _ = ∫ p : Cartesian m × Cartesian k, ‖u p.1‖^2 * ‖partialAt v i p.2‖^2 ∂_ := by
      apply integral_congr_ae
      filter_upwards [] with p
      rcases p with ⟨x,y⟩
      rw [tensor_partial_right e hu hv, norm_mul, mul_pow]
    _ = _ := integral_prod_mul (fun x => ‖u x‖^2) (fun y => ‖partialAt v i y‖^2)


private theorem smooth_multiplier_ae {d : ℕ} {u : Cartesian d → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (i : Fin d) :
    (⇑(multiplierLinear i (fromSmooth hu hc)) : Cartesian d → ℂ)
      =ᵐ[volume] fun x => x i • u x := by
  let v := fromSmooth hu hc
  filter_upwards [v.property.2 i,fromSmooth_state_ae hu hc] with x h₁ h₂
  change multiplierLinear i v x = x i • stateLinear d v x at h₁
  exact h₁.trans (congrArg (x i • ·) h₂)

theorem tensor_graph_multiplier_left (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) (i : Fin m) :
    ‖multiplierLinear (e (.inl i))
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 =
      ‖multiplierLinear i (fromSmooth hu hcu)‖^2 * ‖stateLinear k (fromSmooth hv hcv)‖^2 := by
  rw [lp_sq_ae _ (smooth_multiplier_ae (tensor_diff e hu hv) (tensor_compact e hcu hcv) _),
    lp_sq_ae _ (smooth_multiplier_ae hu hcu _), lp_sq_ae _ (fromSmooth_state_ae hv hcv),
    integral_split e, Measure.volume_eq_prod]
  calc
    _ = ∫ p : Cartesian m × Cartesian k, ‖p.1 i • u p.1‖^2 * ‖v p.2‖^2 ∂_ := by
      apply integral_congr_ae
      filter_upwards [] with p
      rcases p with ⟨x,y⟩
      dsimp only
      rw [join_left, tensor_join, ← smul_mul_assoc, norm_mul, mul_pow]
    _ = _ := integral_prod_mul (fun x => ‖x i • u x‖^2) (fun y => ‖v y‖^2)

theorem tensor_graph_multiplier_right (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) (i : Fin k) :
    ‖multiplierLinear (e (.inr i))
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 =
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * ‖multiplierLinear i (fromSmooth hv hcv)‖^2 := by
  rw [lp_sq_ae _ (smooth_multiplier_ae (tensor_diff e hu hv) (tensor_compact e hcu hcv) _),
    lp_sq_ae _ (fromSmooth_state_ae hu hcu), lp_sq_ae _ (smooth_multiplier_ae hv hcv _),
    integral_split e, Measure.volume_eq_prod]
  calc
    _ = ∫ p : Cartesian m × Cartesian k, ‖u p.1‖^2 * ‖p.2 i • v p.2‖^2 ∂_ := by
      apply integral_congr_ae
      filter_upwards [] with p
      rcases p with ⟨x,y⟩
      dsimp only
      rw [join_right, tensor_join, ← mul_smul_comm, norm_mul, mul_pow]
    _ = _ := integral_prod_mul (fun x => ‖u x‖^2) (fun y => ‖y i • v y‖^2)

open CanonicalWallSlices WallPermutation CartesianContactSum CartesianTraceLinear PairAccounting

theorem tensor_graph_trace_left {n : ℕ} (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2))
    {u : Cartesian (m+2) → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) (p : Pair m)
    (hp : p ∈ pairIndices (Fin (m+2))) (hq : liftedPair e p ∈ pairIndices (Fin (n+2))) :
    ‖traceLinear (liftedPair e p)
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 =
      ‖traceLinear p (fromSmooth hu hcu)‖^2 * ‖stateLinear k (fromSmooth hv hcv)‖^2 := by
  rw [lp_sq_ae _ (fromSmooth_trace_eval_ae (tensor_diff e hu hv) (tensor_compact e hcu hcv) _ hq),
    lp_sq_ae _ (fromSmooth_trace_eval_ae hu hcu _ hp), lp_sq_ae _ (fromSmooth_state_ae hv hcv)]
  change (∫ x, ‖tensor e u v (wallPoint (liftedPair e p) x)‖^2) =
    (∫ x, ‖u (wallPoint p x)‖^2) * ∫ x, ‖v x‖^2
  let hne : p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2.ne'
  rw [← (wallJoin_volume e p hne).integral_comp (wallJoin e p hne).measurableEmbedding
    (fun p₀ => ‖tensor e u v (wallPoint (liftedPair e p) p₀)‖^2)]
  calc
    _ = ∫ z : (Cartesian m × ℝ) × Cartesian k,
        ‖u (wallPoint p z.1)‖^2 * ‖v z.2‖^2
        ∂((volume : Measure (Cartesian m × ℝ)).prod volume) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rcases x with ⟨z,y⟩
      dsimp only [Function.comp_apply]
      rw [wallPoint_wallJoin, tensor_join, norm_mul, mul_pow]
    _ = _ := integral_prod_mul (fun z => ‖u (wallPoint p z)‖^2) (fun y => ‖v y‖^2)

theorem tensor_graph_trace_cross {n : ℕ} (e : Fin m ⊕ Fin k ≃ Fin (n+2))
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J)
    (i : Fin m) (j : Fin k) (hp : (e (.inl i),e (.inr j)) ∈ pairIndices (Fin (n+2))) :
    traceLinear (e (.inl i),e (.inr j))
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) = 0 := by
  apply CanonicalDirichletWhole.cross_wall_zero (tensor_diff e hu hv) (tensor_compact e hcu hcv)
    (tensor_support_box e hI hJ) hp
  simpa using hIJ


private theorem fromSmooth_eq_of_function {d : ℕ} {u v : Cartesian d → ℂ}
    (h : u = v) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) :
    fromSmooth hu hcu = fromSmooth hv hcv := by
  subst v
  rfl

theorem tensor_flip (e : Fin m ⊕ Fin k ≃ Fin N)
    (u : Cartesian m → ℂ) (v : Cartesian k → ℂ) :
    tensor ((Equiv.sumComm (Fin k) (Fin m)).trans e) v u = tensor e u v := by
  funext z
  obtain ⟨⟨x,y⟩,rfl⟩ := (join e).surjective z
  have hj : join ((Equiv.sumComm (Fin k) (Fin m)).trans e) (y,x) = join e (x,y) := by
    funext i
    obtain ⟨a,rfl⟩ := e.surjective i
    cases a with
    | inl j =>
      rw [← show ((Equiv.sumComm (Fin k) (Fin m)).trans e) (.inr j) = e (.inl j) from rfl,
        join_right]
      exact (join_left e (x,y) j).symm
    | inr j =>
      rw [← show ((Equiv.sumComm (Fin k) (Fin m)).trans e) (.inl j) = e (.inr j) from rfl,
        join_left]
      exact (join_right e (x,y) j).symm
  conv_lhs => rw [← hj,tensor_join]
  rw [tensor_join,mul_comm]

theorem tensor_graph_trace_right {n : ℕ} (e : Fin m ⊕ Fin (k+2) ≃ Fin (n+2))
    {u : Cartesian m → ℂ} {v : Cartesian (k+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) (p : Pair k)
    (hp : p ∈ pairIndices (Fin (k+2)))
    (hq : (e (.inr p.1),e (.inr p.2)) ∈ pairIndices (Fin (n+2))) :
    ‖traceLinear (e (.inr p.1),e (.inr p.2))
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 =
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * ‖traceLinear p (fromSmooth hv hcv)‖^2 := by
  let e' := (Equiv.sumComm (Fin (k+2)) (Fin m)).trans e
  have he : liftedPair e' p = (e (.inr p.1),e (.inr p.2)) := rfl
  have hb : fromSmooth (tensor_diff e' hv hu) (tensor_compact e' hcv hcu) =
      fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv) :=
    fromSmooth_eq_of_function (tensor_flip e u v) _ _ _ _
  have hh := tensor_graph_trace_left e' hv hu hcv hcu p hp (he ▸ hq)
  rw [hb,he,mul_comm] at hh
  exact hh

theorem tensor_graph_trace_cross_rev {n : ℕ} (e : Fin m ⊕ Fin k ≃ Fin (n+2))
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J)
    (i : Fin m) (j : Fin k) (hp : (e (.inr j),e (.inl i)) ∈ pairIndices (Fin (n+2))) :
    traceLinear (e (.inr j),e (.inl i))
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) = 0 := by
  apply CanonicalDirichletWhole.cross_wall_zero (tensor_diff e hu hv) (tensor_compact e hcu hcv)
    (tensor_support_box e hI hJ) hp
  simpa using hIJ.symm


open scoped BigOperators

noncomputable def oneBody {d : ℕ} (w : trappedSubmodule d) : ℝ :=
  1/2 * (∑ i : Fin d, (‖derivativeLinear i w‖^2 + ‖multiplierLinear i w‖^2))

theorem tensor_graph_oneBody (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) :
    oneBody (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) =
      oneBody (fromSmooth hu hcu) * ‖stateLinear k (fromSmooth hv hcv)‖^2 +
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * oneBody (fromSmooth hv hcv) := by
  unfold oneBody
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp_rw [tensor_graph_derivative_left e hu hv hcu hcv,
    tensor_graph_derivative_right e hu hv hcu hcv,
    tensor_graph_multiplier_left e hu hv hcu hcv,
    tensor_graph_multiplier_right e hu hv hcu hcv,
    ← add_mul, ← mul_add, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end MaYang.CanonicalTensorTrial
