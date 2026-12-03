import MaYang.CanonicalDirichletWhole

/-! Products supported on distinct cell assignments do not interfere in the
actual whole-space bulk, derivative, trap or pinned contact forms. -/
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalSupportOrthogonal
open ManyBodyCoordinates CanonicalIntervalMeasures CanonicalDirichletWhole
  CartesianContactSum WallPermutation RankShiftSmoothIntegrable

variable {d n : ℕ}

theorem support_disjoint_boxes {κ : Type*} {I : κ → Set ℝ}
    (hI : Pairwise fun a b => Disjoint (I a) (I b))
    {a b : Fin d → κ} (hab : a ≠ b) :
    Disjoint (intervalBox (I ∘ a)) (intervalBox (I ∘ b)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  exact (Set.disjoint_left.mp (hI hi)) (hx i (mem_univ _)) (hy i (mem_univ _))

open FermionicSector GraphPermutation

theorem support_perm_box {κ : Type*} {I : κ → Set ℝ} {a : Fin d → κ}
    {u : Cartesian d → ℂ} (h : tsupport u ⊆ intervalBox (I ∘ a))
    (τ : Equiv.Perm (Fin d)) :
    tsupport (u ∘ permCoordinates τ) ⊆ intervalBox (I ∘ (a ∘ τ)) := by
  have hl : Continuous (permCoordinates τ) := (permCL τ).continuous
  have hh : tsupport (u ∘ permCoordinates τ) ⊆ (permCoordinates τ) ⁻¹' tsupport u :=
    closure_minimal (fun _ hp => subset_closure hp) (isClosed_closure.preimage hl)
  intro x hx i _
  have he := h (hh hx) (τ i) (mem_univ _)
  change permCoordinates τ x (τ i) ∈ I (a (τ i)) at he
  simpa only [permCoordinates_apply,Equiv.symm_apply_apply] using he

theorem disjoint_permuted_boxes {κ : Type*} {I : κ → Set ℝ} {a : Fin d → κ}
    {u : Cartesian d → ℂ} (h : tsupport u ⊆ intervalBox (I ∘ a))
    (hI : Pairwise fun a b => Disjoint (I a) (I b)) (τ ρ : Equiv.Perm (Fin d))
    (hne : a ∘ τ ≠ a ∘ ρ) :
    Disjoint (tsupport (u ∘ permCoordinates τ)) (tsupport (u ∘ permCoordinates ρ)) :=
  (support_disjoint_boxes hI hne).mono (support_perm_box h τ) (support_perm_box h ρ)

theorem point_zero_disjoint {X E : Type*} [TopologicalSpace X] [Zero E]
    {u v : X → E} (h : Disjoint (tsupport u) (tsupport v)) (x : X) :
    u x = 0 ∨ v x = 0 := by
  by_cases hu : x ∈ tsupport u
  · right
    by_contra hv
    exact (Set.disjoint_left.mp h) hu (subset_closure hv)
  · left
    by_contra hv
    exact hu (subset_closure hv)

theorem norm_sq_add_disjoint {X E : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E]
    {u v : X → E} (h : Disjoint (tsupport u) (tsupport v)) (x : X) :
    ‖u x + v x‖^2 = ‖u x‖^2 + ‖v x‖^2 := by
  rcases point_zero_disjoint h x with h' | h' <;> simp [h']

theorem partial_sq_add_disjoint {u v : Cartesian d → ℂ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (h : Disjoint (tsupport u) (tsupport v)) (i : Fin d) (x : Cartesian d) :
    ‖partialAt (u+v) i x‖^2 = ‖partialAt u i x‖^2 + ‖partialAt v i x‖^2 := by
  have hd : partialAt (u+v) i x = partialAt u i x + partialAt v i x := by
    unfold partialAt
    change (fderiv ℝ (fun y => u y + v y) x) _ = _
    rw [fderiv_add (hu x) (hv x)]
    rfl
  rw [hd]
  by_cases hh : x ∈ tsupport u
  · have hzero : fderiv ℝ v x = 0 :=
      fderiv_of_not_mem_tsupport ℝ (fun hx => (Set.disjoint_left.mp h) hh hx)
    simp [partialAt,hzero]
  · have hzero := fderiv_of_not_mem_tsupport ℝ hh
    simp [partialAt,hzero]

theorem wall_sq_add_disjoint {u v : Cartesian (n+2) → ℂ}
    (h : Disjoint (tsupport u) (tsupport v)) (p : Pair n) (w : Cartesian n × ℝ) :
    ‖(u+v) (wallPoint p w)‖^2 = ‖u (wallPoint p w)‖^2 + ‖v (wallPoint p w)‖^2 :=
  norm_sq_add_disjoint h (wallPoint p w)

theorem multiplier_sq_add_disjoint {u v : Cartesian d → ℂ}
    (h : Disjoint (tsupport u) (tsupport v)) (i : Fin d) (x : Cartesian d) :
    ‖x i • ((u+v) x)‖^2 = ‖x i • u x‖^2 + ‖x i • v x‖^2 := by
  rcases point_zero_disjoint h x with h' | h' <;> simp [h']

open SmoothTrappedTrial TrappedGraphLinear CartesianTraceLinear PhysicalLadderEnergy
  CartesianFormComplete PairAccounting

private theorem lp_norm_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : Lp ℂ 2 μ) {f : X → ℂ} (hf : (⇑v : X → ℂ) =ᵐ[μ] f) :
    ‖v‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ v,L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp [hx,inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]

private theorem lp_sq_split {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A B C : Lp ℂ 2 μ) {f g h : X → ℂ}
    (hf : (⇑A : X → ℂ) =ᵐ[μ] f) (hg : (⇑B : X → ℂ) =ᵐ[μ] g)
    (hh : (⇑C : X → ℂ) =ᵐ[μ] h)
    (hs : ∀ x, ‖f x‖^2 = ‖g x‖^2 + ‖h x‖^2) :
    ‖A‖^2 = ‖B‖^2 + ‖C‖^2 := by
  have hi (v : Lp ℂ 2 μ) {u : X → ℂ} (he : (⇑v : X → ℂ) =ᵐ[μ] u) :
      Integrable (fun x => ‖u x‖^2) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).1
      (Lp.memLp v)).congr (he.mono fun x hx => by dsimp only; rw [hx])
  rw [lp_norm_ae A hf,lp_norm_ae B hg,lp_norm_ae C hh]
  simp_rw [hs]
  exact integral_add (hi B hg) (hi C hh)

theorem fromSmooth_multiplier_eval_ae {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (i : Fin d) :
    (⇑(multiplierLinear i (fromSmooth hd hc)) : Cartesian d → ℂ) =ᵐ[volume]
      fun x => x i • u x := by
  filter_upwards [(fromSmooth hd hc).property.2 i,fromSmooth_state_ae hd hc] with x h₁ h₂
  change multiplierLinear i (fromSmooth hd hc) x = x i • stateLinear d (fromSmooth hd hc) x at h₁
  exact h₁.trans (congrArg (x i • ·) h₂)

theorem mass_norm_add {u v : Cartesian d → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (h : Disjoint (tsupport u) (tsupport v)) :
    ‖stateLinear d (fromSmooth (hu.add hv) (hcu.add hcv))‖^2 =
      ‖stateLinear d (fromSmooth hu hcu)‖^2 + ‖stateLinear d (fromSmooth hv hcv)‖^2 :=
  lp_sq_split _ _ _ (fromSmooth_state_ae (hu.add hv) (hcu.add hcv))
    (fromSmooth_state_ae hu hcu) (fromSmooth_state_ae hv hcv) (norm_sq_add_disjoint h)

theorem deriv_norm_add {u v : Cartesian d → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (h : Disjoint (tsupport u) (tsupport v)) (i : Fin d) :
    ‖derivativeLinear i (fromSmooth (hu.add hv) (hcu.add hcv))‖^2 =
      ‖derivativeLinear i (fromSmooth hu hcu)‖^2 + ‖derivativeLinear i (fromSmooth hv hcv)‖^2 :=
  lp_sq_split _ _ _ (fromSmooth_derivative_ae (hu.add hv) (hcu.add hcv) i)
    (fromSmooth_derivative_ae hu hcu i) (fromSmooth_derivative_ae hv hcv i)
    (partial_sq_add_disjoint (hu.differentiable le_rfl) (hv.differentiable le_rfl) h i)

theorem multiplier_norm_add {u v : Cartesian d → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (h : Disjoint (tsupport u) (tsupport v)) (i : Fin d) :
    ‖multiplierLinear i (fromSmooth (hu.add hv) (hcu.add hcv))‖^2 =
      ‖multiplierLinear i (fromSmooth hu hcu)‖^2 + ‖multiplierLinear i (fromSmooth hv hcv)‖^2 :=
  lp_sq_split _ _ _ (fromSmooth_multiplier_eval_ae (hu.add hv) (hcu.add hcv) i)
    (fromSmooth_multiplier_eval_ae hu hcu i) (fromSmooth_multiplier_eval_ae hv hcv i)
    (multiplier_sq_add_disjoint h i)

theorem trace_norm_add {u v : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (h : Disjoint (tsupport u) (tsupport v)) (p : Pair n)
    (hp : p ∈ pairIndices (Fin (n+2))) :
    ‖traceLinear p (fromSmooth (hu.add hv) (hcu.add hcv))‖^2 =
      ‖traceLinear p (fromSmooth hu hcu)‖^2 + ‖traceLinear p (fromSmooth hv hcv)‖^2 :=
  lp_sq_split _ _ _ (fromSmooth_trace_eval_ae (hu.add hv) (hcu.add hcv) p hp)
    (fromSmooth_trace_eval_ae hu hcu p hp) (fromSmooth_trace_eval_ae hv hcv p hp)
    (wall_sq_add_disjoint h p)

set_option maxHeartbeats 2500000 in
theorem shifted_add_disjoint {u v : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (h : Disjoint (tsupport u) (tsupport v)) (c : ℝ) :
    shifted c (fromSmooth (hu.add hv) (hcu.add hcv)).val =
      shifted c (fromSmooth hu hcu).val + shifted c (fromSmooth hv hcv).val := by
  simp only [shifted_components,mass_norm_add hu hv hcu hcv h,
    deriv_norm_add hu hv hcu hcv h,multiplier_norm_add hu hv hcu hcv h]
  have hc : (∑ p ∈ pairIndices (Fin (n+2)), ‖traceLinear p (fromSmooth (hu.add hv) (hcu.add hcv))‖^2) =
      ∑ p ∈ pairIndices (Fin (n+2)),
        (‖traceLinear p (fromSmooth hu hcu)‖^2 + ‖traceLinear p (fromSmooth hv hcv)‖^2) :=
    Finset.sum_congr rfl fun p hp => trace_norm_add hu hv hcu hcv h p hp
  rw [hc]
  simp only [Finset.sum_add_distrib]
  ring

end MaYang.CanonicalSupportOrthogonal
