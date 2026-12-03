import MaYang.CanonicalCellProduct

/-! Slicing a physical contact wall along an arbitrary set of spectator sites. -/
open MeasureTheory Set Function
namespace MaYang.CanonicalWallSlices
open ManyBodyCoordinates CartesianContactSum WallPermutation MinoritySlices
  CanonicalCellPartition CanonicalCellProduct
variable {m k n : ℕ}
local notation "E" => Fin (m+2) ⊕ Fin k ≃ Fin (n+2)

def liftedPair (e : E) (p : Pair m) : Pair n :=
  (e (.inl p.1),e (.inl p.2))

theorem liftedPair_ne (e : E) {p : Pair m} (hp : p.2 ≠ p.1) :
    (liftedPair e p).2 ≠ (liftedPair e p).1 :=
  fun h => hp (Sum.inl.inj (e.injective h))

private noncomputable def spectatorEquiv (p : Pair n) (hp : p.2 ≠ p.1) :
    Fin n ≃ {i : Fin (n+2) // i ≠ p.1 ∧ i ≠ p.2} :=
  Equiv.ofBijective (fun i => ⟨spectator p i,spectator_ne p hp i⟩) (by
    constructor
    · intro a b h
      exact spectator_injective p (congrArg Subtype.val h)
    · rintro ⟨i,hi,hj⟩
      obtain ⟨j,rfl⟩ := exists_spectator p hp hi hj
      exact ⟨j,rfl⟩)

private noncomputable def blockSpectator (e : E) (p : Pair m) :
    Fin m ⊕ Fin k → Fin (n+2) :=
  Sum.elim (fun i => e (.inl (spectator p i))) (fun j => e (.inr j))

private theorem blockSpectator_ne (e : E) (p : Pair m) (hp : p.2 ≠ p.1)
    (j : Fin m ⊕ Fin k) :
    blockSpectator e p j ≠ (liftedPair e p).1 ∧
      blockSpectator e p j ≠ (liftedPair e p).2 := by
  cases j with
  | inl j =>
    exact ⟨fun h => (spectator_ne p hp j).1 (Sum.inl.inj (e.injective h)),
      fun h => (spectator_ne p hp j).2 (Sum.inl.inj (e.injective h))⟩
  | inr j =>
    exact ⟨fun h => Sum.inr_ne_inl (e.injective h),
      fun h => Sum.inr_ne_inl (e.injective h)⟩

private theorem blockSpectator_injective (e : E) (p : Pair m) :
    Injective (blockSpectator e p) := by
  intro i j h
  cases i <;> cases j
  · exact congrArg Sum.inl (spectator_injective p (Sum.inl.inj (e.injective h)))
  · exact False.elim (Sum.inl_ne_inr (e.injective h))
  · exact False.elim (Sum.inr_ne_inl (e.injective h))
  · exact congrArg Sum.inr (Sum.inr.inj (e.injective h))

noncomputable def spectatorJoin (e : E) (p : Pair m) (hp : p.2 ≠ p.1) :
    Fin m ⊕ Fin k ≃ Fin n :=
  (Equiv.ofBijective (fun j => ⟨blockSpectator e p j,blockSpectator_ne e p hp j⟩) (by
    constructor
    · intro i j h
      exact blockSpectator_injective e p (congrArg Subtype.val h)
    · rintro ⟨i,hi,hj⟩
      obtain ⟨b,rfl⟩ := e.surjective i
      cases b with
      | inl l =>
        obtain ⟨j,rfl⟩ := exists_spectator p hp
          (fun h => hi (congrArg (fun j => e (.inl j)) h))
          (fun h => hj (congrArg (fun j => e (.inl j)) h))
        exact ⟨.inl j,rfl⟩
      | inr l => exact ⟨.inr l,rfl⟩)).trans
    (spectatorEquiv (liftedPair e p) (liftedPair_ne e hp)).symm

theorem spectatorJoin_spec (e : E) (p : Pair m) (hp : p.2 ≠ p.1)
    (j : Fin m ⊕ Fin k) :
    spectator (liftedPair e p) (spectatorJoin e p hp j) = blockSpectator e p j := by
  exact congrArg Subtype.val ((spectatorEquiv _ (liftedPair_ne e hp)).apply_symm_apply
    ⟨blockSpectator e p j,blockSpectator_ne e p hp j⟩)

private noncomputable def reorder (A B C : Type*) [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] : ((A × B) × C) ≃ᵐ ((A × C) × B) :=
  MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl A).prodCongr
    MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)

noncomputable def wallJoin (e : E) (p : Pair m) (hp : p.2 ≠ p.1) :
    ((Cartesian m × ℝ) × Cartesian k) ≃ᵐ (Cartesian n × ℝ) :=
  (reorder (Cartesian m) ℝ (Cartesian k)).trans
    ((joinMeas (spectatorJoin e p hp)).prodCongr (MeasurableEquiv.refl ℝ))

theorem wallJoin_apply (e : E) (p : Pair m) (hp : p.2 ≠ p.1)
    (w : Cartesian m × ℝ) (y : Cartesian k) :
    wallJoin e p hp (w,y) = (join (spectatorJoin e p hp) (w.1,y),w.2) := rfl

theorem wallPoint_wallJoin (e : E) (p : Pair m) (hp : p.2 ≠ p.1)
    (w : Cartesian m × ℝ) (y : Cartesian k) :
    wallPoint (liftedPair e p) (wallJoin e p hp (w,y)) = join e (wallPoint p w,y) := by
  funext z
  obtain ⟨b,rfl⟩ := e.surjective z
  cases b with
  | inl i =>
    rw [join_left]
    by_cases h₁ : i = p.1
    · subst i
      change wallPoint (liftedPair e p) (wallJoin e p hp (w,y)) (liftedPair e p).1 = wallPoint p w p.1
      rw [wallPoint_first,wallPoint_first,wallJoin_apply]
    by_cases h₂ : i = p.2
    · subst i
      change wallPoint (liftedPair e p) (wallJoin e p hp (w,y)) (liftedPair e p).2 = wallPoint p w p.2
      rw [wallPoint_second _ (liftedPair_ne e hp),wallPoint_second _ hp,wallJoin_apply]
    obtain ⟨j,rfl⟩ := exists_spectator p hp h₁ h₂
    have h := spectatorJoin_spec e p hp (.inl j)
    change _ = e (.inl (spectator p j)) at h
    rw [← h,wallPoint_spectator]
    change _ = wallPoint p w (spectator p j)
    rw [wallPoint_spectator,wallJoin_apply]
    exact join_left _ _ _
  | inr j =>
    rw [join_right]
    have h := spectatorJoin_spec e p hp (.inr j)
    change _ = e (.inr j) at h
    rw [← h,wallPoint_spectator,wallJoin_apply]
    exact join_right _ _ _

private theorem reorder_preserving {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (reorder A B C) ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  have h := (MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := ν) (ν := ρ))
  exact ((measurePreserving_prodAssoc μ ρ ν).symm MeasurableEquiv.prodAssoc).comp
    (h.comp (measurePreserving_prodAssoc μ ν ρ))

theorem wallJoin_volume (e : E) (p : Pair m) (hp : p.2 ≠ p.1) :
    MeasurePreserving (wallJoin e p hp)
      ((volume : Measure (Cartesian m × ℝ)).prod (volume : Measure (Cartesian k))) volume := by
  have h := (join_volume (spectatorJoin e p hp)).prod (MeasurePreserving.id (volume : Measure ℝ))
  exact h.comp (reorder_preserving (volume : Measure (Cartesian m)) volume volume)

set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

theorem wallJoin_preimage (e : E) (p : Pair m) (hp : p.2 ≠ p.1)
    (label : ℝ → κ) (a : Fin (n+2) → κ) :
    wallJoin e p hp ⁻¹' wallCell label (liftedPair e p) a =
      wallCell label p (a ∘ e ∘ Sum.inl) ×ˢ cell label (a ∘ e ∘ Sum.inr) := by
  ext x
  change wallPoint (liftedPair e p) (wallJoin e p hp (x.1,x.2)) ∈ cell label a ↔ _
  rw [wallPoint_wallJoin]
  have h := Set.ext_iff.mp (join_cell_preimage e label a) (wallPoint p x.1,x.2)
  exact h

theorem wallJoin_cell_volume (e : E) (p : Pair m) (hp : p.2 ≠ p.1)
    (label : ℝ → κ) (a : Fin (n+2) → κ) :
    MeasurePreserving (wallJoin e p hp)
      (((volume : Measure (Cartesian m × ℝ)).restrict
        (wallCell label p (a ∘ e ∘ Sum.inl))).prod
        ((volume : Measure (Cartesian k)).restrict (cell label (a ∘ e ∘ Sum.inr))))
      ((volume : Measure (Cartesian n × ℝ)).restrict (wallCell label (liftedPair e p) a)) := by
  refine ⟨(wallJoin e p hp).measurable,?_⟩
  rw [Measure.prod_restrict, ← wallJoin_preimage e p hp, ← (wallJoin e p hp).restrict_map,
    (wallJoin_volume e p hp).map_eq]

theorem wallIntegral_fubini (e : E) (p : Pair m) (hp : p.2 ≠ p.1)
    (label : ℝ → κ) (a : Fin (n+2) → κ)
    {F : Cartesian n × ℝ → ℝ}
    (hF : IntegrableOn F (wallCell label (liftedPair e p) a)) :
    (∫ w in wallCell label (liftedPair e p) a, F w) =
      ∫ y in cell label (a ∘ e ∘ Sum.inr),
        ∫ w in wallCell label p (a ∘ e ∘ Sum.inl), F (wallJoin e p hp (w,y)) := by
  have h := wallJoin_cell_volume e p hp label a
  have hI := (h.integrable_comp_emb (wallJoin e p hp).measurableEmbedding).2 hF
  rw [← h.integral_comp (wallJoin e p hp).measurableEmbedding F]
  exact integral_prod_symm (F ∘ wallJoin e p hp) hI


theorem bulkIntegral_fubini {a₁ b₁ c₁ : ℕ} (e : Fin a₁ ⊕ Fin b₁ ≃ Fin c₁)
    (label : ℝ → κ) (a : Fin c₁ → κ) {F : Cartesian c₁ → ℝ}
    (hF : IntegrableOn F (cell label a)) :
    (∫ x in cell label a, F x) =
      ∫ y in cell label (a ∘ e ∘ Sum.inr),
        ∫ x in cell label (a ∘ e ∘ Sum.inl), F (join e (x,y)) := by
  have h := join_cell_volume e label a
  have hI := (h.integrable_comp_emb (joinMeas e).measurableEmbedding).2 hF
  rw [← h.integral_comp (joinMeas e).measurableEmbedding F]
  exact integral_prod_symm (F ∘ joinMeas e) hI

open SmoothTrappedTrial CartesianTraceLinear TrappedGraphLinear PairAccounting
  RankShiftSmoothIntegrable
open scoped ContDiff

theorem wallSquare_slice_fubini (e : E) (label : ℝ → κ) (a : Fin (n+2) → κ)
    {p : Pair m} (hp : p ∈ pairIndices (Fin (m+2)))
    (hq : liftedPair e p ∈ pairIndices (Fin (n+2)))
    {f : Cartesian (n+2) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    wallSquare label a (liftedPair e p) (fromSmooth hf hc) =
      ∫ y in cell label (a ∘ e ∘ Sum.inr),
        wallSquare label (a ∘ e ∘ Sum.inl) p
          (fromSmooth (slice_smooth e hf y) (slice_compact e hc y)) := by
  have hlp : MemLp (fun w => f (wallPoint (liftedPair e p) w)) 2 volume :=
    MemLp.ae_eq (fromSmooth_trace_eval_ae hf hc _ hq)
      (Lp.memLp (traceLinear (liftedPair e p) (fromSmooth hf hc)))
  have hI := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
  rw [wallSquare_fromSmooth label a hf hc hq,
    wallIntegral_fubini e p (Finset.mem_filter.mp hp).2.ne' label a hI.integrableOn]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  rw [wallSquare_fromSmooth label _ (slice_smooth e hf y) (slice_compact e hc y) hp]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  dsimp only
  rw [wallPoint_wallJoin]
  rfl

theorem bulkSquare_state_slice_fubini (e : E) (label : ℝ → κ) (a : Fin (n+2) → κ)
    {f : Cartesian (n+2) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    bulkSquare label a (stateLinear (n+2) (fromSmooth hf hc)) =
      ∫ y in cell label (a ∘ e ∘ Sum.inr),
        bulkSquare label (a ∘ e ∘ Sum.inl)
          (stateLinear (m+2) (fromSmooth (slice_smooth e hf y) (slice_compact e hc y))) := by
  have hlp : MemLp f 2 volume := MemLp.ae_eq (fromSmooth_state_ae hf hc)
    (Lp.memLp (stateLinear (n+2) (fromSmooth hf hc)))
  have hI := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
  rw [bulkSquare_congr_ae (fromSmooth_state_ae hf hc),
    bulkIntegral_fubini e label a hI.integrableOn]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    (bulkSquare_congr_ae (fromSmooth_state_ae (slice_smooth e hf y) (slice_compact e hc y))
      label (a ∘ e ∘ Sum.inl)).symm)

theorem bulkSquare_derivative_slice_fubini (e : E) (label : ℝ → κ) (a : Fin (n+2) → κ)
    {f : Cartesian (n+2) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin (m+2)) :
    bulkSquare label a (derivativeLinear (e (.inl i)) (fromSmooth hf hc)) =
      ∫ y in cell label (a ∘ e ∘ Sum.inr),
        bulkSquare label (a ∘ e ∘ Sum.inl)
          (derivativeLinear i (fromSmooth (slice_smooth e hf y) (slice_compact e hc y))) := by
  have hAE : (⇑(derivativeLinear (e (.inl i)) (fromSmooth hf hc)) : Cartesian (n+2) → ℂ)
      =ᵐ[volume] partialAt f (e (.inl i)) := fromSmooth_derivative_ae hf hc (e (.inl i))
  have hlp : MemLp (partialAt f (e (.inl i))) 2 volume :=
    MemLp.ae_eq hAE (Lp.memLp (derivativeLinear (e (.inl i)) (fromSmooth hf hc)))
  have hI := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
  rw [bulkSquare_congr_ae hAE,bulkIntegral_fubini e label a hI.integrableOn]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  have hLoc : (⇑(derivativeLinear i (fromSmooth (slice_smooth e hf y) (slice_compact e hc y))) :
      Cartesian (m+2) → ℂ) =ᵐ[volume] partialAt (slice e f y) i :=
    fromSmooth_derivative_ae (slice_smooth e hf y) (slice_compact e hc y) i
  rw [bulkSquare_congr_ae hLoc]
  simp_rw [slice_partial e hf]

end MaYang.CanonicalWallSlices
