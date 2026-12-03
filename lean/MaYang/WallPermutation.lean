import MaYang.GraphPermutation

/-! Unordered contact-wall measure is invariant under site permutations. -/
open Filter MeasureTheory Set
open scoped ContDiff Topology BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace MaYang.WallPermutation
open ManyBodyCoordinates GraphPermutation FermionicSector CartesianContactSum
  TrappedGraphLinear CartesianTraceLinear SmoothTrappedTrial ModulusEnergy
variable {n : ℕ}
local notation "I" => Fin (n+2)
local notation "P" => Equiv.Perm I
local notation "S" => Cartesian n × ℝ
local notation "X" => Cartesian (n+2)

noncomputable def spectator (p : Pair n) (i : Fin n) : I :=
  p.1.succAbove ((secondIndex p).succAbove i)

theorem spectator_injective (p : Pair n) : Function.Injective (spectator p) :=
  Fin.succAbove_right_injective.comp Fin.succAbove_right_injective

theorem spectator_ne (p : Pair n) (hp : p.2 ≠ p.1) (i : Fin n) :
    spectator p i ≠ p.1 ∧ spectator p i ≠ p.2 := by
  refine ⟨Fin.succAbove_ne _ _,?_⟩
  rw [← secondIndex_spec_of_ne hp]
  exact fun h => Fin.succAbove_ne _ _ (Fin.succAbove_right_injective h)

theorem exists_spectator (p : Pair n) (hp : p.2 ≠ p.1) {i : I}
    (h₁ : i ≠ p.1) (h₂ : i ≠ p.2) : ∃ j, spectator p j = i := by
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq h₁
  have h : j ≠ secondIndex p := by
    intro h
    exact h₂ (hj.symm.trans (h ▸ secondIndex_spec_of_ne hp))
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
  exact ⟨k,(congrArg p.1.succAbove hk).trans hj⟩

def sameWall (τ : P) (p q : Pair n) : Prop :=
  (τ p.1 = q.1 ∧ τ p.2 = q.2) ∨ (τ p.1 = q.2 ∧ τ p.2 = q.1)

theorem exists_spectator_transport (τ : P) (p q : Pair n) (hp : p.2 ≠ p.1) (hq : q.2 ≠ q.1)
    (h : sameWall τ p q) (j : Fin n) : ∃ i, spectator p i = τ.symm (spectator q j) := by
  obtain ⟨h₁,h₂⟩ := spectator_ne q hq j
  apply exists_spectator p hp
  all_goals
    intro he
    have H := (τ.apply_symm_apply _).symm.trans (congrArg τ he)
    rcases h with hh | hh
    · first | exact h₁ (H.trans hh.1) | exact h₂ (H.trans hh.2)
    · first | exact h₁ (H.trans hh.2) | exact h₂ (H.trans hh.1)

noncomputable def spectatorPerm (τ : P) (p q : Pair n) (hp : p.2 ≠ p.1) (hq : q.2 ≠ q.1)
    (h : sameWall τ p q) : Equiv.Perm (Fin n) := by
  let f := fun j => Classical.choose (exists_spectator_transport τ p q hp hq h j)
  have hf : Function.Injective f := by
    intro i j hij
    apply spectator_injective q
    apply τ.symm.injective
    exact (Classical.choose_spec (exists_spectator_transport τ p q hp hq h i)).symm.trans
      ((congrArg (spectator p) hij).trans
        (Classical.choose_spec (exists_spectator_transport τ p q hp hq h j)))
  exact (Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩).symm

theorem spectatorPerm_spec (τ : P) (p q : Pair n) (hp : p.2 ≠ p.1) (hq : q.2 ≠ q.1)
    (h : sameWall τ p q) (j : Fin n) :
    spectator p ((spectatorPerm τ p q hp hq h).symm j) = τ.symm (spectator q j) :=
  by simpa [spectatorPerm] using Classical.choose_spec (exists_spectator_transport τ p q hp hq h j)

noncomputable def wallPoint (p : Pair n) (w : S) : X :=
  (toRelative p.1 (secondIndex p)).symm (w,0)

theorem wallPoint_first (p : Pair n) (w : S) : wallPoint p w p.1 = w.2 := by
  simp [wallPoint]
theorem wallPoint_second (p : Pair n) (hp : p.2 ≠ p.1) (w : S) :
    wallPoint p w p.2 = w.2 := by
  rw [← secondIndex_spec_of_ne hp]
  simp [wallPoint]
theorem wallPoint_spectator (p : Pair n) (w : S) (j : Fin n) :
    wallPoint p w (spectator p j) = w.1 j := by
  exact fromRelative_spectator p.1 (secondIndex p) (w,0) j

noncomputable def wallMap (τ : P) (p q : Pair n) (hp : p.2 ≠ p.1) (hq : q.2 ≠ q.1)
    (h : sameWall τ p q) : S ≃ᵐ S :=
  (permCoordinates (spectatorPerm τ p q hp hq h)).prodCongr (MeasurableEquiv.refl ℝ)

theorem wallMap_mp (τ : P) (p q : Pair n) (hp : p.2 ≠ p.1) (hq : q.2 ≠ q.1)
    (h : sameWall τ p q) : MeasurePreserving (wallMap τ p q hp hq h) volume volume :=
  (perm_mp (spectatorPerm τ p q hp hq h)).prod (MeasurePreserving.id volume)

theorem wallPoint_transport (τ : P) (p q : Pair n) (hp : p.2 ≠ p.1) (hq : q.2 ≠ q.1)
    (h : sameWall τ p q) (w : S) :
    permCoordinates τ (wallPoint p w) = wallPoint q (wallMap τ p q hp hq h w) := by
  funext k
  rw [permCoordinates_apply]
  by_cases hk₁ : k = q.1
  · subst k
    rw [wallPoint_first]
    change wallPoint p w (τ.symm q.1) = w.2
    rcases h with hh | hh
    · rw [← hh.1,τ.symm_apply_apply,wallPoint_first]
    · rw [← hh.2,τ.symm_apply_apply,wallPoint_second p hp]
  by_cases hk₂ : k = q.2
  · subst k
    rw [wallPoint_second q hq]
    change wallPoint p w (τ.symm q.2) = w.2
    rcases h with hh | hh
    · rw [← hh.2,τ.symm_apply_apply,wallPoint_second p hp]
    · rw [← hh.1,τ.symm_apply_apply,wallPoint_first]
  obtain ⟨j,rfl⟩ := exists_spectator q hq hk₁ hk₂
  rw [← spectatorPerm_spec τ p q hp hq h,wallPoint_spectator,wallPoint_spectator]
  exact (permCoordinates_apply _ _ _).symm

noncomputable def pullWall (τ : P) (p q : Pair n)
    (hp : p.2 ≠ p.1) (hq : q.2 ≠ q.1) (h : sameWall τ p q) :
    Lp ℂ 2 (volume : Measure S) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure S) :=
  Lp.compMeasurePreservingₗᵢ ℝ (wallMap τ p q hp hq h) (wallMap_mp τ p q hp hq h)

theorem act_continuous (τ : P) :
    Continuous (act τ : trappedSubmodule (n+2) → trappedSubmodule (n+2)) :=
  ((raw_continuous τ).comp continuous_subtype_val).subtype_mk (raw_mem τ)

theorem trace_act_eq (τ : P) (p q : Pair n)
    (hp : p ∈ PairAccounting.pairIndices I) (hq : q ∈ PairAccounting.pairIndices I)
    (h : sameWall τ p q) (u : trappedSubmodule (n+2)) :
    let hp' := ne_of_gt (Finset.mem_filter.mp hp).2
    let hq' := ne_of_gt (Finset.mem_filter.mp hq).2
    traceLinear p (act τ u) = pullWall τ p q hp' hq' h (traceLinear q u) := by
  dsimp only
  let hp' := ne_of_gt (Finset.mem_filter.mp hp).2
  let hq' := ne_of_gt (Finset.mem_filter.mp hq).2
  let E := wallMap τ p q hp' hq' h
  let L := pullWall τ p q hp' hq' h
  change traceLinear p (act τ u) = L (traceLinear q u)
  have hclosed : IsClosed {v : trappedSubmodule (n+2) |
      traceLinear p (act τ v) = L (traceLinear q v)} :=
    isClosed_eq ((traceLinear_continuous hp).comp (act_continuous τ))
      (L.continuous.comp (traceLinear_continuous hq))
  apply closure_minimal _ hclosed (TrappedDensity.smoothCore_dense u)
  rintro v ⟨f,hd,hc,rfl⟩
  have hD := hd.comp (permCL τ).toContinuousLinearMap.contDiff
  have hC := hc.comp_isClosedEmbedding (permCL τ).toHomeomorph.isClosedEmbedding
  have he : act τ (fromSmooth hd hc) = fromSmooth hD hC :=
    Subtype.ext (raw_of_smooth τ hd hc)
  change traceLinear p (act τ (fromSmooth hd hc)) = L (traceLinear q (fromSmooth hd hc))
  rw [he]
  apply Lp.ext
  have heq : (⇑(L (traceLinear q (fromSmooth hd hc))) : S → ℂ) =ᵐ[volume]
      fun w => traceLinear q (fromSmooth hd hc) (E w) :=
    Lp.coeFn_compMeasurePreserving _ (wallMap_mp τ p q hp' hq' h)
  have hmap : MeasurePreserving E volume volume := wallMap_mp τ p q hp' hq' h
  filter_upwards [heq,fromSmooth_trace_eval_ae hD hC p hp,
    hmap.quasiMeasurePreserving.ae_eq_comp (fromSmooth_trace_eval_ae hd hc q hq)] with w h₁ h₂ h₃
  rw [h₁,h₂]
  change traceLinear q (fromSmooth hd hc) (E w) = f (wallPoint q (E w)) at h₃
  rw [h₃]
  exact congrArg f (wallPoint_transport τ p q hp' hq' h w)

theorem trace_act_norm (τ : P) (p q : Pair n)
    (hp : p ∈ PairAccounting.pairIndices I) (hq : q ∈ PairAccounting.pairIndices I)
    (h : sameWall τ p q) (u : trappedSubmodule (n+2)) :
    ‖traceLinear p (act τ u)‖ = ‖traceLinear q u‖ := by
  rw [trace_act_eq τ p q hp hq h u]
  exact LinearIsometry.norm_map _ _

noncomputable def ordered (p : Pair n) : Pair n := (min p.1 p.2,max p.1 p.2)

theorem ordered_mem (p : Pair n) (h : p.1 ≠ p.2) :
    ordered p ∈ PairAccounting.pairIndices I := by
  rcases lt_or_gt_of_ne h with hl | hg
  · simp [PairAccounting.pairIndices,ordered,min_eq_left hl.le,max_eq_right hl.le,hl]
  · simp [PairAccounting.pairIndices,ordered,min_eq_right hg.le,max_eq_left hg.le,hg]

theorem ordered_of_mem {p : Pair n} (hp : p ∈ PairAccounting.pairIndices I) : ordered p = p := by
  have hl := (Finset.mem_filter.mp hp).2
  exact Prod.ext (min_eq_left hl.le) (max_eq_right hl.le)

theorem ordered_sameWall (τ : P) (p : Pair n) :
    sameWall τ (ordered p) (ordered (τ p.1,τ p.2)) := by
  rcases le_total p.1 p.2 with h | h <;>
    rcases le_total (τ p.1) (τ p.2) with hk | hk <;>
    simp [sameWall,ordered,min_eq_left,min_eq_right,max_eq_left,max_eq_right,h,hk]

noncomputable def pairSq (u : trappedSubmodule (n+2)) (p : Pair n) : ℝ :=
  if p.1 = p.2 then 0 else ‖traceLinear (ordered p) u‖^2

theorem pairSq_swap (u : trappedSubmodule (n+2)) (p : Pair n) :
    pairSq u p.swap = pairSq u p := by
  rcases p with ⟨i,j⟩
  by_cases h : i=j
  · simp [pairSq,h]
  · have hh : j ≠ i := fun hj => h hj.symm
    simp [pairSq,ordered,h,hh,min_comm j i,max_comm j i]

theorem pairSq_ordered (u : trappedSubmodule (n+2)) {p : Pair n}
    (hp : p ∈ PairAccounting.pairIndices I) : pairSq u p = ‖traceLinear p u‖^2 := by
  have h := ne_of_lt (Finset.mem_filter.mp hp).2
  simp [pairSq,h,ordered_of_mem hp]

theorem pairSq_act (τ : P) (u : trappedSubmodule (n+2)) (p : Pair n) :
    pairSq (act τ u) p = pairSq u (τ p.1,τ p.2) := by
  by_cases hp : p.1 = p.2
  · simp [pairSq,hp]
  · have hq : τ p.1 ≠ τ p.2 := fun h => hp (τ.injective h)
    simp only [pairSq,if_neg hp,Prod.fst,Prod.snd,if_neg hq]
    rw [trace_act_norm τ _ _ (ordered_mem p hp) (ordered_mem _ hq) (ordered_sameWall τ p)]

theorem sum_trace_sq_act (τ : P) (u : trappedSubmodule (n+2)) :
    (∑ p ∈ PairAccounting.pairIndices I, ‖traceLinear p (act τ u)‖^2) =
      ∑ p ∈ PairAccounting.pairIndices I, ‖traceLinear p u‖^2 := by
  have hs (v : trappedSubmodule (n+2)) :
      (∑ p : Pair n, pairSq v p) = 2 * ∑ p ∈ PairAccounting.pairIndices I, ‖traceLinear p v‖^2 := by
    rw [PairAccounting.sum_pair_twice (pairSq v) (pairSq_swap v) (fun i => by simp [pairSq])]
    congr 1
    exact Finset.sum_congr rfl (fun p hp => pairSq_ordered v hp)
  have he : (∑ p : Pair n, pairSq (act τ u) p) = ∑ p : Pair n, pairSq u p := by
    apply Fintype.sum_equiv (Equiv.prodCongr τ τ)
    intro p
    exact pairSq_act τ u p
  rw [hs,hs] at he
  linarith

open PhysicalLadderEnergy CartesianFormComplete

theorem shifted_act (τ : P) (u : trappedSubmodule (n+2)) (c : ℝ) :
    shifted c (act τ u).val = shifted c u.val := by
  have hd : (∑ k, ‖derivativeLinear k (act τ u)‖^2) = ∑ k, ‖derivativeLinear k u‖^2 := by
    apply Fintype.sum_equiv τ
    intro k
    rw [act_derivative,(permPullback τ).norm_map]
  have hm : (∑ k, ‖multiplierLinear k (act τ u)‖^2) = ∑ k, ‖multiplierLinear k u‖^2 := by
    apply Fintype.sum_equiv τ
    intro k
    rw [act_multiplier,(permPullback τ).norm_map]
  rw [shifted_components,shifted_components,hd,hm,sum_trace_sq_act,act_norm]

theorem shifted_signedAct (τ : P) (u : trappedSubmodule (n+2)) (c : ℝ) :
    shifted c (signedAct τ u).val = shifted c u.val := by
  unfold signedAct
  rw [shifted_components,← shifted_act τ u c,shifted_components]
  simp only [map_smul,norm_smul,Real.norm_eq_abs,ModulusSpin.abs_exchangeSign,one_mul]

end MaYang.WallPermutation
