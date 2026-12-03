import MaYang.CanonicalWallSlices
import MaYang.BlockCoordinates

/-! From a smooth canonical block inequality to the exact cell block of the
original trapped graph. The block inequality itself is a separate input. -/
open MeasureTheory Set Function Filter
open scoped BigOperators ContDiff
namespace MaYang.CanonicalBoxLowerLift
open ManyBodyCoordinates CanonicalCellPartition CanonicalCellProduct CanonicalWallSlices
  CartesianContactSum WallPermutation MinoritySlices SmoothTrappedTrial CartesianTraceLinear
  TrappedGraphLinear PairAccounting RankShiftSmoothIntegrable SpinSmoothDensity PhysicalSpin
  FermionicSector BlockCoordinates
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {m k n : ℕ}
local notation "E" => Fin (m+2) ⊕ Fin k ≃ Fin (n+2)

theorem slice_same_spin_exchange (e : E)
    {f : Configuration (n+2) → Cartesian (n+2) → ℂ} (h : pointAntisym f)
    (σ : Configuration (n+2)) {i j : Fin (m+2)} (hij : i ≠ j)
    (hs : σ (e (.inl i)) = σ (e (.inl j))) (x : Cartesian (m+2)) (y : Cartesian k) :
    slice e (f σ) y (permCoordinates (Equiv.swap i j) x) = -slice e (f σ) y x := by
  let a := e (.inl i)
  let b := e (.inl j)
  let τ := Equiv.swap a b
  have hab : a ≠ b := fun he => hij (Sum.inl.inj (e.injective he))
  have hσ : σ ∘ τ.symm = σ := by
    funext l
    change σ ((Equiv.swap a b).symm l) = σ l
    rw [Equiv.symm_swap]
    by_cases ha : l=a
    · rw [ha,Equiv.swap_apply_left,hs]
    by_cases hb : l=b
    · rw [hb,Equiv.swap_apply_right,hs]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have hsg : exchangeSign τ = -1 := by
    simp [τ,exchangeSign, Equiv.Perm.sign_swap hab]
  unfold slice
  rw [join_swap_left]
  have H := h τ σ (join e (x,y))
  rw [hσ,hsg,neg_one_smul] at H
  exact H

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
variable (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2)) (label : ℝ → κ) (a : Fin (n+2) → κ)

private theorem bulk_slices_integrable {F : Cartesian (n+2) → ℝ}
    (hF : IntegrableOn F (cell label a)) :
    Integrable (fun y => ∫ x in cell label (a ∘ e ∘ Sum.inl), F (join e (x,y))) ((volume : Measure (Cartesian k)).restrict (cell label (a ∘ e ∘ Sum.inr))) := by
  have h := join_cell_volume e label a
  exact ((h.integrable_comp_emb (joinMeas e).measurableEmbedding).2 hF).integral_prod_right

private theorem wall_slices_integrable (p : Pair m) (hp : p.2 ≠ p.1)
    {F : Cartesian n × ℝ → ℝ} (hF : IntegrableOn F (wallCell label (liftedPair e p) a)) :
    Integrable (fun y => ∫ w in wallCell label p (a ∘ e ∘ Sum.inl), F (wallJoin e p hp (w,y))) ((volume : Measure (Cartesian k)).restrict (cell label (a ∘ e ∘ Sum.inr))) := by
  have h := wallJoin_cell_volume e p hp label a
  exact ((h.integrable_comp_emb (wallJoin e p hp).measurableEmbedding).2 hF).integral_prod_right

variable {f : Cartesian (n+2) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
local notation "U" => (fromSmooth hf hc)

theorem sliced_state_integrable :
    Integrable (fun y => bulkSquare label (a ∘ e ∘ Sum.inl) (stateLinear (m+2) (fromSmooth (slice_smooth e hf y) (slice_compact e hc y)))) ((volume : Measure (Cartesian k)).restrict (cell label (a ∘ e ∘ Sum.inr))) := by
  have hLp : MemLp f 2 volume := MemLp.ae_eq (fromSmooth_state_ae hf hc)
    (Lp.memLp (stateLinear (n+2) U))
  have hI := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp
  apply (bulk_slices_integrable e label a hI.integrableOn).congr
  exact Filter.Eventually.of_forall (fun y =>
    (bulkSquare_congr_ae (fromSmooth_state_ae (slice_smooth e hf y) (slice_compact e hc y))
      label (a ∘ e ∘ Sum.inl)).symm)

theorem sliced_derivative_integrable (i : Fin (m+2)) :
    Integrable (fun y => bulkSquare label (a ∘ e ∘ Sum.inl) (derivativeLinear i (fromSmooth (slice_smooth e hf y) (slice_compact e hc y)))) ((volume : Measure (Cartesian k)).restrict (cell label (a ∘ e ∘ Sum.inr))) := by
  have hEq : (⇑(derivativeLinear (e (.inl i)) U) : Cartesian (n+2) → ℂ)
      =ᵐ[volume] partialAt f (e (.inl i)) := fromSmooth_derivative_ae hf hc _
  have hLp : MemLp (partialAt f (e (.inl i))) 2 volume :=
    MemLp.ae_eq hEq (Lp.memLp (derivativeLinear (e (.inl i)) U))
  have hI := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp
  apply (bulk_slices_integrable e label a hI.integrableOn).congr
  refine Filter.Eventually.of_forall (fun y => ?_)
  dsimp only
  have hLoc : (⇑(derivativeLinear i (fromSmooth (slice_smooth e hf y) (slice_compact e hc y))) : Cartesian (m+2) → ℂ)
      =ᵐ[volume] partialAt (slice e f y) i :=
    fromSmooth_derivative_ae (slice_smooth e hf y) (slice_compact e hc y) i
  rw [bulkSquare_congr_ae hLoc]
  simp_rw [slice_partial e hf]

theorem sliced_wall_integrable {p : Pair m} (hp : p ∈ pairIndices (Fin (m+2)))
    (hq : liftedPair e p ∈ pairIndices (Fin (n+2))) :
    Integrable (fun y => wallSquare label (a ∘ e ∘ Sum.inl) p (fromSmooth (slice_smooth e hf y) (slice_compact e hc y))) ((volume : Measure (Cartesian k)).restrict (cell label (a ∘ e ∘ Sum.inr))) := by
  have hLp : MemLp (fun w => f (wallPoint (liftedPair e p) w)) 2 volume :=
    MemLp.ae_eq (fromSmooth_trace_eval_ae hf hc _ hq)
      (Lp.memLp (traceLinear (liftedPair e p) U))
  have hI := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp
  apply (wall_slices_integrable e label a p (Finset.mem_filter.mp hp).2.ne'
    hI.integrableOn).congr
  refine Filter.Eventually.of_forall (fun y => ?_)
  dsimp only
  rw [wallSquare_fromSmooth label _ (slice_smooth e hf y) (slice_compact e hc y) hp]
  simp_rw [wallPoint_wallJoin]
  rfl

theorem lift_interacting_block_lower (c E₀ : ℝ)
    (horder : StrictMono (fun i : Fin (m+2) => e (.inl i)))
    (h : ∀ y, E₀ * bulkSquare label (a ∘ e ∘ Sum.inl) (stateLinear (m+2) (fromSmooth (slice_smooth e hf y) (slice_compact e hc y))) ≤
      (1/2 : ℝ) * ∑ i, bulkSquare label (a ∘ e ∘ Sum.inl) (derivativeLinear i (fromSmooth (slice_smooth e hf y) (slice_compact e hc y))) +
      c * ∑ p ∈ pairIndices (Fin (m+2)), wallSquare label (a ∘ e ∘ Sum.inl) p (fromSmooth (slice_smooth e hf y) (slice_compact e hc y))) :
    E₀ * bulkSquare label a (stateLinear (n+2) U) ≤
      (1/2 : ℝ) * ∑ i : Fin (m+2), bulkSquare label a (derivativeLinear (e (.inl i)) U) +
      c * ∑ p ∈ pairIndices (Fin (m+2)), wallSquare label a (liftedPair e p) U := by
  have ho (p : Pair m) (hp : p ∈ pairIndices (Fin (m+2))) :
      liftedPair e p ∈ pairIndices (Fin (n+2)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,horder (Finset.mem_filter.mp hp).2⟩
  have hK (i : Fin (m+2)) := sliced_derivative_integrable e label a hf hc i
  have hW (p : Pair m) (hp : p ∈ pairIndices (Fin (m+2))) :=
    sliced_wall_integrable e label a hf hc hp (ho p hp)
  have hL := (sliced_state_integrable e label a hf hc).const_mul E₀
  have hR := ((integrable_finset_sum Finset.univ (fun i _ => hK i)).const_mul (1/2:ℝ)).add
    ((integrable_finset_sum (pairIndices (Fin (m+2))) hW).const_mul c)
  have H := integral_mono_ae hL hR (Filter.Eventually.of_forall h)
  simp only [Pi.add_apply] at H
  rw [integral_add ((integrable_finset_sum Finset.univ (fun i _ => hK i)).const_mul (1/2:ℝ))
    ((integrable_finset_sum (pairIndices (Fin (m+2))) hW).const_mul c)] at H
  simp_rw [integral_const_mul,integral_finset_sum _ (fun i _ => hK i)] at H
  rw [integral_finset_sum _ hW, ← bulkSquare_state_slice_fubini e label a hf hc] at H
  simp_rw [← bulkSquare_derivative_slice_fubini e label a hf hc] at H
  refine H.trans_eq ?_
  congr 2
  exact Finset.sum_congr rfl (fun p hp => (wallSquare_slice_fubini e label a hp (ho p hp) hf hc).symm)


/-- Pointwise Pauli condition on a scalar block of either spin composition. -/
def blockAntisym {d : ℕ} (s : Configuration d) (v : Cartesian d → ℂ) : Prop :=
  ∀ (i j : Fin d), i ≠ j → s i = s j → ∀ x,
    v (permCoordinates (Equiv.swap i j) x) = -v x

theorem lift_interacting_weak_block_lower {label : ℝ → κ} (hlabel : Measurable label)
    (e : E) (a : Fin (n+2) → κ) (c E₀ : ℝ)
    (horder : StrictMono (fun i : Fin (m+2) => e (.inl i)))
    (σ : Configuration (n+2))
    (h : ∀ (v : Cartesian (m+2) → ℂ) (hd : ContDiff ℝ 1 v) (hc : HasCompactSupport v),
      blockAntisym (σ ∘ e ∘ Sum.inl) v →
      E₀ * bulkSquare label (a ∘ e ∘ Sum.inl) (stateLinear (m+2) (fromSmooth hd hc)) ≤
        (1/2 : ℝ) * ∑ i, bulkSquare label (a ∘ e ∘ Sum.inl) (derivativeLinear i (fromSmooth hd hc)) +
        c * ∑ p ∈ pairIndices (Fin (m+2)), wallSquare label (a ∘ e ∘ Sum.inl) p (fromSmooth hd hc))
    {u : Configuration (n+2) → trappedSubmodule (n+2)}
    (hu : (fun τ => (u τ).val.1) ∈ antisymmetric) :
    E₀ * bulkSquare label a (stateLinear (n+2) (u σ)) ≤
      (1/2 : ℝ) * ∑ i : Fin (m+2), bulkSquare label a (derivativeLinear (e (.inl i)) (u σ)) +
      c * ∑ p ∈ pairIndices (Fin (m+2)), wallSquare label a (liftedPair e p) (u σ) := by
  let D := trappedSubmodule (n+2)
  let LHS := fun (q : Configuration (n+2) → D) => E₀ * bulkSquare label a (stateLinear (n+2) (q σ))
  let RHS := fun (q : Configuration (n+2) → D) =>
    (1/2 : ℝ) * ∑ i : Fin (m+2), bulkSquare label a (derivativeLinear (e (.inl i)) (q σ)) +
    c * ∑ p ∈ pairIndices (Fin (m+2)), wallSquare label a (liftedPair e p) (q σ)
  have hC : IsClosed {q | LHS q ≤ RHS q} := by
    have hD (i : Fin (m+2)) : Continuous (fun q : Configuration (n+2) → D =>
        bulkSquare label a (derivativeLinear (e (.inl i)) (q σ))) :=
      (bulkSquare_continuous hlabel a).comp ((continuous_apply (e (.inl i))).comp
        (continuous_fst.comp (continuous_snd.comp
          (continuous_subtype_val.comp (continuous_apply σ)))))
    apply isClosed_le
    · exact continuous_const.mul ((bulkSquare_continuous hlabel a).comp
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_apply σ))))
    · exact (continuous_const.mul (continuous_finset_sum _ (fun i _ => hD i))).add
        (continuous_const.mul (continuous_finset_sum _ (fun p hp =>
          (wallSquare_continuous hlabel a
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,horder (Finset.mem_filter.mp hp).2⟩ :
              liftedPair e p ∈ pairIndices (Fin (n+2)))).comp (continuous_apply σ))))
  refine (closure_minimal ?_ hC) (graph_mem_closure hu)
  rintro q ⟨v,hd,hc,ha,rfl⟩
  exact lift_interacting_block_lower e label a (hd σ) (hc σ) c E₀ horder
    (fun y => h (slice e (v σ) y) (slice_smooth e (hd σ) y) (slice_compact e (hc σ) y)
      (fun i j hij hs x => slice_same_spin_exchange e ha σ hij hs x y))

end MaYang.CanonicalBoxLowerLift
