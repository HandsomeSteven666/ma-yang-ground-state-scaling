import MaYang.TrappedCompact
import MaYang.HilbertConvexTail
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-! A Hilbert relabeling of the existing physical packet coordinates. -/
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace MaYang.TrappedHilbert
open CartesianWeakGraph CartesianFormComplete TrappedGraphLinear

abbrev Code (N : ℕ) := Unit ⊕ (Fin N ⊕ Fin N)
noncomputable abbrev Packet (N : ℕ) (σ : Type*) := σ → Space N
noncomputable abbrev Ambient (N : ℕ) (σ : Type*) :=
  PiLp 2 (fun _ : σ × Code N => Ltwo N)

variable {N : ℕ} {σ : Type*} [Fintype σ]

theorem ambient_complete (N : ℕ) (σ : Type*) [Fintype σ] :
    CompleteSpace (Ambient N σ) := by
  let U : Ambient N σ ≃ᵤ ((σ × Code N) → Ltwo N) :=
    { toEquiv := WithLp.equiv 2 _
      uniformContinuous_toFun := PiLp.uniformContinuous_equiv 2 _
      uniformContinuous_invFun := PiLp.uniformContinuous_equiv_symm 2 _ }
  exact U.completeSpace_iff.2 inferInstance

noncomputable def flat (N : ℕ) (σ : Type*) [Fintype σ] :
    Packet N σ ≃L[ℝ] ((σ × Code N) → Ltwo N) where
  toFun p k := match k.2 with
    | .inl _ => (p k.1).1
    | .inr (.inl i) => (p k.1).2.1 i
    | .inr (.inr i) => (p k.1).2.2 i
  invFun f a :=
    (f (a,.inl ()), (fun i => f (a,.inr (.inl i))), (fun i => f (a,.inr (.inr i))))
  left_inv p := rfl
  right_inv f := by
    funext k
    rcases k with ⟨a,_ | i | i⟩ <;> rfl
  map_add' p q := by
    funext k
    rcases k with ⟨a,_ | i | i⟩ <;> rfl
  map_smul' c p := by
    funext k
    rcases k with ⟨a,_ | i | i⟩ <;> rfl
  continuous_toFun := by
    apply continuous_pi
    rintro ⟨a,_ | i | i⟩
    · exact continuous_fst.comp (continuous_apply a)
    · exact (continuous_apply i).comp (continuous_fst.comp
        (continuous_snd.comp (continuous_apply a)))
    · exact (continuous_apply i).comp (continuous_snd.comp
        (continuous_snd.comp (continuous_apply a)))
  continuous_invFun := by
    apply continuous_pi
    intro a
    exact (continuous_apply _).prodMk
      ((continuous_pi fun i => continuous_apply _).prodMk
        (continuous_pi fun i => continuous_apply _))

noncomputable def decode (N : ℕ) (σ : Type*) [Fintype σ] :
    Ambient N σ ≃L[ℝ] Packet N σ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : σ × Code N => Ltwo N)).trans (flat N σ).symm

noncomputable def statesCLM (N : ℕ) (σ : Type*) [Fintype σ] :
    Ambient N σ →L[ℝ] (σ → Ltwo N) where
  toFun u a := (decode N σ u a).1
  map_add' u v := by simp [map_add]; rfl
  map_smul' c u := by simp [map_smul]; rfl
  cont := continuous_pi fun a => continuous_fst.comp
    ((continuous_apply a).comp (decode N σ).continuous)

noncomputable def graph (N : ℕ) (σ : Type*) [Fintype σ] : Submodule ℝ (Ambient N σ) :=
  (Submodule.pi Set.univ (fun _ : σ => trappedSubmodule N)).comap (decode N σ).toLinearMap

theorem graph_closed (N : ℕ) (σ : Type*) [Fintype σ] :
    IsClosed (graph N σ : Set (Ambient N σ)) := by
  change IsClosed ((decode N σ) ⁻¹' ((Set.univ : Set σ).pi
    (fun _ => (trappedSubmodule N : Set (Space N)))))
  exact (isClosed_set_pi (fun _ _ => trappedSubmodule_closed N)).preimage (decode N σ).continuous

noncomputable def liftGraph (p : σ → trappedSubmodule N) : graph N σ :=
  ⟨(decode N σ).symm (fun a => (p a).val), by
    change (decode N σ) ((decode N σ).symm _) ∈
      Submodule.pi Set.univ (fun _ : σ => trappedSubmodule N)
    rw [(decode N σ).apply_symm_apply]
    exact fun a _ => (p a).property⟩

noncomputable def lowerGraph (u : graph N σ) (a : σ) : trappedSubmodule N :=
  ⟨decode N σ u.val a, u.property a (Set.mem_univ a)⟩

theorem lower_lift (p : σ → trappedSubmodule N) : lowerGraph (liftGraph p) = p := by
  funext a
  apply Subtype.ext
  change (decode N σ ((decode N σ).symm (fun a => (p a).val))) a = (p a).val
  rw [(decode N σ).apply_symm_apply]

theorem graph_complete (N : ℕ) (σ : Type*) [Fintype σ] :
    CompleteSpace (graph N σ) := by
  letI := ambient_complete N σ
  exact (graph_closed N σ).isComplete.completeSpace_coe

theorem ambient_norm_sq (u : Ambient N σ) :
    ‖u‖^2 = ∑ a : σ, (‖(decode N σ u a).1‖^2 +
      (∑ i, ‖(decode N σ u a).2.1 i‖^2) + ∑ i, ‖(decode N σ u a).2.2 i‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  change ‖(decode N σ u a).1‖^2 +
      ((∑ i, ‖(decode N σ u a).2.1 i‖^2) + ∑ i, ‖(decode N σ u a).2.2 i‖^2) = _
  ring


theorem decode_lift (p : σ → trappedSubmodule N) (a : σ) :
    decode N σ (liftGraph p).val a = (p a).val := by
  change (decode N σ ((decode N σ).symm (fun j => (p j).val))) a = (p a).val
  rw [(decode N σ).apply_symm_apply]

theorem states_lift (p : σ → trappedSubmodule N) :
    statesCLM N σ (liftGraph p).val = fun a => (p a).val.1 := by
  funext a
  change (decode N σ (liftGraph p).val a).1 = _
  rw [decode_lift]

/-- The derivative and trap slots with the state slot set to zero. -/
noncomputable def energyCLM (N : ℕ) (σ : Type*) [Fintype σ] :
    Ambient N σ →L[ℝ] Ambient N σ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : σ × Code N => Ltwo N)
  let shift : ((σ × Code N) → Ltwo N) →L[ℝ] ((σ × Code N) → Ltwo N) :=
    { toFun := fun v k => match k.2 with
        | .inl _ => 0
        | .inr _ => v k
      map_add' := by intro u v; ext ⟨a,k⟩; cases k <;> simp
      map_smul' := by intro c u; ext ⟨a,k⟩; cases k <;> simp
      cont := by
        apply continuous_pi
        rintro ⟨a,k⟩
        cases k
        · exact continuous_const
        · exact continuous_apply _ }
  exact e.symm.toContinuousLinearMap.comp (shift.comp e.toContinuousLinearMap)

theorem energy_norm_sq (u : Ambient N σ) :
    ‖energyCLM N σ u‖^2 = ∑ a : σ,
      ((∑ i, ‖(decode N σ u a).2.1 i‖^2) + ∑ i, ‖(decode N σ u a).2.2 i‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  change ‖(0 : Ltwo N)‖^2 +
      ((∑ i, ‖(decode N σ u a).2.1 i‖^2) + ∑ i, ‖(decode N σ u a).2.2 i‖^2) = _
  simp


noncomputable def graphStatesCLM (N : ℕ) (σ : Type*) [Fintype σ] :
    graph N σ →L[ℝ] (σ → Ltwo N) :=
  (statesCLM N σ).comp (graph N σ).subtypeL

noncomputable def graphEnergyCLM (N : ℕ) (σ : Type*) [Fintype σ] :
    graph N σ →L[ℝ] Ambient N σ :=
  (energyCLM N σ).comp (graph N σ).subtypeL

noncomputable def lowerCLM (N : ℕ) (σ : Type*) [Fintype σ] (a : σ) :
    graph N σ →L[ℝ] trappedSubmodule N where
  toFun u := lowerGraph u a
  map_add' u v := by apply Subtype.ext; change decode N σ (u.val+v.val) a = _; rw [map_add]; rfl
  map_smul' c u := by apply Subtype.ext; change decode N σ (c • u.val) a = _; rw [map_smul]; rfl
  cont := by
    apply Continuous.subtype_mk
    exact (continuous_apply a).comp ((decode N σ).continuous.comp continuous_subtype_val)

private theorem convex_norm_sq_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) (b : ℝ) :
    Convex ℝ {v | ‖A v‖^2 ≤ b} := by
  by_cases hb : 0 ≤ b
  · have he : {v | ‖A v‖^2 ≤ b} = A.toLinearMap ⁻¹' Metric.closedBall 0 (Real.sqrt b) := by
      ext v
      change ‖A v‖^2 ≤ b ↔ dist (A v) 0 ≤ Real.sqrt b
      rw [dist_eq_norm,sub_zero,← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        Real.sq_sqrt hb]
    rw [he]
    exact (convex_closedBall _ _).linear_preimage _
  · have he : {v | ‖A v‖^2 ≤ b} = ∅ := by
      ext v
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun h => hb ((sq_nonneg _).trans h)
    rw [he]
    exact convex_empty

open scoped Topology
open Filter HilbertConvexTail

theorem exists_graph_convex_limit (x : ℕ → graph N σ) {B : ℝ}
    (hb : ∀ n, ‖x n‖ ≤ B) {u : σ → Ltwo N}
    (hs : Tendsto (fun n => graphStatesCLM N σ (x n)) atTop (𝓝 u))
    {b : ℕ → ℝ} {L : ℝ} (ht : Tendsto b atTop (𝓝 L))
    (hn : ∀ n, ‖graphEnergyCLM N σ (x n)‖^2 ≤ b n) :
    ∃ z : graph N σ, (∀ n, z ∈ closedTail x n) ∧
      graphStatesCLM N σ z = u ∧ ‖graphEnergyCLM N σ z‖^2 ≤ L := by
  letI := graph_complete N σ
  obtain ⟨z,hz⟩ := exists_common_closedTail x hb
  refine ⟨z,hz,image_of_mem_all_tail hz (graphStatesCLM N σ) hs,?_⟩
  exact upper_of_mem_all_tail hz ((graphEnergyCLM N σ).continuous.norm.pow 2)
    (convex_norm_sq_le (graphEnergyCLM N σ)) ht hn

end MaYang.TrappedHilbert
