import MaYang.NeumannGraphLower
import MaYang.BlockCoordinates
import MaYang.AttractiveStability

/-! A Neumann free lower bound for the two spin blocks of the original
fermionic packet on a common rectangular box. -/
open MeasureTheory Set Filter
open scoped BigOperators
namespace MaYang.NeumannSpinBlocks
open ManyBodyCoordinates MinoritySlices BlockCoordinates NeumannGatedLower
  NeumannSmoothLower RankShiftSmoothIntegrable NeumannGrandPotential

theorem join_boxVolume {m k N : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N) (L : ℝ) :
    MeasurePreserving (joinMeas e) ((boxVolume L m).prod (boxVolume L k)) (boxVolume L N) := by
  let B (n : ℕ) : Set (Cartesian n) := (Set.univ : Set (Fin n)).pi fun _ => Icc 0 L
  have hb (n : ℕ) : boxVolume L n = volume.restrict (B n) := boxVolume_eq_restrict L n
  refine ⟨(joinMeas e).measurable, ?_⟩
  simp only [hb]
  rw [Measure.prod_restrict]
  have hpre : joinMeas e ⁻¹' B N = B m ×ˢ B k := by
    ext x
    change (∀ i ∈ (Set.univ : Set (Fin N)), joinMeas e x i ∈ Icc 0 L) ↔
      ((∀ i ∈ (Set.univ : Set (Fin m)), x.1 i ∈ Icc 0 L) ∧
        (∀ j ∈ (Set.univ : Set (Fin k)), x.2 j ∈ Icc 0 L))
    simp only [Set.mem_univ, true_implies, joinMeas_eq]
    constructor
    · intro H
      exact ⟨fun i => by simpa using H (e (.inl i)), fun j => by simpa using H (e (.inr j))⟩
    · rintro ⟨Hl,Hr⟩ i
      obtain ⟨a,rfl⟩ := e.surjective i
      cases a with
      | inl j => simpa using Hl j
      | inr j => simpa using Hr j
  rw [← hpre, ← (joinMeas e).restrict_map, (join_volume e).map_eq]

theorem smooth_left_lower {m k N : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N)
    {L : ℝ} (hL : 0 < L) {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hz : ∀ i j : Fin m, i ≠ j → ∀ x, x (e (.inl i)) = x (e (.inl j)) → u x = 0) :
    neumannCost (boxCoeff L) m * (∫ x, ‖u x‖^2 ∂boxVolume L N) ≤
      (1/2:ℝ) * ∑ i : Fin m, ∫ x, ‖partialAt u (e (.inl i)) x‖^2 ∂boxVolume L N := by
  let A (x : Cartesian N) : ℝ := ‖u x‖^2
  let K (i : Fin m) (x : Cartesian N) : ℝ := ‖partialAt u (e (.inl i)) x‖^2
  let J := joinMeas e
  let μ := boxVolume L m
  let ν := boxVolume L k
  letI : SigmaFinite μ := by dsimp [μ,boxVolume]; infer_instance
  letI : SigmaFinite ν := by dsimp [ν,boxVolume]; infer_instance
  have hJ := join_boxVolume e L
  have hA := (hJ.integrable_comp_emb J.measurableEmbedding).2
    (boxVolume_integrable_of_continuous (L := L) (hu.continuous.norm.pow 2))
  have hK (i : Fin m) : Integrable (K i ∘ J) (μ.prod ν) := by
    apply (hJ.integrable_comp_emb J.measurableEmbedding).2
    apply boxVolume_integrable_of_continuous
    have hC : Continuous (partialAt u (e (.inl i))) :=
      (hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
    exact hC.norm.pow 2
  have H (y : Cartesian k) :
      neumannCost (boxCoeff L) m * (∫ x : Cartesian m, (A ∘ J) (x,y) ∂μ) ≤
        (1/2:ℝ) * ∑ i : Fin m, ∫ x : Cartesian m, (K i ∘ J) (x,y) ∂μ := by
    have hz' (i j : Fin m) (hij : i≠j) (x : Cartesian m) (hx : x i=x j) :
        slice e u y x = 0 := hz i j hij _ (by simpa using hx)
    have H' := smooth_kinetic_lower_all hL (slice_smooth e hu y) (slice_compact e hc y) hz'
    simpa only [A,K,J,Function.comp_apply,joinMeas_eq,slice_partial e hu,MinoritySlices.slice] using H'
  have h := integral_mono_ae (hA.integral_prod_right.const_mul (neumannCost (boxCoeff L) m))
    ((integrable_finset_sum Finset.univ (fun i _ => (hK i).integral_prod_right)).const_mul (1/2:ℝ))
    (Eventually.of_forall H)
  rw [integral_const_mul, integral_const_mul, ← integral_prod_symm _ hA,
    integral_finset_sum _ (fun i _ => (hK i).integral_prod_right)] at h
  simp_rw [← integral_prod_symm _ (hK _)] at h
  have hAi : (∫ p, (A ∘ J) p ∂μ.prod ν) = ∫ z, A z ∂boxVolume L N :=
    hJ.integral_comp J.measurableEmbedding A
  have hKi (i : Fin m) : (∫ p, (K i ∘ J) p ∂μ.prod ν) = ∫ z, K i z ∂boxVolume L N :=
    hJ.integral_comp J.measurableEmbedding (K i)
  rw [hAi] at h
  simpa only [A,K,hKi] using h

open NeumannGraphLower TrappedGraphLinear CartesianWeakGraph SmoothTrappedTrial
  PhysicalSpin FermionicSector SpinWeights

/-- The lower bound for one arbitrary same-spin block extends to the actual
weak fermionic graph. Both other-spin occupancy and box exterior data are free. -/
theorem sameSpin_block_lower {m k N : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N)
    {L : ℝ} (hL : 0 < L) {p : Configuration N → trappedSubmodule N}
    (hp : (fun σ => (p σ).val.1) ∈ antisymmetric)
    (σ : Configuration N) (hσ : ∀ i j : Fin m, σ (e (.inl i))=σ (e (.inl j))) :
    neumannCost (boxCoeff L) m * boxMass L (stateLinear N (p σ)) ≤
      (1/2:ℝ) * ∑ i : Fin m, boxMass L (derivativeLinear (e (.inl i)) (p σ)) := by
  have hcM : Continuous (fun q : Configuration N → trappedSubmodule N =>
      boxMass L (stateLinear N (q σ))) :=
    (boxMass_continuous L).comp (continuous_fst.comp (continuous_subtype_val.comp (continuous_apply σ)))
  have hcK (i : Fin m) : Continuous (fun q : Configuration N → trappedSubmodule N =>
      boxMass L (derivativeLinear (e (.inl i)) (q σ))) :=
    (boxMass_continuous L).comp ((continuous_apply (e (.inl i))).comp
      (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_apply σ)))))
  have hC : IsClosed {q : Configuration N → trappedSubmodule N |
      neumannCost (boxCoeff L) m * boxMass L (stateLinear N (q σ)) ≤
      (1/2:ℝ) * ∑ i : Fin m, boxMass L (derivativeLinear (e (.inl i)) (q σ))} :=
    isClosed_le (continuous_const.mul hcM)
      (continuous_const.mul (continuous_finset_sum Finset.univ (fun i _ => hcK i)))
  refine closure_minimal ?_ hC (SpinSmoothDensity.graph_mem_closure hp)
  rintro q ⟨f, hf, hc, ha, rfl⟩
  have hm : boxVolume L N ≤ volume := by rw [boxVolume_eq_restrict]; exact Measure.restrict_le_self
  have to_box {a b : Cartesian N → ℂ} (h : a =ᵐ[volume] b) :
      (∫ x, ‖a x‖^2 ∂boxVolume L N) = ∫ x, ‖b x‖^2 ∂boxVolume L N := by
    have H : a =ᵐ[boxVolume L N] b := ae_mono hm h
    exact integral_congr_ae (H.mono (fun _ hz => congrArg (fun z : ℂ => ‖z‖^2) hz))
  change neumannCost (boxCoeff L) m * boxMass L (stateLinear N (fromSmooth (hf σ) (hc σ))) ≤
    (1/2:ℝ) * ∑ i : Fin m, boxMass L (derivativeLinear (e (.inl i)) (fromSmooth (hf σ) (hc σ)))
  unfold boxMass
  rw [to_box (fromSmooth_state_ae (hf σ) (hc σ))]
  simp_rw [to_box (fromSmooth_derivative_ae (hf σ) (hc σ) _)]
  apply smooth_left_lower e hL (hf σ) (hc σ)
  intro i j hij x hx
  exact SpinSmoothDensity.point_same_spin_wall_zero ha σ _ _
    (fun hj => hij (Sum.inl.inj (e.injective hj))) (hσ i j) x hx

/-- Both occupancies are those in the original spin configuration. The
one-box kinetic lower bound adds their two filling costs. -/
theorem spin_component_lower {N : ℕ} {L : ℝ} (hL : 0 < L)
    {p : Configuration N → trappedSubmodule N}
    (hp : (fun σ => (p σ).val.1) ∈ antisymmetric) (σ : Configuration N) :
    (neumannCost (boxCoeff L) (N-downCount σ) + neumannCost (boxCoeff L) (downCount σ)) *
        boxMass L (stateLinear N (p σ)) ≤
      (1/2:ℝ) * ∑ i : Fin N, boxMass L (derivativeLinear i (p σ)) := by
  obtain ⟨e,hL',hR'⟩ := AttractiveStability.spin_partition σ rfl rfl
  let e' := (Equiv.sumComm (Fin (downCount σ)) (Fin (N-downCount σ))).trans e
  have h₁ := sameSpin_block_lower e hL hp σ (fun i j => (hL' i).trans (hL' j).symm)
  have h₂ := sameSpin_block_lower e' hL hp σ (fun i j =>
    (hR' i).trans (hR' j).symm)
  have hh : (∑ i : Fin (N-downCount σ), boxMass L (derivativeLinear (e (.inl i)) (p σ))) +
      (∑ i : Fin (downCount σ), boxMass L (derivativeLinear (e' (.inl i)) (p σ))) =
      ∑ i : Fin N, boxMass L (derivativeLinear i (p σ)) := by
    rw [← Equiv.sum_comp e (fun i => boxMass L (derivativeLinear i (p σ))), Fintype.sum_sum_type]
    rfl
  have H := add_le_add h₁ h₂
  rw [← add_mul, ← mul_add, hh] at H
  exact H


/-- Grand-potential lower bound on the actual box kinetic energy, with
explicit finite-size errors for the two separate component occupancies. -/
theorem spin_component_grand_lower {N : ℕ} {L : ℝ} (hL : 0 < L)
    {p : Configuration N → trappedSubmodule N}
    (hp : (fun σ => (p σ).val.1) ∈ antisymmetric) (σ : Configuration N)
    (aUp aDown : ℝ) :
    (aUp * ((N-downCount σ : ℕ) : ℝ) + aDown * (downCount σ : ℝ) -
      L*(continuumPressure aUp + continuumPressure aDown) - (max 0 aUp + max 0 aDown)) *
        boxMass L (stateLinear N (p σ)) ≤
      (1/2:ℝ) * ∑ i : Fin N, boxMass L (derivativeLinear i (p σ)) := by
  have hU := box_grand_lower aUp L hL (N-downCount σ)
  have hD := box_grand_lower aDown L hL (downCount σ)
  have hM : 0 ≤ boxMass L (stateLinear N (p σ)) :=
    integral_nonneg (fun _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right (by linarith only [hU, hD]) hM).trans
    (spin_component_lower hL hp σ)

end MaYang.NeumannSpinBlocks
