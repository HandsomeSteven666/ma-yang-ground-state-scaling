import MaYang.MinoritySlices

/-! Same-spin Hardy control on an arbitrary minority block of the
original weak graph, without setting unlike-spin traces to zero. -/
open MeasureTheory Set Filter
open scoped BigOperators
namespace MaYang.MinorityGraphHardy
open ManyBodyCoordinates MinoritySlices BoundedLtwoWeight
open FermionicSector PhysicalSpin TrappedGraphLinear CartesianWeakGraph
open SmoothTrappedTrial SpinSmoothDensity MollifierLtwo MinorityHardy

variable {m k N : ℕ}

noncomputable def weight (e : Fin m ⊕ Fin k ≃ Fin N) (ε : ℝ) (hε : 0<ε) :
    Ltwo N →L[ℝ] Ltwo N :=
  weightCLM (Real.continuous_sqrt.measurable.comp (restrictedWeight_measurable e ε))
    (show 0≤(m:ℝ)*ε⁻¹ by positivity)
    (fun z => GraphHardy.bound_sqrt ε hε ((join e).symm z).1)

theorem weight_norm_sq (e : Fin m ⊕ Fin k ≃ Fin N) (ε : ℝ) (hε : 0<ε) (u : Ltwo N) :
    ‖weight e ε hε u‖^2 = ∫ z, restrictedWeight e ε z*‖u z‖^2 := by
  unfold weight
  rw [weightCLM_norm_sq]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Function.comp_apply,Real.sq_sqrt (restrictedWeight_nonneg e ε _)]

noncomputable def blockKinetic (e : Fin m ⊕ Fin k ≃ Fin N) (u : trappedSubmodule N) : ℝ :=
  ∑ i : Fin m, ‖derivativeLinear (e (.inl i)) u‖^2

theorem blockKinetic_continuous (e : Fin m ⊕ Fin k ≃ Fin N) : Continuous (blockKinetic e) :=
  continuous_finset_sum _ fun i _ =>
    ((continuous_apply (e (.inl i))).comp (continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val))).norm.pow 2

theorem regularized (e : Fin (m+1) ⊕ Fin k ≃ Fin N) (ε : ℝ) (hε : 0<ε)
    (q : Configuration N → trappedSubmodule N)
    (hq : (fun σ => (q σ).val.1) ∈ antisymmetric)
    (σ : Configuration N) (hspin : ∀ i j : Fin (m+1), σ (e (.inl i))=σ (e (.inl j))) :
    (1/4)*‖weight e ε hε (stateLinear N (q σ))‖^2 ≤ blockKinetic e (q σ) := by
  have hW : Continuous (fun p : Configuration N → trappedSubmodule N =>
      (1/4:ℝ)*‖weight e ε hε (stateLinear N (p σ))‖^2) :=
    continuous_const.mul (((weight e ε hε).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).comp (continuous_apply σ))).norm.pow 2)
  have hK : Continuous (fun p : Configuration N → trappedSubmodule N => blockKinetic e (p σ)) :=
    (blockKinetic_continuous e).comp (continuous_apply σ)
  refine closure_minimal ?_ (isClosed_le hW hK) (graph_mem_closure hq)
  rintro p ⟨f,hf,hc,ha,rfl⟩
  change (1/4)*‖weight e ε hε (stateLinear N (fromSmooth (hf σ) (hc σ)))‖^2 ≤
    blockKinetic e (fromSmooth (hf σ) (hc σ))
  have hWeight : ‖weight e ε hε (stateLinear N (fromSmooth (hf σ) (hc σ)))‖^2 =
      ∫ z, restrictedWeight e ε z*‖f σ z‖^2 := by
    rw [weight_norm_sq]
    apply integral_congr_ae
    filter_upwards [fromSmooth_state_ae (hf σ) (hc σ)] with z hz
    change stateLinear N (fromSmooth (hf σ) (hc σ)) z = f σ z at hz
    rw [hz]
  have hkin : blockKinetic e (fromSmooth (hf σ) (hc σ)) =
      ∑ i : Fin (m+1), ∫ z, ‖RankShiftSmoothIntegrable.partialAt (f σ) (e (.inl i)) z‖^2 := by
    unfold blockKinetic
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_sq_integral]
    exact integral_congr_ae ((fromSmooth_derivative_ae (hf σ) (hc σ) (e (.inl i))).mono
      (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))
  rw [hWeight,hkin]
  apply smooth_restricted_regularized (hf σ) (hc σ) e _ ε hε
  intro i j hij z hz
  exact point_same_spin_wall_zero ha σ _ _
    (fun h => hij (Sum.inl.inj (e.injective h))) (hspin i j) z hz

private theorem weight_integrable (e : Fin m ⊕ Fin k ≃ Fin N) (ε : ℝ) (hε : 0<ε) (u : Ltwo N) :
    Integrable (fun z => restrictedWeight e ε z * ‖u z‖^2) := by
  apply ((Lp.memLp (weight e ε hε u)).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).congr
  unfold weight
  filter_upwards [weightCLM_ae _ _ _ u] with z hz
  rw [hz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [Function.comp_apply,Real.sq_sqrt (restrictedWeight_nonneg e ε _)]

theorem block_injective_ae (e : Fin m ⊕ Fin k ≃ Fin N) :
    ∀ᵐ z ∂(volume : Measure (Cartesian N)), Function.Injective ((join e).symm z).1 := by
  have hp := (join_volume e).symm (joinMeas e)
  have hF : ∀ᵐ p : Cartesian m × Cartesian k ∂(volume.prod volume),
      Function.Injective p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (MaYang.ae_injective_coordinates (I:=Fin m))
  exact hp.quasiMeasurePreserving.ae hF

/-- Singular Hardy bound within one genuine same-spin block of a
fermionic packet. No assumption on inter-spin contact. -/
theorem hardy (e : Fin (m+1) ⊕ Fin k ≃ Fin N)
    (q : Configuration N → trappedSubmodule N)
    (hq : (fun σ => (q σ).val.1) ∈ antisymmetric)
    (σ : Configuration N) (hspin : ∀ i j : Fin (m+1), σ (e (.inl i))=σ (e (.inl j))) :
    Integrable (fun z => orderedInverseSq ((join e).symm z).1*‖stateLinear N (q σ) z‖^2) ∧
    (1/4)*(∫ z, orderedInverseSq ((join e).symm z).1*‖stateLinear N (q σ) z‖^2) ≤
      blockKinetic e (q σ) := by
  apply regularized_to_hardy_of
    ((continuous_fst.comp (join e).symm.continuous).measurable) (block_injective_ae e)
    (Lp.memLp (stateLinear N (q σ))).aestronglyMeasurable
  · unfold blockKinetic
    positivity
  intro ε hε
  exact ⟨weight_integrable e ε hε _,by
    simpa only [weight_norm_sq] using regularized e ε hε q hq σ hspin⟩

end MaYang.MinorityGraphHardy
