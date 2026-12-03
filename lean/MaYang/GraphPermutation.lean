import MaYang.WeightInfimum
import MaYang.TrappedDensity

/-! Coordinate permutations on the actual weak trapped graph. -/
open Filter MeasureTheory Set
open scoped ContDiff Topology BigOperators
namespace MaYang.GraphPermutation
open ManyBodyCoordinates CartesianWeakGraph CartesianFormComplete FermionicSector
  TrappedGraphLinear TrappedDensity SmoothTrappedTrial
variable {N : ℕ}
local notation "P" => Equiv.Perm (Fin N)
local notation "X" => Cartesian N

noncomputable def permCL (τ : P) : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) τ

theorem permCL_apply (τ : P) (x : X) (i : Fin N) :
    permCL τ x i = x (τ.symm i) :=
  permCoordinates_apply τ x i

theorem permCL_single (τ : P) (i : Fin N) :
    permCL τ (Pi.single i (1:ℝ)) = Pi.single (τ i) 1 := by
  classical
  ext j
  rw [permCL_apply,Pi.single_apply,Pi.single_apply]
  have h : τ.symm j = i ↔ j = τ i := τ.symm_apply_eq
  simp [h]

theorem perm_mp (τ : P) : MeasurePreserving (permCoordinates τ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) τ

theorem pullback_ae (τ : P) (u : Ltwo N) :
    (⇑(permPullback τ u) : X → ℂ) =ᵐ[volume] fun x => u (permCoordinates τ x) :=
  Lp.coeFn_compMeasurePreserving u (perm_mp τ)

theorem permCoordinates_mul (π τ : P) (x : X) :
    permCoordinates π (permCoordinates τ x) = permCoordinates (π*τ) x := by
  funext i
  simp only [permCoordinates_apply]
  rfl

theorem pullback_mul (π τ : P) (u : Ltwo N) :
    permPullback τ (permPullback π u) = permPullback (π*τ) u := by
  apply Lp.ext
  filter_upwards [pullback_ae τ (permPullback π u),
    (perm_mp τ).quasiMeasurePreserving.ae_eq_comp (pullback_ae π u),
    pullback_ae (π*τ) u] with x h₁ h₂ h₃
  change (permPullback π u) (permCoordinates τ x) =
    u (permCoordinates π (permCoordinates τ x)) at h₂
  rw [h₁,h₂,h₃,permCoordinates_mul]

theorem pullback_one (u : Ltwo N) : permPullback (1 : P) u = u := by
  apply Lp.ext
  filter_upwards [pullback_ae (1:P) u] with x hx
  rw [hx,show permCoordinates (1:P) x = x by funext i; rw [permCoordinates_apply]; rfl]

noncomputable def raw (τ : P) (u : Space N) : Space N :=
  (permPullback τ u.1, fun k => permPullback τ (u.2.1 (τ k)),
    fun k => permPullback τ (u.2.2 (τ k)))

theorem raw_continuous (τ : P) : Continuous (raw τ) := by
  apply ((permPullback τ).continuous.comp continuous_fst).prodMk
  exact (continuous_pi fun i => (permPullback τ).continuous.comp
    ((continuous_apply (τ i)).comp (continuous_fst.comp continuous_snd))).prodMk
    (continuous_pi fun i => (permPullback τ).continuous.comp
    ((continuous_apply (τ i)).comp (continuous_snd.comp continuous_snd)))

theorem raw_of_smooth (τ : P) {f : X → ℂ} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    raw τ (fromSmooth hd hc).val =
      (fromSmooth (hd.comp (permCL τ).toContinuousLinearMap.contDiff)
        (hc.comp_isClosedEmbedding (permCL τ).toHomeomorph.isClosedEmbedding)).val := by
  let hD := hd.comp (permCL τ).toContinuousLinearMap.contDiff
  let hC := hc.comp_isClosedEmbedding (permCL τ).toHomeomorph.isClosedEmbedding
  apply Prod.ext
  · apply Lp.ext
    change (⇑(permPullback τ (stateLinear N (fromSmooth hd hc))) : X → ℂ)
      =ᵐ[volume] ⇑(stateLinear N (fromSmooth hD hC))
    exact (pullback_ae τ _).trans (((perm_mp τ).quasiMeasurePreserving.ae_eq_comp
      (fromSmooth_state_ae hd hc)).trans (fromSmooth_state_ae hD hC).symm)
  · apply Prod.ext
    · funext i
      apply Lp.ext
      change (⇑(permPullback τ (derivativeLinear (τ i) (fromSmooth hd hc))) : X → ℂ)
        =ᵐ[volume] ⇑(derivativeLinear i (fromSmooth hD hC))
      filter_upwards [pullback_ae τ (derivativeLinear (τ i) (fromSmooth hd hc)),
        (perm_mp τ).quasiMeasurePreserving.ae_eq_comp (fromSmooth_derivative_ae hd hc (τ i)),
        fromSmooth_derivative_ae hD hC i] with x h₁ h₂ h₃
      rw [h₁,h₃]
      change derivativeLinear (τ i) (fromSmooth hd hc) (permCoordinates τ x) = _ at h₂
      rw [h₂]
      have h := fderiv_comp x ((hd.differentiable (by norm_num)).differentiableAt
        (x := permCL τ x)) (permCL τ).toContinuousLinearMap.differentiableAt
      change fderiv ℝ f (permCL τ x) (Pi.single (τ i) 1) =
        fderiv ℝ (f ∘ (⇑(permCL τ) : X → X)) x (Pi.single i 1)
      rw [h,ContinuousLinearMap.comp_apply]
      have hcl : fderiv ℝ (⇑(permCL τ) : X → X) x = (permCL τ).toContinuousLinearMap :=
        (permCL τ).toContinuousLinearMap.fderiv
      rw [hcl]
      exact congrArg (fderiv ℝ f (permCL τ x)) (permCL_single τ i).symm
    · funext i
      apply Lp.ext
      change (⇑(permPullback τ (multiplierLinear (τ i) (fromSmooth hd hc))) : X → ℂ)
        =ᵐ[volume] ⇑(multiplierLinear i (fromSmooth hD hC))
      have h₄ := (fromSmooth hD hC).property.2 i
      have h₅ := (perm_mp τ).quasiMeasurePreserving.ae_eq_comp
        ((fromSmooth hd hc).property.2 (τ i))
      filter_upwards [pullback_ae τ (multiplierLinear (τ i) (fromSmooth hd hc)), h₄, h₅,
        (perm_mp τ).quasiMeasurePreserving.ae_eq_comp (fromSmooth_state_ae hd hc),
        fromSmooth_state_ae hD hC] with x h₁ h₄ h₅ h₆ h₇
      change multiplierLinear i (fromSmooth hD hC) x = x i • stateLinear N (fromSmooth hD hC) x at h₄
      change multiplierLinear (τ i) (fromSmooth hd hc) (permCoordinates τ x) =
        permCoordinates τ x (τ i) • stateLinear N (fromSmooth hd hc) (permCoordinates τ x) at h₅
      change stateLinear N (fromSmooth hd hc) (permCoordinates τ x) = f (permCoordinates τ x) at h₆
      rw [h₁,h₅,h₄,h₆,h₇,permCoordinates_apply,τ.symm_apply_apply]
      rfl

theorem raw_mem (τ : P) (u : trappedSubmodule N) : raw τ u.val ∈ trappedGraph N := by
  have hclosed : IsClosed {v : trappedSubmodule N | raw τ v.val ∈ trappedGraph N} :=
    (trapped_graph_closed N).preimage ((raw_continuous τ).comp continuous_subtype_val)
  have hs : smoothCore N ⊆ {v : trappedSubmodule N | raw τ v.val ∈ trappedGraph N} := by
    rintro v ⟨f,hd,hc,rfl⟩
    change raw τ (fromSmooth hd hc).val ∈ trappedGraph N
    rw [raw_of_smooth]
    exact (fromSmooth _ _).property
  exact (closure_minimal hs hclosed) (smoothCore_dense u)

noncomputable def act (τ : P) (u : trappedSubmodule N) : trappedSubmodule N :=
  ⟨raw τ u.val,raw_mem τ u⟩

theorem act_state (τ : P) (u : trappedSubmodule N) :
    stateLinear N (act τ u) = permPullback τ (stateLinear N u) := rfl

theorem act_mul (π τ : P) (u : trappedSubmodule N) :
    act τ (act π u) = act (π*τ) u := by
  apply stateLinear_injective N
  simp only [act_state,pullback_mul]

theorem act_one (u : trappedSubmodule N) : act (1:P) u = u := by
  apply stateLinear_injective N
  rw [act_state,pullback_one]

theorem act_smul (τ : P) (a : ℝ) (u : trappedSubmodule N) :
    act τ (a • u) = a • act τ u := by
  apply stateLinear_injective N
  simp only [act_state, LinearMap.map_smul, LinearIsometry.map_smul]

theorem act_norm (τ : P) (u : trappedSubmodule N) :
    ‖stateLinear N (act τ u)‖ = ‖stateLinear N u‖ :=
  (permPullback τ).norm_map _

theorem act_derivative (τ : P) (u : trappedSubmodule N) (i : Fin N) :
    derivativeLinear i (act τ u) = permPullback τ (derivativeLinear (τ i) u) := rfl

theorem act_multiplier (τ : P) (u : trappedSubmodule N) (i : Fin N) :
    multiplierLinear i (act τ u) = permPullback τ (multiplierLinear (τ i) u) := rfl

theorem sign_mul (π τ : P) : exchangeSign (π*τ) = exchangeSign π * exchangeSign τ := by
  unfold exchangeSign
  simp

noncomputable def signedAct (τ : P) (u : trappedSubmodule N) : trappedSubmodule N :=
  exchangeSign τ • act τ u

theorem signedAct_mul (π τ : P) (u : trappedSubmodule N) :
    signedAct τ (signedAct π u) = signedAct (π*τ) u := by
  rw [signedAct,signedAct,act_smul,act_mul,smul_smul,signedAct,sign_mul,mul_comm]

theorem signedAct_one (u : trappedSubmodule N) : signedAct (1:P) u = u := by
  simp [signedAct,act_one,exchangeSign]

theorem signedAct_mass (τ : P) (u : trappedSubmodule N) :
    ‖stateLinear N (signedAct τ u)‖ = ‖stateLinear N u‖ := by
  have h : |exchangeSign τ| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with H | H <;> simp [exchangeSign,H]
  rw [signedAct,map_smul,norm_smul,Real.norm_eq_abs,h,one_mul,act_norm]

end MaYang.GraphPermutation
