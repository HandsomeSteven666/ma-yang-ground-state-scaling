import MaYang.BlockCoordinates
import MaYang.CrossWallSplit
import MaYang.MinorityGraphHardy

/-! Integrate the conditional estimate and absorb it using the actual
minority-only Hardy form. -/
open MeasureTheory Filter Set
open scoped BigOperators
namespace MaYang.AttractiveBlock
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear
open PhysicalSpin FermionicSector SpinSmoothDensity SmoothTrappedTrial
open MinoritySlices BlockCoordinates AttractiveMajority MollifierLtwo
open CrossWallSplit RankShiftSmoothIntegrable MinorityHardy

variable {n m k : ℕ}

theorem smoothGraph_antisym {N : ℕ} {f : Configuration N → Cartesian N → ℂ}
    (ha : pointAntisym f) (h₁ : ∀ σ, ContDiff ℝ 1 (f σ))
    (h₂ : ∀ σ, HasCompactSupport (f σ)) :
    (fun σ => (fromSmooth (h₁ σ) (h₂ σ)).val.1) ∈ antisymmetric := by
  let v := fun σ => (fromSmooth (h₁ σ) (h₂ σ)).val.1
  intro τ
  funext σ
  change exchange τ v σ = exchangeSign τ • v σ
  apply Lp.ext
  have hvol : MeasurePreserving (permCoordinates τ) :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) τ
  filter_upwards [exchange_apply_ae τ v σ,Lp.coeFn_smul (exchangeSign τ) (v σ),
    fromSmooth_state_ae (h₁ σ) (h₂ σ),
    hvol.quasiMeasurePreserving.ae_eq_comp
      (fromSmooth_state_ae (h₁ (σ ∘ τ.symm)) (h₂ (σ ∘ τ.symm)))] with x hE hS hx ht
  rw [hE,hS,Pi.smul_apply]
  have he : (fun i => x (τ.symm i)) = permCoordinates τ x :=
    (funext (permCoordinates_apply τ x)).symm
  rw [he]
  change v (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ • v σ x
  change v σ x = f σ x at hx
  change v (σ ∘ τ.symm) (permCoordinates τ x) = f (σ ∘ τ.symm) (permCoordinates τ x) at ht
  rw [ht,hx]
  exact ha τ σ x

private theorem same_swap_configuration {N : ℕ} (σ : Configuration N) (i j : Fin N)
    (h : σ i=σ j) : σ ∘ (Equiv.swap i j).symm = σ := by
  funext p
  by_cases h₁ : p=i
  · subst p; simp [h]
  by_cases h₂ : p=j
  · subst p; simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem slice_odd {U M N : ℕ} (e : Fin U ⊕ Fin M ≃ Fin N)
    {f : Configuration N → Cartesian N → ℂ} (ha : pointAntisym f)
    (σ : Configuration N) (hL : ∀ i, σ (e (.inl i)) = true)
    (y : Cartesian M) {v : Ltwo U} (hv : ⇑v =ᵐ[volume] slice e (f σ) y)
    (i j : Fin U) (hij : i≠j) :
    (fun x => v (permCoordinates (Equiv.swap i j) x)) =ᵐ[volume] (fun x => -v x) := by
  have hp : MeasurePreserving (permCoordinates (Equiv.swap i j)) :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin U => ℝ) (Equiv.swap i j)
  filter_upwards [hp.quasiMeasurePreserving.ae_eq_comp hv,hv] with x h1 h2
  change v (permCoordinates (Equiv.swap i j) x) = slice e (f σ) y (permCoordinates (Equiv.swap i j) x) at h1
  rw [h1,h2]
  unfold slice
  rw [join_swap_left]
  let t := Equiv.swap (e (.inl i)) (e (.inl j))
  have ht : exchangeSign t = -1 := by
    unfold t exchangeSign
    rw [Equiv.Perm.sign_swap (fun he => hij (Sum.inl.inj (e.injective he)))]
    norm_num
  have he := ha t σ (join e (x,y))
  rw [show σ ∘ t.symm=σ from same_swap_configuration σ _ _ ((hL i).trans (hL j).symm),
    ht,neg_one_smul] at he
  exact he

theorem integral_join {U M N : ℕ} (e : Fin U ⊕ Fin M ≃ Fin N) {F : Cartesian N → ℝ}
    (hf : Integrable F) :
    Integrable (fun y : Cartesian M => ∫ x : Cartesian U, F (join e (x,y))) ∧
    (∫ y : Cartesian M, ∫ x : Cartesian U, F (join e (x,y))) = ∫ z, F z := by
  let J := joinMeas e
  have hJ := join_volume e
  have hi := (hJ.integrable_comp_emb J.measurableEmbedding).2 hf
  refine ⟨hi.integral_prod_right,?_⟩
  exact (integral_prod_symm (F ∘ J) hi).symm.trans (hJ.integral_comp J.measurableEmbedding F)

private theorem derivative_mass_int {N : ℕ} {u : Cartesian N → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (i : Fin N) :
    Integrable (fun z => ‖partialAt u i z‖^2) := by
  have h : Continuous (partialAt u i) :=
    (hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  exact (h.norm.pow 2).integrable_of_hasCompactSupport
    ((hc.fderiv_apply ℝ _).comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp))

private theorem derivative_mass_eq {N : ℕ} {u : Cartesian N → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (i : Fin N) :
    ‖derivativeLinear i (fromSmooth hu hc)‖^2 = ∫ z, ‖partialAt u i z‖^2 := by
  rw [norm_sq_integral]
  exact integral_congr_ae ((fromSmooth_derivative_ae hu hc i).mono
    (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))

set_option maxHeartbeats 800000 in
/-- Smooth fixed spin component with at least one minority site and two
majority labels. The estimate uses exactly the original graph energies. -/
theorem smooth_component_lower (e : Fin (m+2) ⊕ Fin (k+1) ≃ Fin (n+2))
    {f : Configuration (n+2) → Cartesian (n+2) → ℂ} (ha : pointAntisym f)
    (h₁ : ∀ σ, ContDiff ℝ 1 (f σ)) (h₂ : ∀ σ, HasCompactSupport (f σ))
    (σ : Configuration (n+2))
    (hL : ∀ i, σ (e (.inl i)) = true) (hR : ∀ j, σ (e (.inr j)) = false)
    {a α β : ℝ} (ha0 : 0<a) (hα : 0<α) (hβ : 0<β) :
    let u := fromSmooth (h₁ σ) (h₂ σ)
    (α/2)*(∑ i : Fin (m+2), ‖derivativeLinear (e (.inl i)) u‖^2) +
      (β/2)*(∑ j : Fin (k+1), ‖derivativeLinear (e (.inr j)) u‖^2) -
      a*(∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), ‖CartesianTraceLinear.traceLinear p u‖^2) ≥
      -((2/3)*(k+1:ℝ)*a^2/α+(k:ℝ)*(4*a^2/β))*‖stateLinear (n+2) u‖^2 := by
  dsimp only
  let u := fromSmooth (h₁ σ) (h₂ σ)
  let p := fun τ => fromSmooth (h₁ τ) (h₂ τ)
  let C := (2/3)*(k+1:ℝ)*a^2/α+(k:ℝ)*(4*a^2/β)
  let e' := (Equiv.sumComm (Fin (k+1)) (Fin (m+2))).trans e
  let M (z : Cartesian (n+2)) := ‖f σ z‖^2
  let A (z : Cartesian (n+2)) := orderedInverseSq ((join e).symm z).2
  let K (i : Fin (m+2)) (z : Cartesian (n+2)) := ‖partialAt (f σ) (e (.inl i)) z‖^2
  let G (y : Cartesian (k+1)) := ∫ x : Cartesian (m+2), M (join e (x,y))
  let D (y : Cartesian (k+1)) := ∑ j : Fin (k+1), ∑ i : Fin (m+2), siteD (slice e (f σ) y) i (y j)
  let B (y : Cartesian (k+1)) := ∑ i : Fin (m+2), ∫ x : Cartesian (m+2), K i (join e (x,y))
  have hM : Integrable M :=
    (((h₁ σ).continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((h₂ σ).comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp)))
  have hK (i : Fin (m+2)) : Integrable (K i) := derivative_mass_int (h₁ σ) (h₂ σ) _
  have hH := MinorityGraphHardy.hardy e' p (smoothGraph_antisym ha h₁ h₂) σ
    (fun i j => (hR i).trans (hR j).symm)
  have hH' : Integrable (fun z => A z*‖stateLinear (n+2) u z‖^2) ∧
      (1/4)*(∫ z, A z*‖stateLinear (n+2) u z‖^2) ≤
        ∑ j : Fin (k+1), ‖derivativeLinear (e (.inr j)) u‖^2 := by
    have hh (z : Cartesian (n+2)) : ((join e').symm z).1 = ((join e).symm z).2 :=
      swapped_block_left e z
    simp only [hh] at hH
    exact hH
  have hAE : (fun z => A z*‖stateLinear (n+2) u z‖^2) =ᵐ[volume] (fun z => A z*M z) := by
    filter_upwards [fromSmooth_state_ae (h₁ σ) (h₂ σ)] with z hz
    change stateLinear (n+2) u z = f σ z at hz
    rw [hz]
  have hAM : Integrable (fun z => A z*M z) := hH'.1.congr hAE
  have hAM' := hH'.2
  rw [integral_congr_ae hAE] at hAM'
  have hG := integral_join e hM
  have hG2 := integral_join e hAM
  have hfactors (y : Cartesian (k+1)) :
      (∫ x : Cartesian (m+2), A (join e (x,y))*M (join e (x,y))) =
        orderedInverseSq y*G y := by
    simp only [A,ContinuousLinearEquiv.symm_apply_apply,G,integral_const_mul]
  have hIG2 : Integrable (fun y => orderedInverseSq y*G y) := by simpa only [hfactors] using hG2.1
  have hIntG2 : (∫ y, orderedInverseSq y*G y) = ∫ z, A z*M z := by
    simpa only [hfactors] using hG2.2
  have hD : Integrable D :=
    integrable_finset_sum _ (fun j _ => integrable_finset_sum _
      (fun i _ => cross_wall_integrable e i j (h₁ σ).continuous (h₂ σ)))
  have hB : Integrable B :=
    integrable_finset_sum _ (fun i _ => (integral_join e (hK i)).1)
  have H : ∀ᵐ y : Cartesian (k+1) ∂volume,
      -(C*G y+(β/8)*(orderedInverseSq y*G y)) ≤ (α/2)*B y-a*D y := by
    filter_upwards [MaYang.ae_injective_coordinates (I:=Fin (k+1))] with y hy
    have hs := slice_smooth e (h₁ σ) y
    have hc := slice_compact e (h₂ σ) y
    let v := (fromSmooth hs hc).val.1
    have hv : ⇑v =ᵐ[volume] slice e (f σ) y := fromSmooth_state_ae hs hc
    have hm : ‖v‖^2 = G y := by
      rw [norm_sq_integral]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
      rfl
    have Hloc := smooth_all_sites_lower hs hc v hv
      (fun i j hij => slice_odd e ha σ hL y hv i j hij) y hy ha0 hα hβ
    rw [hm] at Hloc
    simp only [slice_partial e (h₁ σ)] at Hloc
    change -(C*G y+(β/8)*(orderedInverseSq y*G y)) ≤ (α/2)*B y-a*D y
    rw [show -(C*G y+(β/8)*(orderedInverseSq y*G y)) =
      -((2/3)*(k+1:ℝ)*a^2/α+(β/8)*orderedInverseSq y+(k:ℝ)*(4*a^2/β))*G y by dsimp [C]; ring]
    exact Hloc
  have hi := integral_mono_ae
    (((hG.1.const_mul C).add (hIG2.const_mul (β/8))).neg)
    ((hB.const_mul (α/2)).sub (hD.const_mul a)) H
  simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply] at hi
  rw [integral_neg,integral_add (hG.1.const_mul C) (hIG2.const_mul (β/8)),
    integral_sub (hB.const_mul (α/2)) (hD.const_mul a),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    hG.2,hIntG2] at hi
  have hDint : (∫ y, D y) =
      ∑ r ∈ PairAccounting.pairIndices (Fin (n+2)), ‖CartesianTraceLinear.traceLinear r u‖^2 := by
    unfold D
    rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _
      (fun i _ => cross_wall_integrable e i j (h₁ σ).continuous (h₂ σ)))]
    have hh (j : Fin (k+1)) :
        (∫ y : Cartesian (k+1), ∑ i : Fin (m+2), siteD (slice e (f σ) y) i (y j)) =
          ∑ i : Fin (m+2), ∫ y : Cartesian (k+1), siteD (slice e (f σ) y) i (y j) :=
      integral_finset_sum _ (fun i _ => cross_wall_integrable e i j (h₁ σ).continuous (h₂ σ))
    simp_rw [hh]
    exact cross_contact_sum_eq e ha σ hL hR (h₁ σ) (h₂ σ)
  have hBint : (∫ y, B y) = ∑ i : Fin (m+2), ‖derivativeLinear (e (.inl i)) u‖^2 := by
    unfold B
    rw [integral_finset_sum _ (fun i _ => (integral_join e (hK i)).1)]
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_join e (hK i)).2.trans (derivative_mass_eq (h₁ σ) (h₂ σ) _).symm
  have hMass : (∫ z, M z) = ‖stateLinear (n+2) u‖^2 := by
    rw [norm_sq_integral]
    exact (integral_congr_ae ((fromSmooth_state_ae (h₁ σ) (h₂ σ)).mono
      (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))).symm
  rw [hDint,hBint,hMass] at hi
  have hmin := mul_le_mul_of_nonneg_left hAM' (by positivity : 0≤β/2)
  change -C*‖stateLinear (n+2) u‖^2 ≤ _
  nlinarith only [hi,hmin]

end MaYang.AttractiveBlock
