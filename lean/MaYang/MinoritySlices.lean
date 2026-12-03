import MaYang.GraphHardy
import MaYang.SpinSmoothDensity

/-! Split the original labeled coordinates into minority and spectator blocks,
with no Jacobian or replacement of physical derivatives. -/
open MeasureTheory Filter Set
open scoped ContDiff ENNReal
namespace MaYang.MinoritySlices
open ManyBodyCoordinates CartesianWeakGraph
open RankShiftSmoothIntegrable MinorityHardy RankShiftPointwise

variable {m k N : ℕ}

noncomputable def join (e : Fin m ⊕ Fin k ≃ Fin N) :
    (Cartesian m × Cartesian k) ≃L[ℝ] Cartesian N :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin m) (Fin k) (fun _ => ℝ)).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin N => ℝ) e)

noncomputable def joinMeas (e : Fin m ⊕ Fin k ≃ Fin N) :
    (Cartesian m × Cartesian k) ≃ᵐ Cartesian N :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) e)

theorem joinMeas_eq (e : Fin m ⊕ Fin k ≃ Fin N) (p : Cartesian m × Cartesian k) :
    joinMeas e p = join e p := rfl

theorem join_volume (e : Fin m ⊕ Fin k ≃ Fin N) :
    MeasurePreserving (joinMeas e)
      ((volume : Measure (Cartesian m)).prod (volume : Measure (Cartesian k))) volume := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin k => ℝ))
  exact h

theorem join_apply (e : Fin m ⊕ Fin k ≃ Fin N) (p : Cartesian m × Cartesian k) (a : Fin m ⊕ Fin k) :
    join e p (e a) = Sum.rec p.1 p.2 a := by
  change Equiv.piCongrLeft (fun _ : Fin N => ℝ) e
    ((Equiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => ℝ)).symm p) (e a) = _
  simp only [Equiv.piCongrLeft_apply_eq_cast,cast_eq,Equiv.symm_apply_apply,Equiv.sumPiEquivProdPi_symm_apply]

@[simp] theorem join_left (e : Fin m ⊕ Fin k ≃ Fin N) (p : Cartesian m × Cartesian k) (i : Fin m) :
    join e p (e (.inl i)) = p.1 i := join_apply e p (.inl i)

@[simp] theorem join_right (e : Fin m ⊕ Fin k ≃ Fin N) (p : Cartesian m × Cartesian k) (i : Fin k) :
    join e p (e (.inr i)) = p.2 i := join_apply e p (.inr i)

theorem join_single (e : Fin m ⊕ Fin k ≃ Fin N) (i : Fin m) :
    join e (Pi.single i 1,0) = Pi.single (e (.inl i)) 1 := by
  classical
  funext r
  obtain ⟨r,rfl⟩ := e.surjective r
  cases r with
  | inl j =>
    by_cases h : i=j
    · subst j; simp
    · have hh : e (.inl i) ≠ e (.inl j) := fun he => h (Sum.inl.inj (e.injective he))
      simp [Pi.single_eq_of_ne (Ne.symm h),Pi.single_eq_of_ne (Ne.symm hh)]
  | inr j =>
    have hh : e (.inr j) ≠ e (.inl i) := fun he => Sum.inr_ne_inl (e.injective he)
    simp [Pi.single_eq_of_ne hh]

noncomputable def slice (e : Fin m ⊕ Fin k ≃ Fin N)
    (u : Cartesian N → ℂ) (y : Cartesian k) (x : Cartesian m) : ℂ :=
  u (join e (x,y))

theorem slice_smooth (e : Fin m ⊕ Fin k ≃ Fin N) {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (y : Cartesian k) : ContDiff ℝ 1 (slice e u y) :=
  hu.comp ((join e).contDiff.comp (contDiff_id.prodMk contDiff_const))

theorem slice_compact (e : Fin m ⊕ Fin k ≃ Fin N) {u : Cartesian N → ℂ}
    (hu : HasCompactSupport u) (y : Cartesian k) : HasCompactSupport (slice e u y) := by
  let P : Cartesian N → Cartesian m := fun z => ((join e).symm z).1
  have hP : Continuous P := continuous_fst.comp (join e).symm.continuous
  have hK : IsCompact (P '' tsupport u) := hu.image hP
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  have hux : u (join e (x,y)) ≠ 0 := hx
  exact ⟨join e (x,y),subset_closure hux,by simp [P]⟩

theorem slice_partial (e : Fin m ⊕ Fin k ≃ Fin N) {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (y : Cartesian k) (x : Cartesian m) (i : Fin m) :
    partialAt (slice e u y) i x = partialAt u (e (.inl i)) (join e (x,y)) := by
  let L := (ContinuousLinearMap.id ℝ (Cartesian m)).prod
    (0 : Cartesian m →L[ℝ] Cartesian k)
  have hd : HasFDerivAt (fun t : Cartesian m => (t,y)) L x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hj := (join e).toContinuousLinearMap.hasFDerivAt.comp x hd
  have hf := ((hu.differentiable le_rfl (join e (x,y))).hasFDerivAt).comp x hj
  unfold partialAt
  rw [show fderiv ℝ (slice e u y) x = _ from hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change fderiv ℝ u (join e (x,y)) (join e (Pi.single i 1,0)) = _
  rw [join_single]

noncomputable def restrictedWeight (e : Fin m ⊕ Fin k ≃ Fin N) (ε : ℝ)
    (z : Cartesian N) : ℝ :=
  orderedInverseSq (RankShiftDrift.shifted ε ((join e).symm z).1)

theorem restrictedWeight_join (e : Fin m ⊕ Fin k ≃ Fin N) (ε : ℝ) (p : Cartesian m × Cartesian k) :
    restrictedWeight e ε (join e p) = orderedInverseSq (RankShiftDrift.shifted ε p.1) := by
  unfold restrictedWeight
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem restrictedWeight_nonneg (e : Fin m ⊕ Fin k ≃ Fin N) (ε : ℝ) (z : Cartesian N) :
    0 ≤ restrictedWeight e ε z := orderedInverseSq_nonneg _

theorem restrictedWeight_measurable (e : Fin m ⊕ Fin k ≃ Fin N) (ε : ℝ) :
    Measurable (restrictedWeight e ε) :=
  (weight_measurable ε).comp (continuous_fst.comp (join e).symm.continuous).measurable

theorem restrictedWeight_bound (e : Fin m ⊕ Fin k ≃ Fin N) (ε : ℝ) (hε : 0<ε) (z : Cartesian N) :
    restrictedWeight e ε z ≤ ((m:ℝ)*ε⁻¹)^2 := by
  have h := GraphHardy.bound_sqrt ε hε ((join e).symm z).1
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt (orderedInverseSq_nonneg _)] at hh

private theorem restricted_integrable {u : Cartesian N → ℂ}
    (hu : Integrable (fun z => ‖u z‖^2)) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N)
    (ε : ℝ) (hε : 0<ε) :
    Integrable (fun z => restrictedWeight e ε z * ‖u z‖^2) := by
  apply (hu.const_mul (((m:ℝ)*ε⁻¹)^2)).mono'
    ((restrictedWeight_measurable e ε).aestronglyMeasurable.mul hu.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (restrictedWeight_nonneg e ε x) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (restrictedWeight_bound e ε hε x) (sq_nonneg _)

theorem smooth_restricted_regularized {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (e : Fin (m+1) ⊕ Fin k ≃ Fin N)
    (hz : ∀ i j : Fin (m+1), i≠j → ∀ z, z (e (.inl i)) = z (e (.inl j)) → u z=0)
    (ε : ℝ) (hε : 0<ε) :
    (1/4)*(∫ z, restrictedWeight e ε z*‖u z‖^2) ≤
      ∑ i : Fin (m+1), ∫ z, ‖partialAt u (e (.inl i)) z‖^2 := by
  let A (z : Cartesian N) := restrictedWeight e ε z*‖u z‖^2
  let K (i : Fin (m+1)) (z : Cartesian N) := ‖partialAt u (e (.inl i)) z‖^2
  have hA : Integrable A := restricted_integrable
    ((hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hc.comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp))) e ε hε
  have hK (i : Fin (m+1)) : Integrable (K i) := by
    have h : Continuous (partialAt u (e (.inl i))) :=
      (hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
    exact (h.norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp))
  let J := joinMeas e
  have hJ := join_volume e
  have hAJ := (hJ.integrable_comp_emb J.measurableEmbedding).2 hA
  have hKJ (i : Fin (m+1)) := (hJ.integrable_comp_emb J.measurableEmbedding).2 (hK i)
  have hL (y : Cartesian k) :
      (1/4)*(∫ x : Cartesian (m+1), (A ∘ J) (x,y)) ≤
      ∑ i : Fin (m+1), ∫ x : Cartesian (m+1), (K i ∘ J) (x,y) := by
    have hy (i j : Fin (m+1)) (hij : i≠j) (x : Cartesian (m+1)) (hx : x i=x j) :
        slice e u y x = 0 := hz i j hij _ (by simpa using hx)
    have hs := smooth_regularized (slice_smooth e hu y) (slice_compact e hc y) hy ε hε
    simpa only [A,K,J,Function.comp_apply,joinMeas_eq,restrictedWeight_join,slice_partial e hu,slice]
      using hs
  have h := integral_mono_ae (hAJ.integral_prod_right.const_mul (1/4:ℝ))
    (integrable_finset_sum _ (fun i _ => (hKJ i).integral_prod_right)) (Eventually.of_forall hL)
  rw [integral_const_mul,← integral_prod_symm _ hAJ,
    integral_finset_sum _ (fun i _ => (hKJ i).integral_prod_right)] at h
  simp_rw [← integral_prod_symm _ (hKJ _)] at h
  have hKi (i : Fin (m+1)) : (∫ p, (K i ∘ J) p ∂(volume.prod volume)) = ∫ z, K i z :=
    hJ.integral_comp J.measurableEmbedding (K i)
  have hAi : (∫ p, (A ∘ J) p ∂(volume.prod volume)) = ∫ z, A z :=
    hJ.integral_comp J.measurableEmbedding A
  rw [hAi] at h
  exact h.trans_eq (Finset.sum_congr rfl (fun i _ => hKi i))

end MaYang.MinoritySlices
