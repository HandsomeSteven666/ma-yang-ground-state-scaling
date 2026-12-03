import MaYang.RankShiftPartition

/-! Integrability of the actual smooth-form drift factors. -/
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace
namespace MaYang.RankShiftSmoothIntegrable
open ManyBodyCoordinates RankShiftPointwise RankShiftDrift

private theorem integrable_mul_of_local_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B f : X → ℝ} (hB : Measurable B) (hf : Integrable f μ)
    {C : ℝ} (hC : ∀ x, f x ≠ 0 → |B x| ≤ C) :
    Integrable (fun x => B x * f x) μ := by
  apply (hf.norm.const_mul C).mono'
  · exact hB.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards with x
    change ‖B x * f x‖ ≤ C * ‖f x‖
    by_cases h : f x = 0
    · simp [h]
    · rw [norm_mul,Real.norm_eq_abs (B x)]
      exact mul_le_mul_of_nonneg_right (hC x h) (norm_nonneg _)

noncomputable local instance : InnerProductSpace ℝ ℂ :=
  InnerProductSpace.rclikeToReal ℂ ℂ

variable {N : ℕ}

noncomputable def partialAt (u : Cartesian N → ℂ) (i : Fin N) (x : Cartesian N) : ℂ :=
  fderiv ℝ u x (Pi.single i 1)

noncomputable def crossTerm (u : Cartesian N → ℂ) (i : Fin N) (x : Cartesian N) : ℝ :=
  2*⟪partialAt u i x,u x⟫_ℝ

noncomputable def bodyA (e α : ℝ) (u : Cartesian N → ℂ) (i : Fin N)
    (x : Cartesian N) : ℝ :=
  (scaledDiag α (shifted e x) i-(scaledDrift α (shifted e x) i)^2)*‖u x‖^2

noncomputable def bodyD (e α : ℝ) (u : Cartesian N → ℂ) (i : Fin N)
    (x : Cartesian N) : ℝ :=
  scaledDiag α (shifted e x) i*‖u x‖^2+scaledDrift α (shifted e x) i*crossTerm u i x

private theorem drift_bound_on_tsupport (e α : ℝ) (he : 0<e) {u : Cartesian N → ℂ}
    (hc : HasCompactSupport u) (i : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ tsupport u, |scaledDrift α (shifted e x) i| ≤ C := by
  obtain ⟨b,hb⟩ := hc.bddAbove_image (continuous_apply i).abs.continuousOn
  refine ⟨|α| * (max b 0+e*(N:ℝ))+(N:ℝ)*e⁻¹,by positivity,?_⟩
  intro x hx
  have h : |x i| ≤ b := hb (mem_image_of_mem (fun x => |x i|) hx)
  exact (abs_scaled_shifted_drift_le α e he x i).trans (by gcongr; exact h.trans (le_max_left _ _))

theorem integrable_bodyA (e α : ℝ) (he : 0<e) {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (i : Fin N) :
    Integrable (bodyA e α u i) := by
  obtain ⟨C,hC,hbound⟩ := drift_bound_on_tsupport e α he hc i
  have hu2 : Integrable (fun x => ‖u x‖^2) :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hc.comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp))
  apply integrable_mul_of_local_bound (C := |α|+(N:ℝ)*(e⁻¹)^2+C^2)
    ((measurable_scaledDiag e α i).sub ((measurable_scaled_shifted_drift e α i).pow_const 2)) hu2
  intro x hx
  have hxu : u x ≠ 0 := fun h => hx (by simp [h])
  have hb := hbound x (subset_closure hxu)
  refine (abs_sub _ _).trans (add_le_add (abs_scaledDiag_le e α he x i) ?_)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hb _

theorem integrable_bodyD (e α : ℝ) (he : 0<e) {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (i : Fin N) :
    Integrable (bodyD e α u i) := by
  obtain ⟨C,hC,hbound⟩ := drift_bound_on_tsupport e α he hc i
  have hU : Integrable (fun x => ‖u x‖^2) :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hc.comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp))
  have hd : Continuous (partialAt u i) :=
    (hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  have hcross : Continuous (crossTerm u i) :=
    continuous_const.mul (hd.inner hu.continuous)
  have hS : HasCompactSupport (crossTerm u i) := by
    apply hc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply subset_closure
    intro h
    exact hx (by simp [crossTerm,h])
  have hD := integrable_mul_of_local_bound (measurable_scaledDiag e α i) hU
    (fun x _ => abs_scaledDiag_le e α he x i)
  have hE := integrable_mul_of_local_bound (μ := volume) (measurable_scaled_shifted_drift e α i)
    (hcross.integrable_of_hasCompactSupport hS) (fun x hx =>
      hbound x (subset_closure (fun h => hx (by simp [crossTerm,h]))))
  exact hD.add hE

private theorem compact_line {m : ℕ} {u : Cartesian (m+1) → ℂ}
    (hc : HasCompactSupport u) (i : Fin (m+1)) (z : Cartesian m) :
    HasCompactSupport (fun t : ℝ => u (i.insertNth t z)) := by
  let P : Cartesian (m+1) → ℝ := fun x => x i
  have h := hc.image (continuous_apply i)
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  intro t ht
  exact ⟨i.insertNth t z,subset_closure ht,by simp [P]⟩

theorem integrable_wall_eval {m : ℕ} {u : Cartesian (m+1) → ℂ}
    (hu : Continuous u) (hc : HasCompactSupport u) (i : Fin (m+1)) (j : Fin m) :
    Integrable (fun z : Cartesian m => ‖u (i.insertNth (z j) z)‖^2) := by
  let P : Cartesian (m+1) → Cartesian m := fun x => i.removeNth x
  have hP : Continuous P := continuous_pi fun k => continuous_apply (i.succAbove k)
  let E : Cartesian m → Cartesian (m+1) := fun z => i.insertNth (z j) z
  have hE : Continuous E := by
    apply continuous_pi
    intro k
    refine i.succAboveCases ?_ (fun l => ?_) k
    · simpa [E] using (continuous_apply j : Continuous (fun z : Cartesian m => z j))
    · simpa [E] using (continuous_apply l : Continuous (fun z : Cartesian m => z l))
  have H := hc.image hP
  have hsup : HasCompactSupport (fun z => ‖u (E z)‖^2) := by
    apply H.of_isClosed_subset isClosed_closure
    apply closure_minimal _ H.isClosed
    intro z hz
    have hn : u (E z) ≠ 0 := fun h => hz (by simp [h])
    exact ⟨E z,subset_closure hn,by simp [E,P]⟩
  exact ((hu.comp hE).norm.pow 2).integrable_of_hasCompactSupport hsup

noncomputable def bodyAWeighted (e α w : ℝ) (u : Cartesian N → ℂ) (i : Fin N)
    (x : Cartesian N) : ℝ :=
  (w*scaledDiag α (shifted e x) i-(w*scaledDrift α (shifted e x) i)^2)*‖u x‖^2

theorem integrable_bodyAWeighted (e α w : ℝ) (he : 0<e) {u : Cartesian N → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (i : Fin N) :
    Integrable (bodyAWeighted e α w u i) := by
  obtain ⟨C,hC,hbound⟩ := drift_bound_on_tsupport e α he hc i
  have hu2 : Integrable (fun x => ‖u x‖^2) :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hc.comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp))
  apply integrable_mul_of_local_bound (C := |w| *(|α|+(N:ℝ)*(e⁻¹)^2)+(|w| *C)^2)
    ((measurable_const.mul (measurable_scaledDiag e α i)).sub
      ((measurable_const.mul (measurable_scaled_shifted_drift e α i)).pow_const 2)) hu2
  intro x hx
  have hxu : u x ≠ 0 := fun h => hx (by simp [h])
  have hb := hbound x (subset_closure hxu)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_scaledDiag_le e α he x i) (abs_nonneg _)
  · rw [abs_pow,abs_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) _

theorem smooth_coordinate_lower_weighted {m : ℕ} (e α w : ℝ) (he : 0<e) (hα : 0≤α) (hw : 0≤w)
    {u : Cartesian (m+1) → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (i : Fin (m+1)) :
    (∫ x, bodyAWeighted e α w u i x) -
      (w*(2/e))*(∑ j : Fin m, ∫ z : Cartesian m, ‖u (i.insertNth (z j) z)‖^2) ≤
      ∫ x, ‖partialAt u i x‖^2 := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm
  have hvol := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm
  change MeasurePreserving E (volume.prod volume) volume at hvol
  let A := bodyAWeighted e α w u i
  let D := bodyD e α u i
  let K := fun x => ‖partialAt u i x‖^2
  have hk : Integrable K := by
    have hd : Continuous (partialAt u i) :=
      (hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
    exact (hd.norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp))
  have hA := (hvol.integrable_comp_emb E.measurableEmbedding).2 (integrable_bodyAWeighted e α w he hu hc i)
  have hD := (hvol.integrable_comp_emb E.measurableEmbedding).2 (integrable_bodyD e α he hu hc i)
  have hK := (hvol.integrable_comp_emb E.measurableEmbedding).2 hk
  have HE : ∀ᵐ z : Cartesian m ∂volume,
      (∫ t : ℝ, (A ∘ E) (t,z))-(w*(2/e))*(∑ j : Fin m, ‖u (i.insertNth (z j) z)‖^2) ≤
      ∫ t : ℝ, (K ∘ E) (t,z) := by
    filter_upwards [MaYang.ae_injective_coordinates (I := Fin m),
      hA.prod_left_ae,hD.prod_left_ae,hK.prod_left_ae] with z hz hza hzd hzk
    have hV (t : ℝ) : HasDerivAt (fun t => u (i.insertNth t z))
        (partialAt u i (i.insertNth t z)) t :=
      ((hu.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t
        (HardCoreDrift.insertNth_hasDerivAt i z t))
    exact RankShiftPartition.fiber_kinetic_lower_full_weighted e α w he hα hw i z hz hV
      (compact_line hc i z)
      (D:=fun t => (D ∘ E) (t,z)) (A:=fun t => (A ∘ E) (t,z))
      (fun _ => rfl) (fun _ => rfl) hzd hza hzk
  have hW : Integrable (fun z : Cartesian m => (w*(2/e))*(∑ j : Fin m,
      ‖u (i.insertNth (z j) z)‖^2)) :=
    (integrable_finset_sum _ (fun j _ => integrable_wall_eval hu.continuous hc i j)).const_mul _
  have hh := integral_mono_ae (hA.integral_prod_right.sub hW) hK.integral_prod_right HE
  change (∫ z : Cartesian m,
    (∫ t : ℝ, (A ∘ E) (t,z)) - (w*(2/e))*(∑ j : Fin m, ‖u (i.insertNth (z j) z)‖^2)) ≤
      ∫ z : Cartesian m, ∫ t : ℝ, (K ∘ E) (t,z) at hh
  rw [integral_sub hA.integral_prod_right hW,integral_const_mul,
      integral_finset_sum _ (fun j _ => integrable_wall_eval hu.continuous hc i j),
      ← integral_prod_symm _ hA,← integral_prod_symm _ hK] at hh
  simp only [Function.comp_apply] at hh
  rw [hvol.integral_comp E.measurableEmbedding A,hvol.integral_comp E.measurableEmbedding K] at hh
  exact hh

theorem smooth_coordinate_lower {m : ℕ} (e α : ℝ) (he : 0<e) (hα : 0≤α)
    {u : Cartesian (m+1) → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (i : Fin (m+1)) :
    (∫ x, bodyA e α u i x) -
      (2/e)*(∑ j : Fin m, ∫ z : Cartesian m, ‖u (i.insertNth (z j) z)‖^2) ≤
      ∫ x, ‖partialAt u i x‖^2 := by
  simpa only [bodyAWeighted,bodyA,one_mul] using
    smooth_coordinate_lower_weighted e α 1 he hα zero_le_one hu hc i

/-- Uniform rank-shift lower bound on the genuine, smooth Cartesian form. -/
theorem smooth_form_lower {n : ℕ} (e α : ℝ) (he : 0<e) (hα : 0≤α) (hα' : α<1)
    {u : Cartesian (n+2) → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (α*((n+2:ℕ):ℝ)^2 -
      α^2*(e^2*((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)^2-1)/12)/(1-α^2)) * (∫ x, ‖u x‖^2) ≤
    (∑ i, ∫ x, ‖partialAt u i x‖^2) +
      (∫ x, (∑ i, (x i)^2)*‖u x‖^2) +
      (4/e)*CartesianContactSum.contacts (SmoothTrappedTrial.fromSmooth hu hc).val.1
        (fun k => ⇑((SmoothTrappedTrial.fromSmooth hu hc).val.2.1 k)) := by
  let M : ℝ := ((n+2:ℕ):ℝ)
  let C := α*M^2-α^2*(e^2*M*(M^2-1)/12)/(1-α^2)
  let U := fun x : Cartesian (n+2) => ‖u x‖^2
  let T := fun x : Cartesian (n+2) => (∑ i, (x i)^2)*U x
  have hU : Integrable U :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hc.comp_left (g:=fun z : ℂ=>‖z‖^2) (by simp))
  have hT : Integrable T :=
    ((continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2).mul
      (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      ((hc.comp_left (g:=fun z : ℂ=>‖z‖^2) (by simp)).mul_left)
  have hIA := integrable_finset_sum (μ := volume) (Finset.univ : Finset (Fin (n+2)))
    (fun i _ => integrable_bodyA e α he hu hc i)
  have hP : ∀ᵐ x : Cartesian (n+2) ∂volume, C*U x ≤ (∑ i, bodyA e α u i x)+T x := by
    filter_upwards [MaYang.ae_injective_coordinates (I := Fin (n+2))] with x hx
    have HS := scaled_drift_identity α (shifted e x) (shifted_injective e he x hx)
    have HT := trap_shift_sum_lower α e x hx hα hα'
    have H0 : (∑ i, (scaledDiag α (shifted e x) i -
        (scaledDrift α (shifted e x) i)^2)) + ∑ i, (x i)^2 =
        α*M^2+((∑ i, (x i)^2)-α^2*(∑ i, shifted e x i ^ 2)) := by
      have hn : (∑ i, (scaledDiag α (shifted e x) i -
          (scaledDrift α (shifted e x) i)^2)) =
          -(∑ i, ((scaledDrift α (shifted e x) i)^2 - scaledDiag α (shifted e x) i)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hn,HS]
      dsimp [M]
      ring
    change C*U x ≤ (∑ i, (scaledDiag α (shifted e x) i -
        (scaledDrift α (shifted e x) i)^2)*U x)+(∑ i, (x i)^2)*U x
    rw [← Finset.sum_mul,← add_mul,H0]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact add_le_add_left HT _
  have H := integral_mono_ae (hU.const_mul C) (hIA.add hT) hP
  change (∫ x, C*U x) ≤ ∫ x, (∑ i, bodyA e α u i x)+T x at H
  rw [integral_const_mul,integral_add hIA hT,
    integral_finset_sum _ (fun i _ => integrable_bodyA e α he hu hc i)] at H
  have HK := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n+2))))
    (fun i _ => smooth_coordinate_lower e α he hα hu hc i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,
    RankShiftWallSum.smooth_wall_sum_eq_contacts hu hc] at HK
  dsimp [M,C,U,T] at H
  have hfactor (D : ℝ) : (2/e)*(2*D)=(4/e)*D := by ring
  rw [hfactor] at HK
  linarith

end MaYang.RankShiftSmoothIntegrable
