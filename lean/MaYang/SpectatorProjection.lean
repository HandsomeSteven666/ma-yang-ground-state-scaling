import MaYang.CartesianWeak
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Project an actual relative weak equation on any compact spectator
test. This works with scalar product-measure L², without a separate
Bochner currying isomorphism. -/

open MeasureTheory Filter
open scoped ContDiff

namespace MaYang.SpectatorProjection

section Product

variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  {ν : Measure S} {μ : Measure R} [SFinite ν] [SFinite μ]

noncomputable def project (η : S → ℝ) (u : S × R → ℂ) (r : R) : ℂ :=
  ∫ w, η w • u (w,r) ∂ν

theorem project_memLp {η : S → ℝ} {u : S × R → ℂ}
    (hη : MemLp η 2 ν) (hu : MemLp u 2 (ν.prod μ)) :
    MemLp (project (ν := ν) η u) 2 μ := by
  have huM := hu.aestronglyMeasurable
  have hnorm := (memLp_two_iff_integrable_sq_norm huM).1 hu
  have hmeas : AEStronglyMeasurable (project (ν := ν) η u) μ :=
    (hη.aestronglyMeasurable.snd.smul huM.prod_swap).integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  have hI := hnorm.swap.integral_prod_left.const_mul (∫ w, η w ^ 2 ∂ν)
  refine Integrable.mono' hI (hmeas.norm.pow 2) ?_
  filter_upwards [hnorm.prod_left_ae, huM.prod_swap.prodMk_left] with r hr hm
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact WeakContact.kernel_pairing_sq hη ((memLp_two_iff_integrable_sq_norm hm).2 hr)

omit [SFinite ν] [SFinite μ] in
theorem tensor_memLp {η : S → ℝ} {f : R → ℝ} (hη : MemLp η 2 ν)
    (hf : MemLp f 2 μ) :
    MemLp (fun p : S × R => η p.1 * f p.2) 2 (ν.prod μ) := by
  apply (memLp_two_iff_integrable_sq
    (hη.aestronglyMeasurable.fst.mul hf.aestronglyMeasurable.snd)).2
  simpa only [Pi.mul_apply,mul_pow] using hη.integrable_sq.mul_prod hf.integrable_sq

theorem project_pairing {η : S → ℝ} {f : R → ℝ} {u : S × R → ℂ}
    (hη : MemLp η 2 ν) (hf : MemLp f 2 μ) (hu : MemLp u 2 (ν.prod μ)) :
    (∫ r, f r • project (ν := ν) η u r ∂μ) =
      ∫ p, (η p.1 * f p.2) • u p ∂(ν.prod μ) := by
  have hi := WeakContact.kernel_pairing_integrable (tensor_memLp hη hf) hu
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    change f r • (∫ w, η w • u (w,r) ∂ν) = _
    rw [← integral_smul]
    congr 1
    funext w
    rw [← mul_smul, mul_comm]

end Product

open ManyBodyCoordinates CartesianWeak

theorem compactScalar_memLp {S : Type*}
    [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} [IsLocallyFiniteMeasure ν] {f : S → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 ν := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  have hs : HasCompactSupport (fun x => f x^2) := by
    apply hc.mono'
    intro x hx
    apply subset_closure
    by_contra h
    exact hx (by simp [not_not.mp h])
  exact (hf.pow 2).integrable_of_hasCompactSupport hs

theorem projected_cartesian_weak_derivative {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u g : Cartesian (n+2) → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : IsDirectionalWeak (relativeDirection i j) u g)
    {η : Cartesian n × ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    WeakContact.IsWeakDerivative
      (project (ν := volume) η (u ∘ (toRelative i j).symm))
      (project (ν := volume) η (g ∘ (toRelative i j).symm)) := by
  let U := u ∘ (toRelative i j).symm
  let G := g ∘ (toRelative i j).symm
  have hMp : MeasurePreserving (toRelative i j).symm := fromRelative_volume i j
  have hu' : MemLp U 2 (volume.prod volume) := hu.comp_measurePreserving hMp
  have hg' : MemLp G 2 (volume.prod volume) := hg.comp_measurePreserving hMp
  have hη' : MemLp η 2 volume := compactScalar_memLp hη.continuous hηc
  intro f d hd hdc hc
  have hf' : MemLp f 2 volume := compactScalar_memLp
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt) hc
  have hd' : MemLp d 2 volume := by
    apply compactScalar_memLp hdc
    have h : d = deriv f := funext fun x => (hd x).deriv.symm
    exact h ▸ hc.mono' support_deriv_subset
  change (∫ r, f r • project η G r) + (∫ r, d r • project η U r) = 0
  rw [project_pairing hη' hf' hg', project_pairing hη' hd' hu']
  exact relative_tensor_test i j hw hη hηc hd hdc hc


section FiberTrace

open WeakContact

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]

private theorem swap_memLp {u : S × ℝ → ℂ} (hu : MemLp u 2 (ν.prod volume)) :
    MemLp (u ∘ Prod.swap) 2 (volume.prod ν) :=
  hu.comp_measurePreserving ⟨measurable_swap, Measure.prod_swap⟩

noncomputable def sectionPairing (k : ℝ → ℝ) (u : S × ℝ → ℂ) (w : S) : ℂ :=
  ∫ r, k r • u (w,r)

theorem sectionPairing_memLp {k : ℝ → ℝ} {u : S × ℝ → ℂ}
    (hk : MemLp k 2 volume) (hu : MemLp u 2 (ν.prod volume)) :
    MemLp (sectionPairing k u) 2 ν :=
  project_memLp hk (swap_memLp hu)

noncomputable def fiberTrace (l : ℝ) (u g : S × ℝ → ℂ) (w : S) : ℂ :=
  traceAtScale l (fun r => u (w,r)) (fun r => g (w,r))

theorem fiberTrace_memLp {l : ℝ} (hl : 0 < l) {u g : S × ℝ → ℂ}
    (hu : MemLp u 2 (ν.prod volume)) (hg : MemLp g 2 (ν.prod volume)) :
    MemLp (fiberTrace l u g) 2 ν :=
  (((sectionPairing_memLp (even_memLp hl) hu).const_smul l).sub
    (sectionPairing_memLp (odd_memLp hl) hg)).const_smul (1/2 : ℝ)

theorem section_pairing_interchange {k : ℝ → ℝ} {η : S → ℝ} {u : S × ℝ → ℂ}
    (hk : MemLp k 2 volume) (hη : MemLp η 2 ν) (hu : MemLp u 2 (ν.prod volume)) :
    (∫ w, η w • sectionPairing k u w ∂ν) = ∫ r, k r • project (ν := ν) η u r := by
  have h := project_pairing hk hη (swap_memLp hu)
  have hh := project_pairing hη hk hu
  rw [hh]
  change (∫ w, η w • project (ν := volume) k (u ∘ Prod.swap) w ∂ν) = _
  rw [h, ← integral_prod_swap]
  simp [Function.comp_def,mul_comm]

theorem tested_fiberTrace_eq_trace {l : ℝ} (hl : 0 < l)
    {u g : S × ℝ → ℂ} (hu : MemLp u 2 (ν.prod volume)) (hg : MemLp g 2 (ν.prod volume))
    {η : S → ℝ} (hη : MemLp η 2 ν) :
    (∫ w, η w • fiberTrace l u g w ∂ν) =
      traceAtScale l (project (ν := ν) η u) (project (ν := ν) η g) := by
  have hU := kernel_pairing_integrable hη (sectionPairing_memLp (even_memLp hl) hu)
  have hG := kernel_pairing_integrable hη (sectionPairing_memLp (odd_memLp hl) hg)
  have hUl : Integrable (fun w => l • (η w • sectionPairing (evenKernel l) u w)) ν := hU.smul l
  change (∫ w, η w • ((1/2 : ℝ) •
      (l • sectionPairing (evenKernel l) u w - sectionPairing (oddKernel l) g w)) ∂ν) = _
  have hrew (w : S) :
      η w • ((1/2 : ℝ) • (l • sectionPairing (evenKernel l) u w - sectionPairing (oddKernel l) g w)) =
      (1/2 : ℝ) • (l • (η w • sectionPairing (evenKernel l) u w) -
        η w • sectionPairing (oddKernel l) g w) := by
    simp [Complex.real_smul, mul_sub]; ring
  simp_rw [hrew]
  rw [integral_smul, integral_sub hUl hG, integral_smul]
  rw [section_pairing_interchange (even_memLp hl) hη hu,
    section_pairing_interchange (odd_memLp hl) hη hg]
  rfl


theorem fiberTrace_bound {l : ℝ} (hl : 0 < l) {u g : S × ℝ → ℂ}
    (hu : MemLp u 2 (ν.prod volume)) (hg : MemLp g 2 (ν.prod volume)) :
    (∫ w, ‖fiberTrace l u g w‖^2 ∂ν) ≤
      (1/(2*l))*(∫ p, ‖g p‖^2 ∂(ν.prod volume)) +
      (l/2)*(∫ p, ‖u p‖^2 ∂(ν.prod volume)) := by
  have hU := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hG := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hT := (memLp_two_iff_integrable_sq_norm
    (fiberTrace_memLp hl hu hg).aestronglyMeasurable).1 (fiberTrace_memLp hl hu hg)
  have hineq := integral_mono_ae hT
    ((hG.integral_prod_left.const_mul (1/(2*l))).add (hU.integral_prod_left.const_mul (l/2)))
    (by
      filter_upwards [hU.prod_right_ae,hG.prod_right_ae,hu.aestronglyMeasurable.prodMk_left,
        hg.aestronglyMeasurable.prodMk_left] with w hUw hGw hUm hGm
      exact traceAtScale_bound hl
        ((memLp_two_iff_integrable_sq_norm hUm).2 hUw)
        ((memLp_two_iff_integrable_sq_norm hGm).2 hGw))
  simp only [Pi.add_apply] at hineq
  rwa [integral_add (hG.integral_prod_left.const_mul _) (hU.integral_prod_left.const_mul _),
    integral_const_mul, integral_const_mul, ← integral_prod _ hG, ← integral_prod _ hU] at hineq

end FiberTrace

open WeakContact

theorem cartesian_fiberTrace_scale_ae {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    {u g : Cartesian (n+2) → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : IsDirectionalWeak (relativeDirection i j) u g) :
    fiberTrace l (u ∘ (toRelative i j).symm) (g ∘ (toRelative i j).symm) =ᵐ[volume]
      fiberTrace m (u ∘ (toRelative i j).symm) (g ∘ (toRelative i j).symm) := by
  let U := u ∘ (toRelative i j).symm
  let G := g ∘ (toRelative i j).symm
  have hMp : MeasurePreserving (toRelative i j).symm := fromRelative_volume i j
  have hU : MemLp U 2 (volume.prod volume) := hu.comp_measurePreserving hMp
  have hG : MemLp G 2 (volume.prod volume) := hg.comp_measurePreserving hMp
  have hTl := fiberTrace_memLp hl hU hG
  have hTm := fiberTrace_memLp hm hU hG
  apply ae_eq_of_integral_contDiff_smul_eq (hTl.locallyIntegrable (by norm_num))
    (hTm.locallyIntegrable (by norm_num))
  intro η hη hηc
  have hη' : MemLp η 2 volume := compactScalar_memLp hη.continuous hηc
  rw [tested_fiberTrace_eq_trace hl hU hG hη', tested_fiberTrace_eq_trace hm hU hG hη']
  exact traceAtScale_eq_of_weak hl hm (project_memLp hη' hU) (project_memLp hη' hG)
    (projected_cartesian_weak_derivative i j hu hg hw (hη.of_le (by simp)) hηc)

/-- Canonical Cartesian contact trace on an actual directional weak domain. -/
noncomputable def cartesianTrace {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (u g : Cartesian (n+2) → ℂ) : Cartesian n × ℝ → ℂ :=
  fiberTrace 1 (u ∘ (toRelative i j).symm) (g ∘ (toRelative i j).symm)

theorem cartesianTrace_bound {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {l : ℝ} (hl : 0 < l)
    {u g : Cartesian (n+2) → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : IsDirectionalWeak (relativeDirection i j) u g) :
    (∫ w, ‖cartesianTrace i j u g w‖^2) ≤
      (1/(2*l))*(∫ x, ‖g x‖^2) + (l/2)*(∫ x, ‖u x‖^2) := by
  rw [cartesianTrace, integral_congr_ae ((cartesian_fiberTrace_scale_ae i j zero_lt_one hl hu hg hw).mono
    (fun w hw => by rw [hw]))]
  have hMp : MeasurePreserving (toRelative i j).symm := fromRelative_volume i j
  have h := fiberTrace_bound hl (hu.comp_measurePreserving hMp) (hg.comp_measurePreserving hMp)
  change _ ≤ (1/(2*l))*(∫ p, ‖g ((toRelative i j).symm p)‖^2) +
    (l/2)*(∫ p, ‖u ((toRelative i j).symm p)‖^2) at h
  rwa [hMp.integral_comp' (fun x => ‖g x‖^2), hMp.integral_comp' (fun x => ‖u x‖^2)] at h


theorem cartesianTrace_eq_eval_core {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u : Cartesian (n+2) → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (w : Cartesian n × ℝ) :
    cartesianTrace i j u (fun x => fderiv ℝ u x (relativeDirection i j)) w =
      u ((toRelative i j).symm (w,0)) := by
  let F : Relative n → ℂ := u ∘ (toRelative i j).symm
  have hCF : HasCompactSupport F :=
    hc.comp_isClosedEmbedding (toRelativeHomeomorph i j).symm.isClosedEmbedding
  have hC : HasCompactSupport (fun r => F (w,r)) := by
    apply HasCompactSupport.intro (IsCompact.image hCF continuous_snd)
    intro r hr
    by_contra h
    exact hr ⟨(w,r),subset_closure h,rfl⟩
  let G : ℝ → ℂ := fun r => fderiv ℝ u ((toRelative i j).symm (w,r)) (relativeDirection i j)
  have hG : Continuous G :=
    (ContinuousLinearMap.apply ℝ ℂ (relativeDirection i j)).continuous.comp
      ((hu.continuous_fderiv (by norm_num)).comp ((fromRelative_continuous i j).comp
        (continuous_const.prodMk continuous_id)))
  have hd (r : ℝ) : HasDerivAt (fun t => F (w,t)) (G r) r :=
    ((hu.differentiable (by norm_num) ((toRelative i j).symm (w,r))).hasFDerivAt)
      |>.comp_hasDerivAt r (fromRelative_slice_deriv i j w r)
  exact traceAtScale_eq_eval_smooth 1 hd hG hC

theorem cartesianTrace_from_partials_bound {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {l : ℝ} (hl : 0 < l) {u : Cartesian (n+2) → ℂ}
    {g : Fin (n+2) → Cartesian (n+2) → ℂ}
    (hu : MemLp u 2 volume) (hg : ∀ k, MemLp (g k) 2 volume)
    (hw : ∀ k, IsDirectionalWeak (Pi.single k 1) u (g k)) :
    let d := fun x => (1/2 : ℝ) • (g i x - g (i.succAbove j) x)
    (∫ w, ‖cartesianTrace i j u d w‖^2) ≤
      (1/(2*l))*(∫ x, ‖d x‖^2) + (l/2)*(∫ x, ‖u x‖^2) := by
  exact cartesianTrace_bound i j hl hu (((hg i).sub (hg (i.succAbove j))).const_smul _)
    (relative_from_partials i j hu hg hw)

theorem cartesianTrace_congr_ae {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u u' g g' : Cartesian (n+2) → ℂ}
    (hu : u =ᵐ[volume] u') (hg : g =ᵐ[volume] g') :
    cartesianTrace i j u g =ᵐ[volume] cartesianTrace i j u' g' := by
  have hp : MeasurePreserving (toRelative i j).symm := fromRelative_volume i j
  have hU := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae_eq_comp hu)
  have hG := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae_eq_comp hg)
  filter_upwards [hU,hG] with w hw hg'
  exact traceAtScale_congr_ae 1 hw hg'

theorem cartesianDirectional_unique {n : ℕ} {v : Cartesian n}
    {u u' g g' : Cartesian n → ℂ} (hu : u =ᵐ[volume] u')
    (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume)
    (hw : IsDirectionalWeak v u g) (hw' : IsDirectionalWeak v u' g') :
    g =ᵐ[volume] g' := by
  apply ae_eq_of_integral_contDiff_smul_eq
    (hg.locallyIntegrable (by norm_num)) (hg'.locallyIntegrable (by norm_num))
  intro φ hφ hc
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have h := hw φ h1 hc
  have h' := hw' φ h1 hc
  rw [integral_congr_ae (hu.mono (fun x hx => congrArg (fderiv ℝ φ x v • ·) hx))] at h
  exact (add_eq_zero_iff_eq_neg.mp h).trans (add_eq_zero_iff_eq_neg.mp h').symm

theorem cartesianTrace_congr_state_ae {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u u' g g' : Cartesian (n+2) → ℂ} (hu : u =ᵐ[volume] u')
    (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume)
    (hw : IsDirectionalWeak (relativeDirection i j) u g)
    (hw' : IsDirectionalWeak (relativeDirection i j) u' g') :
    cartesianTrace i j u g =ᵐ[volume] cartesianTrace i j u' g' :=
  cartesianTrace_congr_ae i j hu (cartesianDirectional_unique hu hg hg' hw hw')
end MaYang.SpectatorProjection
