import MaYang.TrappedTrace

/-! Reversing the labels of a coincidence hyperplane preserves its zero trace. -/
open MeasureTheory Filter
namespace MaYang.TraceOrientation
open ManyBodyCoordinates WeakContact SpectatorProjection
variable {n : ℕ}

private theorem fromRelative_on_spectator
    (i : Fin (n+2)) (j : Fin (n+1)) (a : Fin (n+2))
    (ha : a ≠ i) (hb : a ≠ i.succAbove j) (w : Cartesian n × ℝ) (r : ℝ) :
    (toRelative i j).symm (w,r) a = (toRelative i j).symm (w,0) a := by
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ha
  have h : b ≠ j := fun he => hb (congrArg i.succAbove he)
  obtain ⟨c,rfl⟩ := Fin.exists_succAbove_eq h
  simp

private noncomputable def flipBase (i k : Fin (n+2)) (j l : Fin (n+1))
    (w : Cartesian n × ℝ) : Cartesian n × ℝ :=
  (toRelative i j ((toRelative k l).symm (w,0))).1

private theorem flip_coordinates (i k : Fin (n+2)) (j l : Fin (n+1))
    (hj : i.succAbove j = k) (hl : k.succAbove l = i)
    (w : Cartesian n × ℝ) (r : ℝ) :
    toRelative i j ((toRelative k l).symm (w,r)) = (flipBase i k j l w, -r) := by
  apply Prod.ext
  · apply Prod.ext
    · funext a
      simp only [flipBase,toRelative_apply]
      apply fromRelative_on_spectator
      · rw [← hj]
        exact fun h => Fin.succAbove_ne j a (Fin.succAbove_right_injective h)
      · rw [hl]
        exact Fin.succAbove_ne _ _
    · simp only [flipBase,toRelative_apply,hj]
      rw [← hl]
      simp
  · simp only [toRelative_apply,hj]
    rw [← hl]
    simp
    ring

open Set

private theorem flipBase_leftInverse (i k : Fin (n+2)) (j l : Fin (n+1))
    (hj : i.succAbove j = k) (hl : k.succAbove l = i) :
    Function.LeftInverse (flipBase k i l j) (flipBase i k j l) := by
  intro w
  have h := flip_coordinates i k j l hj hl w 0
  rw [neg_zero] at h
  change ((toRelative k l) ((toRelative i j).symm (flipBase i k j l w,0))).1 = w
  rw [← h]
  simp

private noncomputable def flipBaseEquiv (i k : Fin (n+2)) (j l : Fin (n+1))
    (hj : i.succAbove j = k) (hl : k.succAbove l = i) :
    (Cartesian n × ℝ) ≃ᵐ (Cartesian n × ℝ) where
  toFun := flipBase i k j l
  invFun := flipBase k i l j
  left_inv := flipBase_leftInverse i k j l hj hl
  right_inv := flipBase_leftInverse k i l j hl hj
  measurable_toFun := (toRelative i j).measurable.comp
    ((toRelative k l).symm.measurable.comp
      (measurable_id.prodMk measurable_const)) |>.fst
  measurable_invFun := (toRelative k l).measurable.comp
    ((toRelative i j).symm.measurable.comp
      (measurable_id.prodMk measurable_const)) |>.fst

private theorem flipBase_measurePreserving (i k : Fin (n+2)) (j l : Fin (n+1))
    (hj : i.succAbove j = k) (hl : k.succAbove l = i) :
    MeasurePreserving (flipBaseEquiv i k j l hj hl) volume volume := by
  let e := flipBaseEquiv i k j l hj hl
  have h := (toRelative_volume i j).comp (fromRelative_volume k l)
  let I := Icc (0:ℝ) 1
  have hI : MeasurableSet I := measurableSet_Icc
  have hV : volume I = 1 := by simp [I,Real.volume_Icc]
  have hV' : (volume : Measure ℝ) ((fun r : ℝ => -r) ⁻¹' I) = 1 := by
    rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      hI.nullMeasurableSet,hV]
  refine ⟨e.measurable,?_⟩
  apply Measure.ext
  intro S hS
  have hprod :
      ((toRelative i j) ∘ (toRelative k l).symm) ⁻¹' (S ×ˢ I) =
         (e ⁻¹' S) ×ˢ ((fun r : ℝ => -r) ⁻¹' I) := by
    ext w
    simp [Function.comp_apply,flip_coordinates i k j l hj hl,e,flipBaseEquiv]
  have H := h.measure_preimage (hS.prod hI).nullMeasurableSet
  rw [hprod] at H
  change ((volume : Measure (Cartesian n × ℝ)).prod (volume : Measure ℝ))
      ((e ⁻¹' S) ×ˢ ((fun r : ℝ => -r) ⁻¹' I)) =
    ((volume : Measure (Cartesian n × ℝ)).prod (volume : Measure ℝ)) (S ×ˢ I) at H
  rw [Measure.prod_prod,Measure.prod_prod,hV,hV',mul_one,mul_one] at H
  rw [Measure.map_apply e.measurable hS]
  exact H

/-- Smooth-wall evaluation has the same full Lebesgue integral in both
orientations, not only when the trace vanishes. -/
theorem wall_eval_flip (i k : Fin (n+2)) (j l : Fin (n+1))
    (hj : i.succAbove j = k) (hl : k.succAbove l = i)
    (f : Cartesian (n+2) → ℝ) :
    (∫ w : Cartesian n × ℝ, f ((toRelative i j).symm (w,0))) =
      ∫ w : Cartesian n × ℝ, f ((toRelative k l).symm (w,0)) := by
  let e := flipBaseEquiv i k j l hj hl
  have H := (flipBase_measurePreserving i k j l hj hl).integral_comp e.measurableEmbedding
    (fun w => f ((toRelative i j).symm (w,0)))
  rw [← H]
  apply integral_congr_ae
  filter_upwards with w
  apply congrArg f
  apply (toRelative i j).injective
  rw [MeasurableEquiv.apply_symm_apply,flip_coordinates i k j l hj hl,neg_zero]
  rfl

private theorem trace_flip_point (i k : Fin (n+2)) (j l : Fin (n+1))
    (hj : i.succAbove j = k) (hl : k.succAbove l = i)
    (u g : Cartesian (n+2) → ℂ) (w : Cartesian n × ℝ) :
    cartesianTrace k l u (fun x => -g x) w =
      cartesianTrace i j u g (flipBase i k j l w) := by
  let v := flipBase i k j l w
  have hs (r : ℝ) : (toRelative k l).symm (w,r) =
      (toRelative i j).symm (v,-r) := by
    apply (toRelative i j).injective
    rw [MeasurableEquiv.apply_symm_apply,flip_coordinates i k j l hj hl]
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have he := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have h1 : (∫ r, evenKernel 1 r • u ((toRelative k l).symm (w,r))) =
      ∫ r, evenKernel 1 r • u ((toRelative i j).symm (v,r)) := by
    rw [← hn.integral_comp he (fun r => evenKernel 1 r • u ((toRelative i j).symm (v,r)))]
    apply integral_congr_ae
    filter_upwards with r
    simp [hs r, evenKernel]
  have h2 : (∫ r, oddKernel 1 r • -g ((toRelative k l).symm (w,r))) =
      ∫ r, oddKernel 1 r • g ((toRelative i j).symm (v,r)) := by
    rw [← hn.integral_comp he (fun r => oddKernel 1 r • g ((toRelative i j).symm (v,r)))]
    apply integral_congr_ae
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using (measure_singleton (μ := volume) (0 : ℝ))
    filter_upwards [hne] with r hr
    have ho : oddKernel 1 (-r) = -oddKernel 1 r := by
      rcases lt_or_gt_of_ne hr with h|h
      · simp [oddKernel, evenKernel, h.le, neg_pos.mpr h, not_le.mpr (neg_pos.mpr h)]
      · simp [oddKernel, evenKernel, not_le.mpr h, (neg_neg_of_pos h).le]
    simp [hs r, ho, smul_neg, neg_smul]
  unfold cartesianTrace fiberTrace traceAtScale
  change (1/2 : ℝ) • ((1:ℝ) • (∫ r, evenKernel 1 r • u ((toRelative k l).symm (w,r))) -
    (∫ r, oddKernel 1 r • -g ((toRelative k l).symm (w,r)))) = _
  rw [h1,h2]
  rfl

theorem zero_trace_flip (i k : Fin (n+2)) (j l : Fin (n+1))
    (hj : i.succAbove j = k) (hl : k.succAbove l = i)
    (u g : Cartesian (n+2) → ℂ)
    (hz : cartesianTrace i j u g =ᵐ[volume] 0) :
    cartesianTrace k l u (fun x => -g x) =ᵐ[volume] 0 := by
  have hg := (toRelative_volume i j).comp (fromRelative_volume k l)
  have ha := Measure.quasiMeasurePreserving_fst.ae_eq_comp
    (ν := (volume : Measure (Cartesian n × ℝ))) (μ := (volume : Measure (Cartesian n × ℝ)).prod
      (volume : Measure ℝ)) hz
  have ht := hg.quasiMeasurePreserving.ae_eq_comp ha
  have hsec := Measure.ae_ae_of_ae_prod ht
  filter_upwards [hsec] with w hw
  obtain ⟨r,hr⟩ := hw.exists
  change cartesianTrace i j u g
    (toRelative i j ((toRelative k l).symm (w,r))).1 = 0 at hr
  rw [flip_coordinates i k j l hj hl] at hr
  exact (trace_flip_point i k j l hj hl u g w).trans hr

end MaYang.TraceOrientation
