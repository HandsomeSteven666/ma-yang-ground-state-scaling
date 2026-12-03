import MaYang.SpectatorProjection
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Pointwise identification of the original weak trace for decaying smooth fibers. -/
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace MaYang.TraceNoncompact
open WeakContact

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem traceAtScale_eq_eval_decay {l : ℝ} (hl : 0<l) {u g : ℝ → H}
    (hd : ∀ x, HasDerivAt u (g x) x)
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hminus : Tendsto u atBot (𝓝 0)) (hplus : Tendsto u atTop (𝓝 0)) :
    traceAtScale l u g = u 0 := by
  let F : ℝ → H := fun x => evenKernel l x • u x
  let K : ℝ → H := fun x => oddKernel l x • g x
  let W : ℝ → H := fun x => l • F x - K x
  have hiF : Integrable F := kernel_pairing_integrable (even_memLp hl) hu
  have hiK : Integrable K := kernel_pairing_integrable (odd_memLp hl) hg
  have hiW : Integrable W := (hiF.smul l).sub hiK
  have hWl (x : ℝ) (hx : x ≤ 0) :
      W x = (l * Real.exp (l*x)) • u x + Real.exp (l*x) • g x := by
    simp [W,F,K,oddKernel,evenKernel,hx,abs_of_nonpos hx,neg_smul,mul_smul,sub_eq_add_neg]
  have hWr (x : ℝ) (hx : 0 < x) :
      W x = -((-l * Real.exp (-l*x)) • u x + Real.exp (-l*x) • g x) := by
    simp [W,F,K,oddKernel,evenKernel,not_le_of_gt hx,abs_of_pos hx,mul_smul,neg_smul,sub_eq_add_neg,add_comm]
  have hPart (k x : ℝ) :
      HasDerivAt (fun t => Real.exp (k*t) • u t)
          ((k * Real.exp (k*x)) • u x + Real.exp (k*x) • g x) x := by
    simpa [mul_comm,add_comm] using (((hasDerivAt_id' x).const_mul k).exp).smul (hd x)
  have hpE : Tendsto (fun x : ℝ => Real.exp (-l*x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hl))
  have hmE : Tendsto (fun x : ℝ => Real.exp (l*x)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using hpE.comp tendsto_neg_atBot_atTop
  have hm : Tendsto (fun x => Real.exp (l*x) • u x) atBot (𝓝 0) := by
    simpa using hmE.smul hminus
  have hp : Tendsto (fun x => -(Real.exp (-l*x) • u x)) atTop (𝓝 0) := by
    simpa using (hpE.smul hplus).neg
  have hLeft := integral_Iic_of_hasDerivAt_of_tendsto' (a:=0)
    (fun x hx => (hPart l x).congr_deriv (hWl x hx).symm) hiW.integrableOn hm
  have hRight := integral_Ioi_of_hasDerivAt_of_tendsto (a:=0)
    ((hPart (-l) 0).neg.continuousAt.continuousWithinAt)
    (fun x hx => ((hPart (-l) x).neg).congr_deriv (hWr x hx).symm)
    hiW.integrableOn hp
  simp at hLeft hRight
  have he : (∫ x, W x) = l • (∫ x, F x) - ∫ x, K x := by
    change (∫ x, l • F x - K x) = _
    rw [integral_sub (show Integrable (fun x => l • F x) volume from hiF.smul l) hiK,
      integral_smul]
  have hsplit : (∫ x in Iic (0:ℝ), W x) + (∫ x in Ioi (0:ℝ), W x) = ∫ x, W x := by
    rw [← compl_Iic]; exact integral_add_compl measurableSet_Iic hiW
  change (1/2 : ℝ) • (l • (∫ x, F x) - ∫ x, K x) = u 0
  rw [← he, ← hsplit, hLeft, hRight, ← two_smul ℝ, smul_smul]
  norm_num


open ManyBodyCoordinates CartesianWeak SpectatorProjection

/-- Noncompact C¹ functions on the actual Cartesian weak domain, with
decaying relative fibers, have the original coincidence evaluation. -/
theorem cartesianTrace_eq_eval_decay {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u : Cartesian (n+2) → ℂ} (hu : Differentiable ℝ u)
    (hU : MemLp u 2 volume)
    (hG : MemLp (fun x => fderiv ℝ u x (relativeDirection i j)) 2 volume)
    (hminus : ∀ w : Cartesian n × ℝ,
      Tendsto (fun r : ℝ => u ((toRelative i j).symm (w,r))) atBot (𝓝 0))
    (hplus : ∀ w : Cartesian n × ℝ,
      Tendsto (fun r : ℝ => u ((toRelative i j).symm (w,r))) atTop (𝓝 0)) :
    cartesianTrace i j u (fun x => fderiv ℝ u x (relativeDirection i j)) =ᵐ[volume]
      fun w => u ((toRelative i j).symm (w,0)) := by
  have hMp : MeasurePreserving (toRelative i j).symm := fromRelative_volume i j
  have hU' := hU.comp_measurePreserving hMp
  have hG' := hG.comp_measurePreserving hMp
  have hUInt := (memLp_two_iff_integrable_sq_norm hU'.aestronglyMeasurable).1 hU'
  have hGInt := (memLp_two_iff_integrable_sq_norm hG'.aestronglyMeasurable).1 hG'
  filter_upwards [hUInt.prod_right_ae,hGInt.prod_right_ae,
      hU'.aestronglyMeasurable.prodMk_left,hG'.aestronglyMeasurable.prodMk_left]
    with w hUi hGi hUm hGm
  have hd (r : ℝ) : HasDerivAt
      (fun t : ℝ => u ((toRelative i j).symm (w,t)))
      (fderiv ℝ u ((toRelative i j).symm (w,r)) (relativeDirection i j)) r :=
    (hu ((toRelative i j).symm (w,r))).hasFDerivAt.comp_hasDerivAt r
      (fromRelative_slice_deriv i j w r)
  exact traceAtScale_eq_eval_decay zero_lt_one hd
    ((memLp_two_iff_integrable_sq_norm hUm).2 hUi)
    ((memLp_two_iff_integrable_sq_norm hGm).2 hGi)
    (hminus w) (hplus w)

end MaYang.TraceNoncompact
