import MaYang.RelativeStrip
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! A one-site inequality for the attractive contact term on a finite interval. -/
open MeasureTheory Set Filter
open scoped Interval ENNReal
namespace MaYang.AttractiveTent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
private theorem bounded_norm_memLp {F : Type*} [NormedAddCommGroup F]
    (h : ℝ → F) (hh : Continuous h) (a b : ℝ) :
    MemLp (fun x => ‖h x‖) (ENNReal.ofReal (2:ℝ)) (volume.restrict (Ioc a b)) := by
  let μ := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure μ := ⟨by
    simp only [μ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hh.norm.continuousOn
  change MemLp (fun x => ‖h x‖) (ENNReal.ofReal (2:ℝ)) μ
  apply MemLp.of_bound hh.norm.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact hC ⟨x,Ioc_subset_Icc_self hx,rfl⟩

omit [CompleteSpace E] in
/-- Bounded-interval Cauchy--Schwarz for a real weight and a vector slope. -/
private theorem weighted_norm_le {f : ℝ → ℝ} {g : ℝ → E} (hf : Continuous f)
    (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ x in a..b, f x • g x‖ ≤
      Real.sqrt (∫ x in a..b, (f x)^2) * Real.sqrt (∫ x in a..b, ‖g x‖^2) := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  let μ := volume.restrict (Ioc a b)
  have h2 : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  let F₁ : ℝ → ℝ := fun x => ‖f x‖
  let G₁ : ℝ → ℝ := fun x => ‖g x‖
  have hF : (0 : ℝ → ℝ) ≤ᵐ[μ] F₁ := Eventually.of_forall fun x => norm_nonneg (f x)
  have hG : (0 : ℝ → ℝ) ≤ᵐ[μ] G₁ := Eventually.of_forall fun x => norm_nonneg (g x)
  have hFm : MemLp F₁ (ENNReal.ofReal (2:ℝ)) μ := bounded_norm_memLp f hf a b
  have hGm : MemLp G₁ (ENNReal.ofReal (2:ℝ)) μ := bounded_norm_memLp g hg a b
  have H := @integral_mul_le_Lp_mul_Lq_of_nonneg ℝ _ μ 2 2 h2 F₁ G₁ hF hG hFm hGm
  dsimp only [F₁,G₁] at H
  have hs : ∀ x : ℝ, x ^ ((2:ℝ)) = x^2 := fun x => by norm_cast
  simp only [hs,Real.norm_eq_abs,sq_abs] at H
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at H
  change ‖∫ x, f x • g x ∂μ‖ ≤
    Real.sqrt (∫ x, (f x)^2 ∂μ) * Real.sqrt (∫ x, ‖g x‖^2 ∂μ)
  have hI := norm_integral_le_integral_norm (μ:=μ) (fun x => f x • g x)
  simp only [norm_smul,Real.norm_eq_abs] at hI
  exact hI.trans H

private theorem integrate_affine_smul {u g : ℝ → E} (hd : ∀ x, HasDerivAt u (g x) x)
    (hg : Continuous g) (a b c : ℝ) :
    (∫ x in a..b, (x-c) • g x) + (∫ x in a..b, u x) = (b-c) • u b - (a-c) • u a := by
  have hu : Continuous u := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have H (x : ℝ) : HasDerivAt (fun y => (y-c) • u y) ((x-c) • g x + u x) x := by
    simpa only [one_smul] using (((hasDerivAt_id x).sub_const c).smul (hd x))
  have hfg : IntervalIntegrable (fun x => (x-c) • g x) volume a b :=
    ((continuous_id.sub (continuous_const (y:=c))).smul hg).intervalIntegrable a b
  exact (intervalIntegral.integral_add hfg (hu.intervalIntegrable (μ := volume) a b)).symm.trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)
      (hfg.add (hu.intervalIntegrable (μ := volume) a b)))

private theorem integral_affine_sq (a b c : ℝ) :
    (∫ x in a..b, (x-c)^2) = ((b-c)^3-(a-c)^3)/3 := by
  have H (x : ℝ) : HasDerivAt (fun y => (y-c)^3/3) ((x-c)^2) x := by
    convert (((hasDerivAt_id x).sub_const c).pow 3).div_const 3 using 1
    simp only [id_eq]
    ring
  rw [show ((b-c)^3-(a-c)^3)/3 = (b-c)^3/3-(a-c)^3/3 by ring]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable (μ := volume) _ _)

/-- Difference between the center value and the interval mean. The
constant is exactly the squared L² norm of the signed tent kernel. -/
theorem center_sub_mean_sq {u g : ℝ → E}
    (hd : ∀ x, HasDerivAt u (g x) x) (hg : Continuous g)
    (d : ℝ) (hD : 0 < d) :
    ‖u 0 - (1/(2*d):ℝ) • (∫ x in (-d)..d, u x)‖^2 ≤
      (d/6) * (∫ x in (-d)..d, ‖g x‖^2) := by
  let L := ∫ x in (-d)..0, (x-(-d)) • g x
  let R := ∫ x in (0:ℝ)..d, (x-d) • g x
  let A := ∫ x in (-d)..0, ‖g x‖^2
  let B := ∫ x in (0:ℝ)..d, ‖g x‖^2
  have hl := integrate_affine_smul hd hg (-d) 0 (-d)
  have hr := integrate_affine_smul hd hg 0 d d
  change L + _ = _ at hl
  change R + _ = _ at hr
  simp only [zero_sub,neg_neg,sub_self,zero_smul,sub_zero,neg_smul,sub_neg_eq_add,zero_add] at hl hr
  have hu : Continuous u := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable (μ := volume) (-d) 0) (hu.intervalIntegrable (μ := volume) 0 d)
  have he : L+R = (2*d) • u 0 - ∫ x in (-d)..d, u x := by
    rw [← hi, two_mul,add_smul]
    apply eq_sub_iff_add_eq.2
    calc
      _ = (L + ∫ x in (-d)..0, u x) + (R + ∫ x in (0:ℝ)..d, u x) := by abel
      _ = _ := by rw [hl,hr]
  have hL := weighted_norm_le (f := fun x => x-(-d)) (continuous_id.sub continuous_const) hg
    (a:= -d) (b:=0) (by linarith : -d≤0)
  have hR := weighted_norm_le (f := fun x => x-d) (continuous_id.sub continuous_const) hg
    (a:=0) (b:=d) hD.le
  rw [integral_affine_sq] at hL hR
  change ‖L‖ ≤ _ * Real.sqrt A at hL
  change ‖R‖ ≤ _ * Real.sqrt B at hR
  have h₂ : ((d-d)^3-(0-d)^3)/3 = d^3/3 := by ring
  have h₁' : ((0-(-d))^3-((-d)-(-d))^3)/3 = d^3/3 := by ring
  rw [h₁'] at hL
  rw [h₂] at hR
  have ha : 0 ≤ A := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hb : 0 ≤ B := intervalIntegral.integral_nonneg hD.le (fun _ _ => sq_nonneg _)
  have hn : ‖L+R‖ ≤ Real.sqrt (d^3/3) * (Real.sqrt A + Real.sqrt B) := by
    rw [mul_add]
    exact (norm_add_le L R).trans (add_le_add hL hR)
  have hN := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ d^3/3)] at hN
  have hs : (Real.sqrt A+Real.sqrt B)^2 ≤ 2*(A+B) := by
    nlinarith [sq_nonneg (Real.sqrt A-Real.sqrt B),Real.sq_sqrt ha,Real.sq_sqrt hb]
  have hN' := hN.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hsum : A+B = ∫ x in (-d)..d, ‖g x‖^2 :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hg.norm.pow 2).intervalIntegrable (μ := volume) _ _) ((hg.norm.pow 2).intervalIntegrable (μ := volume) _ _)
  have hE : (1/(2*d):ℝ) • (L+R) = u 0-(1/(2*d):ℝ) • (∫ x in (-d)..d,u x) := by
    rw [he,smul_sub,smul_smul,one_div_mul_cancel (by positivity : (2*d:ℝ) ≠ 0),one_smul]
  rw [← hE,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(1/(2*d):ℝ)),mul_pow,← hsum]
  have hc : ((1/(2*d):ℝ)^2) * ((d^3/3)*(2*(A+B))) = (d/6)*(A+B) := by
    field_simp
    ring
  exact (mul_le_mul_of_nonneg_left hN' (sq_nonneg _)).trans_eq hc

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem weighted_norm_sq (v c : E) (l : ℝ) (hL : 0<l) (hU : l<1) :
    ‖v‖^2 ≤ ‖c‖^2/(1-l) + ‖v-c‖^2/l := by
  have hn : ‖v‖ ≤ ‖c‖+‖v-c‖ := by
    simpa only [sub_add_cancel,add_comm ‖v-c‖ ‖c‖] using norm_add_le (v-c) c
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  have h1 : 0 < 1-l := sub_pos.mpr hU
  have he :
      ‖c‖^2/(1-l) + ‖v-c‖^2/l - (‖c‖+‖v-c‖)^2 =
        (l*‖c‖-(1-l)*‖v-c‖)^2/((1-l)*l) := by
    field_simp
    ring
  have hh : 0 ≤ (l*‖c‖-(1-l)*‖v-c‖)^2/((1-l)*l) :=
    div_nonneg (sq_nonneg _) (mul_nonneg h1.le hL.le)
  rw [← he] at hh
  exact sub_nonneg.mp hh

/-- One attractive contact can be paid for by local kinetic energy and a
single interval average. The proportion of kinetic energy is explicit. -/
theorem local_contact_lower {u g : ℝ → E}
    (hd : ∀ x, HasDerivAt u (g x) x) (hg : Continuous g)
    {d a α : ℝ} (hD : 0 < d) (hA : 0 < a) (hα : 0 < α)
    (hcap : d ≤ 3*α/(2*a)) :
    let l := a*d/(3*α)
    (α/2)*(∫ x in (-d)..d, ‖g x‖^2) - a*‖u 0‖^2 ≥
      -(a/(1-l))*‖(1/(2*d):ℝ) • (∫ x in (-d)..d, u x)‖^2 := by
  dsimp only
  let l := a*d/(3*α)
  let V := (1/(2*d):ℝ) • (∫ x in (-d)..d, u x)
  let K := ∫ x in (-d)..d, ‖g x‖^2
  have hl : 0 < l := by dsimp [l]; positivity
  have hlh : l ≤ 1/2 := by
    have hh := (le_div_iff₀ (show 0<2*a by positivity)).1 hcap
    apply (div_le_iff₀ (show 0<3*α by positivity)).2
    nlinarith only [hh]
  have hlt : l<1 := hlh.trans_lt (by norm_num)
  have hmean : ‖u 0-V‖^2 ≤ (d/6)*K := center_sub_mean_sq hd hg d hD
  have hh := (weighted_norm_sq (u 0) V l hl hlt).trans
    (add_le_add_left (div_le_div_of_nonneg_right hmean hl.le) _)
  have hh' := mul_le_mul_of_nonneg_left hh hA.le
  have he : a*(d/6*K/l) = α/2*K := by
    dsimp [l]
    field_simp
    ring
  rw [mul_add,he] at hh'
  change -(a/(1-l))*‖V‖^2 ≤ (α/2)*K-a*‖u 0‖^2
  have hF : a*(‖V‖^2/(1-l)) = (a/(1-l))*‖V‖^2 := by ring
  rw [hF] at hh'
  linarith only [hh']

/-- The residual coefficient for the L²-normalized constant mode splits
into an inverse gap and a bounded coupling contribution. -/
theorem capped_coefficient {D a α : ℝ} (hD : 0<D) (hA : 0<a) (hα : 0<α) :
    let d := min D (3*α/(2*a))
    a/(2*d*(1-a*d/(3*α))) ≤ a/(2*D)+2*a^2/(3*α) := by
  dsimp only
  have hc : 0<3*α/(2*a) := by positivity
  rcases le_total D (3*α/(2*a)) with h|h
  · rw [min_eq_left h]
    let l := a*D/(3*α)
    have hl : l ≤ 1/2 := by
      have hh := (le_div_iff₀ (show 0<2*a by positivity)).1 h
      apply (div_le_iff₀ (show 0<3*α by positivity)).2
      nlinarith only [hh]
    have hi : 0<1-l := by linarith
    change a/(2*D*(1-l)) ≤ _
    have hsplit : a/(2*D*(1-l)) = a/(2*D)+a^2/(6*α*(1-l)) := by
      field_simp [ne_of_gt hD,ne_of_gt hα,ne_of_gt hi]
      dsimp [l]
      field_simp [ne_of_gt hα]
      ring
    rw [hsplit]
    apply add_le_add_left
    apply (div_le_div_iff₀ (show 0<6*α*(1-l) by positivity) (show 0<3*α by positivity)).2
    have hh : 0 ≤ 3*α*a^2*(1-2*l) := by
      have hhl : 0 ≤ 1-2*l := by linarith
      positivity
    have hp : 0 ≤ 3*α*a^2 := by positivity
    nlinarith only [hh,hp]
  · rw [min_eq_right h]
    have he : a*(3*α/(2*a))/(3*α)=1/2 := by field_simp; ring
    rw [he]
    have hh : a/(2*(3*α/(2*a))*(1-1/2)) = 2*a^2/(3*α) := by field_simp; ring
    rw [hh]
    exact le_add_of_nonneg_left (by positivity)

/-- The coefficient uses the overlap with the L²-normalized constant
orbital, rather than the unnormalized mean. -/
theorem local_constant_mode {u g : ℝ → E}
    (hd : ∀ x, HasDerivAt u (g x) x) (hg : Continuous g)
    {d a α : ℝ} (hD : 0 < d) (hA : 0 < a) (hα : 0 < α)
    (hcap : d ≤ 3*α/(2*a)) :
    (α/2)*(∫ x in (-d)..d, ‖g x‖^2) - a*‖u 0‖^2 ≥
      -(a/(2*d*(1-a*d/(3*α)))) *
        ‖(1/Real.sqrt (2*d):ℝ) • (∫ x in (-d)..d, u x)‖^2 := by
  have h := local_contact_lower hd hg hD hA hα hcap
  dsimp only at h
  have hr : 0 < Real.sqrt (2*d) := Real.sqrt_pos.2 (by positivity)
  have hs : (Real.sqrt (2*d))^2 = 2*d := Real.sq_sqrt (by positivity)
  have hlt : a*d/(3*α) < 1 := by
    have hh := (le_div_iff₀ (show 0<2*a by positivity)).1 hcap
    apply (div_lt_iff₀ (show 0<3*α by positivity)).2
    nlinarith only [hh,hα]
  convert h using 1
  · rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0<(1/Real.sqrt (2*d):ℝ)),
      abs_of_pos (by positivity : (0:ℝ)<1/(2*d)),mul_pow,mul_pow,
      div_pow,div_pow,hs]
    field_simp [ne_of_gt hD,ne_of_gt hα,ne_of_gt (sub_pos.mpr hlt)]
    ring

/-- The scalar absorption used once the physical same-spin Hardy
estimate has supplied the inverse-square gap energy. -/
theorem inverse_gap_lower (β a x : ℝ) (hβ : 0<β) :
    -(4*a^2/β) ≤ (β/4)*x^2-2*a*x := by
  have he : (β/4)*x^2-2*a*x+4*a^2/β = (β/4)*(x-4*a/β)^2 := by
    field_simp [ne_of_gt hβ]
    ring
  linarith only [he, show 0≤(β/4)*(x-4*a/β)^2 by positivity]

end MaYang.AttractiveTent
