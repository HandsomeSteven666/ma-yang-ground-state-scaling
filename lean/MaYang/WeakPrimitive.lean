import MaYang.WeakContactUniqueness
import MaYang.RelativeStrip
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Primitive reconstruction for the relative weak derivative. -/
open MeasureTheory Filter Set
open scoped Topology Interval ContDiff
namespace MaYang.WeakPrimitive
open WeakContact

/-- A compactly supported continuous scalar test of zero total integral
    has a compactly supported, continuously differentiable primitive. -/
theorem compact_primitive_of_integral_zero {f : ℝ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hz : (∫ x, f x) = 0) :
    ∃ F : ℝ → ℝ, HasCompactSupport F ∧ ∀ x, HasDerivAt F (f x) x := by
  obtain ⟨a,b,hab⟩ := bddBelow_bddAbove_iff_subset_Icc.mp ⟨hc.bddBelow,hc.bddAbove⟩
  let l := min a b - 1
  let r := max a b + 1
  let F : ℝ → ℝ := fun x => ∫ t in l..x, f t
  have hla : l < a := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hbr : b < r := (le_max_right _ _).trans_lt (lt_add_one _)
  have hsup : Function.support f ⊆ Ioc l r := by
    intro x hx
    have hx' := hab (subset_closure hx)
    exact ⟨hla.trans_le hx'.1,hx'.2.trans hbr.le⟩
  refine ⟨F, HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc l r)) ?_, ?_⟩
  · intro x hx
    by_cases hxl : x < l
    · change (∫ t in l..x, f t) = 0
      rw [intervalIntegral.integral_of_ge hxl.le,neg_eq_zero]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      exact by_contra (fun ht' => (not_lt.mpr ht.2) (hsup ht').1)
    · have hrx : r < x := lt_of_not_ge (fun h => hx ⟨not_lt.mp hxl,h⟩)
      change (∫ t in l..x, f t) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset
        (hsup.trans (Ioc_subset_Ioc_right hrx.le)),hz]
  · intro x
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable l x)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private noncomputable def standardBump : ContDiffBump (0:ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A locally integrable vector function with zero relative weak slope is
    constant almost everywhere. -/
theorem weak_zero_ae_constant {u : ℝ → E} (hu : LocallyIntegrable u volume)
    (hw : IsWeakDerivative u 0) :
    ∃ c : E, u =ᵐ[volume] fun _ => c := by
  let ψ := standardBump.normed (volume : Measure ℝ)
  let c := ∫ x, ψ x • u x
  refine ⟨c, ae_eq_of_integral_contDiff_smul_eq hu (locallyIntegrable_const c) ?_⟩
  intro f hf hfc
  let b := ∫ x, f x
  let d : ℝ → ℝ := fun x => f x - b * ψ x
  have hψ : Continuous ψ := standardBump.continuous_normed
  have hψc : HasCompactSupport ψ := standardBump.hasCompactSupport_normed
  have hd : Continuous d := hf.continuous.sub (continuous_const.mul hψ)
  have hbψ : HasCompactSupport (fun x => b * ψ x) := hψc.mul_left
  have hdc : HasCompactSupport d := by
    simpa only [d, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply] using hfc.add (hbψ.comp_left (g := fun t : ℝ => -t) neg_zero)
  have hfi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hfc
  have hψi := hψ.integrable_of_hasCompactSupport (μ := volume) hψc
  have hzero : (∫ x, d x) = 0 := by
    simp only [d]
    rw [integral_sub hfi (hψi.const_mul b),integral_const_mul,
      standardBump.integral_normed]
    simp [b]
  obtain ⟨F,hFc,hFd⟩ := compact_primitive_of_integral_zero hd hdc hzero
  have hz := hw F d hFd hd hFc
  simp only [Pi.zero_apply,smul_zero,integral_zero,zero_add] at hz
  have hfiu := hu.integrable_smul_left_of_hasCompactSupport hf.continuous hfc
  have hψiu := hu.integrable_smul_left_of_hasCompactSupport hψ hψc
  simp only [d,sub_smul,mul_smul] at hz
  have hbI : Integrable (fun x => b • (ψ x • u x)) volume := hψiu.smul b
  rw [integral_sub hfiu hbI,integral_smul] at hz
  rw [integral_smul_const]
  exact sub_eq_zero.mp hz

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem loc_interval {g : ℝ → E} (hg : LocallyIntegrable g volume) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  exact (hg.integrableOn_isCompact isCompact_uIcc).mono_set Ioc_subset_Icc_self

/-- Integration by parts on a finite interval for a Bochner primitive of
    a merely locally integrable slope. -/
theorem primitive_local_ibp {g : ℝ → E} (hg : LocallyIntegrable g volume)
    {f d : ℝ → ℝ} (hd : Continuous d) (hfd : ∀ x, HasDerivAt f (d x) x)
    {a b : ℝ} :
    (∫ x in Ioc a b, d x • (∫ r in a..x, g r)) =
      ∫ r in Ioc a b, (f b - f r) • g r := by
  let M := (volume : Measure ℝ).restrict (Ioc a b)
  let s : Set (ℝ × ℝ) := {z | z.2 ≤ z.1}
  let K (z : ℝ × ℝ) := d z.1 • g z.2
  have hs : MeasurableSet s := measurableSet_le measurable_snd measurable_fst
  have hgi : Integrable g M := (hg.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hdi : Integrable d M := (hd.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self
  have hi : Integrable (s.indicator K) (M.prod M) := (hdi.smul_prod hgi).indicator hs
  have h1 : ∀ᵐ x ∂M, (∫ r, s.indicator K (x,r) ∂M) = d x • (∫ r in a..x, g r) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have he : (fun r => s.indicator K (x,r)) = (Iic x).indicator (fun r => d x • g r) := by
      funext r
      by_cases hh : r ≤ x <;> simp [s,K,hh]
    have hin : Iic x ∩ Ioc a b = Ioc a x := by
      ext r
      simp only [mem_inter_iff,mem_Iic,mem_Ioc]
      constructor
      · exact fun h => ⟨h.2.1,h.1⟩
      · exact fun h => ⟨h.2,h.1,h.2.trans hx.2⟩
    rw [he,integral_indicator measurableSet_Iic]
    dsimp only [M]
    rw [Measure.restrict_restrict measurableSet_Iic,
      hin, ← intervalIntegral.integral_of_le hx.1.le,
      intervalIntegral.integral_smul]
  have h2 : ∀ᵐ r ∂M, (∫ x, s.indicator K (x,r) ∂M) = (f b-f r) • g r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    have he : (fun x => s.indicator K (x,r)) = (Ici r).indicator (fun x => d x • g r) := by
      funext x
      by_cases hh : r ≤ x <;> simp [s,K,hh]
    have hin : Ici r ∩ Ioc a b = Icc r b := by
      ext x
      simp only [mem_inter_iff,mem_Ici,mem_Ioc,mem_Icc]
      constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      · exact fun h => ⟨h.1,hr.1.trans_le h.1,h.2⟩
    rw [he,integral_indicator measurableSet_Ici]
    dsimp only [M]
    rw [Measure.restrict_restrict measurableSet_Ici,
      hin,integral_smul_const,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hfd x) (hd.intervalIntegrable r b)]
  calc
    _ = ∫ x, (∫ r, s.indicator K (x,r) ∂M) ∂M := integral_congr_ae (h1.mono (fun _ h => h.symm))
    _ = ∫ r, (∫ x, s.indicator K (x,r) ∂M) ∂M := integral_integral_swap hi
    _ = _ := integral_congr_ae h2

/-- The Bochner primitive of an arbitrary locally integrable slope
    has that slope as its weak derivative. -/
theorem primitive_has_weak_derivative {g : ℝ → E} (hg : LocallyIntegrable g volume) :
    IsWeakDerivative (fun x => ∫ r in (0:ℝ)..x, g r) g := by
  intro f d hfd hd hc
  let P : ℝ → E := fun x => ∫ r in (0:ℝ)..x, g r
  have hd' : d = deriv f := funext (fun x => (hfd x).deriv.symm)
  have hdc : HasCompactSupport d := hd' ▸ hc.mono' support_deriv_subset
  obtain ⟨a,b,hab⟩ := bddBelow_bddAbove_iff_subset_Icc.mp
    ⟨hc.bddBelow.union hdc.bddBelow, hc.bddAbove.union hdc.bddAbove⟩
  let l := min (min a b) 0 - 1
  let r := max (max a b) 0 + 1
  have hla : l < a := (sub_lt_self _ zero_lt_one).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hbr : b < r := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hl0 : l < 0 := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have h0r : 0 < r := (le_max_right _ _).trans_lt (lt_add_one _)
  have hlr := hl0.le.trans h0r.le
  have hs {h : ℝ → ℝ} (hh : tsupport h ⊆ tsupport f ∪ tsupport d) :
      Function.support h ⊆ Ioo l r := by
    intro x hx
    have hy := hab (hh (subset_closure hx))
    exact ⟨hla.trans_le hy.1,hy.2.trans_lt hbr⟩
  have hsf := hs (h := f) subset_union_left
  have hsd := hs (h := d) subset_union_right
  have hfl : f l = 0 := by
    by_contra h
    exact lt_irrefl _ (hsf h).1
  have hfr : f r = 0 := by
    by_contra h
    exact lt_irrefl _ (hsf h).2
  have hrestrict {h : ℝ → ℝ} (hh : Function.support h ⊆ Ioo l r) (q : ℝ → E) :
      (∫ x in Ioc l r, h x • q x) = ∫ x, h x • q x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h0 : h x = 0 := by
      by_contra hn
      exact hx ⟨(hh hn).1,(hh hn).2.le⟩
    simp [h0]
  have hsum (x : ℝ) : P x = (∫ q in l..x, g q) - (∫ q in l..(0:ℝ), g q) := by
    change (∫ r in (0:ℝ)..x, g r) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (loc_interval hg l 0)
      (loc_interval hg 0 x),add_sub_cancel_left]
  have hA : Continuous (fun x => ∫ r in l..x, g r) :=
    intervalIntegral.continuous_primitive (loc_interval hg) l
  have hleft : IntegrableOn (fun x => d x • (∫ q in l..x, g q)) (Ioc l r) :=
    ((hd.smul hA).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hright : IntegrableOn (fun x => d x • (∫ q in l..(0:ℝ), g q)) (Ioc l r) :=
    ((hd.smul continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hdInt : (∫ x in Ioc l r, d x) = 0 := by
    rw [← intervalIntegral.integral_of_le hlr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hfd x) (hd.intervalIntegrable l r),
      hfl,hfr,sub_self]
  change (∫ x, f x • g x) + (∫ x, d x • P x) = 0
  rw [← hrestrict hsf g, ← hrestrict hsd P]
  simp_rw [hsum,smul_sub]
  rw [integral_sub hleft hright,integral_smul_const,hdInt,zero_smul,sub_zero,
    primitive_local_ibp hg hd hfd]
  simp only [hfr,zero_sub,neg_smul,integral_neg,add_neg_cancel]

/-- Weak fundamental theorem of calculus for locally integrable states
    and slopes, with no continuity assumption on either representative. -/
theorem weak_ae_constant_add_primitive {u g : ℝ → E} (hu : LocallyIntegrable u volume)
    (hg : LocallyIntegrable g volume) (hw : IsWeakDerivative u g) :
    ∃ c : E, u =ᵐ[volume] fun x => c + ∫ r in (0:ℝ)..x, g r := by
  let P : ℝ → E := fun x => ∫ r in (0:ℝ)..x, g r
  have hp : IsWeakDerivative P g := primitive_has_weak_derivative hg
  have hP : Continuous P := intervalIntegral.continuous_primitive (loc_interval hg) 0
  have hPl : LocallyIntegrable P volume := hP.locallyIntegrable
  have he : IsWeakDerivative (fun x => u x - P x) 0 := by
    intro f d hfd hd hc
    have hd' : d = deriv f := funext (fun x => (hfd x).deriv.symm)
    have hdc : HasCompactSupport d := hd' ▸ hc.mono' support_deriv_subset
    have hi := hu.integrable_smul_left_of_hasCompactSupport hd hdc
    have hj := hPl.integrable_smul_left_of_hasCompactSupport hd hdc
    have h1 := hw f d hfd hd hc
    have h2 := hp f d hfd hd hc
    simp only [Pi.zero_apply,smul_zero,integral_zero,zero_add,smul_sub]
    rw [integral_sub hi hj]
    exact sub_eq_zero.mpr (add_left_cancel (h1.trans h2.symm))
  obtain ⟨c,hc⟩ := weak_zero_ae_constant (hu.sub hPl) he
  refine ⟨c, hc.mono (fun x hx => ?_)⟩
  exact sub_eq_iff_eq_add.mp hx

/-- The actual weak L² domain has a continuous representative with the
    quantitative modulus at the contact point needed for the kernel trace. -/
theorem weak_ae_continuous_contact_modulus {u g : ℝ → E} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (hw : IsWeakDerivative u g) :
    ∃ v : ℝ → E, Continuous v ∧ u =ᵐ[volume] v ∧
      ∀ x, ‖v x - v 0‖ ^ 2 ≤ |x| * ∫ r in Ι (0:ℝ) x, ‖g r‖ ^ 2 := by
  have hgl := hg.locallyIntegrable (by norm_num)
  obtain ⟨c,hc⟩ :=
    weak_ae_constant_add_primitive (hu.locallyIntegrable (by norm_num)) hgl hw
  refine ⟨fun x => c + ∫ r in (0:ℝ)..x, g r, ?_, hc, ?_⟩
  · exact continuous_const.add (intervalIntegral.continuous_primitive (loc_interval hgl) 0)
  · intro x
    simp only [intervalIntegral.integral_same,add_zero,add_sub_cancel_left]
    exact RelativeStrip.primitive_sq_le hg x

end MaYang.WeakPrimitive
