import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two-sided contact estimate on a smooth relative-coordinate core.
The functions are complex-valued and the kinetic factor is the original
one after changing to the coordinate r = x - y. -/

open MeasureTheory

namespace MaYang.ContactTrace

noncomputable def cross (z w : ℂ) : ℝ :=
  2 * (z.re * w.re + z.im * w.im)

theorem hasDerivAt_normSq {f : ℝ → ℂ} {d : ℂ} {x : ℝ}
    (h : HasDerivAt f d x) : HasDerivAt (fun t => Complex.normSq (f t)) (cross (f x) d) x := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  convert (hr.mul hr).add (hi.mul hi) using 1
  simp [cross, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

theorem continuous_normSq_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) :
    Continuous (fun t => Complex.normSq (f t)) := by
  unfold Complex.normSq
  change Continuous (fun t => (f t).re * (f t).re + (f t).im * (f t).im)
  exact ((Complex.continuous_re.comp hf).mul (Complex.continuous_re.comp hf)).add
    ((Complex.continuous_im.comp hf).mul (Complex.continuous_im.comp hf))

theorem square_integral_sub {f d : ℝ → ℂ}
    (hd : ∀ t, HasDerivAt f (d t) t) (hdc : Continuous d) (a b ell : ℝ) :
    (∫ t in a..b, Complex.normSq (d t + (ell : ℂ) * f t)) =
      (∫ t in a..b, Complex.normSq (d t)) +
      ell ^ 2 * (∫ t in a..b, Complex.normSq (f t)) +
      ell * (Complex.normSq (f b) - Complex.normSq (f a)) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hcross : Continuous (fun t => cross (f t) (d t)) := by
    unfold cross
    exact continuous_const.mul
      (((Complex.continuous_re.comp hf).mul (Complex.continuous_re.comp hdc)).add
        ((Complex.continuous_im.comp hf).mul (Complex.continuous_im.comp hdc)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun t _ => hasDerivAt_normSq (hd t)) (hcross.intervalIntegrable a b)
  have heq (t : ℝ) : Complex.normSq (d t + (ell : ℂ) * f t) =
      Complex.normSq (d t) + ell ^ 2 * Complex.normSq (f t) + ell * cross (f t) (d t) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, cross]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFTC]
  · exact (continuous_normSq_comp hdc).intervalIntegrable a b
  · exact (continuous_const.mul (continuous_normSq_comp hf)).intervalIntegrable a b
  · exact ((continuous_normSq_comp hdc).add
      (continuous_const.mul (continuous_normSq_comp hf))).intervalIntegrable a b
  · exact (continuous_const.mul hcross).intervalIntegrable a b

/-- Split at the contact and take opposite signs on the two intervals.
Only the outer endpoint values and the genuine differentiability of f are
required. No assumption about the values of the derivative at the ends. -/
theorem two_sided_square {f d : ℝ → ℂ}
    (hd : ∀ t, HasDerivAt f (d t) t) (hdc : Continuous d)
    (L R ell : ℝ) (hL : f L = 0) (hR : f R = 0) :
    (∫ t in L..0, Complex.normSq (d t - (ell : ℂ) * f t)) +
    (∫ t in (0 : ℝ)..R, Complex.normSq (d t + (ell : ℂ) * f t)) =
      (∫ t in L..R, Complex.normSq (d t)) +
        ell ^ 2 * (∫ t in L..R, Complex.normSq (f t)) - 2 * ell * Complex.normSq (f 0) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hleft := square_integral_sub hd hdc L 0 (-ell)
  have hright := square_integral_sub hd hdc 0 R ell
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, hL, hR,
    Complex.normSq_zero, sub_zero, zero_sub, neg_sq] at hleft hright
  have hj (g : ℝ → ℂ) (hg : Continuous g) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_normSq_comp hg).intervalIntegrable (μ := volume) L 0)
      ((continuous_normSq_comp hg).intervalIntegrable (μ := volume) 0 R)
  linear_combination hleft + hright + hj d hdc + ell ^ 2 * hj f hf

/-- Trace at zero for the complex smooth core on a box. Optimizable ell is
the parameter used to make the relative form bound arbitrarily small. -/
theorem core_trace_bound {f d : ℝ → ℂ}
    (hd : ∀ t, HasDerivAt f (d t) t) (hdc : Continuous d)
    (L R ell : ℝ) (hL : f L = 0) (hR : f R = 0)
    (hLo : L ≤ 0) (hRo : 0 ≤ R) (hell : 0 < ell) :
    Complex.normSq (f 0) ≤ (1 / (2 * ell)) * (∫ t in L..R, Complex.normSq (d t)) +
      (ell / 2) * (∫ t in L..R, Complex.normSq (f t)) := by
  have hp := intervalIntegral.integral_nonneg_of_forall (μ := volume) hLo
    (fun t => Complex.normSq_nonneg (d t - (ell : ℂ) * f t))
  have hq := intervalIntegral.integral_nonneg_of_forall (μ := volume) hRo
    (fun t => Complex.normSq_nonneg (d t + (ell : ℂ) * f t))
  have h := two_sided_square hd hdc L R ell hL hR
  have hn : 0 < 2 * ell := by linarith
  calc
    _ ≤ ((∫ t in L..R, Complex.normSq (d t)) +
        ell ^ 2 * (∫ t in L..R, Complex.normSq (f t))) / (2 * ell) :=
      (le_div_iff₀ hn).2 (by nlinarith)
    _ = _ := by field_simp; ring


/-- The trace bound on the full relative line, for the actual compactly
supported C¹ core. -/
theorem compact_trace_bound {f d : ℝ → ℂ}
    (hd : ∀ t, HasDerivAt f (d t) t) (hdc : Continuous d)
    (hc : HasCompactSupport f) (ell : ℝ) (hell : 0 < ell) :
    Complex.normSq (f 0) ≤ (1 / (2 * ell)) * (∫ t, Complex.normSq (d t)) +
      (ell / 2) * (∫ t, Complex.normSq (f t)) := by
  obtain ⟨a, b, hab⟩ := bddBelow_bddAbove_iff_subset_Icc.mp ⟨hc.bddBelow, hc.bddAbove⟩
  let L := min 0 (a - 1)
  let R := max 0 (b + 1)
  have haL : L < a := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hbR : b < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hL : f L = 0 := by
    by_contra h
    exact (not_le_of_gt haL) (hab (subset_closure h)).1
  have hR : f R = 0 := by
    by_contra h
    exact (not_le_of_gt hbR) (hab (subset_closure h)).2
  have hK : ∀ {g : ℝ → ℂ}, Function.support g ⊆ tsupport f →
      Function.support (fun t => Complex.normSq (g t)) ⊆ Set.Ioc L R := by
    intro g hg t ht
    have ht' : t ∈ Function.support g := by
      contrapose! ht
      simpa only [Function.mem_support, not_not, Complex.normSq_eq_zero] using ht
    exact ⟨haL.trans_le (hab (hg ht')).1, (hab (hg ht')).2.trans hbR.le⟩
  have hder : d = deriv f := funext fun t => (hd t).deriv.symm
  have hsd : Function.support d ⊆ tsupport f := hder ▸ support_deriv_subset
  have hbox := core_trace_bound hd hdc L R ell hL hR (min_le_left _ _) (le_max_left _ _) hell
  rwa [intervalIntegral.integral_eq_integral_of_support_subset (hK hsd),
    intervalIntegral.integral_eq_integral_of_support_subset (hK subset_closure)] at hbox

/-- Attractive δ relative energy with the original kinetic coefficient.
This is the lower bound on the compactly supported C¹ core, not a
statement about an eigenfunction or the full many-body form domain. -/
theorem compact_pair_lower {f d : ℝ → ℂ}
    (hd : ∀ t, HasDerivAt f (d t) t) (hdc : Continuous d)
    (hc : HasCompactSupport f) (a : ℝ) (ha : 0 ≤ a) :
    -(a ^ 2 / 4) * (∫ t, Complex.normSq (f t)) ≤
      (∫ t, Complex.normSq (d t)) - a * Complex.normSq (f 0) := by
  rcases eq_or_lt_of_le ha with he | hp
  · subst a
    simpa using integral_nonneg (fun t => Complex.normSq_nonneg (d t))
  have h := compact_trace_bound hd hdc hc (a / 2) (by linarith)
  have h' := mul_le_mul_of_nonneg_left h ha
  have ha' : a ≠ 0 := hp.ne'
  have hc' : a * (1 / (2 * (a / 2))) = 1 := by field_simp
  rw [mul_add, ← mul_assoc, hc', one_mul, ← mul_assoc] at h'
  nlinarith only [h']


section Spectators

variable {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S]
    [BorelSpace S] (ν : Measure S) [IsLocallyFiniteMeasure ν] [SFinite ν]

/-- Integrate the complex trace estimate over the other coordinates,
including the pair center. Finite-dimensional product Lebesgue measure
is one instance. The derivative is the true derivative along r, and its
compact support follows from that of f. -/
theorem product_core_trace_bound {f d : S × ℝ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hdc : Continuous d)
    (hd : ∀ s r, HasDerivAt (fun t => f (s, t)) (d (s, r)) r)
    (ell : ℝ) (hell : 0 < ell) :
    (∫ s, Complex.normSq (f (s, 0)) ∂ν) ≤
      (1 / (2 * ell)) * (∫ p, Complex.normSq (d p) ∂ν.prod volume) +
      (ell / 2) * (∫ p, Complex.normSq (f p) ∂ν.prod volume) := by
  have hslice (s : S) : HasCompactSupport (fun t => f (s, t)) := by
    apply HasCompactSupport.intro (IsCompact.image hc continuous_snd)
    intro t ht
    by_contra h
    exact ht ⟨(s,t), subset_closure h, rfl⟩
  have hc0 : HasCompactSupport (fun s => f (s, 0)) := by
    apply HasCompactSupport.intro (IsCompact.image hc continuous_fst)
    intro s hs
    by_contra h
    exact hs ⟨(s,0), subset_closure h, rfl⟩
  have hdc' : HasCompactSupport d := by
    apply hc.mono'
    rintro ⟨s,r⟩ hdr
    have heq : (fun t => d (s, t)) = deriv (fun t => f (s, t)) :=
      funext fun t => (hd s t).deriv.symm
    have hsupp : r ∈ tsupport (fun t => f (s, t)) := by
      apply support_deriv_subset
      rw [← heq]
      exact hdr
    apply closure_minimal (t := (fun t : ℝ => (s,t)) ⁻¹' tsupport f) _ _ hsupp
    · exact fun t ht => subset_closure ht
    · exact (isClosed_tsupport f).preimage (continuous_const.prodMk continuous_id)
  have hi0 : Integrable (fun s => Complex.normSq (f (s, 0))) ν :=
    (continuous_normSq_comp (hf.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport (hc0.comp_left Complex.normSq_zero)
  have hik : Integrable (fun p => Complex.normSq (d p)) (ν.prod volume) :=
    (continuous_normSq_comp hdc).integrable_of_hasCompactSupport
      (hdc'.comp_left Complex.normSq_zero)
  have him : Integrable (fun p => Complex.normSq (f p)) (ν.prod volume) :=
    (continuous_normSq_comp hf).integrable_of_hasCompactSupport
      (hc.comp_left Complex.normSq_zero)
  have hineq := integral_mono hi0
    ((hik.integral_prod_left.const_mul (1 / (2 * ell))).add
      (him.integral_prod_left.const_mul (ell / 2)))
    (fun s => compact_trace_bound (hd s)
      (hdc.comp (continuous_const.prodMk continuous_id)) (hslice s) ell hell)
  simp only [Pi.add_apply] at hineq
  rw [integral_add (hik.integral_prod_left.const_mul _) (him.integral_prod_left.const_mul _),
    integral_const_mul, integral_const_mul, ← integral_prod _ hik, ← integral_prod _ him] at hineq
  exact hineq

end Spectators

end MaYang.ContactTrace
