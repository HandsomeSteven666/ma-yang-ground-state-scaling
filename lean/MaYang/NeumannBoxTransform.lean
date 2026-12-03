import MaYang.NeumannCosineSeed
import MaYang.RankShiftSquare

/-! Ground-state transform on finite coordinate fibers. No endpoint condition
on the test state; the exterior flux vanishes by the Neumann seed. -/

open scoped Topology InnerProductSpace Interval
open Filter Set MeasureTheory

namespace MaYang.NeumannBoxTransform
open NeumannCosineSeed RankShiftSquare

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A gated test obeys the slice kinetic lower bound, even when the seed has
zeros. The test is arbitrary at the exterior endpoints. -/
theorem slice_kinetic_lower {a b : ℝ} (hab : a ≤ b)
    {g p q : ℝ → ℝ} {v v' : ℝ → H}
    (hg : ∀ t, HasDerivAt g (p t) t) (hp : ∀ t, HasDerivAt p (q t) t)
    (hq : Continuous q) (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : Continuous v')
    (hgate : ∀ t ∈ Icc a b, g t = 0 → v =ᶠ[𝓝 t] fun _ => 0)
    (ha : p a = 0) (hb : p b = 0) :
    (∫ t in a..b, (-q t / g t) * ‖v t‖^2) ≤ ∫ t in a..b, ‖v' t‖^2 := by
  let B (t : ℝ) := -p t / g t
  let C (t : ℝ) := (-q t * g t - (-p t) * p t) / (g t)^2
  let D (t : ℝ) := C t * ‖v t‖^2 + B t * (2 * ⟪v' t,v t⟫_ℝ)
  let A (t : ℝ) := (-q t / g t) * ‖v t‖^2
  have cG : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have cP : Continuous p := continuous_iff_continuousAt.mpr (fun t => (hp t).continuousAt)
  have cV : Continuous v := continuous_iff_continuousAt.mpr (fun t => (hv t).continuousAt)
  have dW (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun z => B z * ‖v z‖^2) (D t) t := by
    by_cases h : g t = 0
    · have h0 := hgate t ht h
      have hZ : (fun z => B z * ‖v z‖^2) =ᶠ[𝓝 t] fun _ => 0 :=
        h0.mono (fun z hz => by simp [hz])
      have hv0 : v t = 0 := h0.eq_of_nhds
      simp only [D, hv0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, inner_zero_right, add_zero]
      exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hZ
    · exact weighted_drift_hasDerivAt (hv t) (((hp t).neg.div (hg t) h))
  have cD : ContinuousOn D (Icc a b) := by
    intro t ht
    by_cases h : g t = 0
    · have h0 := hgate t ht h
      have hZ : D =ᶠ[𝓝 t] fun _ => 0 :=
        h0.mono (fun z hz => by simp [D,hz])
      exact (continuousAt_const.congr hZ.symm).continuousWithinAt
    · have cB : ContinuousAt B t := cP.continuousAt.neg.div cG.continuousAt h
      have cC : ContinuousAt C t := by
        exact ((hq.continuousAt.neg.mul cG.continuousAt).sub
          (cP.continuousAt.neg.mul cP.continuousAt)).div
          (cG.continuousAt.pow _) (pow_ne_zero _ h)
      exact ((cC.mul (cV.continuousAt.norm.pow _)).add
        (cB.mul (continuousAt_const.mul (hv'.continuousAt.inner cV.continuousAt)))).continuousWithinAt
  have cA : ContinuousOn A (Icc a b) := by
    intro t ht
    by_cases h : g t = 0
    · have h0 := hgate t ht h
      have hZ : A =ᶠ[𝓝 t] fun _ => 0 := h0.mono (fun z hz => by simp [A,hz])
      exact (continuousAt_const.congr hZ.symm).continuousWithinAt
    · exact (((hq.continuousAt.neg.div cG.continuousAt h).mul
        (cV.continuousAt.norm.pow _))).continuousWithinAt
  have iD := cD.intervalIntegrable_of_Icc (μ := volume) hab
  have iA := cA.intervalIntegrable_of_Icc (μ := volume) hab
  have iK := (hv'.norm.pow 2).intervalIntegrable (μ := volume) a b
  have intD : (∫ t in a..b, D t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => dW t (by
      simpa only [uIcc_of_le hab] using ht)) iD]
    simp [B,ha,hb]
  have hbound : (∫ t in a..b, A t-D t) ≤ ∫ t in a..b, ‖v' t‖^2 := by
    apply intervalIntegral.integral_mono_on hab (iA.sub iD) iK
    intro t ht
    by_cases h : g t = 0
    · have hv0 : v t = 0 := (hgate t ht h).eq_of_nhds
      simp [A,D,hv0]
    · have hs : C t-(B t)^2 = -q t / g t := by
        unfold C B
        field_simp
        ring
      have hpw := square_lower_pointwise (v := v t) (f' := v' t) (D := D t)
        (B := B t) (B' := C t) rfl
      rwa [hs] at hpw
  rw [intervalIntegral.integral_sub iA iD, intD, sub_zero] at hbound
  exact hbound

end MaYang.NeumannBoxTransform
