import MaYang.WeakPrimitive
import MaYang.SpectatorProjection
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Lift the relative weak derivative to actual fibers using separable L² test jets. -/
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace Interval
namespace MaYang.RelativeFiber
open WeakContact SpectatorProjection ManyBodyCoordinates CartesianWeak

private structure TestJet where
  f : ℝ → ℝ
  d : ℝ → ℝ
  hf : ∀ x, HasDerivAt f (d x) x
  hd : Continuous d
  hc : HasCompactSupport f

private theorem mem_compact {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    ((hf.pow 2).integrable_of_hasCompactSupport (hc.comp_left (g := fun x : ℝ => x^2) (by simp)))

private theorem TestJet.memF (t : TestJet) : MemLp t.f 2 volume :=
  mem_compact (continuous_iff_continuousAt.mpr (fun x => (t.hf x).continuousAt)) t.hc

private theorem TestJet.memD (t : TestJet) : MemLp t.d 2 volume :=
  mem_compact t.hd ((show t.d = deriv t.f from funext (fun x => (t.hf x).deriv.symm)) ▸
    t.hc.mono' support_deriv_subset)

local notation "L" => Lp ℝ 2 (volume : Measure ℝ)

private noncomputable def jets (t : TestJet) : L × L :=
  (t.memF.toLp t.f, t.memD.toLp t.d)

private noncomputable def pairLeft {v : ℝ → ℂ} (hv : MemLp v 2 volume) : L →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun k => ∫ x, k x • v x
      map_add' := fun k l => by
        rw [integral_congr_ae ((Lp.coeFn_add k l).mono (fun x hx => congrArg (· • v x) hx))]
        simp_rw [Pi.add_apply,add_smul]
        exact integral_add (kernel_pairing_integrable (Lp.memLp k) hv)
          (kernel_pairing_integrable (Lp.memLp l) hv)
      map_smul' := fun r k => by
        rw [integral_congr_ae ((Lp.coeFn_smul r k).mono (fun x hx => congrArg (· • v x) hx))]
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul, RingHom.id_apply] }
    (Real.sqrt (∫ x, ‖v x‖^2))
    (fun k => by
      have hk : ‖k‖^2 = ∫ x, (k x)^2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
      have h := kernel_pairing_sq (Lp.memLp k) hv
      rw [← hk] at h
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      change ‖∫ x, k x • v x‖^2 ≤ (Real.sqrt (∫ x, ‖v x‖^2) * ‖k‖)^2
      rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),mul_comm]
      exact h)

private theorem pairLeft_test {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    pairLeft hu (hg.toLp g) = ∫ x, g x • u x :=
  integral_congr_ae (hg.coeFn_toLp.mono (fun x hx => congrArg (· • u x) hx))

private theorem ae_of_test_jets {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
    {u g : S × ℝ → ℂ} (hu : MemLp u 2 (ν.prod volume)) (hg : MemLp g 2 (ν.prod volume))
    (h : ∀ t : TestJet, ∀ᵐ w ∂ν,
      (∫ x, t.f x • g (w,x)) + (∫ x, t.d x • u (w,x)) = 0) :
    ∀ᵐ w ∂ν, IsWeakDerivative (fun r => u (w,r)) (fun r => g (w,r)) := by
  classical
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨s,hsub,hcnt,hd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (range jets)).exists_countable_dense_subset
  haveI : Countable s := hcnt.to_subtype
  let t (z : s) : TestJet := Classical.choose (hsub z.property)
  have ht (z : s) : jets (t z) = z.val := Classical.choose_spec (hsub z.property)
  have hall : ∀ᵐ w ∂ν, ∀ z : s,
      (∫ x, (t z).f x • g (w,x)) + (∫ x, (t z).d x • u (w,x)) = 0 :=
    ae_all_iff.mpr (fun z => h (t z))
  filter_upwards [hall,(hu.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).prod_right_ae,
    (hg.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).prod_right_ae,
    hu.aestronglyMeasurable.prodMk_left,hg.aestronglyMeasurable.prodMk_left]
    with w hw hui hgi hum hgm
  have hu' : MemLp (fun r => u (w,r)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hum).2 hui
  have hg' : MemLp (fun r => g (w,r)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hgm).2 hgi
  let Z : L × L → ℂ := fun z => pairLeft hg' z.1 + pairLeft hu' z.2
  have hcZ : IsClosed {z | Z z = 0} :=
    isClosed_eq (((pairLeft hg').continuous.comp continuous_fst).add
      ((pairLeft hu').continuous.comp continuous_snd)) continuous_const
  have hval (j : TestJet) : Z (jets j) =
      (∫ x, j.f x • g (w,x)) + (∫ x, j.d x • u (w,x)) := by
    simp only [jets,Z,pairLeft_test]
  have hsZ : s ⊆ {z | Z z = 0} := by
    intro z hz
    change Z z = 0
    have hz' : jets (t ⟨z,hz⟩) = z := ht ⟨z,hz⟩
    rw [← hz',hval]
    exact hw ⟨z,hz⟩
  intro f d hf hd' hc
  let j : TestJet := ⟨f,d,hf,hd',hc⟩
  have hz := (hcZ.closure_subset_iff.mpr hsZ) (hd (mem_range_self j))
  change Z (jets j) = 0 at hz
  simpa only [hval,j] using hz

/-- A Cartesian directional weak derivative is the actual weak derivative
    on almost every relative-coordinate fiber, all compact C¹ tests at once. -/
theorem cartesian_ae_fiber_weak {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u g : Cartesian (n+2) → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : IsDirectionalWeak (relativeDirection i j) u g) :
    ∀ᵐ w : Cartesian n × ℝ ∂volume,
      IsWeakDerivative (fun r => u ((toRelative i j).symm (w,r)))
        (fun r => g ((toRelative i j).symm (w,r))) := by
  let U := u ∘ (toRelative i j).symm
  let G := g ∘ (toRelative i j).symm
  have hU : MemLp U 2 (volume.prod volume) := hu.comp_measurePreserving (fromRelative_volume i j)
  have hG : MemLp G 2 (volume.prod volume) := hg.comp_measurePreserving (fromRelative_volume i j)
  apply ae_of_test_jets hU hG
  intro t
  let K := sectionPairing t.f G
  let Q := sectionPairing t.d U
  have hK : MemLp K 2 volume := sectionPairing_memLp t.memF hG
  have hQ : MemLp Q 2 volume := sectionPairing_memLp t.memD hU
  apply ae_eq_of_integral_contDiff_smul_eq ((hK.add hQ).locallyIntegrable (by norm_num))
    (locallyIntegrable_const (0:ℂ))
  intro η hη hηc
  have hηL := compactScalar_memLp (ν := volume) hη.continuous hηc
  have hKP := kernel_pairing_integrable hηL hK
  have hQP := kernel_pairing_integrable hηL hQ
  change (∫ w, η w • (K w + Q w)) = ∫ w, η w • (0:ℂ)
  simp only [smul_add,smul_zero,integral_zero]
  rw [integral_add hKP hQP, section_pairing_interchange t.memF hηL hG,
    section_pairing_interchange t.memD hηL hU]
  exact projected_cartesian_weak_derivative i j hu hg hw (hη.of_le (by simp)) hηc
    t.f t.d t.hf t.hd t.hc

/-- Every actual Cartesian weak state has a continuous relative
    primitive on almost every spectator fiber. -/
theorem cartesian_ae_fiber_primitive {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u g : Cartesian (n+2) → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : IsDirectionalWeak (relativeDirection i j) u g) :
    ∀ᵐ w : Cartesian n × ℝ ∂volume, ∃ c : ℂ,
      ∀ᵐ x : ℝ ∂volume, u ((toRelative i j).symm (w,x)) =
        c + ∫ r in (0:ℝ)..x, g ((toRelative i j).symm (w,r)) := by
  let U := u ∘ (toRelative i j).symm
  let G := g ∘ (toRelative i j).symm
  have hU : MemLp U 2 (volume.prod volume) := hu.comp_measurePreserving (fromRelative_volume i j)
  have hG : MemLp G 2 (volume.prod volume) := hg.comp_measurePreserving (fromRelative_volume i j)
  filter_upwards [cartesian_ae_fiber_weak i j hu hg hw,
    (hU.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).prod_right_ae,
    (hG.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).prod_right_ae,
    hU.aestronglyMeasurable.prodMk_left,hG.aestronglyMeasurable.prodMk_left]
    with w hw' hu' hg' hum hgm
  exact WeakPrimitive.weak_ae_constant_add_primitive
    (((memLp_two_iff_integrable_sq_norm hum).2 hu').locallyIntegrable (by norm_num))
    (((memLp_two_iff_integrable_sq_norm hgm).2 hg').locallyIntegrable (by norm_num)) hw'

end MaYang.RelativeFiber
