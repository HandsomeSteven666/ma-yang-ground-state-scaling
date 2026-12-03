import MaYang.HermiteTensorComplete
import MaYang.TrappedDensity

/-! Mode testing against the actual full weak oscillator graph. -/
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace MaYang.OscillatorModeForm
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear SmoothTrappedTrial
open HermiteProduct HermiteTensorComplete TrappedDensity
variable {N : ℕ}

noncomputable def ofRealLtwo {v : Cartesian N → ℝ} (hv : MemLp v 2 volume) : Ltwo N :=
  (Complex.ofRealCLM.comp_memLp' hv).toLp (fun x => (v x : ℂ))

theorem ofRealLtwo_inner {v : Cartesian N → ℝ} (hv : MemLp v 2 volume) (p : Ltwo N) :
    @inner ℂ (Ltwo N) _ (ofRealLtwo hv) p = ∫ x, v x • p x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(Complex.ofRealCLM.comp_memLp' hv).coeFn_toLp] with x hx
  change (ofRealLtwo hv) x = (v x : ℂ) at hx
  rw [hx,RCLike.inner_apply',Complex.conj_ofReal,Complex.real_smul]

noncomputable def coordinateForm (a : Fin N → ℕ) (k : Fin N) (p : trappedSubmodule N) : ℂ :=
  (1/2 : ℝ) • (@inner ℂ (Ltwo N) _ (ofRealLtwo (partialMode_memLp a k)) (p.val.2.1 k) +
      @inner ℂ (Ltwo N) _ (ofRealLtwo (product_x_memLp a k)) (p.val.2.2 k))

theorem coordinateForm_continuous (a : Fin N → ℕ) (k : Fin N) :
    Continuous (coordinateForm a k) := by
  unfold coordinateForm
  fun_prop

private theorem coordinateForm_smooth (a : Fin N → ℕ) (k : Fin N)
    {u : Cartesian N → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    coordinateForm a k (fromSmooth hu hc) =
      ((a k : ℝ)+1/2) • @inner ℂ (Ltwo N) _ (complexMode a) (fromSmooth hu hc).val.1 := by
  let v : Cartesian N := Pi.single k (1 : ℝ)
  let f := partialMode a k
  have hf : ContDiff ℝ 1 f := partialMode_contDiff a k
  have hfu : Continuous (fun x => fderiv ℝ u x v) :=
    (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp (hu.continuous_fderiv (by norm_num))
  have hff : Continuous (fun x => fderiv ℝ f x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf.continuous_fderiv (by norm_num))
  have hi : (∫ x, f x • fderiv ℝ u x v) = -∫ x, fderiv ℝ f x v • u x :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((hff.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_left)
      ((hf.continuous.smul hfu).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).smul_left))
      ((hf.continuous.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_left)
      (hf.differentiable (by norm_num)) (hu.differentiable (by norm_num))
  have ha := fromSmooth_state_ae hu hc
  have hb := fromSmooth_derivative_ae hu hc k
  have hd : (⇑((fromSmooth hu hc).val.2.2 k) : Cartesian N → ℂ) =ᵐ[volume] (fun x => x k • u x) := by
    filter_upwards [(fromSmooth hu hc).property.2 k,ha] with x h1 h2
    exact h1.trans (congrArg (x k • ·) h2)
  rw [coordinateForm, ofRealLtwo_inner,ofRealLtwo_inner,complexMode_inner]
  have hA : (∫ x, partialMode a k x • (fromSmooth hu hc).val.2.1 k x) =
      ∫ x, f x • fderiv ℝ u x v :=
    integral_congr_ae (hb.mono (fun x hx => congrArg (partialMode a k x • ·) hx))
  have hB : (∫ x, (x k * productMode a x) • (fromSmooth hu hc).val.2.2 k x) =
      ∫ x, (x k * productMode a x) • (x k • u x) :=
    integral_congr_ae (hd.mono (fun x hx => congrArg ((x k * productMode a x) • ·) hx))
  have hC : (∫ x, productMode a x • (fromSmooth hu hc).val.1 x) =
      ∫ x, productMode a x • u x :=
    integral_congr_ae (ha.mono (fun x hx => congrArg (productMode a x • ·) hx))
  rw [hA,hB,hC]
  rw [hi,← integral_neg]
  have hI : Integrable (fun x => -(fderiv ℝ f x v • u x)) :=
    ((hff.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_left).neg
  have hJ : Integrable (fun x => (x k * productMode a x) • (x k • u x)) :=
    (((continuous_apply k).mul (productMode_continuous a)).smul
      ((continuous_apply k).smul hu.continuous)).integrable_of_hasCompactSupport
        (hc.smul_left.smul_left)
  rw [← integral_add hI hJ, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  change (1/2:ℝ) • (-(fderiv ℝ f x v • u x) + (x k * productMode a x) • (x k • u x)) =
    ((a k : ℝ)+1/2) • (productMode a x • u x)
  rw [← neg_smul,smul_smul,← add_smul,smul_smul,smul_smul]
  congr 1
  dsimp only [f,v]
  linear_combination product_oscillator_coordinate a k x

theorem coordinateForm_eq_eigen (a : Fin N → ℕ) (k : Fin N) (p : trappedSubmodule N) :
    coordinateForm a k p =
      ((a k : ℝ)+1/2) • @inner ℂ (Ltwo N) _ (complexMode a) p.val.1 := by
  let C := {p : trappedSubmodule N | coordinateForm a k p =
      ((a k : ℝ)+1/2) • @inner ℂ (Ltwo N) _ (complexMode a) p.val.1}
  have hC : IsClosed C := by
    apply isClosed_eq (coordinateForm_continuous a k)
    fun_prop
  have hs : smoothCore N ⊆ C := by
    rintro _ ⟨u,hu,hc,rfl⟩
    exact coordinateForm_smooth a k hu hc
  exact closure_minimal hs hC (smoothCore_dense p)

end MaYang.OscillatorModeForm
