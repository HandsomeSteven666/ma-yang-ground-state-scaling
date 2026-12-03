import MaYang.HermiteMoments
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Fourier uniqueness for the integrable real densities occurring in
the Hermite completeness proof. -/
open MeasureTheory Filter
open scoped ENNReal
namespace MaYang.FourierUniqueness

private noncomputable def density (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

private theorem finite_density {f : ℝ → ℝ} (hf : Integrable f) :
    IsFiniteMeasure (density f) := by
  constructor
  unfold density
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply lt_of_le_of_lt (lintegral_mono _)
    hf.2
  intro x
  change ENNReal.ofReal (f x) ≤ ‖f x‖ₑ
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

noncomputable def chi (t x : ℝ) : ℂ := Complex.exp ((t:ℂ)*x*Complex.I)

private theorem chi_norm (t x : ℝ) : ‖chi t x‖ = 1 := by
  simp [chi, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem chi_smul_integrable {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun x => f x • chi t x) := by
  apply hf.norm.mono'
  · exact hf.aestronglyMeasurable.smul ((by unfold chi; fun_prop : Continuous (chi t)).aestronglyMeasurable)
  filter_upwards with x
  simp [norm_smul,chi_norm]

theorem ae_zero_of_real_fourier_zero {f : ℝ → ℝ} (hf : Integrable f)
    (hz : ∀ t : ℝ, (∫ x, f x • chi t x) = 0) :
    f =ᵐ[volume] 0 := by
  let P := density f
  let N := density (fun x => -f x)
  have hmf := hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmn : AEMeasurable (fun x => ENNReal.ofReal (-f x)) volume :=
    hf.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  letI : IsFiniteMeasure P := finite_density hf
  letI : IsFiniteMeasure N := finite_density hf.neg
  have he : charFun P = charFun N := by
    funext t
    rw [charFun_apply_real,charFun_apply_real]
    change (∫ x, chi t x ∂P) = ∫ x, chi t x ∂N
    unfold P N density
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmf (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hmn (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal',Pi.neg_apply]
    apply sub_eq_zero.mp
    have h1 := chi_smul_integrable hf.pos_part t
    have h2 : Integrable (fun x => max (-f x) 0 • chi t x) := chi_smul_integrable hf.neg.pos_part t
    rw [← integral_sub h1 h2]
    convert hz t using 1
    apply integral_congr_ae
    filter_upwards with x
    change max (f x) 0 • chi t x - max (-f x) 0 • chi t x = f x • chi t x
    rw [← sub_smul, max_zero_sub_eq_self]
  have h := Measure.ext_of_charFun he
  have hw := (withDensity_eq_iff_of_sigmaFinite hmf hmn).mp h
  filter_upwards [hw] with x hx
  have h' := congrArg ENNReal.toReal hx
  simp only [Function.comp_apply,ENNReal.toReal_ofReal',Pi.neg_apply] at h'
  change f x = 0
  rw [← max_zero_sub_eq_self (f x),h',sub_self]


open WeakContact HermitePolynomial HermiteL2 HermiteMoments GaussianPolynomial

theorem ae_zero_of_real_hermite_moments {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (h : ∀ n, (∫ x : ℝ, mode n x * f x) = 0) :
    f =ᵐ[volume] 0 := by
  let g (x : ℝ) := Real.exp (-(x^2/2))*f x
  have kg : (fun x : ℝ => Real.exp (-(x^2/2))) = pg (1/2) 1 := by
    funext x
    simp [pg]
    ring
  have hl : MemLp (fun x : ℝ => Real.exp (-(x^2/2))) 2 volume := by
    rw [kg]
    exact pg_memLp (by norm_num) _
  have hg : Integrable g := kernel_pairing_integrable hl hf
  have hf' : MemLp (fun x => (f x : ℂ)) 2 volume :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
      |> fun hmf => hf.of_le_mul (c := 1) hmf (Eventually.of_forall (fun x => by simp))
  have hm (n : ℕ) : (∫ x : ℝ, mode n x • (f x : ℂ)) = 0 := by
    simp_rw [Complex.real_smul, ← Complex.ofReal_mul,integral_complex_ofReal,h,Complex.ofReal_zero]
  have hz : g =ᵐ[volume] 0 := by
    apply ae_zero_of_real_fourier_zero hg
    intro t
    have H := gaussian_exponential_zero_of_hermite hf' hm ((t:ℂ)*Complex.I)
    convert H using 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [g,chi,Complex.real_smul,Complex.ofReal_mul]
    rw [show (t:ℂ) * Complex.I * (x:ℂ) = (t:ℂ) * (x:ℂ) * Complex.I by ring]
    ring
  filter_upwards [hz] with x hx
  change Real.exp (-(x^2/2)) * f x = 0 at hx
  exact (mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _)

theorem ae_zero_of_complex_hermite_moments {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (h : ∀ n, (∫ x : ℝ, mode n x • f x) = 0) :
    f =ᵐ[volume] 0 := by
  have hRe : (fun x => (f x).re) =ᵐ[volume] 0 := by
    apply ae_zero_of_real_hermite_moments hf.re
    intro n
    have hi := kernel_pairing_integrable (mode_memLp n) hf
    have H := integral_re hi
    rw [h n] at H
    convert H using 1
    apply integral_congr_ae
    filter_upwards with x
    change mode n x * (f x).re = (mode n x • f x).re
    simp [Complex.real_smul, Complex.mul_re]
  have hIm : (fun x => (f x).im) =ᵐ[volume] 0 := by
    apply ae_zero_of_real_hermite_moments hf.im
    intro n
    have hi := kernel_pairing_integrable (mode_memLp n) hf
    have H := integral_im hi
    rw [h n] at H
    convert H using 1
    apply integral_congr_ae
    filter_upwards with x
    change mode n x * (f x).im = (mode n x • f x).im
    simp [Complex.real_smul, Complex.mul_im]
  filter_upwards [hRe,hIm] with x hr hi
  exact Complex.ext hr hi


theorem ae_zero_of_normalized_hermite_moments {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (h : ∀ n, (∫ x : ℝ, normalized n x • f x) = 0) :
    f =ᵐ[volume] 0 := by
  apply ae_zero_of_complex_hermite_moments hf
  intro n
  have hn := h n
  simp_rw [normalized, mul_smul, integral_smul] at hn
  exact (smul_eq_zero.mp hn).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (modeL2_ne_zero n)))

end MaYang.FourierUniqueness
