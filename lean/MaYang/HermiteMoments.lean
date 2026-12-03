import MaYang.HermiteL2
import MaYang.WeakContact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Polynomial.Sequence

/-! The analytic moment step used for oscillator completeness. -/
open MeasureTheory Polynomial
open scoped BigOperators ENNReal
namespace MaYang.HermiteMoments

theorem exponential_pairing_zero_of_moments
    (h : ℝ → ℂ) (hm : AEStronglyMeasurable h volume)
    (hz : ∀ n : ℕ, (∫ x : ℝ, (x:ℂ)^n*h x) = 0)
    (c : ℂ) (hE : Integrable (fun x : ℝ => Real.exp (‖c‖ * |x|)*‖h x‖)) :
    (∫ x : ℝ, Complex.exp (c*x)*h x) = 0 := by
  let A (n : ℕ) (x : ℝ) : ℂ := (c*(x:ℂ))^n / (n.factorial:ℂ)*h x
  have ha (n : ℕ) : AEStronglyMeasurable (A n) volume := by
    dsimp [A]
    exact (by fun_prop : Continuous (fun x : ℝ => (c*(x:ℂ))^n / (n.factorial:ℂ))).measurable.aestronglyMeasurable.mul hm
  have aNorm (n : ℕ) (x : ℝ) :
      ‖A n x‖ = (‖c‖ * |x|)^n / (n.factorial:ℝ) * ‖h x‖ := by
    simp [A, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have hNorm (x : ℝ) :
      HasSum (fun n => ‖A n x‖) (Real.exp (‖c‖ * |x|) * ‖h x‖) := by
    simp_rw [aNorm]
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℝ _).mul_right _
  have hEnorm (x : ℝ) :
      ∑' n, ‖A n x‖ₑ = ENNReal.ofReal (Real.exp (‖c‖ * |x|)*‖h x‖) := by
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (A n x)) (hNorm x).summable,
      (hNorm x).tsum_eq]
  have hin : (∑' n, ∫⁻ x, ‖A n x‖ₑ) ≠ ∞ := by
    rw [← lintegral_tsum (fun n => (ha n).enorm)]
    simp_rw [hEnorm]
    have hE' := hE.2
    rw [hasFiniteIntegral_def] at hE'
    apply LT.lt.ne
    convert hE' using 1
    apply lintegral_congr
    intro x
    rw [← ofReal_norm,Real.norm_of_nonneg (by positivity)]
  have he (x : ℝ) : ∑' n, A n x = Complex.exp (c*x)*h x := by
    rw [Complex.exp_eq_exp_ℂ]
    exact ((NormedSpace.expSeries_div_hasSum_exp ℂ (c*x)).mul_right (h x)).tsum_eq
  rw [show (fun x : ℝ => Complex.exp (c*x)*h x) = fun x => ∑' n, A n x from funext (fun x => (he x).symm)]
  rw [integral_tsum ha hin]
  have hz' (n : ℕ) : (∫ x : ℝ, A n x) = 0 := by
    have heq (x : ℝ) : A n x = (c^n/(n.factorial:ℂ))*((x:ℂ)^n*h x) := by
      unfold A
      rw [mul_pow]
      ring
    simp_rw [heq, integral_const_mul, hz, mul_zero]
  simp [hz']


/-- The exponential moment enclosure for a Gaussian times any L² input
requires no smoothness or boundedness of that input. -/
theorem gaussian_exponential_envelope {f : ℝ → ℂ} (hf : MemLp f 2 volume) (B : ℝ) :
    Integrable (fun x : ℝ => Real.exp (B*|x|) *
      ‖(Real.exp (-(x^2/2)) : ℝ) • f x‖) := by
  let k (x : ℝ) := Real.exp (-(1/4:ℝ)*x^2)
  have hk : MemLp k 2 volume := by
    have he : k = GaussianPolynomial.pg (1/4) (1 : ℝ[X]) := by
      funext x
      simp [k,GaussianPolynomial.pg]
    rw [he]
    exact GaussianPolynomial.pg_memLp (by norm_num) _
  have hi := ((WeakContact.kernel_pairing_integrable hk hf).norm).const_mul (Real.exp (B^2))
  apply hi.mono'
    ((by fun_prop : Continuous (fun x : ℝ => Real.exp (B*|x|))).aestronglyMeasurable.mul
      (((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x^2/2)))).aestronglyMeasurable.smul
       hf.aestronglyMeasurable).norm))
  filter_upwards with x
  change ‖Real.exp (B*|x|) * ‖(Real.exp (-(x^2/2)) : ℝ) • f x‖‖ ≤
    Real.exp (B^2) * ‖k x • f x‖
  rw [Real.norm_of_nonneg (by positivity), norm_smul,norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ k x)]
  rw [← mul_assoc, ← Real.exp_add, ← mul_assoc]
  dsimp [k]
  rw [← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (|x|/2-B),sq_abs x]


noncomputable def hermiteSequence : Polynomial.Sequence ℝ where
  elems' := HermiteL2.poly
  degree_eq' n := by
    have hl : (C (Real.sqrt 2) * X : ℝ[X]).natDegree = 1 :=
      natDegree_C_mul_X (Real.sqrt 2) (by positivity)
    have hm : ((hermite n).map (Int.castRingHom ℝ)).Monic :=
      (hermite_monic n).map _
    have hn : (HermiteL2.poly n).natDegree = n := by
      rw [HermiteL2.poly,natDegree_comp,hl,mul_one,
        natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℝ)),natDegree_hermite]
    have hp : HermiteL2.poly n ≠ 0 := by
      unfold HermiteL2.poly
      intro hz
      rcases comp_eq_zero_iff.mp hz with he | he
      · exact hm.ne_zero he
      · rw [he.2, natDegree_C] at hl
        contradiction
    rw [degree_eq_natDegree hp,hn]

open GaussianPolynomial WeakContact HermiteL2 HermitePolynomial

noncomputable def polynomialMoments (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    ℝ[X] →ₗ[ℝ] ℂ where
  toFun p := ∫ x, pg (1/2) p x • f x
  map_add' p q := by
    have hp := kernel_pairing_integrable (pg_memLp (by norm_num : (0:ℝ)<1/2) p) hf
    have hq := kernel_pairing_integrable (pg_memLp (by norm_num : (0:ℝ)<1/2) q) hf
    have he (x : ℝ) : pg (1/2) (p+q) x • f x = pg (1/2) p x • f x + pg (1/2) q x • f x := by
      simp [pg,add_mul,add_smul]
    simp_rw [he]
    exact integral_add hp hq
  map_smul' c p := by
    have he (x : ℝ) : pg (1/2) (c • p) x • f x = c • (pg (1/2) p x • f x) := by
      simp [pg,Polynomial.smul_eq_C_mul,mul_assoc,smul_smul]
    simp_rw [he]
    exact integral_smul _ _

theorem polynomial_moments_zero_of_hermite {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (h : ∀ n, (∫ x : ℝ, mode n x • f x) = 0) :
    polynomialMoments f hf = 0 := by
  have he : Submodule.span ℝ (Set.range hermiteSequence) = ⊤ :=
    hermiteSequence.span (fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (hermiteSequence.ne_zero i)))
  apply LinearMap.ext
  intro p
  have hs : Submodule.span ℝ (Set.range hermiteSequence) ≤ LinearMap.ker (polynomialMoments f hf) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change (∫ x : ℝ, pg (1/2) (poly n) x • f x) = 0
    rw [← mode_eq_pg]
    exact h n
  change polynomialMoments f hf p = 0
  apply LinearMap.mem_ker.mp (hs _)
  rw [he]
  exact Submodule.mem_top

/-- Any L² vector orthogonal to the oscillator modes has vanishing
Fourier–Laplace pairing after multiplication by the physical Gaussian. -/
theorem gaussian_exponential_zero_of_hermite {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (h : ∀ n, (∫ x : ℝ, mode n x • f x) = 0) (c : ℂ) :
    (∫ x : ℝ, Complex.exp (c*x) * ((Real.exp (-(x^2/2)) : ℝ) • f x)) = 0 := by
  apply exponential_pairing_zero_of_moments _ ?_ ?_ c (gaussian_exponential_envelope hf ‖c‖)
  · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x^2/2)))).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · intro n
    have H := congrArg (fun F : ℝ[X] →ₗ[ℝ] ℂ => F (X^n)) (polynomial_moments_zero_of_hermite hf h)
    change (∫ x : ℝ, pg (1/2) (X^n) x • f x) = 0 at H
    convert H using 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [pg,eval_pow,eval_X,Complex.real_smul,Complex.ofReal_mul, Complex.ofReal_pow]
    rw [show -(x^2/2) = -(1/2:ℝ)*x^2 by ring, mul_assoc]

end MaYang.HermiteMoments
