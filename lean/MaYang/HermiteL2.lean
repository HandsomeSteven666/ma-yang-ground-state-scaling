import MaYang.HermitePolynomial
import MaYang.GaussianPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Orthonormal one-dimensional oscillator modes in the physical scaling. -/
open MeasureTheory Polynomial Filter
open scoped RealInnerProductSpace
namespace MaYang.HermiteL2
open HermitePolynomial GaussianPolynomial

noncomputable def poly (n : ℕ) : ℝ[X] :=
  ((hermite n).map (Int.castRingHom ℝ)).comp (C (Real.sqrt 2)*X)

theorem poly_eval (n : ℕ) (x : ℝ) :
    (poly n).eval x = aeval (Real.sqrt 2 * x) (hermite n) := by
  simp only [poly,eval_comp,eval_mul,eval_C,eval_X,aeval_def]
  rw [eval₂_eq_eval_map]
  rfl

theorem mode_eq_pg (n : ℕ) : mode n = pg (1/2) (poly n) := by
  funext x
  rw [mode_explicit,pg,poly_eval]
  congr 2
  ring

theorem mode_memLp (n : ℕ) : MemLp (mode n) 2 volume := by
  rw [mode_eq_pg]
  exact pg_memLp (by norm_num) _

theorem mode_deriv_memLp (n : ℕ) : MemLp (deriv (mode n)) 2 volume := by
  rw [mode_eq_pg,pg_deriv]
  exact pg_memLp (by norm_num) _

theorem mode_deriv2_memLp (n : ℕ) : MemLp (deriv (deriv (mode n))) 2 volume := by
  rw [mode_eq_pg,pg_deriv,pg_deriv]
  exact pg_memLp (by norm_num) _

theorem mode_x_memLp (n : ℕ) : MemLp (fun x => x * mode n x) 2 volume := by
  simp_rw [mode_eq_pg,pg_xMul]
  exact pg_memLp (by norm_num) _

theorem mode_ne_zero (n : ℕ) : mode n ≠ 0 := by
  intro h
  let P := (hermite n).map (Int.castRingHom ℝ)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hz (y : ℝ) : P.eval y = 0 := by
    have h' := congrFun h (y/Real.sqrt 2)
    rw [mode_explicit,Pi.zero_apply,mul_eq_zero] at h'
    rcases h' with hq | hq
    · rw [show Real.sqrt 2 * (y/Real.sqrt 2) = y by field_simp] at hq
      simpa only [P,aeval_def,eval₂_eq_eval_map] using hq
    · exact (Real.exp_ne_zero _ hq).elim
  have hP : P = 0 := Polynomial.zero_of_eval_zero _ hz
  have hn : hermite n = 0 := (Polynomial.map_eq_zero_iff (f := Int.castRingHom ℝ) Int.cast_injective).1 hP
  exact (hermite_monic n).ne_zero hn

private theorem mode_hasDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (mode n) (deriv (mode n) x) x := by
  rw [mode_eq_pg,pg_deriv]
  exact pg_hasDerivAt _ _ x

private theorem mode_hasDeriv2 (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (mode n)) (deriv (deriv (mode n)) x) x := by
  rw [mode_eq_pg,pg_deriv,pg_deriv]
  exact pg_hasDerivAt _ _ x

theorem mode_ibp (m n : ℕ) :
    (∫ x, mode m x * deriv (deriv (mode n)) x) =
      - ∫ x, deriv (mode m) x * deriv (mode n) x := by
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (mode_hasDeriv m) (mode_hasDeriv2 n)
    ((mode_memLp m).integrable_mul (mode_deriv2_memLp n))
    ((mode_deriv_memLp m).integrable_mul (mode_deriv_memLp n))
    ((mode_memLp m).integrable_mul (mode_deriv_memLp n))

noncomputable def modePair (m n : ℕ) : ℝ :=
  (1/2 : ℝ)*(∫ x, deriv (mode m) x * deriv (mode n) x) +
    (1/2 : ℝ)*(∫ x, (x*mode m x)*(x*mode n x))

theorem mode_pair_energy (m n : ℕ) :
    modePair m n = ((n:ℝ)+1/2)*(∫ x, mode m x * mode n x) := by
  have h₁ := ((mode_memLp m).integrable_mul (mode_deriv2_memLp n)).const_mul (-(1/2 : ℝ))
  have h₂ := ((mode_x_memLp m).integrable_mul (mode_x_memLp n)).const_mul (1/2 : ℝ)
  change Integrable (fun x => -(1/2 : ℝ) * (mode m x * deriv (deriv (mode n)) x)) at h₁
  change Integrable (fun x => (1/2 : ℝ) * ((x*mode m x)*(x*mode n x))) at h₂
  have he (x : ℝ) :
      -(1/2 : ℝ) * (mode m x * deriv (deriv (mode n)) x) +
         (1/2 : ℝ) * ((x*mode m x)*(x*mode n x)) =
       ((n:ℝ)+1/2) * (mode m x * mode n x) := by
    linear_combination mode m x * mode_oscillator n x
  have h : (∫ x, -(1/2 : ℝ) * (mode m x * deriv (deriv (mode n)) x) +
      (1/2 : ℝ) * ((x*mode m x)*(x*mode n x))) = _ :=
    integral_congr_ae (Eventually.of_forall he)
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul,
    mode_ibp] at h
  unfold modePair
  linarith only [h]

theorem mode_orthogonal {m n : ℕ} (h : m ≠ n) :
    (∫ x, mode m x * mode n x) = 0 := by
  have hsym : modePair m n = modePair n m := by
    unfold modePair
    congr 1
    · congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun _ => mul_comm _ _)
    · congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun _ => mul_comm _ _)
  rw [mode_pair_energy,mode_pair_energy] at hsym
  have hI : (∫ x, mode n x * mode m x) = ∫ x, mode m x * mode n x :=
    integral_congr_ae (Eventually.of_forall (fun _ => mul_comm _ _))
  rw [hI,← sub_eq_zero,← sub_mul] at hsym
  have hd : (n:ℝ)+1/2-((m:ℝ)+1/2) ≠ 0 := by
    intro hc
    have hn : (n:ℝ) = m := by linarith
    exact h.symm (by exact_mod_cast hn)
  exact (mul_eq_zero.mp hsym).resolve_left hd

noncomputable def modeL2 (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (mode_memLp n).toLp (mode n)

theorem modeL2_ae (n : ℕ) : (⇑(modeL2 n) : ℝ → ℝ) =ᵐ[volume] mode n :=
  (mode_memLp n).coeFn_toLp

theorem modeL2_ne_zero (n : ℕ) : modeL2 n ≠ 0 := by
  intro h
  have he := modeL2_ae n
  rw [h] at he
  have hc : Continuous (mode n) := by rw [mode_eq_pg]; exact pg_continuous _ _
  exact mode_ne_zero n ((Continuous.ae_eq_iff_eq volume hc continuous_const).mp
    (he.symm.trans (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ))))

theorem modeL2_inner (m n : ℕ) :
    ⟪modeL2 m, modeL2 n⟫ = ∫ x, mode m x * mode n x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [modeL2_ae m,modeL2_ae n] with x hm hn
  rw [hm,hn]
  simp [real_inner_comm,mul_comm]

noncomputable def normalizedL2 (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  ‖modeL2 n‖⁻¹ • modeL2 n

theorem normalizedL2_norm (n : ℕ) : ‖normalizedL2 n‖ = 1 := by
  have h := norm_pos_iff.2 (modeL2_ne_zero n)
  rw [normalizedL2,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 h),inv_mul_cancel₀ h.ne']

theorem normalizedL2_orthonormal : Orthonormal ℝ normalizedL2 := by
  rw [orthonormal_iff_ite]
  intro m n
  by_cases h : m = n
  · subst n
    simp [real_inner_self_eq_norm_sq,normalizedL2_norm]
  · simp only [if_neg h,normalizedL2,real_inner_smul_left,real_inner_smul_right,
      modeL2_inner,mode_orthogonal h,mul_zero]

noncomputable def normalized (n : ℕ) (x : ℝ) : ℝ := ‖modeL2 n‖⁻¹ * mode n x

theorem normalized_continuous (n : ℕ) : Continuous (normalized n) := by
  unfold normalized
  rw [mode_eq_pg]
  exact continuous_const.mul (pg_continuous _ _)

theorem normalized_memLp (n : ℕ) : MemLp (normalized n) 2 volume :=
  (mode_memLp n).const_mul _

theorem normalized_ae (n : ℕ) : (⇑(normalizedL2 n) : ℝ → ℝ) =ᵐ[volume] normalized n := by
  unfold normalizedL2 normalized
  filter_upwards [Lp.coeFn_smul (‖modeL2 n‖⁻¹) (modeL2 n),modeL2_ae n] with x hx hy
  rw [hx,Pi.smul_apply,hy]
  rfl

theorem normalized_integral (m n : ℕ) :
    (∫ x, normalized m x * normalized n x) = if m=n then 1 else 0 := by
  have h := (orthonormal_iff_ite.1 normalizedL2_orthonormal) m n
  rw [L2.inner_def] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [normalized_ae m,normalized_ae n] with x hm hn
  rw [hm,hn]
  simp [real_inner_comm,mul_comm]

theorem normalized_deriv (n : ℕ) :
    deriv (normalized n) = fun x => ‖modeL2 n‖⁻¹ * deriv (mode n) x :=
  funext fun x => ((mode_hasDeriv n x).const_mul _).deriv

theorem normalized_hasDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (normalized n) (deriv (normalized n) x) x := by
  rw [normalized_deriv]
  exact (mode_hasDeriv n x).const_mul _

theorem normalized_deriv2 (n : ℕ) :
    deriv (deriv (normalized n)) = fun x => ‖modeL2 n‖⁻¹ * deriv (deriv (mode n)) x := by
  rw [normalized_deriv]
  exact funext fun x => ((mode_hasDeriv2 n x).const_mul _).deriv

theorem normalized_hasDeriv2 (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (normalized n)) (deriv (deriv (normalized n)) x) x := by
  rw [normalized_deriv2,normalized_deriv]
  exact (mode_hasDeriv2 n x).const_mul _

theorem normalized_deriv_continuous (n : ℕ) : Continuous (deriv (normalized n)) := by
  rw [normalized_deriv,mode_eq_pg,pg_deriv]
  exact continuous_const.mul (pg_continuous _ _)

theorem normalized_deriv_memLp (n : ℕ) : MemLp (deriv (normalized n)) 2 volume := by
  rw [normalized_deriv]
  exact (mode_deriv_memLp n).const_mul _

theorem normalized_deriv2_memLp (n : ℕ) : MemLp (deriv (deriv (normalized n))) 2 volume := by
  rw [normalized_deriv2]
  exact (mode_deriv2_memLp n).const_mul _

theorem normalized_x_memLp (n : ℕ) : MemLp (fun x => x * normalized n x) 2 volume := by
  have he : (fun x => x * normalized n x) = fun x => ‖modeL2 n‖⁻¹ * (x * mode n x) := by
    funext x
    simp [normalized,mul_left_comm]
  rw [he]
  exact (mode_x_memLp n).const_mul _

theorem normalized_oscillator (n : ℕ) (x : ℝ) :
    -(1/2 : ℝ) * deriv (deriv (normalized n)) x + (x^2/2)*normalized n x =
      ((n : ℝ)+1/2) * normalized n x := by
  rw [normalized_deriv2]
  unfold normalized
  linear_combination ‖modeL2 n‖⁻¹ * mode_oscillator n x

theorem normalized_deriv2_continuous (n : ℕ) : Continuous (deriv (deriv (normalized n))) := by
  have h (x : ℝ) : deriv (deriv (normalized n)) x =
      (x^2 - (2*(n : ℝ)+1))*normalized n x := by
    linarith [normalized_oscillator n x]
  rw [funext h]
  exact ((continuous_id.pow 2).sub continuous_const).mul (normalized_continuous n)

theorem normalized_formPair (m n : ℕ) :
    (1/2 : ℝ)*(∫ x, deriv (normalized m) x * deriv (normalized n) x) +
      (1/2 : ℝ)*(∫ x, (x*normalized m x)*(x*normalized n x)) =
      ((n:ℝ)+1/2)*(if m=n then 1 else 0) := by
  have pull (f g : ℝ → ℝ) (a b : ℝ) :
      (∫ x, (a*f x)*(b*g x)) = (a*b)*(∫ x, f x*g x) := by
    simp_rw [show ∀ x, (a*f x)*(b*g x) = (a*b)*(f x*g x) by intro x; ring, integral_const_mul]
  have hnorm := normalized_integral m n
  unfold normalized at hnorm
  rw [pull] at hnorm
  simp only [normalized_deriv]
  rw [pull]
  have hx (k : ℕ) (x : ℝ) : x * normalized k x = ‖modeL2 k‖⁻¹ * (x*mode k x) := by
    simp [normalized,mul_left_comm]
  simp_rw [hx,pull]
  rw [← hnorm]
  have he := mode_pair_energy m n
  unfold modePair at he
  linear_combination (‖modeL2 m‖⁻¹*‖modeL2 n‖⁻¹) * he

end MaYang.HermiteL2
