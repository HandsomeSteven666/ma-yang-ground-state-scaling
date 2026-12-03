import MaYang.HermiteL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! One-dimensional finite-band density bound for oscillator Slater trials. -/
open Filter MeasureTheory Set Polynomial
open scoped Topology
namespace MaYang.HermiteBand
open HermiteL2 GaussianPolynomial

private theorem pg_tendsto (p : ℝ[X]) :
    Tendsto (pg (1/2) p) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    have he : Tendsto (fun x : ℝ => Real.exp (-(1/2:ℝ)*x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
      (b := (1/2:ℝ)) (by norm_num) (n:ℝ)).tendsto_zero_of_tendsto he
    have H := tendsto_const_nhds (x := c) |>.mul h
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp [pg, Polynomial.eval_monomial, abs_of_nonneg hx, Real.rpow_natCast, mul_assoc]
  | add p q hp hq =>
    have h := hp.add hq
    rw [add_zero] at h
    apply h.congr'
    exact Eventually.of_forall (fun x => by simp [pg,add_mul])

theorem normalized_tendsto (n : ℕ) : Tendsto (normalized n) atTop (𝓝 0) := by
  unfold normalized
  rw [mode_eq_pg]
  simpa using (tendsto_const_nhds (x := ‖modeL2 n‖⁻¹)).mul (pg_tendsto (poly n))

theorem normalized_tendsto_atBot (n : ℕ) : Tendsto (normalized n) atBot (𝓝 0) := by
  unfold normalized
  rw [mode_eq_pg]
  have h := (pg_tendsto ((poly n).comp (-Polynomial.X))).comp tendsto_neg_atBot_atTop
  have he : (pg (1/2) ((poly n).comp (-Polynomial.X)) ∘ fun x : ℝ => -x) =
      pg (1/2) (poly n) := by
    funext x
    simp [Function.comp_def,pg,Polynomial.eval_comp]
  rw [he] at h
  simpa using (tendsto_const_nhds (x := ‖modeL2 n‖⁻¹)).mul h

/-- Full-line upper bound on point evaluation, with a free Young parameter. -/
theorem point_sq_le {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hf2 : MemLp f 2 volume) (hg2 : MemLp g 2 volume)
    (hdec : Tendsto f atTop (𝓝 0)) {l : ℝ} (hl : 0<l) (x : ℝ) :
    f x ^ 2 ≤ l*(∫ t, f t ^ 2) + (∫ t, g t ^ 2)/l := by
  let F : ℝ → ℝ := fun t => f t ^ 2
  let G : ℝ → ℝ := fun t => 2*(f t*g t)
  have hG : Integrable G := (hf2.integrable_mul hg2).const_mul _
  have hF : ∀ t, HasDerivAt F (G t) t := by
    intro t
    convert (hf t).pow 2 using 1
    dsimp [G]
    ring
  have hdec' : Tendsto F atTop (𝓝 0) := by simpa [F] using hdec.pow 2
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := x) (fun t _ => hF t) hG.integrableOn hdec'
  have hfI : Integrable F := by
    simpa [F,pow_two] using hf2.integrable_mul hf2
  have hgI : Integrable (fun t => g t ^ 2) := by
    simpa [pow_two] using hg2.integrable_mul hg2
  let H : ℝ → ℝ := fun t => l*F t+(g t)^2/l
  have hH : Integrable H := (hfI.const_mul _).add (hgI.div_const _)
  have hp (t : ℝ) : -(G t) ≤ H t := by
    apply (le_of_mul_le_mul_right ?_ hl)
    dsimp [G,H,F]
    calc
      -(2 * (f t * g t)) * l ≤ (l*f t)^2 + (g t)^2 := by
        nlinarith only [sq_nonneg (l*f t+g t)]
      _ = (l * f t ^ 2 + g t ^ 2 / l) * l := by
        field_simp
        ring
  have he : (∫ t in Ioi x, -(G t)) = f x ^ 2 := by
    rw [integral_neg,hFTC,zero_sub,neg_neg]
  calc
    f x ^ 2 = ∫ t in Ioi x, -(G t) := he.symm
    _ ≤ ∫ t in Ioi x, H t := integral_mono hG.neg.integrableOn hH.integrableOn hp
    _ ≤ ∫ t, H t := setIntegral_le_integral hH (Eventually.of_forall (fun t => by
      dsimp [H,F]
      positivity))
    _ = _ := by
      simp [H,F,integral_add (hfI.const_mul _) (hgI.div_const _),integral_const_mul,
        integral_div]

noncomputable def band (N : ℕ) (a : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i, a i * normalized i.val x

noncomputable def bandD (N : ℕ) (a : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i, a i * deriv (normalized i.val) x

theorem band_hasDeriv (N : ℕ) (a : Fin N → ℝ) (x : ℝ) :
    HasDerivAt (band N a) (bandD N a x) x :=
  HasDerivAt.sum (u := Finset.univ) fun i _ => (normalized_hasDeriv i.val x).const_mul (a i)

theorem band_memLp (N : ℕ) (a : Fin N → ℝ) : MemLp (band N a) 2 volume :=
  memLp_finset_sum _ (fun i _ => (normalized_memLp i.val).const_mul (a i))

theorem bandD_memLp (N : ℕ) (a : Fin N → ℝ) : MemLp (bandD N a) 2 volume :=
  memLp_finset_sum _ (fun i _ => (normalized_deriv_memLp i.val).const_mul (a i))

theorem band_tendsto (N : ℕ) (a : Fin N → ℝ) : Tendsto (band N a) atTop (𝓝 0) := by
  have H (i : Fin N) : Tendsto (fun x => a i * normalized i.val x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a i)).mul (normalized_tendsto i.val)
  simpa [band] using tendsto_finset_sum Finset.univ (fun i _ => H i)

private theorem integral_band_mul {N : ℕ} (a b : Fin N → ℝ)
    (f g : Fin N → ℝ → ℝ) (hf : ∀ i, MemLp (f i) 2 volume)
    (hg : ∀ i, MemLp (g i) 2 volume) :
    (∫ x, (∑ i, a i * f i x)*(∑ j, b j*g j x)) =
      ∑ i, ∑ j, (a i*b j)*(∫ x, f i x*g j x) := by
  have hInt (i j : Fin N) : Integrable (fun x => (a i*f i x)*(b j*g j x)) :=
    ((hf i).const_mul _).integrable_mul ((hg j).const_mul _)
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hInt i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hInt _ j)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [show ∀ x, a i*f i x*(b j*g j x)=(a i*b j)*(f i x*g j x) by intro x; ring,
    integral_const_mul]

theorem band_mass (N : ℕ) (a : Fin N → ℝ) : (∫ x, band N a x ^ 2) = ∑ i, a i ^ 2 := by
  classical
  simp only [band,pow_two]
  rw [integral_band_mul a a (fun i => normalized i.val) (fun i => normalized i.val)
    (fun i => normalized_memLp i.val) (fun i => normalized_memLp i.val)]
  simp only [normalized_integral]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem band_form (N : ℕ) (a : Fin N → ℝ) :
    (1/2:ℝ)*(∫ x, bandD N a x ^ 2) + (1/2:ℝ)*(∫ x, (x * band N a x)^2) =
      ∑ i, ((i.val:ℝ)+1/2)*a i^2 := by
  classical
  have htrap (x : ℝ) : x * band N a x = ∑ i, a i*(x*normalized i.val x) := by
    unfold band
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [bandD,htrap,pow_two]
  rw [integral_band_mul a a (fun i => deriv (normalized i.val)) (fun i => deriv (normalized i.val))
     (fun i => normalized_deriv_memLp i.val) (fun i => normalized_deriv_memLp i.val)]
  rw [integral_band_mul a a (fun i x => x*normalized i.val x) (fun i x => x*normalized i.val x)
     (fun i => normalized_x_memLp i.val) (fun i => normalized_x_memLp i.val)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [show ∀ (u v A B : ℝ), 1/2*(u*v*A)+1/2*(u*v*B)=(u*v)*(1/2*A+1/2*B)
    by intros; ring, normalized_formPair, Fin.val_inj, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring


theorem band_kinetic (N : ℕ) (a : Fin N → ℝ) :
    (∫ x, bandD N a x ^ 2) ≤ (2*(N:ℝ))*(∑ i, a i^2) := by
  have h := band_form N a
  have ht : 0 ≤ ∫ x, (x * band N a x)^2 := integral_nonneg fun _ => sq_nonneg _
  have hsum : (∑ i : Fin N, ((i.val:ℝ)+1/2)*a i^2) ≤ (N:ℝ)*(∑ i, a i^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hi : (i.val:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast i.isLt
    linarith
  linarith only [h,ht,hsum]

/-- The local density of the first N filled oscillator orbitals is O(sqrt N).
The proof bounds point evaluation on the entire band, not each orbital
separately. -/
theorem filled_density_le (N : ℕ) (x : ℝ) :
    (∑ i : Fin N, (normalized i.val x)^2) ≤ 2*Real.sqrt (2*(N:ℝ)) := by
  by_cases hn : N=0
  · subst N
    simp [Fin.sum_univ_zero]
  let l : ℝ := Real.sqrt (2*(N:ℝ))
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl : 0<l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l^2=2*(N:ℝ) := Real.sq_sqrt (by positivity)
  let a : Fin N → ℝ := fun i => normalized i.val x
  let M := ∑ i, a i^2
  have hM : 0≤M := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have heq : band N a x = M := by simp [band,M,a,pow_two]
  have hK := band_kinetic N a
  change (∫ y, bandD N a y ^ 2) ≤ (2*(N:ℝ))*M at hK
  have H := point_sq_le (band_hasDeriv N a) (band_memLp N a) (bandD_memLp N a)
    (band_tendsto N a) hl x
  rw [heq,band_mass] at H
  change M^2 ≤ l*M + (∫ y, bandD N a y ^ 2)/l at H
  have HD := div_le_div_of_nonneg_right hK hl.le
  rw [← hl2, show l^2*M/l=l*M by field_simp; ring] at HD
  have hN' : M^2 ≤ (2*l)*M := by linarith only [H,HD]
  change M ≤ 2*l
  rcases hM.eq_or_lt with h|h
  · rw [← h]
    positivity
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [hN']


noncomputable def filledDensity (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, (normalized i.val x)^2

theorem filledDensity_nonneg (N : ℕ) (x : ℝ) : 0≤filledDensity N x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem filledDensity_integrable (N : ℕ) : Integrable (filledDensity N) := by
  apply integrable_finset_sum
  intro i _
  simpa [pow_two] using (normalized_memLp i.val).integrable_mul (normalized_memLp i.val)

theorem filledDensity_integral (N : ℕ) : (∫ x, filledDensity N x) = (N:ℝ) := by
  unfold filledDensity
  have hInt (i : Fin N) : Integrable (fun x => normalized i.val x^2) := by
    simpa [pow_two] using (normalized_memLp i.val).integrable_mul (normalized_memLp i.val)
  rw [integral_finset_sum _ (fun i _ => hInt i)]
  simp only [pow_two,normalized_integral,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]

/-- Bounding the density-overlap integral costs O(M sqrt U), instead of a
bound proportional to the number of all pairs. This is an integral
of the two filled bands; identification with the spinor trace is separate. -/
theorem filledDensity_overlap (U M : ℕ) :
    (∫ x, filledDensity U x*filledDensity M x) ≤ 2*Real.sqrt (2*(U:ℝ))*(M:ℝ) := by
  let C : ℝ := 2*Real.sqrt (2*(U:ℝ))
  have hm := filledDensity_integrable M
  have hmC : Integrable (fun x => C*filledDensity M x) := hm.const_mul _
  have hle (x : ℝ) : filledDensity U x*filledDensity M x ≤ C*filledDensity M x :=
    mul_le_mul_of_nonneg_right (filled_density_le U x) (filledDensity_nonneg M x)
  have hmeas (N : ℕ) : AEStronglyMeasurable (filledDensity N) volume :=
    (filledDensity_integrable N).aestronglyMeasurable
  have hI : Integrable (fun x => filledDensity U x*filledDensity M x) :=
    hmC.mono' ((hmeas U).mul (hmeas M)) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (filledDensity_nonneg U x) (filledDensity_nonneg M x))]
      exact hle x)
  have hb := integral_mono hI hmC hle
  rwa [integral_const_mul,filledDensity_integral] at hb

end MaYang.HermiteBand
