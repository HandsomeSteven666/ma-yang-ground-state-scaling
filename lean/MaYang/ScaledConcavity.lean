import MaYang.WeakAttractiveScaling

/-! Concavity and compact-interval stiffness bounds of the genuine scaled
finite-size variational energies. -/
open Set
namespace MaYang.ScaledConcavity
open PhysicalSpin PhysicalLadderEnergy PhysicalSpinDecomposition RepulsivePenalty
open PolarizedRepulsiveScaling

theorem top_bdd_below (n M : ℕ) (hA : 2*M≤n+2) (c : ℝ) :
    BddBelow (quotients (n:=n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c) := by
  by_cases hc : 0≤c
  · use 0
    rintro x ⟨u,_,hm,rfl⟩
    rw [rayleigh_eq_oscillator_penalty c u hm]
    exact add_nonneg (oscillator_nonneg u hm) (mul_nonneg hc (penalty_nonneg u hm))
  · refine ⟨(1-1)*OscillatorFreeLower.freeBound n M-(14/3)*(M:ℝ)*(-c)^2/1,?_⟩
    rintro x ⟨u,hu,hm,rfl⟩
    have h := WeakAttractiveScaling.rayleigh_lower n M hA u hu hm
      (a:= -c) (θ:=1) (by linarith [lt_of_not_ge hc]) zero_lt_one le_rfl
    rwa [neg_neg] at h

theorem original_eq_top (n M : ℕ) (hA : 2*M≤n+2) (c : ℝ) :
    originalEnergy n M c = sInf (quotients (n:=n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c) := by
  unfold originalEnergy
  have hJ : (0:ℝ)≤(n+2:ℝ)/2-M := by
    have H : (2:ℝ)*(M:ℝ)≤(n:ℝ)+2 := by exact_mod_cast hA
    linarith
  exact full_top_infimum _ _ M hJ rfl (quotients_nonempty n M hA c)

theorem original_monotone (n M : ℕ) (hA : 2*M≤n+2) : Monotone (originalEnergy n M) := by
  intro a b hab
  rw [original_eq_top n M hA a, original_eq_top n M hA b]
  apply le_csInf (quotients_nonempty n M hA b)
  rintro _ ⟨u,hu,hm,rfl⟩
  have hl := csInf_le (top_bdd_below n M hA a)
    (show rayleigh a u ∈ quotients _ _ a from ⟨u,hu,hm,rfl⟩)
  apply hl.trans
  rw [rayleigh_eq_oscillator_penalty a u hm,rayleigh_eq_oscillator_penalty b u hm]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hab (penalty_nonneg u hm)) _

theorem original_concave (n M : ℕ) (hA : 2*M≤n+2) : ConcaveOn ℝ univ (originalEnergy n M) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  rw [original_eq_top n M hA x,original_eq_top n M hA y,original_eq_top n M hA (a*x+b*y)]
  apply le_csInf (quotients_nonempty n M hA _)
  rintro _ ⟨u,hu,hm,rfl⟩
  have hx := csInf_le (top_bdd_below n M hA x)
    (show rayleigh x u ∈ quotients _ _ x from ⟨u,hu,hm,rfl⟩)
  have hy := csInf_le (top_bdd_below n M hA y)
    (show rayleigh y u ∈ quotients _ _ y from ⟨u,hu,hm,rfl⟩)
  apply (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans
  simp only [rayleigh_eq_oscillator_penalty _ u hm]
  apply le_of_eq
  linear_combination oscillator u * hab

noncomputable def scaled (n M : ℕ) (t : ℝ) : ℝ :=
  originalEnergy n M (t*Real.sqrt (n+2:ℝ))/(n+2:ℝ)^2

theorem scaled_monotone (n M : ℕ) (hA : 2*M≤n+2) : Monotone (scaled n M) := by
  intro t s h
  exact div_le_div_of_nonneg_right
    (original_monotone n M hA (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))) (sq_nonneg _)

theorem scaled_concave (n M : ℕ) (hA : 2*M≤n+2) : ConcaveOn ℝ univ (scaled n M) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h := (original_concave n M hA).2
    (mem_univ (x*Real.sqrt (n+2:ℝ))) (mem_univ (y*Real.sqrt (n+2:ℝ))) ha hb hab
  unfold scaled
  simp only [smul_eq_mul] at *
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [show (a*x+b*y)*Real.sqrt (n+2:ℝ) = a*(x*Real.sqrt (n+2:ℝ))+b*(y*Real.sqrt (n+2:ℝ)) by ring]
  exact h

theorem scaled_uniform_bounds (n M : ℕ) (hA : 2*M≤n+2) (t R : ℝ) (ht : |t|≤R) :
    -(7/3)*R^2 ≤ scaled n M t ∧ scaled n M t ≤ 1/2 := by
  by_cases h : 0≤t
  · have hx := PolarizedRepulsiveScaling.normalized_bounds n M hA (t*Real.sqrt (n+2:ℝ)) (by positivity)
    exact ⟨(show -(7/3:ℝ)*R^2≤1/4+spinFraction n M^2 by nlinarith [sq_nonneg R,sq_nonneg (spinFraction n M)]).trans hx.1,hx.2⟩
  · have H := WeakAttractiveScaling.normalized_bounds n M hA (neg_pos.mpr (lt_of_not_ge h))
      (θ:=1) zero_lt_one le_rfl
    rw [neg_mul,neg_neg,sub_self,zero_mul,zero_sub,div_one,neg_sq] at H
    have hδ : (M:ℝ)/(n+2:ℝ)≤1/2 := by
      rw [div_le_iff₀ (by positivity : 0<(n+2:ℝ))]
      have h' : (2:ℝ)*(M:ℝ)≤(n:ℝ)+2 := by exact_mod_cast hA
      linarith
    have hB := (PolarizedRepulsiveScaling.normalized_bounds n M hA 0 le_rfl).2
    rw [MaYang.SlaterModeTrial.normalized_energy_zero n M hA] at hB
    have ht2 : t^2≤R^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ht _
    have h1 := mul_le_mul_of_nonneg_right hδ (show 0≤(14/3:ℝ)*t^2 by positivity)
    exact ⟨le_trans (by nlinarith only [ht2,h1]) H.1,H.2.trans hB⟩

theorem scaled_modulus_ordered (n M : ℕ) (hA : 2*M≤n+2) (R x y : ℝ)
    (hR : 0≤R) (hx : |x|≤R) (hxy : x≤y) :
    scaled n M y-scaled n M x ≤ (1/2+(7/3)*(R+1)^2)*(y-x) := by
  let z := -R-1
  have hxz : 1≤x-z := by dsimp [z]; linarith [(abs_le.mp hx).1]
  have hyz : 0<y-z := by linarith
  let p : ℝ := (y-x)/(y-z)
  let q : ℝ := (x-z)/(y-z)
  have hp : 0≤p := div_nonneg (sub_nonneg.mpr hxy) hyz.le
  have hq : 0≤q := div_nonneg (by linarith) hyz.le
  have hsum : p+q=1 := by dsimp [p,q]; field_simp
  have he : p*z+q*y=x := by dsimp [p,q]; field_simp; ring
  have h := (scaled_concave n M hA).2 (mem_univ z) (mem_univ y) hp hq hsum
  simp only [smul_eq_mul] at h
  rw [he] at h
  dsimp [p,q] at h
  have h' := mul_le_mul_of_nonneg_right h hyz.le
  have he' :
      ((y-x)/(y-z)*scaled n M z+(x-z)/(y-z)*scaled n M y)*(y-z) =
        (y-x)*scaled n M z+(x-z)*scaled n M y := by field_simp
  rw [he'] at h'
  have hm := sub_nonneg.mpr (scaled_monotone n M hA hxy)
  have hstep := mul_le_mul_of_nonneg_right hxz hm
  have hz : |z|≤R+1 := by dsimp [z]; rw [abs_of_nonpos (by linarith)]; linarith
  have hB := (scaled_uniform_bounds n M hA z (R+1) hz).1
  have hX := (scaled_uniform_bounds n M hA x R hx).2
  have hprod := mul_le_mul_of_nonneg_left (sub_le_sub hX hB) (sub_nonneg.mpr hxy)
  nlinarith only [h',hstep,hprod]

theorem scaled_uniform_lipschitz (n M : ℕ) (hA : 2*M≤n+2) {R : ℝ} (hR : 0≤R) :
    LipschitzOnWith (Real.toNNReal (1/2+(7/3)*(R+1)^2)) (scaled n M) (Icc (-R) R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  by_cases h : x≤y
  · rw [abs_of_nonpos (sub_nonpos.mpr ((scaled_monotone n M hA) h)),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub]
    exact scaled_modulus_ordered n M hA R x y hR (abs_le.mpr hx) h
  · have h' := le_of_not_ge h
    rw [abs_of_nonneg (sub_nonneg.mpr ((scaled_monotone n M hA) h')),
      abs_of_nonneg (sub_nonneg.mpr h')]
    exact scaled_modulus_ordered n M hA R y x hR (abs_le.mpr hy) h'

end MaYang.ScaledConcavity
