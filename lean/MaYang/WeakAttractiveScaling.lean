import MaYang.AttractiveStability

/-! Uniform joint approach to the noninteracting endpoint from attraction. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace MaYang.WeakAttractiveScaling
open AttractiveStability RankShiftGraph PhysicalLadderEnergy PhysicalSpin
open PhysicalSpinDecomposition RepulsivePenalty PolarizedRepulsiveScaling
open OscillatorFreeLower SlaterModeTrial HardCoreGraph GatedRayleigh
variable {n : ℕ}

theorem rayleigh_lower (n M : ℕ) (hA : 2*M≤n+2)
    (u : Configuration (n+2) → D n)
    (hu : jointSector ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) u) (hm : 0<totalMass u)
    {a θ : ℝ} (ha : 0<a) (hθ : 0<θ) (hθ1 : θ≤1) :
    (1-θ)*freeBound n M-(14/3)*(M:ℝ)*a^2/θ ≤ rayleigh (-a) u := by
  let T := (1/2:ℝ)*kineticIntegral u
  let V := (1/2:ℝ)*trapIntegral u
  let D := ∑ σ, contactSq (u σ)
  let C := (14/3)*(M:ℝ)*a^2/θ
  have hS := top_stability n M hA u hu ha hθ
  have hTS : θ*T-a*D ≥ -C*totalMass u := by
    dsimp [T,D,C]
    convert hS using 1
    ring
  have hV : 0≤V := by dsimp [V]; rw [HardCoreGraph.trap_eq_norm]; positivity
  have hVθ := mul_nonneg hθ.le hV
  have hfree := rayleigh_zero_lower u M hu hm
  rw [rayleigh_eq_oscillator_penalty 0 u hm,zero_mul,add_zero] at hfree
  change freeBound n M ≤ (T+V)/totalMass u at hfree
  rw [le_div_iff₀ hm] at hfree
  have hfree' := mul_le_mul_of_nonneg_left hfree (sub_nonneg.mpr hθ1)
  have hmain : ((1-θ)*freeBound n M-C)*totalMass u ≤ T+V-a*D := by
    nlinarith only [hfree',hTS,hVθ]
  rw [rayleigh_eq_oscillator_penalty (-a) u hm]
  change _ ≤ (T+V)/totalMass u + (-a)*(D/totalMass u)
  rw [← mul_div_assoc,← add_div,le_div_iff₀ hm]
  linarith only [hmain]

theorem energy_bounds (n M : ℕ) (hA : 2*M≤n+2)
    {a θ : ℝ} (ha : 0<a) (hθ : 0<θ) (hθ1 : θ≤1) :
    (1-θ)*freeBound n M-(14/3)*(M:ℝ)*a^2/θ ≤ originalEnergy n M (-a) ∧
      originalEnergy n M (-a) ≤ freeBound n M := by
  let J : ℝ := (n+2:ℝ)/2-M
  have hJ : 0≤J := by
    have H : (2:ℝ)*(M:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hA
    dsimp [J]
    linarith
  have hn := quotients_nonempty n M hA (-a)
  have hz := quotients_nonempty n M hA 0
  let L := (1-θ)*freeBound n M-(14/3)*(M:ℝ)*a^2/θ
  have hLB : ∀ x ∈ quotients (n:=n) J J (-a), L≤x := by
    rintro x ⟨u,hu,hm,rfl⟩
    exact rayleigh_lower n M hA u hu hm ha hθ hθ1
  have hB : BddBelow (quotients (n:=n) J J (-a)) := ⟨L,hLB⟩
  have hzero : sInf (quotients (n:=n) J J 0) = freeBound n M := by
    rw [← full_top_infimum _ _ M hJ rfl hz,full_energy_zero_eq n M hA]
  unfold originalEnergy
  rw [full_top_infimum _ _ M hJ rfl hn]
  refine ⟨le_csInf hn hLB,?_⟩
  rw [← hzero]
  apply le_csInf hz
  rintro x ⟨u,hu,hm,rfl⟩
  have hle := csInf_le hB (show rayleigh (-a) u ∈ quotients J J (-a) from ⟨u,hu,hm,rfl⟩)
  refine hle.trans ?_
  rw [rayleigh_eq_oscillator_penalty (-a) u hm,rayleigh_eq_oscillator_penalty 0 u hm,zero_mul,add_zero]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha.le) (penalty_nonneg u hm))

theorem normalized_bounds (n M : ℕ) (hA : 2*M≤n+2)
    {t θ : ℝ} (ht : 0<t) (hθ : 0<θ) (hθ1 : θ≤1) :
    (1-θ)*(1/4+spinFraction n M^2)-(14/3)*((M:ℝ)/(n+2:ℝ))*t^2/θ ≤
      originalEnergy n M (-(t*Real.sqrt (n+2:ℝ)))/(n+2:ℝ)^2 ∧
    originalEnergy n M (-(t*Real.sqrt (n+2:ℝ)))/(n+2:ℝ)^2 ≤
      1/4+spinFraction n M^2 := by
  let N : ℝ := n+2
  have hN : 0<N := by dsimp [N]; positivity
  have hs : (Real.sqrt N)^2=N := Real.sq_sqrt hN.le
  have ha : 0<t*Real.sqrt N := mul_pos ht (Real.sqrt_pos.2 hN)
  obtain ⟨hlo,hhi⟩ := energy_bounds n M hA ha hθ hθ1
  have hfree : freeBound n M / N^2 = 1/4+spinFraction n M^2 := by
    rw [← normalized_energy_zero n M hA]
    simp only [N,originalEnergy,full_energy_zero_eq n M hA]
  constructor
  · have h := div_le_div_of_nonneg_right hlo (sq_nonneg N)
    rw [sub_div,mul_div_assoc,hfree] at h
    have he : ((14/3)*(M:ℝ)*(t*Real.sqrt N)^2/θ)/N^2 =
        (14/3)*((M:ℝ)/N)*t^2/θ := by
      rw [mul_pow,hs]
      field_simp
      ring
    rw [he] at h
    exact h
  · have h := div_le_div_of_nonneg_right hhi (sq_nonneg N)
    rwa [hfree] at h

theorem scaled_bounds (n M : ℕ) (hA : 2*M≤n+2) (t : ℝ) (ht : 0≤t) (h1 : t≤1) :
    1/4+spinFraction n M^2-(17/6)*t ≤ originalEnergy n M (-(t*Real.sqrt (n+2:ℝ)))/(n+2:ℝ)^2 ∧
    originalEnergy n M (-(t*Real.sqrt (n+2:ℝ)))/(n+2:ℝ)^2 ≤ 1/4+spinFraction n M^2 := by
  rcases ht.eq_or_lt with h | h
  · subst t
    rw [zero_mul,neg_zero,normalized_energy_zero n M hA]
    norm_num
  · obtain ⟨hlo,hhi⟩ := normalized_bounds n M hA h h h1
    refine ⟨?_,hhi⟩
    refine le_trans ?_ hlo
    let N : ℝ := n+2
    have hN : 0<N := by dsimp [N]; positivity
    have hM : (M:ℝ)/N ≤ 1/2 := by
      apply (div_le_iff₀ hN).2
      have hx : (2:ℝ)*(M:ℝ)≤(n:ℝ)+2 := by exact_mod_cast hA
      dsimp [N]
      linarith
    have hB := (PolarizedRepulsiveScaling.normalized_bounds n M hA 0 le_rfl).2
    rw [normalized_energy_zero n M hA] at hB
    have hp := mul_le_mul_of_nonneg_left hB ht
    have hm := mul_le_mul_of_nonneg_left hM (show 0≤(14/3:ℝ)*t by positivity)
    change _ ≤ (1-t)*(1/4+spinFraction n M^2)-(14/3)*((M:ℝ)/N)*t^2/t
    rw [show (14/3:ℝ)*((M:ℝ)/N)*t^2/t = (14/3)*t*((M:ℝ)/N) by field_simp; ring]
    nlinarith only [hp,hm]

theorem tendsto_attractive_free (n M : ℕ → ℕ) (t : ℕ → ℝ) (b : ℝ)
    (hM : ∀ k, 2*M k ≤ n k+2) (ht : ∀ᶠ k in atTop, 0 ≤ t k)
    (ht0 : Tendsto t atTop (𝓝 0))
    (hb : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 b)) :
    Tendsto (fun k => originalEnergy (n k) (M k) (-(t k*Real.sqrt (n k+2:ℝ))) /
      (n k+2:ℝ)^2) atTop (𝓝 (1/4+b^2)) := by
  have hR : Tendsto (fun k => 1/4+spinFraction (n k) (M k)^2) atTop (𝓝 (1/4+b^2)) :=
    tendsto_const_nhds.add (hb.pow 2)
  have hL : Tendsto (fun k => 1/4+spinFraction (n k) (M k)^2-(17/6)*t k)
      atTop (𝓝 (1/4+b^2)) := by
    simpa using hR.sub (tendsto_const_nhds.mul ht0 : Tendsto (fun k => (17/6)*t k) atTop _)
  have hlt : ∀ᶠ k in atTop, t k < 1 := ht0 (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hR ?_ ?_
  · exact (ht.and hlt).mono (fun k hk => (scaled_bounds (n k) (M k) (hM k) _ hk.1 hk.2.le).1)
  · exact (ht.and hlt).mono (fun k hk => (scaled_bounds (n k) (M k) (hM k) _ hk.1 hk.2.le).2)

/-- A small scaled coupling may change sign arbitrarily. -/
theorem scaled_two_sided (n M : ℕ) (hA : 2*M≤n+2) (t : ℝ) (ht : |t|≤1) :
    1/4+spinFraction n M^2-(17/6)*|t| ≤ originalEnergy n M (t*Real.sqrt (n+2:ℝ))/(n+2:ℝ)^2 ∧
    originalEnergy n M (t*Real.sqrt (n+2:ℝ))/(n+2:ℝ)^2 ≤ 1/4+spinFraction n M^2+2*|t| := by
  by_cases hs : 0≤t
  · rw [abs_of_nonneg hs]
    refine ⟨?_,?_⟩
    · apply le_trans _ (PolarizedRepulsiveScaling.normalized_bounds n M hA _ (by positivity)).1
      linarith
    · apply (WeakRepulsiveScaling.scaled_upper n M hA t hs).trans
      have hS : Real.sqrt 2≤2 :=
        (Real.sqrt_le_sqrt (show (2:ℝ)≤2^2 by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      exact add_le_add_left (mul_le_mul_of_nonneg_right hS hs) _
  · have hneg : 0≤-t := neg_nonneg.mpr (le_of_not_ge hs)
    have ht' : -t≤1 := by simpa only [abs_of_nonpos (le_of_not_ge hs)] using ht
    have H := scaled_bounds n M hA (-t) hneg ht'
    rw [neg_mul,neg_neg] at H
    rw [abs_of_nonpos (le_of_not_ge hs)]
    exact ⟨H.1,H.2.trans (le_add_of_nonneg_right (by positivity))⟩

theorem tendsto_free (n M : ℕ → ℕ) (t : ℕ → ℝ) (b : ℝ)
    (hM : ∀ k, 2*M k ≤ n k+2) (ht0 : Tendsto t atTop (𝓝 0))
    (hb : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 b)) :
    Tendsto (fun k => originalEnergy (n k) (M k) (t k*Real.sqrt (n k+2:ℝ)) /
      (n k+2:ℝ)^2) atTop (𝓝 (1/4+b^2)) := by
  have habs : Tendsto (fun k => |t k|) atTop (𝓝 0) := by simpa using ht0.abs
  have hmain : Tendsto (fun k => 1/4+spinFraction (n k) (M k)^2) atTop (𝓝 (1/4+b^2)) :=
    tendsto_const_nhds.add (hb.pow 2)
  have hlo : Tendsto (fun k => 1/4+spinFraction (n k) (M k)^2-(17/6)*|t k|)
      atTop (𝓝 (1/4+b^2)) := by
    simpa using hmain.sub (tendsto_const_nhds.mul habs : Tendsto (fun k => (17/6)*|t k|) atTop _)
  have hhi : Tendsto (fun k => 1/4+spinFraction (n k) (M k)^2+2*|t k|)
      atTop (𝓝 (1/4+b^2)) := by
    simpa using hmain.add (tendsto_const_nhds.mul habs : Tendsto (fun k => (2:ℝ)*|t k|) atTop _)
  have h1 : ∀ᶠ k in atTop, |t k|<1 := habs (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (h1.mono fun k hk => (scaled_two_sided (n k) (M k) (hM k) _ hk.le).1)
    (h1.mono fun k hk => (scaled_two_sided (n k) (M k) (hM k) _ hk.le).2)

theorem minority_fraction_eq (n M : ℕ) :
    (M:ℝ)/(n+2:ℝ) = 1/2-spinFraction n M := by
  unfold spinFraction
  have hN : (n+2:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem polarized_margin (n M : ℕ) (hA : 2*M≤n+2) {R : ℝ}
    (t : ℝ) (ht : |t|≤R) :
    1/4+spinFraction n M^2-(1/2+(14/3)*R^2)*Real.sqrt ((M:ℝ)/(n+2:ℝ)) ≤
        originalEnergy n M (t*Real.sqrt (n+2:ℝ))/(n+2:ℝ)^2 ∧
      originalEnergy n M (t*Real.sqrt (n+2:ℝ))/(n+2:ℝ)^2 ≤ 1/2 := by
  let δ : ℝ := (M:ℝ)/(n+2:ℝ)
  let B : ℝ := 1/4+spinFraction n M^2
  let C : ℝ := 1/2+(14/3)*R^2
  have hB : B≤1/2 := by
    have h := (PolarizedRepulsiveScaling.normalized_bounds n M hA 0 le_rfl).2
    rwa [normalized_energy_zero n M hA] at h
  have hC : 0≤C := by dsimp [C]; positivity
  change B-C*Real.sqrt δ ≤ _ ∧ _ ≤ 1/2
  by_cases hs : 0≤t
  · have H := PolarizedRepulsiveScaling.normalized_bounds n M hA _ (show 0≤t*Real.sqrt (n+2:ℝ) by positivity)
    exact ⟨(sub_le_self _ (mul_nonneg hC (Real.sqrt_nonneg _))).trans H.1,H.2⟩
  · have htp : 0 < -t := neg_pos.mpr (lt_of_not_ge hs)
    by_cases hm : M=0
    · subst M
      have he : originalEnergy n 0 (t*Real.sqrt (n+2:ℝ)) = originalEnergy n 0 0 := by
        unfold originalEnergy
        simp only [Nat.cast_zero,sub_zero]
        rw [PolarizedEnergy.polarized_full_energy,PolarizedEnergy.polarized_full_energy]
      rw [he,normalized_energy_zero n 0 hA]
      exact ⟨sub_le_self _ (mul_nonneg hC (Real.sqrt_nonneg _)),hB⟩
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hδ' : δ≤1/2 := by
      dsimp [δ]
      rw [div_le_iff₀ (by positivity : 0<(n+2:ℝ))]
      have H : (2:ℝ)*(M:ℝ)≤(n:ℝ)+2 := by exact_mod_cast hA
      linarith
    let θ := Real.sqrt δ
    have hθ : 0<θ := Real.sqrt_pos.2 hδ
    have hθ1 : θ≤1 := by dsimp [θ]; rw [Real.sqrt_le_iff]; norm_num; linarith
    have hθsq : θ^2=δ := Real.sq_sqrt hδ.le
    obtain ⟨hlo,hhi⟩ := normalized_bounds n M hA htp hθ hθ1
    rw [neg_mul,neg_neg] at hlo hhi
    have he : (14/3:ℝ)*δ*(-t)^2/θ = (14/3)*t^2*θ := by
      rw [← hθsq,neg_sq]
      field_simp
      ring
    change (1-θ)*B-(14/3)*δ*(-t)^2/θ ≤ _ at hlo
    rw [he] at hlo
    have ht2 : t^2≤R^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ht _
    have hTC := mul_le_mul_of_nonneg_right ht2 (show 0≤(14/3:ℝ)*θ by positivity)
    have hBC := mul_le_mul_of_nonneg_right hB hθ.le
    refine ⟨le_trans ?_ hlo,hhi.trans hB⟩
    change B-C*θ ≤ _
    dsimp [C]
    nlinarith only [hTC,hBC]

theorem tendsto_polarized_bounded (n M : ℕ → ℕ) (t : ℕ → ℝ) {R : ℝ}
    (hM : ∀ k, 2*M k ≤ n k+2) (ht : ∀ᶠ k in atTop, |t k|≤R)
    (hb : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 (1/2))) :
    Tendsto (fun k => originalEnergy (n k) (M k) (t k*Real.sqrt (n k+2:ℝ)) /
      (n k+2:ℝ)^2) atTop (𝓝 (1/2)) := by
  have hb' : Tendsto (fun k => 1/4+spinFraction (n k) (M k)^2) atTop (𝓝 (1/2)) := by
    convert (tendsto_const_nhds (x:=(1/4:ℝ))).add (hb.pow 2) using 1
    norm_num
  have hδ : Tendsto (fun k => (M k:ℝ)/(n k+2:ℝ)) atTop (𝓝 0) := by
    simpa only [minority_fraction_eq, sub_self] using (tendsto_const_nhds (x:=(1/2:ℝ))).sub hb
  have hS : Tendsto (fun k => Real.sqrt ((M k:ℝ)/(n k+2:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hδ
  have hlo : Tendsto (fun k => 1/4+spinFraction (n k) (M k)^2-
      (1/2+(14/3)*R^2)*Real.sqrt ((M k:ℝ)/(n k+2:ℝ))) atTop (𝓝 (1/2)) := by
    simpa using hb'.sub (tendsto_const_nhds.mul hS :
      Tendsto (fun k => (1/2+(14/3)*R^2)*Real.sqrt ((M k:ℝ)/(n k+2:ℝ))) atTop _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (ht.mono fun k hk => (polarized_margin (n k) (M k) (hM k) _ hk).1)
    (ht.mono fun k hk => (polarized_margin (n k) (M k) (hM k) _ hk).2)

end MaYang.WeakAttractiveScaling
