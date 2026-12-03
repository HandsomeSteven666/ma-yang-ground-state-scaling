import MaYang.SlaterModeWall

/-! Zero-coupling continuity along arbitrary joint repulsive scaling sequences. -/
open Filter
open scoped Topology
namespace MaYang.WeakRepulsiveScaling
open SlaterModeWall SlaterModeTrial PhysicalSpin PhysicalLadderEnergy
open PhysicalSpinDecomposition PolarizedRepulsiveScaling OscillatorFreeLower
open RepulsivePenalty HermiteBand SlaterModeMass OscillatorModeGraph

theorem energy_upper (n M : ℕ) (hM : 2*M ≤ n+2) (c : ℝ) (hc : 0 ≤ c) :
    originalEnergy n M c ≤ freeBound n M +
      c * (2*Real.sqrt (2*((n+2-M:ℕ):ℝ))*(M:ℝ)) := by
  let U := n+2-M
  let e : Fin (n+2) ≃ Fin (U+M) := finCongr (by dsimp [U]; omega)
  let σ₀ : Configuration (n+2) := fillingSpin U M ∘ e
  let a : Fin (n+2) → ℕ := fillingLabel U M ∘ e
  let u : Configuration (n+2) → D n := trial σ₀ a
  let J := (n+2:ℝ)/2-M
  have heN : U+M = n+2 := by dsimp [U]; omega
  have hJ : 0 ≤ J := by
    have hh : (2:ℝ)*(M:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hM
    dsimp [J]
    linarith
  have hw : weight σ₀ = J := by
    have h : weight σ₀ = weight (fillingSpin U M) := Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h,filling_weight,heN]
    simp [J]
  have hL : OscillatorBessel.level a = freeBound n M := by
    have h : OscillatorBessel.level a = OscillatorBessel.level (fillingLabel U M) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h,filling_level]
    rfl
  have hjoint : jointSector J J u := by
    refine (top_sector_iff _ _).2 ⟨trial_antisymmetric _ _,?_⟩
    rw [← hw]
    apply trial_highest
    intro j hj
    obtain ⟨i,hi,hai⟩ := filling_pairs U M (by dsimp [U]; omega) (e j) hj
    exact ⟨e.symm i,by simpa [σ₀] using hi,by simpa [a] using hai⟩
  have hinj : Function.Injective (fun i => (σ₀ i, a i)) :=
    (filling_injective U M).comp e.injective
  have hm : 0 < totalMass u := by
    change 0 < totalMass (trial σ₀ a)
    rw [trial_totalMass σ₀ a hinj]
    exact_mod_cast Fintype.card_pos (α := P (n+2))
  have hr : rayleigh 0 u = freeBound n M := by
    apply spinor_sum_rayleigh_zero
    · intro τ _
      rw [level_perm,hL]
    · exact hm
  have ho : oscillator u = freeBound n M := by
    simpa using (rayleigh_eq_oscillator_penalty 0 u hm).symm.trans hr
  have hp : penalty u ≤ 2*Real.sqrt (2*(U:ℝ))*(M:ℝ) := by
    change penalty (trial σ₀ a) ≤ _
    rw [trial_penalty_eq σ₀ a hinj, filling_unlikeOverlap U M e]
    exact filledDensity_overlap U M
  unfold originalEnergy
  rw [full_top_infimum _ _ M hJ rfl (quotients_nonempty n M hM c)]
  have hb : BddBelow (quotients (n:=n) J J c) := by
    use 0
    rintro y ⟨v,_,hv,rfl⟩
    rw [rayleigh_eq_oscillator_penalty c v hv]
    exact add_nonneg (oscillator_nonneg v hv) (mul_nonneg hc (penalty_nonneg v hv))
  apply (csInf_le hb (show rayleigh c u ∈ quotients J J c from ⟨u,hjoint,hm,rfl⟩)).trans
  rw [rayleigh_eq_oscillator_penalty c u hm,ho]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hp hc) _

theorem scaled_upper (n M : ℕ) (hM : 2*M ≤ n+2) (t : ℝ) (ht : 0 ≤ t) :
    originalEnergy n M (t*Real.sqrt (n+2:ℝ))/(n+2:ℝ)^2 ≤
      1/4 + spinFraction n M ^ 2 + Real.sqrt 2 * t := by
  let N : ℝ := n+2
  have hn : 0 < N := by dsimp [N]; positivity
  have hs : (Real.sqrt N)^2 = N := Real.sq_sqrt hn.le
  have hM' : 2*(M:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hM
  have hU : ((n+2-M:ℕ):ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast Nat.sub_le (n+2) M
  have hS : Real.sqrt (2*((n+2-M:ℕ):ℝ)) ≤ Real.sqrt 2 * Real.sqrt N := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcoef :
      2*Real.sqrt (2*((n+2-M:ℕ):ℝ))*(M:ℝ) ≤ Real.sqrt 2 * Real.sqrt N * N := by
    calc
      _ = Real.sqrt (2*((n+2-M:ℕ):ℝ)) * (2*(M:ℝ)) := by ring
      _ ≤ Real.sqrt 2 * Real.sqrt N * N :=
        mul_le_mul hS hM' (by positivity) (by positivity)
  change originalEnergy n M (t*Real.sqrt N)/N^2 ≤ _
  apply (div_le_div_of_nonneg_right (energy_upper n M hM _ (by positivity)) (sq_nonneg N)).trans
  have hfree : freeBound n M / N^2 = 1/4 + spinFraction n M ^ 2 := by
    rw [← SlaterModeTrial.normalized_energy_zero n M hM]
    simp only [N,originalEnergy,full_energy_zero_eq n M hM]
  rw [add_div,hfree]
  apply add_le_add_left
  apply (div_le_iff₀ (sq_pos_of_pos hn)).2
  calc
    _ ≤ (t*Real.sqrt N)*(Real.sqrt 2 * Real.sqrt N * N) :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = _ := by linear_combination t * Real.sqrt 2 * N * hs

/-- No fixed coupling path (apart from the original scaling) or exact
spin-fraction equality is required when approaching the free endpoint. -/
theorem tendsto_repulsive_free (n M : ℕ → ℕ) (t : ℕ → ℝ) (b : ℝ)
    (hM : ∀ k, 2*M k ≤ n k+2) (ht : ∀ᶠ k in atTop, 0 ≤ t k)
    (ht0 : Tendsto t atTop (𝓝 0))
    (hb : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 b)) :
    Tendsto (fun k => originalEnergy (n k) (M k) (t k*Real.sqrt (n k+2:ℝ)) /
      (n k+2:ℝ)^2) atTop (𝓝 (1/4+b^2)) := by
  have hL : Tendsto (fun k => 1/4+spinFraction (n k) (M k)^2) atTop (𝓝 (1/4+b^2)) :=
    tendsto_const_nhds.add (hb.pow 2)
  have hR : Tendsto (fun k => 1/4+spinFraction (n k) (M k)^2+Real.sqrt 2*t k)
      atTop (𝓝 (1/4+b^2)) := by
    simpa using hL.add (tendsto_const_nhds.mul ht0 : Tendsto (fun k => Real.sqrt 2*t k) atTop _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hR ?_ ?_
  · exact ht.mono (fun k hk => (normalized_bounds (n k) (M k) (hM k) _
      (mul_nonneg hk (Real.sqrt_nonneg _))).1)
  · exact ht.mono (fun k hk => scaled_upper (n k) (M k) (hM k) (t k) hk)

end MaYang.WeakRepulsiveScaling
