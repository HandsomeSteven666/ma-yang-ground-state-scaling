import MaYang.SmoothTrappedTrial
import MaYang.SameSpinGate
import MaYang.SpinSmoothDensity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The regularized real modulus used in the signed-modulus approximation:
it preserves support and does not increase any directional derivative norm. -/

open scoped ContDiff Topology InnerProductSpace
open Filter
namespace MaYang.RegularizedModulus

noncomputable def amplitude (δ : ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (‖z‖^2 + δ^2) - δ

theorem amplitude_zero {δ : ℝ} (h : 0 ≤ δ) : amplitude δ 0 = 0 := by
  simp [amplitude, Real.sqrt_sq h]

theorem amplitude_bounds {δ : ℝ} (h : 0 ≤ δ) (z : ℂ) :
    0 ≤ amplitude δ z ∧ amplitude δ z ≤ ‖z‖ ∧ ‖z‖ - δ ≤ amplitude δ z := by
  have h₀ : δ ≤ Real.sqrt (‖z‖^2 + δ^2) := by
    exact (Real.sqrt_sq h).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖z‖)))
  have h₁ : ‖z‖ ≤ Real.sqrt (‖z‖^2 + δ^2) := by
    exact (Real.sqrt_sq (norm_nonneg z)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ)))
  have h₂ : Real.sqrt (‖z‖^2 + δ^2) ≤ ‖z‖+δ := by
    have hn : 0 ≤ ‖z‖+δ := add_nonneg (norm_nonneg z) h
    calc
      _ ≤ Real.sqrt ((‖z‖+δ)^2) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (norm_nonneg z) h])
      _ = _ := Real.sqrt_sq hn
  unfold amplitude
  exact ⟨by linarith, by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem amplitude_comp_contDiff {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (fun x => amplitude δ (f x)) := by
  unfold amplitude
  apply (((hf.norm_sq ℝ).add contDiff_const).sqrt fun x => ?_).sub contDiff_const
  positivity

omit [NormedSpace ℝ E] in
theorem amplitude_comp_support {f : E → ℂ} (hf : HasCompactSupport f)
    {δ : ℝ} (hδ : 0 ≤ δ) : HasCompactSupport (fun x => amplitude δ (f x)) :=
  hf.comp_left (amplitude_zero hδ)

theorem amplitude_neg (δ : ℝ) (z : ℂ) : amplitude δ (-z) = amplitude δ z := by
  simp [amplitude]

theorem amplitude_comp_fderiv {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    {δ : ℝ} (hδ : 0 < δ) (x v : E) :
    fderiv ℝ (fun y => amplitude δ (f y)) x v =
      ⟪f x, fderiv ℝ f x v⟫_ℝ / Real.sqrt (‖f x‖^2 + δ^2) := by
  have hs : 0 < Real.sqrt (‖f x‖^2 + δ^2) := Real.sqrt_pos.2 (by positivity)
  have h₀ := (hf.differentiable (by norm_num) x).hasFDerivAt.norm_sq.add_const (δ^2)
  have h₁ := h₀.sqrt (show ‖f x‖^2 + δ^2 ≠ 0 by positivity)
  have h := (h₁.sub_const δ).fderiv
  change fderiv ℝ (fun y => amplitude δ (f y)) x = _ at h
  rw [h]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply, smul_eq_mul]
  field_simp [hs.ne']
  ring

theorem amplitude_comp_fderiv_le {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    {δ : ℝ} (hδ : 0 < δ) (x v : E) :
    |fderiv ℝ (fun y => amplitude δ (f y)) x v| ≤ ‖fderiv ℝ f x v‖ := by
  have hs : 0 < Real.sqrt (‖f x‖^2 + δ^2) := Real.sqrt_pos.2 (by positivity)
  have hn : ‖f x‖ ≤ Real.sqrt (‖f x‖^2 + δ^2) := by
    have hh := (amplitude_bounds hδ.le (f x)).2.2
    unfold amplitude at hh
    linarith
  rw [amplitude_comp_fderiv hf hδ, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact (abs_real_inner_le_norm _ _).trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hn (norm_nonneg (fderiv ℝ f x v)))

theorem amplitude_comp_fderiv_at_zero {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    {δ : ℝ} (hδ : 0 < δ) (x v : E) (hx : f x = 0) :
    fderiv ℝ (fun y => amplitude δ (f y)) x v = 0 := by
  rw [amplitude_comp_fderiv hf hδ, hx]
  simp

theorem amplitude_comp_fderiv_tendsto {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    {δ : ℕ → ℝ} (hp : ∀ j, 0 < δ j) (hδ : Tendsto δ atTop (𝓝 0)) (x v : E) :
    Tendsto (fun j => fderiv ℝ (fun y => amplitude (δ j) (f y)) x v)
      atTop (𝓝 (if f x = 0 then 0 else ⟪f x, fderiv ℝ f x v⟫_ℝ / ‖f x‖)) := by
  by_cases hx : f x = 0
  · simpa only [if_pos hx, amplitude_comp_fderiv_at_zero hf (hp _) x v hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  · simp only [if_neg hx, amplitude_comp_fderiv hf (hp _)]
    have hs : Tendsto (fun j => Real.sqrt (‖f x‖^2 + (δ j)^2)) atTop (𝓝 ‖f x‖) := by
      have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (hδ.pow 2) :
        Tendsto (fun j => ‖f x‖^2 + (δ j)^2) atTop (𝓝 (‖f x‖^2+0^2)))
      simpa [Real.sqrt_sq (norm_nonneg (f x)), Function.comp_def] using hh
    exact tendsto_const_nhds.div hs (norm_ne_zero_iff.mpr hx)


open PhysicalSpin ManyBodyCoordinates FermionicSector SameSpinGate

theorem amplitude_exchangeSign (δ : ℝ) {N : ℕ} (τ : Equiv.Perm (Fin N)) (z : ℂ) :
    amplitude δ (exchangeSign τ • z) = amplitude δ z := by
  rcases Int.units_eq_one_or τ.sign with h | h
  · simp [exchangeSign,h]
  · simpa [exchangeSign,h,neg_one_smul] using amplitude_neg δ z

theorem seedSign_neg (z : ℝ) : seedSign (-z) = -seedSign z := by
  rcases lt_trichotomy z 0 with h | h | h
  · have hp : 0 < -z := neg_pos.mpr h
    simp [seedSign,h,not_lt.mpr h.le,hp]
  · simp [h,seedSign]
  · have hm : -z < 0 := neg_lt_zero.mpr h
    simp [seedSign,h,hm,not_lt.mpr hm.le]

theorem seedSign_exchangeSign {N : ℕ} (τ : Equiv.Perm (Fin N)) (z : ℝ) :
    seedSign (exchangeSign τ * z) = exchangeSign τ * seedSign z := by
  rcases Int.units_eq_one_or τ.sign with h | h
  · simp [exchangeSign,h]
  · simpa [exchangeSign,h] using seedSign_neg z

variable {N : ℕ}

noncomputable def packet (Φ : Configuration N → Cartesian N → ℝ)
    (f : Configuration N → Cartesian N → ℂ) (a δ : ℝ)
    (σ : Configuration N) (x : Cartesian N) : ℂ :=
  ((signedGate σ a (Φ σ) x) * amplitude δ (f σ x) : ℝ)

theorem packet_pointAntisym {Φ : Configuration N → Cartesian N → ℝ}
    {f : Configuration N → Cartesian N → ℂ}
    (hΦ : ∀ (τ : Equiv.Perm (Fin N)) σ x,
      Φ (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ * Φ σ x)
    (hf : SpinSmoothDensity.pointAntisym f) (a δ : ℝ) :
    SpinSmoothDensity.pointAntisym (packet Φ f a δ) := by
  intro τ σ x
  unfold packet signedGate
  rw [hΦ, hf, seedSign_exchangeSign, gate_exchange, amplitude_exchangeSign]
  simp [Complex.real_smul, Complex.ofReal_mul, mul_assoc]

theorem packet_contDiff {Φ : Configuration N → Cartesian N → ℝ}
    {f : Configuration N → Cartesian N → ℂ} {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (σ : Configuration N)
    (hΦ : Continuous (Φ σ)) (hf : ContDiff ℝ 1 (f σ))
    (hnodes : ∀ x, Φ σ x = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j) :
    ContDiff ℝ 1 (packet Φ f a δ σ) := by
  exact Complex.ofRealCLM.contDiff.comp
    ((signedGate_contDiff ha hΦ hnodes).mul (amplitude_comp_contDiff hf hδ))

theorem packet_compact {Φ : Configuration N → Cartesian N → ℝ}
    {f : Configuration N → Cartesian N → ℂ} (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (σ : Configuration N) (hf : HasCompactSupport (f σ)) :
    HasCompactSupport (packet Φ f a δ σ) := by
  have h : HasCompactSupport (signedGate σ a (Φ σ) * fun x => amplitude δ (f σ x)) :=
    (amplitude_comp_support hf hδ).mul_left
  exact h.comp_left Complex.ofReal_zero


theorem gate_locally_one {σ : Configuration N} {a : ℝ} (ha : 0 < a) (x : Cartesian N)
    (h : ∀ i j, i ≠ j → σ i = σ j → 2*a < |x j - x i|) :
    gate σ a =ᶠ[𝓝 x] (fun _ => 1) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → σ i = σ j → 2*a < |y j - y i| := by
    apply eventually_all.2
    intro i
    apply eventually_all.2
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hn _ => (hn hij).elim)
    by_cases hs : σ i = σ j
    · have hc : Continuous (fun y : Cartesian N => |y j - y i|) :=
        ((continuous_apply j).sub (continuous_apply i)).abs
      exact (continuous_const.continuousAt.eventually_lt hc.continuousAt (h i j hij hs)).mono
        (fun _ hy _ _ => hy)
    · exact Eventually.of_forall (fun _ _ he => (hs he).elim)
  exact he.mono (fun _ hy => gate_eq_one ha (fun i j h₁ h₂ => (hy i j h₁ h₂).le))

theorem eventually_open_gaps {σ : Configuration N} {a : ℕ → ℝ}
    (ht : Tendsto a atTop (𝓝 0)) (x : Cartesian N)
    (hx : ∀ i j, i ≠ j → σ i = σ j → x i ≠ x j) :
    ∀ᶠ k in atTop, ∀ i j, i ≠ j → σ i = σ j → 2*a k < |x j - x i| := by
  have h2 : Tendsto (fun k => 2*a k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ht
  apply eventually_all.2
  intro i
  apply eventually_all.2
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall (fun _ hn _ => (hn hij).elim)
  by_cases hs : σ i = σ j
  · have hpos : 0 < |x j - x i| := abs_pos.mpr (sub_ne_zero.mpr (hx i j hij hs).symm)
    exact (tendsto_order.1 h2).2 _ hpos |>.mono (fun _ hk _ _ => hk)
  · exact Eventually.of_forall (fun _ _ he => (hs he).elim)

theorem packet_fderiv_large_gaps {Φ : Configuration N → Cartesian N → ℝ}
    {f : Configuration N → Cartesian N → ℂ} {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (σ : Configuration N) (x v : Cartesian N)
    (hΦ : Continuous (Φ σ)) (hf : ContDiff ℝ 1 (f σ))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j)
    (hg : ∀ i j, i ≠ j → σ i = σ j → 2*a < |x j - x i|) :
    fderiv ℝ (packet Φ f a δ σ) x v =
      ((seedSign (Φ σ x) * fderiv ℝ (fun y => amplitude δ (f σ y)) x v : ℝ) : ℂ) := by
  have hE : packet Φ f a δ σ =ᶠ[𝓝 x]
      (fun y => ((seedSign (Φ σ x) * amplitude δ (f σ y) : ℝ) : ℂ)) := by
    filter_upwards [signedGate_locally ha hΦ hnodes x, gate_locally_one ha x hg] with y h₁ h₂
    simp only [packet, h₁, h₂, mul_one]
  rw [hE.fderiv_eq]
  have hA := ((amplitude_comp_contDiff hf hδ).differentiable (by norm_num) x).hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ (fun y => seedSign (Φ σ x) * amplitude δ (f σ y))) x v = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x (hA.const_mul (seedSign (Φ σ x)))).fderiv]
  rfl

/-- Charge density and actual unlike traces use the same pointwise limit;
the hypothesis excludes only same-spin collisions, not all collisions. -/
theorem packet_fderiv_tendsto {Φ : Configuration N → Cartesian N → ℝ}
    {f : Configuration N → Cartesian N → ℂ} {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hδ : ∀ k, 0 < δ k) (hta : Tendsto a atTop (𝓝 0))
    (htδ : Tendsto δ atTop (𝓝 0)) (σ : Configuration N) (x v : Cartesian N)
    (hΦ : Continuous (Φ σ)) (hf : ContDiff ℝ 1 (f σ))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j)
    (hx : ∀ i j, i ≠ j → σ i = σ j → x i ≠ x j) :
    Tendsto (fun k => fderiv ℝ (packet Φ f (a k) (δ k) σ) x v) atTop
      (𝓝 ((seedSign (Φ σ x) *
        (if f σ x = 0 then 0 else ⟪f σ x, fderiv ℝ (f σ) x v⟫_ℝ / ‖f σ x‖) : ℝ) : ℂ)) := by
  have he := (eventually_open_gaps (σ := σ) hta x hx).mono fun k hk =>
    packet_fderiv_large_gaps (ha k) (hδ k) σ x v hΦ hf hnodes hk
  have h := (tendsto_const_nhds (x := seedSign (Φ σ x))).mul (amplitude_comp_fderiv_tendsto hf hδ htδ x v)
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr' (he.mono fun _ h => h.symm)


theorem amplitude_tendsto (z : ℂ) {δ : ℕ → ℝ} (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun j => amplitude (δ j) z) atTop (𝓝 ‖z‖) := by
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_const_nhds.add (ht.pow 2) :
    Tendsto (fun j => ‖z‖^2+(δ j)^2) atTop (𝓝 (‖z‖^2+0^2)))
  simpa [amplitude, Function.comp_def, Real.sqrt_sq (norm_nonneg z)] using hs.sub ht

theorem seedSign_abs_le (z : ℝ) : |seedSign z| ≤ 1 := by
  unfold seedSign
  split_ifs <;> simp

theorem packet_norm_le (Φ : Configuration N → Cartesian N → ℝ)
    (f : Configuration N → Cartesian N → ℂ) (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (σ : Configuration N) (x : Cartesian N) :
    ‖packet Φ f a δ σ x‖ ≤ ‖f σ x‖ := by
  have h₁ := gate_bounds σ a x
  have h₂ := amplitude_bounds hδ (f σ x)
  simp only [packet, signedGate, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg h₁.1, abs_of_nonneg h₂.1]
  calc
    _ ≤ (1:ℝ) * 1 * ‖f σ x‖ :=
      mul_le_mul (mul_le_mul (seedSign_abs_le _) h₁.2 h₁.1 (by norm_num))
        h₂.2.1 h₂.1 (by norm_num)
    _ = _ := by simp

theorem packet_tendsto {Φ : Configuration N → Cartesian N → ℝ}
    {f : Configuration N → Cartesian N → ℂ} {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0)) (htδ : Tendsto δ atTop (𝓝 0))
    (σ : Configuration N) (x : Cartesian N)
    (hx : ∀ i j, i ≠ j → σ i = σ j → x i ≠ x j) :
    Tendsto (fun k => packet Φ f (a k) (δ k) σ x) atTop
      (𝓝 ((seedSign (Φ σ x) * ‖f σ x‖ : ℝ) : ℂ)) := by
  have he : ∀ᶠ k in atTop, packet Φ f (a k) (δ k) σ x =
      ((seedSign (Φ σ x) * amplitude (δ k) (f σ x) : ℝ) : ℂ) :=
    (eventually_open_gaps (σ := σ) hta x hx).mono fun k hk => by
      simp only [packet, signedGate, gate_eq_one (ha k) (fun i j h₁ h₂ => (hk i j h₁ h₂).le), mul_one]
  have h := (tendsto_const_nhds (x := seedSign (Φ σ x))).mul (amplitude_tendsto (f σ x) htδ)
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr' (he.mono fun _ h => h.symm)

end MaYang.RegularizedModulus

