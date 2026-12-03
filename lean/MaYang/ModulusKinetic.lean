import MaYang.ModulusBulk

open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace
namespace MaYang.ModulusKinetic
open ManyBodyCoordinates PhysicalSpin SameSpinGate RegularizedModulus ModulusBulk SmoothTrappedTrial

variable {n : ℕ}
variable {Φ : Configuration (n+2) → Cartesian (n+2) → ℝ}
  {f : Configuration (n+2) → Cartesian (n+2) → ℂ}

noncomputable def kineticMain (Φ : Configuration (n+2) → Cartesian (n+2) → ℝ)
    (f : Configuration (n+2) → Cartesian (n+2) → ℂ) (a δ : ℝ)
    (σ : Configuration (n+2)) (v x : Cartesian (n+2)) : ℝ :=
  signedGate σ a (Φ σ) x * fderiv ℝ (fun y => amplitude δ (f σ y)) x v

noncomputable def kineticLimit (Φ : Configuration (n+2) → Cartesian (n+2) → ℝ)
    (f : Configuration (n+2) → Cartesian (n+2) → ℂ)
    (σ : Configuration (n+2)) (v x : Cartesian (n+2)) : ℝ :=
  seedSign (Φ σ x) * (if f σ x = 0 then 0
    else ⟪f σ x, fderiv ℝ (f σ) x v⟫_ℝ / ‖f σ x‖)

theorem kineticMain_bound {a δ : ℝ} (hd : 0 < δ) (σ : Configuration (n+2))
    (hc : ContDiff ℝ 1 (f σ)) (v x : Cartesian (n+2)) :
    |kineticMain Φ f a δ σ v x| ≤ ‖fderiv ℝ (f σ) x v‖ := by
  have hg := gate_bounds σ a x
  have H : |signedGate σ a (Φ σ) x| ≤ 1 := by
    rw [signedGate,abs_mul,abs_of_nonneg hg.1]
    simpa using mul_le_mul (seedSign_abs_le (Φ σ x)) hg.2 hg.1 (by norm_num : (0:ℝ) ≤ 1)
  unfold kineticMain
  rw [abs_mul]
  simpa using mul_le_mul H (amplitude_comp_fderiv_le hc hd x v) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

theorem kineticLimit_bound (σ : Configuration (n+2)) (v x : Cartesian (n+2)) :
    |kineticLimit Φ f σ v x| ≤ ‖fderiv ℝ (f σ) x v‖ := by
  unfold kineticLimit
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (seedSign_abs_le _)).trans
  split_ifs with h
  · simp
  · rw [abs_div, abs_of_nonneg (norm_nonneg (f σ x)),
      div_le_iff₀ (norm_pos_iff.mpr h)]
    simpa only [mul_comm] using abs_real_inner_le_norm (f σ x) (fderiv ℝ (f σ) x v)

theorem kineticLimit_measurable (σ : Configuration (n+2))
    (hΦ : Continuous (Φ σ)) (hc : ContDiff ℝ 1 (f σ)) (v : Cartesian (n+2)) :
    Measurable (kineticLimit Φ f σ v) := by
  have hsign : Measurable (fun z : ℝ => seedSign z) := by
    unfold seedSign
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hD := (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp
    (hc.continuous_fderiv (by norm_num))
  unfold kineticLimit
  apply (hsign.comp hΦ.measurable).mul
  apply Measurable.ite (isClosed_singleton.preimage hc.continuous).measurableSet measurable_const
  exact (hc.continuous.inner hD).measurable.div hc.continuous.norm.measurable

theorem kineticMain_ae_tendsto {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0))
    (hd : ∀ k, 0 < δ k) (htd : Tendsto δ atTop (𝓝 0))
    (σ : Configuration (n+2)) (hc : ContDiff ℝ 1 (f σ)) (v : Cartesian (n+2)) :
    ∀ᵐ x ∂(volume : Measure (Cartesian (n+2))),
      Tendsto (fun k => kineticMain Φ f (a k) (δ k) σ v x) atTop
        (𝓝 (kineticLimit Φ f σ v x)) := by
  filter_upwards [MaYang.ae_injective_coordinates (I := Fin (n+2))] with x hx
  have he := eventually_open_gaps (σ := σ) hta x (fun i j hij _ he => hij (hx he))
  have hm := (tendsto_const_nhds (x := seedSign (Φ σ x))).mul
    (amplitude_comp_fderiv_tendsto hc hd htd x v)
  apply hm.congr'
  filter_upwards [he] with k hk
  simp only [kineticMain, signedGate, gate_eq_one (ha k) (fun i j h₁ h₂ => (hk i j h₁ h₂).le),
    mul_one]

theorem kineticMain_error_tendsto {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0))
    (hd : ∀ k, 0 < δ k) (htd : Tendsto δ atTop (𝓝 0))
    (σ : Configuration (n+2)) (hΦ : Continuous (Φ σ)) (hc : ContDiff ℝ 1 (f σ))
    (hs : HasCompactSupport (f σ))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j)
    (v : Cartesian (n+2)) :
    Tendsto (fun k => ∫ x, (kineticMain Φ f (a k) (δ k) σ v x - kineticLimit Φ f σ v x)^2)
      atTop (𝓝 0) := by
  have hD := (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp
    (hc.continuous_fderiv (by norm_num))
  have hI := (compactMemLp hD (hs.fderiv_apply ℝ v)).integrable_norm_pow
    (by norm_num : (2:ℕ) ≠ 0)
  rw [show (0 : ℝ) = ∫ _ : Cartesian (n+2), (0 : ℝ) by simp]
  apply tendsto_integral_of_dominated_convergence
    (bound := fun x => 4 * ‖fderiv ℝ (f σ) x v‖^2)
  · intro k
    have hA := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((amplitude_comp_contDiff hc (hd k)).continuous_fderiv (by norm_num))
    have hG := (signedGate_contDiff (ha k) hΦ hnodes).continuous
    exact (((hG.mul hA).measurable.sub (kineticLimit_measurable σ hΦ hc v)).pow_const 2).aestronglyMeasurable
  · exact hI.const_mul _
  · intro k
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have H := (abs_sub (kineticMain Φ f (a k) (δ k) σ v x)
        (kineticLimit Φ f σ v x)).trans
        (add_le_add (kineticMain_bound (Φ := Φ) (a := a k) (hd k) σ hc v x)
          (kineticLimit_bound (Φ := Φ) (f := f) σ v x))
      calc
        _ ≤ (‖fderiv ℝ (f σ) x v‖ + ‖fderiv ℝ (f σ) x v‖)^2 :=
          pow_le_pow_left₀ (abs_nonneg _) H 2
        _ = _ := by ring
  · filter_upwards [kineticMain_ae_tendsto (Φ := Φ) ha hta hd htd σ hc v] with x hx
    simpa using (hx.sub (tendsto_const_nhds (x := kineticLimit Φ f σ v x))).pow 2


set_option maxHeartbeats 1800000 in
/-- Strong unweighted derivative convergence in every original direction.
The second term is estimated using only actual same-spin zero traces. -/
theorem packet_derivative_error_tendsto {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0))
    (hd : ∀ k, 0 < δ k) (htd : Tendsto δ atTop (𝓝 0))
    (σ : Configuration (n+2)) (hΦ : Continuous (Φ σ)) (hc : ContDiff ℝ 1 (f σ))
    (hs : HasCompactSupport (f σ)) (hf : SpinSmoothDensity.pointAntisym f)
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j)
    (v : Cartesian (n+2)) :
    Tendsto (fun k => ∫ x, ‖fderiv ℝ (packet Φ f (a k) (δ k) σ) x v -
      (kineticLimit Φ f σ v x : ℂ)‖^2) atTop (𝓝 0) := by
  let A (k : ℕ) (x : Cartesian (n+2)) := kineticMain Φ f (a k) (δ k) σ v x - kineticLimit Φ f σ v x
  let E (k : ℕ) (x : Cartesian (n+2)) := seedSign (Φ σ x) *
    fderiv ℝ (gate σ (a k)) x v * amplitude (δ k) (f σ x)
  have hA := kineticMain_error_tendsto ha hta hd htd σ hΦ hc hs hnodes v
  have hE := smooth_modulus_gate_error_tendsto ha hta hd σ hΦ hc hs hf v
  have hsum := (hA.const_mul (2:ℝ)).add (hE.const_mul (2:ℝ))
  have zeroL : (2:ℝ) * 0 + 2 * 0 = 0 := by norm_num
  rw [zeroL] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
  · intro k
    exact integral_nonneg (fun _ => sq_nonneg _)
  · intro k
    have hpacket := packet_contDiff (ha k) (hd k) σ hΦ hc hnodes
    have hpacketS := packet_compact (Φ := Φ) (a k) (hd k).le σ hs
    have hD := (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp
      (hc.continuous_fderiv (by norm_num))
    have hB := (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp
      (hpacket.continuous_fderiv (by norm_num))
    have hA' : Continuous (kineticMain Φ f (a k) (δ k) σ v) :=
      (signedGate_contDiff (ha k) hΦ hnodes).continuous.mul
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          ((amplitude_comp_contDiff hc (hd k)).continuous_fderiv (by norm_num)))
    have hA'S : HasCompactSupport (kineticMain Φ f (a k) (δ k) σ v) :=
      ((amplitude_comp_support hs (hd k).le).fderiv_apply ℝ v).mul_left
    have hEintegrable : Integrable (fun x => (E k x)^2) := by
      have he : E k = fun x => (fderiv ℝ (packet Φ f (a k) (δ k) σ) x v).re -
          kineticMain Φ f (a k) (δ k) σ v x := by
        funext x
        rw [packet_derivative_split (ha k) (hd k) σ hΦ hc hnodes x v, Complex.ofReal_re]
        unfold E kineticMain
        ring
      have hEsc : HasCompactSupport (E k) := by
        unfold E
        exact (amplitude_comp_support hs (hd k).le).mul_left
      have hEc : Continuous (E k) := by
        rw [he]
        exact (Complex.continuous_re.comp hB).sub hA'
      exact (hEc.pow 2).integrable_of_hasCompactSupport
        (hEsc.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
    have hI := (compactMemLp hD (hs.fderiv_apply ℝ v)).integrable_norm_pow
      (by norm_num : (2:ℕ) ≠ 0)
    have hLim := kineticLimit_measurable σ hΦ hc v
    have hAi : Integrable (fun x => (A k x)^2) := by
      apply (hI.const_mul 4).mono' ((hA'.measurable.sub hLim).pow_const 2).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        change ‖(A k x)^2‖ ≤ 4 * ‖fderiv ℝ (f σ) x v‖^2
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (A k x)]
        have H := (abs_sub (kineticMain Φ f (a k) (δ k) σ v x)
          (kineticLimit Φ f σ v x)).trans
          (add_le_add (kineticMain_bound (Φ := Φ) (a := a k) (hd k) σ hc v x)
            (kineticLimit_bound (Φ := Φ) (f := f) σ v x))
        exact (pow_le_pow_left₀ (abs_nonneg (A k x)) H 2).trans_eq (by ring)
    have hFi : Integrable (fun x => ‖fderiv ℝ (packet Φ f (a k) (δ k) σ) x v -
      (kineticLimit Φ f σ v x : ℂ)‖^2) := by
      apply ((hAi.const_mul 2).add (hEintegrable.const_mul 2)).mono'
      · exact (((hB.measurable.sub (Complex.continuous_ofReal.measurable.comp hLim)).norm.pow_const 2)).aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        change ‖‖fderiv ℝ (packet Φ f (a k) (δ k) σ) x v -
          (kineticLimit Φ f σ v x : ℂ)‖^2‖ ≤ 2*(A k x)^2+2*(E k x)^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [packet_derivative_split (ha k) (hd k) σ hΦ hc hnodes x v, ← Complex.ofReal_sub]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        unfold A E kineticMain
        nlinarith [sq_nonneg ((signedGate σ (a k) (Φ σ) x *
          fderiv ℝ (fun y => amplitude (δ k) (f σ y)) x v - kineticLimit Φ f σ v x) -
          seedSign (Φ σ x) * fderiv ℝ (gate σ (a k)) x v * amplitude (δ k) (f σ x))]
    change (∫ x, _) ≤ (2:ℝ)*(∫ x, (A k x)^2) + 2*(∫ x, (E k x)^2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hAi.const_mul 2) (hEintegrable.const_mul 2)]
    apply integral_mono hFi ((hAi.const_mul 2).add (hEintegrable.const_mul 2))
    intro x
    change ‖fderiv ℝ (packet Φ f (a k) (δ k) σ) x v - (kineticLimit Φ f σ v x : ℂ)‖^2 ≤
      2*(A k x)^2+2*(E k x)^2
    rw [packet_derivative_split (ha k) (hd k) σ hΦ hc hnodes x v,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold A E kineticMain
    nlinarith [sq_nonneg ((signedGate σ (a k) (Φ σ) x *
      fderiv ℝ (fun y => amplitude (δ k) (f σ y)) x v - kineticLimit Φ f σ v x) -
      seedSign (Φ σ x) * fderiv ℝ (gate σ (a k)) x v * amplitude (δ k) (f σ x))]

end MaYang.ModulusKinetic

