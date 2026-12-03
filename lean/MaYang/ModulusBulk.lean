import MaYang.ModulusContact

/-! True squared-mass and trap convergence, and the signed modulus
derivative split into its contractive term and shrinking-wall error. -/
open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace
namespace MaYang.ModulusBulk
open ManyBodyCoordinates PhysicalSpin SameSpinGate RegularizedModulus ModulusContact
  SmoothTrappedTrial TrappedGraphLinear CartesianWeak

variable {n : ℕ}
variable {Φ : Configuration (n+2) → Cartesian (n+2) → ℝ}
  {f : Configuration (n+2) → Cartesian (n+2) → ℂ}

noncomputable def signedLimit (Φ : Configuration (n+2) → Cartesian (n+2) → ℝ)
    (f : Configuration (n+2) → Cartesian (n+2) → ℂ)
    (σ : Configuration (n+2)) (x : Cartesian (n+2)) : ℂ :=
  ((seedSign (Φ σ x) * ‖f σ x‖ : ℝ) : ℂ)

theorem signedLimit_norm_le (σ : Configuration (n+2)) (x : Cartesian (n+2)) :
    ‖signedLimit Φ f σ x‖ ≤ ‖f σ x‖ := by
  simp only [signedLimit,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
  simpa using mul_le_mul_of_nonneg_right (seedSign_abs_le (Φ σ x)) (norm_nonneg (f σ x))

theorem weighted_state_error_tendsto {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0))
    (hd : ∀ k, 0 < δ k) (htd : Tendsto δ atTop (𝓝 0))
    (σ : Configuration (n+2)) (hΦ : Continuous (Φ σ)) (hc : ContDiff ℝ 1 (f σ))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j)
    {w : Cartesian (n+2) → ℝ} (hw : Measurable w)
    (hi : Integrable (fun x => |w x| * ‖f σ x‖^2)) :
    Tendsto (fun k => ∫ x, w x * ‖packet Φ f (a k) (δ k) σ x - signedLimit Φ f σ x‖^2)
      atTop (𝓝 0) := by
  have hsign : Measurable (fun z : ℝ => seedSign z) := by
    unfold seedSign
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hM : Measurable (signedLimit Φ f σ) :=
    Complex.continuous_ofReal.measurable.comp ((hsign.comp hΦ.measurable).mul hc.continuous.norm.measurable)
  rw [show (0 : ℝ) = ∫ _ : Cartesian (n+2), (0 : ℝ) by simp]
  apply tendsto_integral_of_dominated_convergence
    (bound := fun x => 4 * (|w x| * ‖f σ x‖^2))
  · intro k
    exact (hw.mul ((((packet_contDiff (ha k) (hd k) σ hΦ hc hnodes).continuous.measurable.sub
      hM).norm).pow_const 2)).aestronglyMeasurable
  · exact hi.const_mul _
  · intro k
    exact Eventually.of_forall fun x => by
      have hb := (norm_sub_le (packet Φ f (a k) (δ k) σ x) (signedLimit Φ f σ x)).trans
        (add_le_add (packet_norm_le Φ f _ (hd k).le σ x) (signedLimit_norm_le (Φ := Φ) (f := f) σ x))
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ |w x| * (‖f σ x‖ + ‖f σ x‖)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (abs_nonneg _)
        _ = _ := by ring
  · filter_upwards [MaYang.ae_injective_coordinates (I := Fin (n+2))] with x hx
    have H := packet_tendsto (Φ := Φ) (f := f) ha hta htd σ x
      (fun i j hij _ he => hij (hx he))
    have HH := (tendsto_const_nhds (x := w x)).mul ((H.sub
      (tendsto_const_nhds (x := signedLimit Φ f σ x))).norm.pow 2)
    simpa [signedLimit] using HH

theorem packet_derivative_split {a δ : ℝ}
    (ha : 0 < a) (hd : 0 < δ) (σ : Configuration (n+2))
    (hΦ : Continuous (Φ σ)) (hc : ContDiff ℝ 1 (f σ))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j)
    (x v : Cartesian (n+2)) :
    fderiv ℝ (packet Φ f a δ σ) x v =
      ((signedGate σ a (Φ σ) x * fderiv ℝ (fun y => amplitude δ (f σ y)) x v +
        seedSign (Φ σ x) * fderiv ℝ (gate σ a) x v * amplitude δ (f σ x) : ℝ) : ℂ) := by
  have hG := ((signedGate_contDiff ha hΦ hnodes).differentiable (by norm_num) x).hasFDerivAt
  have hA := ((amplitude_comp_contDiff hc hd).differentiable (by norm_num) x).hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘
    (fun y => signedGate σ a (Φ σ) y * amplitude δ (f σ y))) x v = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x (hG.mul hA)).fderiv]
  simp [signedGate_fderiv ha hΦ hnodes, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]


/-- The exact product-rule error tends to zero in the unweighted bulk L²
energy, requiring no condition on the opposite-spin traces. -/
theorem smooth_modulus_gate_error_tendsto {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0))
    (hd : ∀ k, 0 < δ k) (σ : Configuration (n+2))
    (hΦ : Continuous (Φ σ)) (hc : ContDiff ℝ 1 (f σ)) (hs : HasCompactSupport (f σ))
    (hf : SpinSmoothDensity.pointAntisym f) (v : Cartesian (n+2)) :
    Tendsto (fun k => ∫ x, (seedSign (Φ σ x) * fderiv ℝ (gate σ (a k)) x v *
      amplitude (δ k) (f σ x))^2) atTop (𝓝 0) := by
  let g (i : Fin (n+2)) (x : Cartesian (n+2)) := fderiv ℝ (f σ) x (Pi.single i 1)
  have hu := compactMemLp hc.continuous hs
  have hg (i : Fin (n+2)) : MemLp (g i) 2 volume :=
    compactMemLp ((ContinuousLinearMap.apply ℝ ℂ _).continuous.comp
      (hc.continuous_fderiv (by norm_num))) (hs.fderiv_apply ℝ _)
  have hz (i : Fin (n+2)) (j : Fin (n+1)) (h : σ i = σ (i.succAbove j)) :
      SpectatorProjection.cartesianTrace i j (f σ)
        (fun x => (1/2:ℝ) • (g i x - g (i.succAbove j) x)) =ᵐ[volume] 0 := by
    have HH (x : Cartesian (n+2)) : (1/2:ℝ) • (g i x - g (i.succAbove j) x) =
        fderiv ℝ (f σ) x (relativeDirection i j) := by
      simp [g,relativeDirection,map_sub,map_smul]
    refine Eventually.of_forall fun w => ?_
    simp_rw [HH]
    rw [SpectatorProjection.cartesianTrace_eq_eval_core _ _ hc hs]
    apply SpinSmoothDensity.point_same_spin_wall_zero hf σ i (i.succAbove j)
      (Fin.succAbove_ne i j).symm h
    simp [fromRelative_first,fromRelative_second]
  have H := SameSpinGateError.gate_error_energy_tendsto σ hu hg
    (fun i => smoothWeak hc hs (Pi.single i 1)) hz ha hta v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
  · intro k
    exact integral_nonneg (fun _ => sq_nonneg _)
  · intro k
    have hi := (SameSpinGateError.gate_deriv_memLp σ (a k) (ha k) v hu).integrable_norm_pow
      (by norm_num : (2:ℕ) ≠ 0)
    let F (x : Cartesian (n+2)) := (seedSign (Φ σ x) * fderiv ℝ (gate σ (a k)) x v *
      amplitude (δ k) (f σ x))^2
    have hsign : Measurable (fun z : ℝ => seedSign z) := by
      unfold seedSign
      exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    have hm : Measurable F := by
      have hG := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((gate_contDiff σ (a k)).continuous_fderiv (by norm_num))
      exact (((hsign.comp hΦ.measurable).mul hG.measurable).mul
        (amplitude_comp_contDiff hc (hd k)).continuous.measurable).pow_const 2
    have hb (x : Cartesian (n+2)) :
        F x ≤ ‖fderiv ℝ (gate σ (a k)) x v • f σ x‖^2 := by
      have hA := amplitude_bounds (hd k).le (f σ x)
      unfold F
      rw [norm_smul, Real.norm_eq_abs]
      rw [← sq_abs (seedSign (Φ σ x) * fderiv ℝ (gate σ (a k)) x v * amplitude (δ k) (f σ x)),
        abs_mul,abs_mul,abs_of_nonneg hA.1]
      apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA.1) _ 2
      have hS := mul_le_mul_of_nonneg_right (seedSign_abs_le (Φ σ x))
        (abs_nonneg (fderiv ℝ (gate σ (a k)) x v))
      rw [one_mul] at hS
      exact mul_le_mul hS hA.2.1 hA.1 (abs_nonneg _)
    have hF : Integrable F := hi.mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ F x from sq_nonneg _)]
        exact hb x)
    exact integral_mono hF hi hb

end MaYang.ModulusBulk

