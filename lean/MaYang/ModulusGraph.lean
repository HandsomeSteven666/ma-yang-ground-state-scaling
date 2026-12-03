import MaYang.ModulusKinetic

/-! The signed modulus lies in the original closed weak trapped graph. -/
open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace
namespace MaYang.ModulusGraph
open ManyBodyCoordinates PhysicalSpin SameSpinGate RegularizedModulus ModulusBulk ModulusKinetic
 SmoothTrappedTrial CartesianWeakGraph CartesianFormComplete TrappedGraphLinear

theorem lp_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : Lp ℂ 2 μ) : ‖g‖^2 = ∫ x, ‖g x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem tendsto_lp_of_squared_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → Lp ℂ 2 μ} {v : Lp ℂ 2 μ} {f : ℕ → X → ℂ} {g : X → ℂ}
    (hu : ∀ k, (u k : X → ℂ) =ᵐ[μ] f k) (hv : (v : X → ℂ) =ᵐ[μ] g)
    (h : Tendsto (fun k => ∫ x, ‖f k x - g x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 v) := by
  have eq (k : ℕ) : dist (u k) v = √(∫ x, ‖f k x - g x‖^2 ∂μ) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (u k-v)), lp_norm_sq_eq_integral]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u k) v, hu k, hv] with x hsub hf hg
    rw [hsub]
    change ‖(u k : X → ℂ) x - (v : X → ℂ) x‖^2 = _
    rw [hf,hg]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_zero, eq] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp h)

variable {n : ℕ}
variable {Φ : Configuration (n+2) → Cartesian (n+2) → ℝ}
  {f : Configuration (n+2) → Cartesian (n+2) → ℂ}

theorem signedLimit_measurable (σ : Configuration (n+2))
    (hΦ : Continuous (Φ σ)) (hc : Continuous (f σ)) :
    Measurable (signedLimit Φ f σ) := by
  have hsign : Measurable (fun z : ℝ => seedSign z) := by
    unfold seedSign
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  exact Complex.continuous_ofReal.measurable.comp ((hsign.comp hΦ.measurable).mul hc.norm.measurable)

/-- Real signed modulus of a smooth fermionic component, represented by a
genuine element of the original complex weak form domain. -/
theorem signed_modulus_exists_graph_limit {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0))
    (hd : ∀ k, 0 < δ k) (htd : Tendsto δ atTop (𝓝 0))
    (σ : Configuration (n+2)) (hΦ : Continuous (Φ σ)) (hc : ContDiff ℝ 1 (f σ))
    (hs : HasCompactSupport (f σ)) (hf : SpinSmoothDensity.pointAntisym f)
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j) :
    let U k := fromSmooth (packet_contDiff (ha k) (hd k) σ hΦ hc hnodes)
      (packet_compact (a k) (hd k).le σ hs)
    ∃ p : trappedSubmodule (n+2),
      Tendsto U atTop (𝓝 p) ∧
      (⇑(stateLinear (n+2) p) =ᵐ[volume] signedLimit Φ f σ) ∧
      (∀ i, ⇑(derivativeLinear i p) =ᵐ[volume]
        fun x => (kineticLimit Φ f σ (Pi.single i 1) x : ℂ)) ∧
      (∀ i, ⇑(multiplierLinear i p) =ᵐ[volume] fun x => x i • signedLimit Φ f σ x) := by
  dsimp only
  let U (k : ℕ) := fromSmooth (packet_contDiff (ha k) (hd k) σ hΦ hc hnodes)
      (packet_compact (a k) (hd k).le σ hs)
  let D (i : Fin (n+2)) (x : Cartesian (n+2)) := (kineticLimit Φ f σ (Pi.single i 1) x : ℂ)
  let V (i : Fin (n+2)) (x : Cartesian (n+2)) := x i • signedLimit Φ f σ x
  have hM := signedLimit_measurable σ hΦ hc.continuous
  have hm : MemLp (signedLimit Φ f σ) 2 volume := (compactMemLp hc.continuous hs).of_le
    hM.aestronglyMeasurable (Eventually.of_forall (signedLimit_norm_le σ))
  have hG (i : Fin (n+2)) : MemLp (D i) 2 volume := by
    have hD := (ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1)).continuous.comp
      (hc.continuous_fderiv (by norm_num))
    apply (compactMemLp hD (hs.fderiv_apply ℝ _)).of_le
      (Complex.continuous_ofReal.measurable.comp (kineticLimit_measurable σ hΦ hc _)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [D,Function.comp_def,ContinuousLinearMap.apply_apply,Complex.norm_real,Real.norm_eq_abs] using
        kineticLimit_bound (Φ := Φ) (f := f) σ (Pi.single i 1) x
  have hV₀ (i : Fin (n+2)) : MemLp (fun x => x i • f σ x) 2 volume :=
    compactMemLp ((continuous_apply i).smul hc.continuous) hs.smul_left
  have hV (i : Fin (n+2)) : MemLp (V i) 2 volume := by
    apply (hV₀ i).of_le ((measurable_pi_apply i).smul hM).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simp only [V,norm_smul]
      exact mul_le_mul_of_nonneg_left (signedLimit_norm_le σ x) (norm_nonneg _)
  let P : Space (n+2) := (hm.toLp _, fun i => (hG i).toLp _, fun i => (hV i).toLp _)
  have h1 : Tendsto (fun k => (U k).val.1) atTop (𝓝 P.1) := by
    apply tendsto_lp_of_squared_error (fun k => fromSmooth_state_ae (packet_contDiff (ha k) (hd k) σ hΦ hc hnodes) (packet_compact (a k) (hd k).le σ hs)) hm.coeFn_toLp
    simpa only [one_mul] using
      weighted_state_error_tendsto ha hta hd htd σ hΦ hc hnodes
        (w := fun _ => 1) measurable_const (by
          simp only [abs_one,one_mul]
          exact (compactMemLp hc.continuous hs).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
  have h2 (i : Fin (n+2)) :
      Tendsto (fun k => (U k).val.2.1 i) atTop (𝓝 (P.2.1 i)) := by
    apply tendsto_lp_of_squared_error (fun k => fromSmooth_derivative_ae (packet_contDiff (ha k) (hd k) σ hΦ hc hnodes) (packet_compact (a k) (hd k).le σ hs) i) (hG i).coeFn_toLp
    exact packet_derivative_error_tendsto ha hta hd htd σ hΦ hc hs hf hnodes _
  have h3 (i : Fin (n+2)) :
      Tendsto (fun k => (U k).val.2.2 i) atTop (𝓝 (P.2.2 i)) := by
    have hU (k : ℕ) : (⇑((U k).val.2.2 i) : Cartesian (n+2) → ℂ) =ᵐ[volume]
        fun x => x i • packet Φ f (a k) (δ k) σ x :=
      ((U k).property.2 i).trans ((fromSmooth_state_ae (packet_contDiff (ha k) (hd k) σ hΦ hc hnodes) (packet_compact (a k) (hd k).le σ hs)).mono fun x h => congrArg (x i • ·) h)
    apply tendsto_lp_of_squared_error hU (hV i).coeFn_toLp
    have hI : Integrable (fun x => |(x i)^2| * ‖f σ x‖^2) := by
      simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs, abs_pow, sq_abs] using
        (hV₀ i).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
    simpa only [V,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using
      weighted_state_error_tendsto ha hta hd htd σ hΦ hc hnodes ((measurable_pi_apply i).pow_const 2) hI
  have H : Tendsto (fun k => (U k).val) atTop (𝓝 P) :=
    h1.prodMk_nhds ((tendsto_pi_nhds.2 h2).prodMk_nhds (tendsto_pi_nhds.2 h3))
  have hP : P ∈ trappedSubmodule (n+2) := (trappedSubmodule_closed _).mem_of_tendsto H
    (Eventually.of_forall fun k => (U k).property)
  let p : trappedSubmodule (n+2) := ⟨P,hP⟩
  refine ⟨p,?_,hm.coeFn_toLp, fun i => (hG i).coeFn_toLp, fun i => (hV i).coeFn_toLp⟩
  exact tendsto_subtype_rng.2 H


theorem signedLimit_norm_ae_eq (σ : Configuration (n+2))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j) :
    ∀ᵐ x ∂(volume : Measure (Cartesian (n+2))), ‖signedLimit Φ f σ x‖ = ‖f σ x‖ := by
  filter_upwards [MaYang.ae_injective_coordinates (I := Fin (n+2))] with x hx
  have hn : Φ σ x ≠ 0 := by
    intro h
    obtain ⟨i,j,hnij,_,he⟩ := hnodes x h
    exact hnij (hx he)
  simp only [signedLimit,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    ModulusContact.seedSign_abs_of_ne hn,one_mul,abs_of_nonneg (norm_nonneg _)]

theorem graph_limit_mass_trap_kinetic {p : trappedSubmodule (n+2)}
    (σ : Configuration (n+2)) (hc : ContDiff ℝ 1 (f σ)) (hs : HasCompactSupport (f σ))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j)
    (hm : (⇑(stateLinear (n+2) p) =ᵐ[volume] signedLimit Φ f σ))
    (hg : ∀ i, ⇑(derivativeLinear i p) =ᵐ[volume]
        fun x => (kineticLimit Φ f σ (Pi.single i 1) x : ℂ)) :
    ‖stateLinear (n+2) p‖^2 = ‖stateLinear (n+2) (fromSmooth hc hs)‖^2 ∧
    (∀ i, ‖multiplierLinear i p‖^2 = ‖multiplierLinear i (fromSmooth hc hs)‖^2) ∧
    (∀ i, ‖derivativeLinear i p‖^2 ≤ ‖derivativeLinear i (fromSmooth hc hs)‖^2) := by
  have hnorm := signedLimit_norm_ae_eq (f := f) σ hnodes
  have hm₀ := fromSmooth_state_ae hc hs
  refine ⟨?_,?_,?_⟩
  · rw [lp_norm_sq_eq_integral,lp_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hm,hm₀,hnorm] with x h1 h2 h3
    simp [h1,h2,h3]
  · intro i
    rw [lp_norm_sq_eq_integral,lp_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hm,hm₀,hnorm,p.property.2 i,(fromSmooth hc hs).property.2 i] with x h1 h2 h3 h4 h5
    change ‖p.val.2.2 i x‖^2 = ‖(fromSmooth hc hs).val.2.2 i x‖^2
    rw [h4,h5,norm_smul,norm_smul]
    change (‖x i‖ * ‖stateLinear (n+2) p x‖)^2 =
      (‖x i‖ * ‖stateLinear (n+2) (fromSmooth hc hs) x‖)^2
    rw [h1,h2,h3]
  · intro i
    rw [lp_norm_sq_eq_integral,lp_norm_sq_eq_integral]
    apply integral_mono_ae
      ((Lp.memLp (derivativeLinear i p)).integrable_norm_pow (by decide : (2:ℕ) ≠ 0))
      ((Lp.memLp (derivativeLinear i (fromSmooth hc hs))).integrable_norm_pow (by decide : (2:ℕ) ≠ 0))
    filter_upwards [hg i,fromSmooth_derivative_ae hc hs i] with x h1 h2
    change ‖derivativeLinear i p x‖^2 ≤ ‖derivativeLinear i (fromSmooth hc hs) x‖^2
    rw [h1,h2,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (kineticLimit_bound σ (Pi.single i 1) x) 2

end MaYang.ModulusGraph

