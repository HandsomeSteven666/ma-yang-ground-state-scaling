import MaYang.GateLimit

/-! Symmetric smooth spatial cutoffs at diverging radius. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace MaYang.SlaterCutoff
open ManyBodyCoordinates FermionicSector PacketNorm
variable {N : ℕ}

noncomputable def base (x : Cartesian N) : ℝ :=
  Real.smoothTransition (2 - trapWeight x)

theorem trapWeight_smooth : ContDiff ℝ 1 (trapWeight (N := N)) := by
  unfold trapWeight
  exact ContDiff.sum (fun k _ => (contDiff_apply ℝ ℝ k).pow 2)

theorem base_smooth : ContDiff ℝ 1 (base (N := N)) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub trapWeight_smooth)

theorem base_nonneg (x : Cartesian N) : 0 ≤ base x :=
  Real.smoothTransition.nonneg _

theorem base_le_one (x : Cartesian N) : base x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem base_one_of_weight_le_one {x : Cartesian N} (hx : trapWeight x ≤ 1) :
    base x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem base_permute (τ : Equiv.Perm (Fin N)) (x : Cartesian N) :
    base (permCoordinates τ x) = base x := by simp only [base, trapWeight_perm]

theorem base_compact : HasCompactSupport (base (N := N)) := by
  refine (isCompact_closedBall (0 : Cartesian N) 2).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  by_contra! hi
  have hw : 2 ≤ trapWeight x := by
    have hq : x i ^ 2 ≤ trapWeight x :=
      Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs] at hi
    nlinarith [sq_abs (x i)]
  exact hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hw))

noncomputable def spatial (R : ℝ) (x : Cartesian N) : ℝ := base (R⁻¹ • x)

theorem spatial_smooth (R : ℝ) : ContDiff ℝ 1 (spatial (N := N) R) :=
  base_smooth.comp (contDiff_const.smul contDiff_id)

theorem spatial_nonneg (R : ℝ) (x : Cartesian N) : 0 ≤ spatial R x := base_nonneg _

theorem spatial_le_one (R : ℝ) (x : Cartesian N) : spatial R x ≤ 1 := base_le_one _

theorem spatial_permute (R : ℝ) (τ : Equiv.Perm (Fin N)) (x : Cartesian N) :
    spatial R (permCoordinates τ x) = spatial R x := by
  have e : R⁻¹ • permCoordinates τ x = permCoordinates τ (R⁻¹ • x) := by
    ext k
    simp only [Pi.smul_apply,permCoordinates_apply]
  rw [spatial,e,base_permute]
  rfl

theorem spatial_compact {R : ℝ} (hR : R ≠ 0) : HasCompactSupport (spatial (N := N) R) := by
  let B := Metric.closedBall (0 : Cartesian N) 2
  have hbase : tsupport (base (N := N)) ⊆ B := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    by_contra! hi
    have hw : 2 ≤ trapWeight x := by
      have hq : x i ^ 2 ≤ trapWeight x :=
        Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      rw [Real.norm_eq_abs] at hi
      nlinarith [sq_abs (x i)]
    exact hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hw))
  refine (isCompact_closedBall (0 : Cartesian N) (2 * ‖R‖)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
  intro x hx
  have hm : R⁻¹ • x ∈ B := hbase (subset_closure (show R⁻¹ • x ∈ Function.support base from hx))
  have hn := mem_closedBall_zero_iff.mp hm
  have he : R • (R⁻¹ • x) = x := by simp [smul_smul,hR]
  apply mem_closedBall_zero_iff.mpr
  calc
    ‖x‖ = ‖R • (R⁻¹ • x)‖ := congrArg norm he.symm
    _ = ‖R‖ * ‖R⁻¹ • x‖ := norm_smul _ _
    _ ≤ 2 * ‖R‖ := by nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg R)]

theorem spatial_derivative_formula (R : ℝ) (x v : Cartesian N) :
    fderiv ℝ (spatial R) x v = fderiv ℝ base (R⁻¹ • x) (R⁻¹ • v) := by
  let L : Cartesian N →L[ℝ] Cartesian N := R⁻¹ • ContinuousLinearMap.id ℝ _
  have h : spatial R = base ∘ L := rfl
  rw [h, fderiv_comp x ((base_smooth.differentiable le_rfl) (L x)) L.differentiableAt,
    L.fderiv]
  rfl

theorem spatial_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (x v : Cartesian N),
      ‖fderiv ℝ (spatial R) x v‖ ≤ C * ‖R⁻¹‖ * ‖v‖ := by
  obtain ⟨C,hC⟩ := (base_compact (N := N)).fderiv ℝ |>.exists_bound_of_continuous
    (base_smooth.continuous_fderiv le_rfl)
  refine ⟨max C 0, le_max_right _ _, fun R x v => ?_⟩
  rw [spatial_derivative_formula]
  calc
    _ ≤ ‖fderiv ℝ base (R⁻¹ • x)‖ * ‖R⁻¹ • v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 0 * (‖R⁻¹‖ * ‖v‖) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (by positivity)
    _ = _ := by ring


theorem spatial_eventually_one {R : ℕ → ℝ}
    (hR : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0)) (x : Cartesian N) :
    ∀ᶠ n in atTop, spatial (R n) x = 1 := by
  have ht : Tendsto (fun n => (R n)⁻¹ • x) atTop (𝓝 (0 : Cartesian N)) := by
    simpa only [zero_smul] using hR.smul (tendsto_const_nhds (x := x))
  have hw : Tendsto (fun n => trapWeight ((R n)⁻¹ • x)) atTop (𝓝 (0 : ℝ)) := by
    simpa [trapWeight] using (trapWeight_smooth.continuous.tendsto (0 : Cartesian N)).comp ht
  filter_upwards [hw.eventually (Iio_mem_nhds zero_lt_one)] with n hn
  exact base_one_of_weight_le_one (le_of_lt hn)

theorem spatial_derivative_zero_of_one {R : ℝ} {x : Cartesian N}
    (hx : spatial R x = 1) : fderiv ℝ (spatial R) x = 0 := by
  have hm : IsLocalMax (spatial R) x :=
    Eventually.of_forall (fun y => hx ▸ spatial_le_one R y)
  exact hm.fderiv_eq_zero

noncomputable def plain (N : ℕ) (x : Cartesian N) : ℂ :=
  Complex.ofRealCLM (SlaterTrial.slater N x)

theorem plain_smooth : ContDiff ℝ 1 (plain N) :=
  Complex.ofRealCLM.contDiff.comp (SlaterGates.slater_smooth N)

theorem plain_derivative (x v : Cartesian N) :
    fderiv ℝ (plain N) x v = (fderiv ℝ (SlaterTrial.slater N) x v : ℂ) := by
  change fderiv ℝ (Complex.ofRealCLM ∘ SlaterTrial.slater N) x v = _
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (SlaterTrial.slater_differentiable N x),
    Complex.ofRealCLM.fderiv]
  rfl

theorem cutoff_eq_smul (cut : Cartesian N → ℝ) :
    ChamberIntegral.cutoffSlater cut = fun x => cut x • plain N x := by
  ext x
  simp [ChamberIntegral.cutoffSlater,plain,Complex.real_smul]

theorem cutoff_derivative_formula {cut : Cartesian N → ℝ} (hc : ContDiff ℝ 1 cut)
    (x v : Cartesian N) :
    fderiv ℝ (ChamberIntegral.cutoffSlater cut) x v =
      cut x • fderiv ℝ (plain N) x v + fderiv ℝ cut x v • plain N x := by
  rw [cutoff_eq_smul, fderiv_smul
    (hc.differentiable le_rfl x) (plain_smooth.differentiable le_rfl x)]
  rfl

theorem cutoff_weighted_mass_tendsto {R : ℕ → ℝ}
    (hR : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0))
    {w : Cartesian N → ℝ} (hw : Continuous w)
    (hint : Integrable (fun x => ‖w x‖ * ‖plain N x‖ ^ 2) volume) :
    Tendsto (fun n => ∫ x, w x * ‖ChamberIntegral.cutoffSlater (spatial (R n)) x‖ ^ 2)
      atTop (𝓝 (∫ x, w x * ‖plain N x‖ ^ 2)) := by
  refine tendsto_integral_of_dominated_convergence _ ?_ hint ?_ ?_
  · intro n
    exact (hw.mul ((ChamberIntegral.cutoffSlater_smooth
      (spatial_smooth (R n))).continuous.norm.pow 2)).aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [norm_mul,norm_pow,Real.norm_of_nonneg (norm_nonneg _),cutoff_eq_smul]
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (spatial_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (spatial_nonneg _ _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (spatial_le_one _ _)) 2) (norm_nonneg _)
  · filter_upwards with x
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [spatial_eventually_one hR x] with n hn
    rw [cutoff_eq_smul]
    simp only [hn,one_smul]

theorem cutoff_spatial_mass_tendsto {R : ℕ → ℝ}
    (hR : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : Cartesian N, ‖ChamberIntegral.cutoffSlater (spatial (R n)) x‖ ^ 2)
      atTop (𝓝 1) := by
  have hi : Integrable (fun x : Cartesian N => ‖plain N x‖ ^ 2) volume := by
    simpa only [plain,Complex.ofRealCLM_apply,Complex.norm_real] using
      (SlaterTrial.slater_memLp N).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have h := cutoff_weighted_mass_tendsto hR (w := fun _ : Cartesian N => 1) continuous_const
    (by simpa only [norm_one,one_mul] using hi)
  have he : (∫ x, ‖plain N x‖ ^ 2) = 1 := by
    simpa only [plain,Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      SlaterTrial.slater_mass N
  simpa only [one_mul,he] using h

theorem cutoff_spatial_trap_tendsto {R : ℕ → ℝ}
    (hR : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : Cartesian N, trapWeight x *
      ‖ChamberIntegral.cutoffSlater (spatial (R n)) x‖ ^ 2)
      atTop (𝓝 (∫ x : Cartesian N, trapWeight x * ‖plain N x‖ ^ 2)) := by
  apply cutoff_weighted_mass_tendsto hR trapWeight_smooth.continuous
  have he (x : Cartesian N) : ‖trapWeight x‖ * ‖plain N x‖ ^ 2 =
      ∑ k : Fin N, (x k * SlaterTrial.slater N x) ^ 2 := by
    have hn : 0 ≤ trapWeight x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg hn]
    simp only [plain,Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      trapWeight,Finset.sum_mul,mul_pow]
  simp_rw [he]
  exact integrable_finset_sum _ (fun k _ => (SlaterTrial.slater_x_memLp N k).integrable_sq)


theorem cutoff_spatial_partial_tendsto {R : ℕ → ℝ}
    (hRi : ∀ n, ‖(R n)⁻¹‖ ≤ 1)
    (hR : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0)) (k : Fin N) :
    Tendsto (fun n => ∫ x : Cartesian N,
      ‖fderiv ℝ (ChamberIntegral.cutoffSlater (spatial (R n))) x (Pi.single k 1)‖ ^ 2)
      atTop (𝓝 (∫ x : Cartesian N, ‖fderiv ℝ (plain N) x (Pi.single k 1)‖ ^ 2)) := by
  let v : Cartesian N := Pi.single k 1
  let D : Cartesian N → ℂ := fun x => fderiv ℝ (plain N) x v
  obtain ⟨C,hC,hCb⟩ := spatial_derivative_bound (N := N)
  let B := C * ‖v‖
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hi : Integrable (fun x : Cartesian N => ‖plain N x‖ ^ 2) volume := by
    simpa only [plain,Complex.ofRealCLM_apply,Complex.norm_real] using
      (SlaterTrial.slater_memLp N).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hid : Integrable (fun x : Cartesian N => ‖D x‖ ^ 2) volume := by
    simpa only [D,v,plain_derivative,Complex.norm_real] using
      (SlaterTrial.slater_partial_memLp N k).integrable_norm_pow (by norm_num : 2 ≠ 0)
  let bd := fun x => 2 * ‖D x‖ ^ 2 + (2*B^2) * ‖plain N x‖ ^ 2
  have hbd : Integrable bd volume := (hid.const_mul 2).add (hi.const_mul (2*B^2))
  change Tendsto (fun n => ∫ x : Cartesian N,
      ‖fderiv ℝ (ChamberIntegral.cutoffSlater (spatial (R n))) x v‖ ^ 2)
    atTop (𝓝 (∫ x, ‖D x‖ ^ 2))
  refine tendsto_integral_of_dominated_convergence bd ?_ hbd ?_ ?_
  · intro n
    have hc := (ChamberIntegral.cutoffSlater_smooth (spatial_smooth (N := N) (R n)))
    have hd := (hc.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk
      (continuous_const (y := v)))
    exact (hd.norm.pow 2).aestronglyMeasurable
  · intro n
    filter_upwards with x
    let L := fderiv ℝ (ChamberIntegral.cutoffSlater (spatial (R n))) x v
    have ht : ‖fderiv ℝ (spatial (R n)) x v‖ ≤ B := by
      exact (hCb _ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC (hRi n)) (norm_nonneg _))
    have hn : ‖L‖ ≤ ‖D x‖ + B * ‖plain N x‖ := by
      dsimp only [L]
      rw [cutoff_derivative_formula (spatial_smooth _)]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (spatial_nonneg _ _)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (spatial_le_one _ _))
        (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    change ‖‖L‖^2‖ ≤ bd x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (‖D x‖ + B * ‖plain N x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ bd x := by
        dsimp only [bd]
        nlinarith [sq_nonneg (‖D x‖ - B * ‖plain N x‖)]
  · filter_upwards with x
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [spatial_eventually_one hR x] with n hn
    rw [cutoff_derivative_formula (spatial_smooth _), hn,
      spatial_derivative_zero_of_one hn]
    simp [D]


noncomputable def energy (A : Cartesian N → ℂ) : ℝ :=
  ∑ k : Fin N, ((1/2:ℝ)*(∫ x, ‖fderiv ℝ A x (Pi.single k 1)‖ ^ 2) +
      (1/2:ℝ)*(∫ x, x k ^ 2 * ‖A x‖ ^ 2))

theorem plain_energy (N : ℕ) : energy (plain N) = (N:ℝ)^2/2 := by
  simpa only [energy,plain_derivative,plain,Complex.ofRealCLM_apply,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,mul_pow] using SlaterTrial.slater_spatial_energy N

theorem cutoff_spatial_energy_tendsto {R : ℕ → ℝ}
    (hRi : ∀ n, ‖(R n)⁻¹‖ ≤ 1)
    (hR : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n => energy (ChamberIntegral.cutoffSlater (spatial (N := N) (R n)))) atTop
      (𝓝 ((N:ℝ)^2/2)) := by
  rw [← plain_energy N]
  unfold energy
  apply tendsto_finset_sum
  intro k _
  have ht : Integrable (fun x : Cartesian N => ‖x k ^ 2‖ * ‖plain N x‖ ^ 2) volume := by
    convert (SlaterTrial.slater_x_memLp N k).integrable_sq using 1
    ext x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [plain,Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
  exact (tendsto_const_nhds.mul (cutoff_spatial_partial_tendsto hRi hR k)).add
    (tendsto_const_nhds.mul (cutoff_weighted_mass_tendsto hR ((continuous_apply k).pow 2) ht))

def radius (n : ℕ) : ℝ := (n : ℝ) + 1

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_inverse_norm (n : ℕ) : ‖(radius n)⁻¹‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos n).le),inv_le_one₀ (radius_pos n)]
  unfold radius
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

theorem radius_inverse_tendsto : Tendsto (fun n => (radius n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

end MaYang.SlaterCutoff
