import MaYang.RankShiftSmoothIntegrable

/-! Regularized Hardy energy for a scalar fiber that vanishes at
same-spin coincidence walls. -/
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace MaYang.MinorityHardy
open ManyBodyCoordinates RankShiftDrift RankShiftSmoothIntegrable
open HardCoreDrift
variable {m : ℕ}

noncomputable def orderedInverseSq {N : ℕ} (y : Cartesian N) : ℝ :=
  ∑ i, ∑ j, invGap y i j ^ 2

theorem orderedInverseSq_nonneg {N : ℕ} (y : Cartesian N) :
    0 ≤ orderedInverseSq y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weighted_sum_eq {N : ℕ} (e : ℝ) (he : 0<e) (x : Cartesian N)
    (hx : Function.Injective x) (u : Cartesian N → ℂ) :
    (∑ i, bodyAWeighted e 0 (1/2) u i x) =
      (1/4)*orderedInverseSq (shifted e x)*‖u x‖^2 := by
  let y := shifted e x
  have H := scaled_drift_identity 0 y (shifted_injective e he x hx)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_zero,Finset.sum_sub_distrib] at H
  have heq := sub_eq_zero.mp H
  simp only [bodyAWeighted,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    mul_pow]
  change ((1/2)*(∑ i, scaledDiag 0 y i) - (1/2)^2*(∑ i, scaledDrift 0 y i ^ 2))*‖u x‖^2 =
    (1/4)*orderedInverseSq y*‖u x‖^2
  rw [heq]
  suffices h : (∑ i, scaledDiag 0 y i) = orderedInverseSq y by rw [h]; ring
  simp [scaledDiag,orderedInverseSq]

/-- The regularized Hardy estimate with its explicit wall term.
The wall-free specialization follows by vanishing coincidence traces. -/
theorem smooth_regularized_wall {u : Cartesian (m+1) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (e : ℝ) (he : 0<e) :
    (1/4)*(∫ x, orderedInverseSq (shifted e x)*‖u x‖^2) ≤
      (∑ i, ∫ x, ‖partialAt u i x‖^2) +
      (1/e)*(∑ i : Fin (m+1), ∑ j : Fin m, ∫ z : Cartesian m, ‖u (i.insertNth (z j) z)‖^2) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => smooth_coordinate_lower_weighted e 0 (1/2) he le_rfl (by norm_num) hu hc i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← integral_finset_sum _
    (fun i _ => integrable_bodyAWeighted e 0 (1/2) he hu hc i)] at h
  have heq : (fun x => ∑ i, bodyAWeighted e 0 (1/2) u i x) =ᵐ[volume]
      (fun x => (1/4:ℝ)*(orderedInverseSq (shifted e x)*‖u x‖^2)) := by
    filter_upwards [MaYang.ae_injective_coordinates (I:=Fin (m+1))] with x hx
    rw [weighted_sum_eq e he x hx u]
    ring
  rw [integral_congr_ae heq,integral_const_mul,
    show (1/2:ℝ)*(2/e)=1/e by ring] at h
  linarith only [h]

theorem smooth_regularized {u : Cartesian (m+1) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hz : ∀ i j : Fin (m+1), i≠j → ∀ x, x i=x j → u x=0)
    (e : ℝ) (he : 0<e) :
    (1/4)*(∫ x, orderedInverseSq (shifted e x)*‖u x‖^2) ≤
      ∑ i, ∫ x, ‖partialAt u i x‖^2 := by
  have hv (i : Fin (m+1)) (j : Fin m) (z : Cartesian m) : u (i.insertNth (z j) z)=0 := by
    apply hz i (i.succAbove j) (Fin.succAbove_ne i j).symm
    simp
  simpa only [hv,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,
    Finset.sum_const_zero,mul_zero,add_zero] using smooth_regularized_wall hu hc e he

private theorem weight_tendsto {N : ℕ} (x : Cartesian N) (hx : Function.Injective x)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => orderedInverseSq (shifted (e k) x)) atTop (𝓝 (orderedInverseSq x)) := by
  have h (i : Fin N) : Tendsto (fun k => shifted (e k) x i) atTop (𝓝 (x i)) := by
    unfold shifted shift
    simpa only [zero_mul,add_zero] using
      (tendsto_const_nhds (x:=x i)).add (he.mul
        (tendsto_const_nhds (x:=((rank x i:ℝ)-((N:ℝ)-1)/2))))
  unfold orderedInverseSq
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro j _
  by_cases hij : i=j
  · subst j
    simp [invGap]
  · exact (((h i).sub (h j)).inv₀ (sub_ne_zero.mpr (fun h => hij (hx h)))).pow 2

theorem weight_measurable {N : ℕ} (e : ℝ) :
    Measurable (fun x : Cartesian N => orderedInverseSq (shifted e x)) := by
  unfold orderedInverseSq invGap
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact (((RankShiftPointwise.measurable_shifted e i).sub
    (RankShiftPointwise.measurable_shifted e j)).inv).pow_const 2

/-- A uniform regularized bound passes to the singular Hardy weight on
the original L² representative. Fatou also proves integrability. -/
theorem regularized_to_hardy_of {N : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℂ} {z : X → Cartesian N} (hz : Measurable z)
    (hi : ∀ᵐ x ∂μ, Function.Injective (z x))
    (hu : AEStronglyMeasurable u μ) (K : ℝ) (hK : 0 ≤ K)
    (hreg : ∀ e : ℝ, 0<e →
      Integrable (fun x => orderedInverseSq (shifted e (z x))*‖u x‖^2) μ ∧
      (1/4)*(∫ x, orderedInverseSq (shifted e (z x))*‖u x‖^2 ∂μ) ≤ K) :
    Integrable (fun x => orderedInverseSq (z x)*‖u x‖^2) μ ∧
      (1/4)*(∫ x, orderedInverseSq (z x)*‖u x‖^2 ∂μ) ≤ K := by
  let e (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  have he (k : ℕ) : 0<e k := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F (k : ℕ) (x : X) : ℝ := (1/4)*orderedInverseSq (shifted (e k) (z x))*‖u x‖^2
  let G (x : X) : ℝ := (1/4)*orderedInverseSq (z x)*‖u x‖^2
  have hF : ∀ k, AEMeasurable (F k) μ := fun k =>
    (measurable_const.mul ((weight_measurable (e k)).comp hz)).aemeasurable.mul
      (hu.aemeasurable.norm.pow_const 2)
  have hGm : AEStronglyMeasurable G μ := by
    have hz' (x : Cartesian N) : shifted 0 x = x := by
      funext i
      simp [shifted,shift]
    have h : Measurable (orderedInverseSq (N:=N)) := by
      simpa only [hz'] using weight_measurable (N:=N) 0
    exact (measurable_const.mul (h.comp hz)).aestronglyMeasurable.mul (hu.norm.pow 2)
  have hGn : 0 ≤ᶠ[ae μ] G := Eventually.of_forall fun x =>
    mul_nonneg (mul_nonneg (by norm_num) (orderedInverseSq_nonneg (z x))) (sq_nonneg _)
  have hFI (k : ℕ) : Integrable (F k) μ := by
    simp_rw [F,mul_assoc (1/4:ℝ)]
    exact ((hreg (e k) (he k)).1).const_mul _
  have hB (k : ℕ) : (∫⁻ x, ENNReal.ofReal (F k x) ∂μ) ≤ ENNReal.ofReal K := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFI k) (Eventually.of_forall fun x =>
      mul_nonneg (mul_nonneg (by norm_num) (orderedInverseSq_nonneg _)) (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    unfold F
    simp_rw [mul_assoc (1/4:ℝ)]
    rw [integral_const_mul]
    exact (hreg (e k) (he k)).2
  have hlim : (fun x => liminf (fun k => ENNReal.ofReal (F k x)) atTop) =ᵐ[μ]
      (fun x => ENNReal.ofReal (G x)) := by
    filter_upwards [hi] with x hx
    have ht : Tendsto (fun k => F k x) atTop (𝓝 (G x)) :=
      (tendsto_const_nhds.mul (weight_tendsto (z x) hx e he0)).mul tendsto_const_nhds
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).liminf_eq
  have hL : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) ≤ ENNReal.ofReal K := by
    rw [← lintegral_congr_ae hlim]
    apply (lintegral_liminf_le' (fun k => (hF k).ennreal_ofReal)).trans
    have hM := liminf_le_liminf (f:=atTop) (Eventually.of_forall hB)
    rwa [liminf_const] at hM
  have hGI : Integrable G μ :=
    ⟨hGm,(hasFiniteIntegral_iff_ofReal hGn).2
      (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  have hI : Integrable (fun x => orderedInverseSq (z x)*‖u x‖^2) μ := by
    have h := hGI.const_mul 4
    convert h using 1
    funext x
    simp only [G]
    ring
  refine ⟨hI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hGI hGn,ENNReal.ofReal_le_ofReal_iff hK] at hL
  unfold G at hL
  simp_rw [mul_assoc (1/4:ℝ)] at hL
  rwa [integral_const_mul] at hL

theorem regularized_to_hardy {N : ℕ} {u : Cartesian N → ℂ}
    (hu : AEStronglyMeasurable u volume) (K : ℝ) (hK : 0 ≤ K)
    (hreg : ∀ e : ℝ, 0<e →
      Integrable (fun x => orderedInverseSq (shifted e x)*‖u x‖^2) ∧
      (1/4)*(∫ x, orderedInverseSq (shifted e x)*‖u x‖^2) ≤ K) :
    Integrable (fun x => orderedInverseSq x*‖u x‖^2) ∧
      (1/4)*(∫ x, orderedInverseSq x*‖u x‖^2) ≤ K :=
  regularized_to_hardy_of (z:=id) measurable_id
    (MaYang.ae_injective_coordinates (I:=Fin N)) hu K hK hreg

/-- Hardy inequality on smooth genuine same-spin fibers. -/
theorem smooth_hardy {u : Cartesian (m+1) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hz : ∀ i j : Fin (m+1), i≠j → ∀ x, x i=x j → u x=0) :
    Integrable (fun x => orderedInverseSq x*‖u x‖^2) ∧
      (1/4)*(∫ x, orderedInverseSq x*‖u x‖^2) ≤ ∑ i, ∫ x, ‖partialAt u i x‖^2 := by
  apply regularized_to_hardy hu.continuous.aestronglyMeasurable
  · exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  intro e he
  refine ⟨?_,smooth_regularized hu hc hz e he⟩
  have h := (integrable_finset_sum (Finset.univ : Finset (Fin (m+1))) (fun i _ => integrable_bodyAWeighted e 0 (1/2) he hu hc i)).const_mul (4:ℝ)
  apply h.congr
  filter_upwards [MaYang.ae_injective_coordinates (I:=Fin (m+1))] with x hx
  rw [weighted_sum_eq e he x hx u]
  ring

theorem ordered_eq_twice_unordered {N : ℕ} (x : Cartesian N) :
    orderedInverseSq x = 2*∑ p ∈ PairAccounting.pairIndices (Fin N), invGap x p.1 p.2 ^ 2 := by
  let f := fun p : Fin N × Fin N => invGap x p.1 p.2 ^ 2
  have hs (p : Fin N × Fin N) : f p.swap = f p := by
    simp only [f,Prod.fst_swap,Prod.snd_swap,invGap]
    rw [show x p.2-x p.1 = -(x p.1-x p.2) by ring, inv_neg,neg_sq]
  have hd (i : Fin N) : f (i,i) = 0 := by simp [f,invGap]
  have h := PairAccounting.sum_pair_twice f hs hd
  rwa [Fintype.sum_prod_type] at h

/-- With the physical factor 1/2 in kinetic energy, the original
unordered gap normalization gives the constant 1/4. -/
theorem smooth_hardy_kinetic {u : Cartesian (m+1) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hz : ∀ i j : Fin (m+1), i≠j → ∀ x, x i=x j → u x=0) :
    (1/4)*(∫ x, (∑ p ∈ PairAccounting.pairIndices (Fin (m+1)),
       invGap x p.1 p.2 ^ 2)*‖u x‖^2) ≤ (1/2)*∑ i, ∫ x, ‖partialAt u i x‖^2 := by
  have h := (smooth_hardy hu hc hz).2
  simp_rw [ordered_eq_twice_unordered,mul_assoc (2:ℝ)] at h
  rw [integral_const_mul] at h
  linarith only [h]

end MaYang.MinorityHardy
