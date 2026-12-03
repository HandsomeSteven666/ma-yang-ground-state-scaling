import MaYang.PhysicalSpin

/-! Concrete algebra of the finite spin-half label space. -/
open scoped BigOperators RealInnerProductSpace
namespace MaYang.SpinAlgebra
open PhysicalSpin
variable {N : ℕ} {H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def flip (i : Fin N) (σ : Configuration N) : Configuration N :=
  Function.update σ i (!σ i)

@[simp] theorem flip_same (i : Fin N) (σ : Configuration N) : flip i σ i = !σ i := by
  simp [flip]

theorem flip_other {i j : Fin N} (h : j ≠ i) (σ : Configuration N) :
    flip i σ j = σ j := by simp [flip,Function.update_of_ne h]

theorem flip_twice (i : Fin N) (σ : Configuration N) : flip i (flip i σ) = σ := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [flip_other h]

def flipEquiv (i : Fin N) : Equiv.Perm (Configuration N) :=
  ⟨flip i, flip i, flip_twice i, flip_twice i⟩

theorem flip_comm {i j : Fin N} (h : i ≠ j) (σ : Configuration N) :
    flip i (flip j σ) = flip j (flip i σ) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [flip_other h]
  · by_cases hkj : k = j
    · subst k
      simp [flip_other hki]
    · simp [flip_other hki,flip_other hkj]

def raiseAt (i : Fin N) (u : Configuration N → H) (σ : Configuration N) : H :=
  if σ i then u (flip i σ) else 0

def lowerAt (i : Fin N) (u : Configuration N → H) (σ : Configuration N) : H :=
  if σ i then 0 else u (flip i σ)

omit [InnerProductSpace ℝ H] in
theorem raiseAt_eq (i : Fin N) (u : Configuration N → H) (σ : Configuration N) :
    raiseAt i u σ = (if σ i then u (Function.update σ i false) else 0) := by
  cases h : σ i <;> simp [raiseAt,flip,h]

omit [InnerProductSpace ℝ H] in
theorem lowerAt_eq (i : Fin N) (u : Configuration N → H) (σ : Configuration N) :
    lowerAt i u σ = (if σ i then 0 else u (Function.update σ i true)) := by
  cases h : σ i <;> simp [lowerAt,flip,h]

omit [InnerProductSpace ℝ H] in
theorem spinRaise_eq_sum (u : Configuration N → H) (σ : Configuration N) :
    spinRaise u σ = ∑ i, raiseAt i u σ := by simp [spinRaise,raiseAt_eq]

omit [InnerProductSpace ℝ H] in
theorem spinLower_eq_sum (u : Configuration N → H) (σ : Configuration N) :
    spinLower u σ = ∑ i, lowerAt i u σ := by simp [spinLower,lowerAt_eq]

theorem raiseAt_adjoint (i : Fin N) (u v : Configuration N → H) :
    (∑ σ, ⟪raiseAt i u σ, v σ⟫) = ∑ σ, ⟪u σ, lowerAt i v σ⟫ := by
  apply Fintype.sum_equiv (flipEquiv i)
  intro σ
  change ⟪raiseAt i u σ, v σ⟫ = ⟪u (flip i σ), lowerAt i v (flip i σ)⟫
  cases h : σ i <;> simp [raiseAt,lowerAt,h,flip_twice]

theorem spinRaise_adjoint (u v : Configuration N → H) :
    (∑ σ, ⟪spinRaise u σ, v σ⟫) = ∑ σ, ⟪u σ, spinLower v σ⟫ := by
  simp_rw [spinRaise_eq_sum,spinLower_eq_sum,sum_inner,inner_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Configuration N)))]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => raiseAt_adjoint i u v

omit [InnerProductSpace ℝ H] in
theorem cross_site_comm {i j : Fin N} (h : i ≠ j) (u : Configuration N → H) (σ : Configuration N) :
    raiseAt i (lowerAt j u) σ = lowerAt j (raiseAt i u) σ := by
  cases hi : σ i <;> cases hj : σ j <;>
    simp [raiseAt,lowerAt,hi,hj,flip_other h,flip_other h.symm,flip_comm h]

theorem same_site_comm (i : Fin N) (u : Configuration N → H) (σ : Configuration N) :
    raiseAt i (lowerAt i u) σ - lowerAt i (raiseAt i u) σ =
      (if σ i then (1:ℝ) else -1) • u σ := by
  cases h : σ i <;> simp [raiseAt,lowerAt,h,flip_twice]

omit [InnerProductSpace ℝ H] in
private theorem raiseAt_spinLower (i : Fin N) (u : Configuration N → H) (σ : Configuration N) :
    raiseAt i (spinLower u) σ = ∑ j, raiseAt i (lowerAt j u) σ := by
  cases h : σ i <;> simp [raiseAt,h,spinLower_eq_sum]

omit [InnerProductSpace ℝ H] in
private theorem lowerAt_spinRaise (j : Fin N) (u : Configuration N → H) (σ : Configuration N) :
    lowerAt j (spinRaise u) σ = ∑ i, lowerAt j (raiseAt i u) σ := by
  cases h : σ j <;> simp [lowerAt,h,spinRaise_eq_sum]

theorem spin_comm (u : Configuration N → H) :
    spinRaise (spinLower u) - spinLower (spinRaise u) = (2:ℝ) • spinZ u := by
  funext σ
  change spinRaise (spinLower u) σ - spinLower (spinRaise u) σ = (2:ℝ) • spinZ u σ
  rw [spinRaise_eq_sum,spinLower_eq_sum]
  simp_rw [raiseAt_spinLower,lowerAt_spinRaise]
  have hswap : (∑ j, ∑ i, lowerAt j (raiseAt i u) σ) =
      ∑ i, ∑ j, lowerAt j (raiseAt i u) σ := Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hdiag (i : Fin N) : (∑ j, (raiseAt i (lowerAt j u) σ - lowerAt j (raiseAt i u) σ)) =
      (if σ i then (1:ℝ) else -1) • u σ := by
    rw [Finset.sum_eq_single i]
    · exact same_site_comm i u σ
    · intro j _ h
      rw [cross_site_comm h.symm,sub_self]
    · simp
  simp_rw [hdiag,spinZ,weight,smul_smul,Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  cases h : σ i <;> norm_num [h]

theorem highestWeight_of_weight_casimir (J : ℝ) (u : Configuration N → H)
    (hz : spinZ u = J • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    u ∈ highestWeight J := by
  refine ⟨hz,?_⟩
  have hz' : spinZ (spinZ u) = (J*J) • u := by
    calc
      _ = spinZ (J • u) := congrArg spinZ hz
      _ = J • spinZ u := by
        funext σ
        exact smul_comm _ _ _
      _ = _ := by rw [hz,smul_smul]
  have hsum : spinZ (spinZ u) + spinZ u = (J*(J+1)) • u := by
    rw [hz',hz,← add_smul,mul_add,mul_one]
  have hkill : spinLower (spinRaise u) = 0 := by
    rw [spinCasimir,add_assoc,hsum] at hc
    exact add_right_cancel (hc.trans (zero_add _).symm)
  have hzero := spinRaise_adjoint u (spinRaise u)
  rw [hkill] at hzero
  simp only [Pi.zero_apply,inner_zero_right,Finset.sum_const_zero,real_inner_self_eq_norm_sq] at hzero
  funext σ
  have hle : ‖spinRaise u σ‖^2 ≤ ∑ τ, ‖spinRaise u τ‖^2 :=
    Finset.single_le_sum (f := fun τ => ‖spinRaise u τ‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
  rw [hzero] at hle
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (spinRaise u σ)])

theorem weight_flip_up (i : Fin N) (σ : Configuration N) (h : σ i = true) :
    weight σ - weight (flip i σ) = 1 := by
  unfold weight
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [h]
    norm_num
  · intro j _ hn
    simp [flip_other hn]
  · simp

theorem spinZ_raise (u : Configuration N → H) :
    spinZ (spinRaise u) = spinRaise (spinZ u) + spinRaise u := by
  funext σ
  change weight σ • spinRaise u σ = spinRaise (spinZ u) σ + spinRaise u σ
  simp_rw [spinRaise_eq_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : σ i = true
  · simp only [raiseAt, h, Bool.true_eq, if_true, spinZ]
    rw [show weight σ = weight (flip i σ)+1 by linarith [weight_flip_up i σ h], add_smul, one_smul]
  · simp [raiseAt,h]

theorem spinRaise_smul (m : ℝ) (u : Configuration N → H) :
    spinRaise (m • u) = m • spinRaise u := by
  funext σ
  simp only [spinRaise_eq_sum, Pi.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases h : σ i <;> simp [raiseAt,h]

theorem raised_weight (m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) : spinZ (spinRaise u) = (m+1) • spinRaise u := by
  rw [spinZ_raise,hm,spinRaise_smul,add_smul,one_smul]

theorem spinZ_quadratic (m : ℝ) (u : Configuration N → H) (hm : spinZ u = m • u) :
    spinZ (spinZ u) + spinZ u = (m*(m+1)) • u := by
  have hm2 : spinZ (spinZ u) = (m*m) • u := by
    calc
      _ = spinZ (m • u) := congrArg spinZ hm
      _ = m • spinZ u := by
        funext σ
        exact smul_comm _ _ _
      _ = _ := by rw [hm,smul_smul]
  rw [hm2,hm,← add_smul,mul_add,mul_one]

theorem lower_raise_eigen (J m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    spinLower (spinRaise u) = (J*(J+1)-m*(m+1)) • u := by
  rw [spinCasimir,add_assoc,spinZ_quadratic m u hm,← eq_sub_iff_add_eq,← sub_smul] at hc
  exact hc

theorem raised_norm_sq (J m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    (∑ σ, ‖spinRaise u σ‖^2) = (J*(J+1)-m*(m+1)) * ∑ σ, ‖u σ‖^2 := by
  have hh := lower_raise_eigen J m u hm hc
  simpa only [hh, Pi.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    Finset.mul_sum] using spinRaise_adjoint u (spinRaise u)

theorem raised_casimir (J m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    spinCasimir (spinRaise u) = (J*(J+1)) • spinRaise u := by
  have hz := raised_weight m u hm
  have ht : spinLower (spinRaise (spinRaise u)) =
      spinRaise (spinLower (spinRaise u)) - (2:ℝ) • spinZ (spinRaise u) := by
    apply (eq_sub_iff_add_eq).2
    rw [add_comm]
    exact (sub_eq_iff_eq_add.mp (spin_comm (spinRaise u))).symm
  rw [lower_raise_eigen J m u hm hc, spinRaise_smul, hz, smul_smul, ← sub_smul] at ht
  rw [spinCasimir,add_assoc,spinZ_quadratic (m+1) (spinRaise u) hz, ht, ← add_smul]
  congr 1
  ring

theorem weight_flip_down (i : Fin N) (σ : Configuration N) (h : σ i = false) :
    weight (flip i σ) - weight σ = 1 := by
  have ht := weight_flip_up i (flip i σ) (by simp [h])
  rwa [flip_twice] at ht

theorem spinZ_lower (u : Configuration N → H) :
    spinZ (spinLower u) = spinLower (spinZ u) - spinLower u := by
  funext σ
  change weight σ • spinLower u σ = spinLower (spinZ u) σ - spinLower u σ
  simp_rw [spinLower_eq_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : σ i
  · simp only [lowerAt,h,Bool.false_eq_true,if_false,spinZ]
    rw [show weight σ = weight (flip i σ)-1 by linarith [weight_flip_down i σ h],
      sub_smul,one_smul]
  · simp [lowerAt,h]

theorem spinLower_smul (m : ℝ) (u : Configuration N → H) :
    spinLower (m • u) = m • spinLower u := by
  funext σ
  simp only [spinLower_eq_sum, Pi.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases h : σ i <;> simp [lowerAt,h]

theorem lowered_weight (m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) : spinZ (spinLower u) = (m-1) • spinLower u := by
  rw [spinZ_lower,hm,spinLower_smul,sub_smul,one_smul]

theorem raise_lower_eigen (J m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    spinRaise (spinLower u) = (J*(J+1)-m*(m-1)) • u := by
  have ht := sub_eq_iff_eq_add.mp (spin_comm u)
  rw [hm,smul_smul,lower_raise_eigen J m u hm hc,← add_smul] at ht
  rw [ht]
  congr 1
  ring

theorem lowered_casimir (J m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    spinCasimir (spinLower u) = (J*(J+1)) • spinLower u := by
  have hz := lowered_weight m u hm
  rw [spinCasimir,add_assoc,spinZ_quadratic (m-1) (spinLower u) hz,
    raise_lower_eigen J m u hm hc,spinLower_smul,← add_smul]
  congr 1
  ring

theorem lowered_norm_sq (J m : ℝ) (u : Configuration N → H)
    (hm : spinZ u = m • u) (hc : spinCasimir u = (J*(J+1)) • u) :
    (∑ σ, ‖spinLower u σ‖^2) = (J*(J+1)-m*(m-1)) * ∑ σ, ‖u σ‖^2 := by
  simpa only [raise_lower_eigen J m u hm hc, Pi.smul_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, Finset.mul_sum] using (spinRaise_adjoint (spinLower u) u).symm

noncomputable def ladderFactor (J m : ℝ) : ℝ := J*(J+1)-m*(m+1)

noncomputable def normalizedRaise (J m : ℝ) (u : Configuration N → H) :=
  (Real.sqrt (ladderFactor J m))⁻¹ • spinRaise u

/-- The lower map from weight m+1 back to m uses the same factor. -/
noncomputable def normalizedLower (J m : ℝ) (u : Configuration N → H) :=
  (Real.sqrt (ladderFactor J m))⁻¹ • spinLower u

theorem normalized_lower_raise (J m : ℝ) (u : Configuration N → H)
    (hk : 0 < ladderFactor J m) (hm : spinZ u = m • u)
    (hc : spinCasimir u = (J*(J+1)) • u) :
    normalizedLower J m (normalizedRaise J m u) = u := by
  have h := lower_raise_eigen J m u hm hc
  change spinLower (spinRaise u) = ladderFactor J m • u at h
  rw [normalizedLower,normalizedRaise,spinLower_smul,h,smul_smul,smul_smul]
  have hs := Real.sqrt_pos.2 hk
  have he : (√(ladderFactor J m))⁻¹ * (√(ladderFactor J m))⁻¹ * ladderFactor J m = 1 := by
    field_simp
  rw [he,one_smul]

theorem normalized_raise_lower (J m : ℝ) (u : Configuration N → H)
    (hk : 0 < ladderFactor J m) (hm : spinZ u = (m+1) • u)
    (hc : spinCasimir u = (J*(J+1)) • u) :
    normalizedRaise J m (normalizedLower J m u) = u := by
  have h := raise_lower_eigen J (m+1) u hm hc
  rw [show J*(J+1)-(m+1)*(m+1-1) = ladderFactor J m by unfold ladderFactor; ring] at h
  rw [normalizedRaise,normalizedLower,spinRaise_smul,h,smul_smul,smul_smul]
  have hs := Real.sqrt_pos.2 hk
  have he : (√(ladderFactor J m))⁻¹ * (√(ladderFactor J m))⁻¹ * ladderFactor J m = 1 := by
    field_simp
  rw [he,one_smul]

end MaYang.SpinAlgebra
