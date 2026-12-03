import MaYang.GateEstimate

/-! Exact spin and permutation accounting for the smooth gated Slater trial. -/
open MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.PacketNorm
open ManyBodyCoordinates PhysicalSpin FermionicSector SmoothChamber SlaterGates GateEstimate
variable {N : ℕ}

theorem norm_sum_sq_of_unique {ι : Type*} [Fintype ι] (a : ι → ℂ) (s : ι → Prop)
    (hs : ∀ i j, s i → s j → i = j) (hz : ∀ i, ¬ s i → a i = 0) :
    ‖∑ i, a i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  classical
  by_cases h : ∃ i, s i
  · obtain ⟨i, hi⟩ := h
    have hz' : ∀ j, j ≠ i → a j = 0 := fun j hj =>
      hz j (fun hj' => hj (hs j i hj' hi))
    rw [Finset.sum_eq_single i (fun j _ hj => hz' j hj) (by simp)]
    symm
    exact Finset.sum_eq_single i (fun j _ hj => by rw [hz' j hj]; simp) (by simp)
  · have ha : ∀ i, a i = 0 := fun i => hz i (fun hi => h ⟨i, hi⟩)
    simp [ha]

theorem signed_norm_sq (τ : Equiv.Perm (Fin N)) (z : ℝ) (a : ℂ) :
    ‖(exchangeSign τ * z) • a‖ ^ 2 = z ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h : |exchangeSign τ| = 1 := by
    rcases Int.units_eq_one_or τ.sign with he | he <;> norm_num [exchangeSign, he]
  rw [h, one_mul, mul_pow, sq_abs]

theorem packet_seed_norm_sq {ε : ℝ} (hε : 0 < ε) (cut : Cartesian N → ℝ)
    (v : Configuration N → ℝ) (σ : Configuration N) (x : Cartesian N) :
    ‖packet (seed ε cut) v σ x‖ ^ 2 =
      ∑ τ : Equiv.Perm (Fin N), (v (σ ∘ τ.symm)) ^ 2 *
        ‖seed ε cut (permCoordinates τ x)‖ ^ 2 := by
  unfold packet
  rw [norm_sum_sq_of_unique _ (fun τ => gate ε (permCoordinates τ x) ≠ 0)]
  · simp_rw [signed_norm_sq]
  · intro i j hi hj
    exact gate_single_perm hε hi hj
  · intro i hi
    have hz : gate ε (permCoordinates i x) = 0 := not_not.mp hi
    simp [seed, hz]

noncomputable def coordinatePerm (τ : Equiv.Perm (Fin N)) :
    Cartesian N ≃L[ℝ] Cartesian N :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) τ

theorem coordinatePerm_eq (τ : Equiv.Perm (Fin N)) :
    ⇑(coordinatePerm τ) = permCoordinates τ := rfl

theorem packet_fderiv_apply (A : Cartesian N → ℂ) (hA : ContDiff ℝ 1 A)
    (v : Configuration N → ℝ) (σ : Configuration N) (x w : Cartesian N) :
    fderiv ℝ (packet A v σ) x w =
      ∑ τ : Equiv.Perm (Fin N), (exchangeSign τ * v (σ ∘ τ.symm)) •
        fderiv ℝ A (permCoordinates τ x) (permCoordinates τ w) := by
  unfold packet
  simp_rw [← coordinatePerm_eq]
  have ht (τ : Equiv.Perm (Fin N)) :
      HasFDerivAt (fun y => (exchangeSign τ * v (σ ∘ τ.symm)) • A (coordinatePerm τ y))
        ((exchangeSign τ * v (σ ∘ τ.symm)) •
          (fderiv ℝ A (coordinatePerm τ x)).comp (coordinatePerm τ).toContinuousLinearMap) x :=
    (((hA.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp x
      (coordinatePerm τ).toContinuousLinearMap.hasFDerivAt).const_smul _
  rw [(HasFDerivAt.sum (fun τ _ => ht τ)).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

theorem packet_seed_fderiv_norm_sq {ε : ℝ} (hε : 0 < ε) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (v : Configuration N → ℝ) (σ : Configuration N)
    (x w : Cartesian N) :
    ‖fderiv ℝ (packet (seed ε cut) v σ) x w‖ ^ 2 =
      ∑ τ : Equiv.Perm (Fin N), (v (σ ∘ τ.symm)) ^ 2 *
        ‖fderiv ℝ (seed ε cut) (permCoordinates τ x) (permCoordinates τ w)‖ ^ 2 := by
  rw [packet_fderiv_apply _ (seed_smooth ε hc)]
  rw [norm_sum_sq_of_unique _ (fun τ => gate ε (permCoordinates τ x) ≠ 0)]
  · simp_rw [signed_norm_sq]
  · intro i j hi hj
    exact gate_single_perm hε hi hj
  · intro i hi
    rw [seed_fderiv_eq_zero_of_gate_zero ε hc (not_not.mp hi)]
    simp


def spinPerm (τ : Equiv.Perm (Fin N)) : Equiv.Perm (Configuration N) where
  toFun σ := σ ∘ τ.symm
  invFun σ := σ ∘ τ
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

theorem spin_sum_permute (τ : Equiv.Perm (Fin N)) (v : Configuration N → ℝ) :
    ∑ σ : Configuration N, (v (σ ∘ τ.symm)) ^ 2 = ∑ σ : Configuration N, (v σ) ^ 2 :=
  Fintype.sum_equiv (spinPerm τ) _ _ (fun _ => rfl)

theorem spin_sum_factor (v : Configuration N → ℝ) (q : Equiv.Perm (Fin N) → ℝ) :
    ∑ σ : Configuration N, ∑ τ : Equiv.Perm (Fin N), (v (σ ∘ τ.symm)) ^ 2 * q τ =
      (∑ σ : Configuration N, (v σ) ^ 2) * (∑ τ, q τ) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, spin_sum_permute]
  rw [Finset.mul_sum]

theorem packet_seed_spin_mass {ε : ℝ} (hε : 0 < ε) (cut : Cartesian N → ℝ)
    (v : Configuration N → ℝ) (x : Cartesian N) :
    ∑ σ : Configuration N, ‖packet (seed ε cut) v σ x‖ ^ 2 =
      (∑ σ : Configuration N, (v σ) ^ 2) *
        (∑ τ : Equiv.Perm (Fin N), ‖seed ε cut (permCoordinates τ x)‖ ^ 2) := by
  simp_rw [packet_seed_norm_sq hε]
  exact spin_sum_factor _ _

theorem coordinatePerm_single (τ : Equiv.Perm (Fin N)) (k : Fin N) :
    permCoordinates τ (Pi.single k (1 : ℝ)) = Pi.single (τ k) 1 := by
  classical
  funext j
  rw [permCoordinates_apply]
  by_cases h : j = τ k
  · subst j
    rw [τ.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
  · have hj : τ.symm j ≠ k := by
      intro hh
      exact h (by simpa using congrArg τ hh)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hj]

theorem packet_seed_spin_kinetic {ε : ℝ} (hε : 0 < ε) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (v : Configuration N → ℝ) (x : Cartesian N) :
    ∑ σ : Configuration N, ∑ k : Fin N,
      ‖fderiv ℝ (packet (seed ε cut) v σ) x (Pi.single k 1)‖ ^ 2 =
      (∑ σ : Configuration N, (v σ) ^ 2) *
        (∑ τ : Equiv.Perm (Fin N), ∑ k : Fin N,
          ‖fderiv ℝ (seed ε cut) (permCoordinates τ x) (Pi.single k 1)‖ ^ 2) := by
  classical
  simp_rw [packet_seed_fderiv_norm_sq hε hc, coordinatePerm_single]
  conv_lhs =>
    enter [2, σ]
    rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h (τ : Equiv.Perm (Fin N)) :
      ∑ k : Fin N, ‖fderiv ℝ (seed ε cut) (permCoordinates τ x) (Pi.single (τ k) 1)‖ ^ 2 =
      ∑ k : Fin N, ‖fderiv ℝ (seed ε cut) (permCoordinates τ x) (Pi.single k 1)‖ ^ 2 :=
    Fintype.sum_equiv τ _ _ (fun _ => rfl)
  simp_rw [h]
  exact spin_sum_factor _ _


theorem integral_perm_sum (q : Cartesian N → ℝ) (hq : Integrable q volume) :
    ∫ x, ∑ τ : Equiv.Perm (Fin N), q (permCoordinates τ x) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ∫ x, q x := by
  classical
  have mp (τ : Equiv.Perm (Fin N)) :
      MeasurePreserving (permCoordinates τ) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ
  have hi (τ : Equiv.Perm (Fin N)) : Integrable (fun x => q (permCoordinates τ x)) volume :=
    ((mp τ).integrable_comp_emb (permCoordinates τ).measurableEmbedding).mpr hq
  have he (τ : Equiv.Perm (Fin N)) :
      ∫ x, q (permCoordinates τ x) = ∫ x, q x := (mp τ).integral_comp' q
  rw [integral_finset_sum _ (fun τ _ => hi τ)]
  simp [he]


theorem packet_seed_mass_integral {ε : ℝ} (hε : 0 < ε) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    (v : Configuration N → ℝ) :
    (∫ x, ∑ σ : Configuration N, ‖packet (seed ε cut) v σ x‖ ^ 2) =
      (∑ σ : Configuration N, (v σ) ^ 2) *
        ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ∫ x, ‖seed ε cut x‖ ^ 2) := by
  have hq : Integrable (fun x => ‖seed ε cut x‖ ^ 2) volume :=
    ((seed_smooth ε hc).continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((seed_compact ε hcc).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  simp_rw [packet_seed_spin_mass hε]
  rw [integral_const_mul, integral_perm_sum _ hq]

theorem packet_seed_kinetic_integral {ε : ℝ} (hε : 0 < ε) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    (v : Configuration N → ℝ) :
    (∫ x, ∑ σ : Configuration N, ∑ k : Fin N,
      ‖fderiv ℝ (packet (seed ε cut) v σ) x (Pi.single k 1)‖ ^ 2) =
      (∑ σ : Configuration N, (v σ) ^ 2) *
        ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
          ∫ x, ∑ k : Fin N, ‖fderiv ℝ (seed ε cut) x (Pi.single k 1)‖ ^ 2) := by
  classical
  have hq : Integrable
      (fun x => ∑ k : Fin N, ‖fderiv ℝ (seed ε cut) x (Pi.single k 1)‖ ^ 2) volume := by
    apply integrable_finset_sum
    intro k _
    have hcont : Continuous (fun x => fderiv ℝ (seed ε cut) x (Pi.single k 1)) :=
      (ContinuousLinearMap.apply ℝ ℂ _).continuous.comp
        ((seed_smooth ε hc).continuous_fderiv (by norm_num))
    exact (hcont.norm.pow 2).integrable_of_hasCompactSupport
      (((seed_compact ε hcc).fderiv_apply ℝ (Pi.single k 1)).comp_left
        (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  simp_rw [packet_seed_spin_kinetic hε hc]
  rw [integral_const_mul, integral_perm_sum _ hq]


noncomputable def trapWeight (x : Cartesian N) : ℝ := ∑ k, x k ^ 2

theorem trapWeight_perm (τ : Equiv.Perm (Fin N)) (x : Cartesian N) :
    trapWeight (permCoordinates τ x) = trapWeight x := by
  unfold trapWeight
  simp_rw [permCoordinates_apply]
  exact Fintype.sum_equiv τ.symm _ _ (fun _ => rfl)

theorem packet_seed_trap_integral {ε : ℝ} (hε : 0 < ε) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    (v : Configuration N → ℝ) :
    (∫ x, trapWeight x * ∑ σ : Configuration N, ‖packet (seed ε cut) v σ x‖ ^ 2) =
      (∑ σ : Configuration N, (v σ) ^ 2) *
        ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
          ∫ x, trapWeight x * ‖seed ε cut x‖ ^ 2) := by
  have hcont : Continuous (trapWeight (N := N)) := by
    unfold trapWeight
    exact continuous_finset_sum _ (fun k _ => (continuous_apply k).pow 2)
  have hs : HasCompactSupport (fun x => ‖seed ε cut x‖ ^ 2) :=
    (seed_compact ε hcc).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hq : Integrable (fun x => trapWeight x * ‖seed ε cut x‖ ^ 2) volume :=
    (hcont.mul ((seed_smooth ε hc).continuous.norm.pow 2)).integrable_of_hasCompactSupport hs.mul_left
  calc
    _ = ∫ x, (∑ σ : Configuration N, (v σ) ^ 2) *
        ∑ τ : Equiv.Perm (Fin N),
          trapWeight (permCoordinates τ x) * ‖seed ε cut (permCoordinates τ x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards with x
      rw [packet_seed_spin_mass hε, mul_left_comm, Finset.mul_sum]
      simp_rw [trapWeight_perm]
    _ = _ := by rw [integral_const_mul, integral_perm_sum _ hq]

end MaYang.PacketNorm
