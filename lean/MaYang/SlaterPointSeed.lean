import MaYang.SpinWeightDensity
import MaYang.SlaterModeMass
import MaYang.HermiteNodal

/-! The genuine free oscillator graph trial has a continuous real
representative, with the correct exchange sign pointwise. -/
open Filter MeasureTheory
open scoped BigOperators Topology

namespace MaYang.SlaterPointSeed
open ManyBodyCoordinates PhysicalSpin FermionicSector SpinSmoothDensity
open CartesianWeakGraph HermiteProduct HermiteTensorComplete SlaterModeTrial
variable {N : ℕ}

noncomputable def seed (σ₀ : Configuration N) (a : Fin N → ℕ) (σ : Configuration N)
    (x : Cartesian N) : ℝ :=
  ∑ τ : P N, coefficient σ₀ σ τ * productMode (a ∘ τ) x

theorem seed_continuous (σ₀ : Configuration N) (a : Fin N → ℕ)
    (σ : Configuration N) : Continuous (seed σ₀ a σ) :=
  continuous_finset_sum _ (fun τ _ => continuous_const.mul (productMode_continuous (a ∘ τ)))

private theorem coe_sum_ae {I : Type*} (s : Finset I) (u : I → Ltwo N) :
    (⇑(∑ i ∈ s, u i) : Cartesian N → ℂ) =ᵐ[volume] fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian N)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j),ih] with x h₁ h₂
    simpa only [Pi.add_apply,h₂] using h₁

theorem seed_represents_trial (σ₀ : Configuration N) (a : Fin N → ℕ)
    (σ : Configuration N) :
    (⇑(trial σ₀ a σ).val.1 : Cartesian N → ℂ) =ᵐ[volume]
      fun x => (seed σ₀ a σ x : ℂ) := by
  rw [trial_state]
  refine (coe_sum_ae Finset.univ _).trans ?_
  have he (τ : P N) :
      (⇑(coefficient σ₀ σ τ • complexMode (a ∘ τ)) : Cartesian N → ℂ)
        =ᵐ[volume] fun x => (↑(coefficient σ₀ σ τ * productMode (a ∘ τ) x) : ℂ) := by
    filter_upwards [Lp.coeFn_smul (coefficient σ₀ σ τ) (complexMode (a ∘ τ)),
      complexMode_ae (a ∘ τ)] with x h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,Complex.real_smul,Complex.ofReal_mul]
  filter_upwards [ae_all_iff.mpr he] with x hx
  simp only [seed,Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun τ _ => hx τ)

theorem pointAntisym_of_continuous {u : Configuration N → Ltwo N}
    {f : Configuration N → Cartesian N → ℂ} (hc : ∀ σ, Continuous (f σ))
    (hu : u ∈ antisymmetric)
    (ha : ∀ σ, (⇑(u σ) : Cartesian N → ℂ) =ᵐ[volume] f σ) : pointAntisym f := by
  intro τ σ x
  have hpc : Continuous (permCoordinates τ) := by
    apply continuous_pi
    intro i
    simpa only [permCoordinates_apply] using
      (continuous_apply (τ.symm i) : Continuous (fun z : Cartesian N => z (τ.symm i)))
  have h₁ : Continuous (fun z => f (σ ∘ τ.symm) (permCoordinates τ z)) :=
    (hc _).comp hpc
  have h₂ : Continuous (fun z => exchangeSign τ • f σ z) := (hc σ).const_smul _
  apply congrFun ((Continuous.ae_eq_iff_eq volume h₁ h₂).mp ?_) x
  have he := exchange_apply_ae τ u σ
  have hp : MeasurePreserving (permCoordinates τ) :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ
  have hb := hp.quasiMeasurePreserving.ae_eq_comp (ha (σ ∘ τ.symm))
  have hf := congrFun (hu τ) σ
  change exchange τ u σ = exchangeSign τ • u σ at hf
  filter_upwards [he,hb,Lp.coeFn_smul (exchangeSign τ) (u σ),ha σ]
    with z hE hB hS hZ
  change u (σ ∘ τ.symm) (permCoordinates τ z) = f (σ ∘ τ.symm) (permCoordinates τ z) at hB
  rw [← hB,funext (permCoordinates_apply τ z),← hE,hf,hS,Pi.smul_apply,hZ]

theorem seed_exchange (σ₀ : Configuration N) (a : Fin N → ℕ) (τ : P N)
    (σ : Configuration N) (x : Cartesian N) :
    seed σ₀ a (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ * seed σ₀ a σ x := by
  have h := pointAntisym_of_continuous
    (fun σ => Complex.continuous_ofReal.comp (seed_continuous σ₀ a σ))
    (trial_antisymmetric σ₀ a) (seed_represents_trial σ₀ a)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  simpa only [Complex.real_smul] using h τ σ x

theorem seed_zero_off_weight (σ₀ : Configuration N) (a : Fin N → ℕ)
    (σ : Configuration N) (h : weight σ ≠ weight σ₀) (x : Cartesian N) :
    seed σ₀ a σ x = 0 := by
  unfold seed
  apply Finset.sum_eq_zero
  intro τ _
  have hn : σ ∘ τ.symm ≠ σ₀ := by
    intro he
    apply h
    rw [← he,SpinExchange.perm_weight]
  simp [coefficient,hn]

theorem filling_graph_has_pointSeed (U M : ℕ) (hM : M ≤ U) :
    let σ₀ := fillingSpin U M
    let a := fillingLabel U M
    let p := trial σ₀ a
    (fun σ => (p σ).val.1) ∈ highestWeight (((U+M:ℕ):ℝ)/2-(M:ℝ)) ∧
      ∀ σ, (⇑(p σ).val.1 : Cartesian (U+M) → ℂ) =ᵐ[volume] fun x => (seed σ₀ a σ x : ℂ) := by
  dsimp only
  refine ⟨?_,seed_represents_trial _ _⟩
  rw [← filling_weight]
  exact trial_highest _ _ (filling_pairs U M hM)


theorem exists_perm_of_weight_eq (σ σ₀ : Configuration N) (h : weight σ = weight σ₀) :
    ∃ τ : P N, σ ∘ τ.symm = σ₀ := by
  classical
  let p : Fin N → Prop := fun i => σ i = false
  let q : Fin N → Prop := fun i => σ₀ i = false
  have hcnt : SpinWeights.downCount σ = SpinWeights.downCount σ₀ := by
    rw [SpinWeights.weight_eq_count,SpinWeights.weight_eq_count] at h
    exact_mod_cast (sub_right_inj.mp h : (SpinWeights.downCount σ : ℝ) =
      (SpinWeights.downCount σ₀ : ℝ))
  have hpq : Fintype.card {i // p i} = Fintype.card {i // q i} := by
    rw [Fintype.card_subtype p,Fintype.card_subtype q]
    exact hcnt
  have hpq' : Fintype.card {i // ¬ p i} = Fintype.card {i // ¬ q i} := by
    rw [Fintype.card_subtype_compl p,Fintype.card_subtype_compl q,hpq]
  let e := Equiv.sumCongr (Fintype.equivOfCardEq hpq) (Fintype.equivOfCardEq hpq')
  let τ := ((Equiv.sumCompl p).symm.trans e).trans (Equiv.sumCompl q)
  have hc (i : Fin N) : σ₀ (τ i) = σ i := by
    by_cases hi : p i
    · have hτ : q (τ i) := by
        simp only [τ,Equiv.trans_apply,Equiv.sumCompl_apply_symm_of_pos p i hi,e]
        exact Subtype.property _
      exact hτ.trans hi.symm
    · have hτ : ¬ q (τ i) := by
        simp only [τ,Equiv.trans_apply,Equiv.sumCompl_apply_symm_of_neg p i hi,e]
        exact (Fintype.equivOfCardEq hpq' ⟨i,hi⟩).property
      change σ i ≠ false at hi
      change σ₀ (τ i) ≠ false at hτ
      cases hi' : σ i <;> cases hj' : σ₀ (τ i) <;> simp_all
  refine ⟨τ,?_⟩
  funext i
  have H := (hc (τ.symm i)).symm
  rw [τ.apply_symm_apply] at H
  exact H

theorem seed_nodes_of_base {σ₀ σ : Configuration N} {a : Fin N → ℕ}
    (h : weight σ = weight σ₀)
    (hbase : ∀ x : Cartesian N, seed σ₀ a σ₀ x = 0 →
      ∃ i j, i ≠ j ∧ σ₀ i = σ₀ j ∧ x i = x j)
    (x : Cartesian N) (hx : seed σ₀ a σ x = 0) :
    ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j := by
  obtain ⟨τ,hτ⟩ := exists_perm_of_weight_eq σ σ₀ h
  have ht := seed_exchange σ₀ a τ σ x
  rw [hτ,hx,mul_zero] at ht
  obtain ⟨i,j,hij,hs,hijx⟩ := hbase (permCoordinates τ x) ht
  refine ⟨τ.symm i,τ.symm j,fun he => hij (τ.symm.injective he),?_,?_⟩
  · rw [← hτ] at hs
    exact hs
  · rwa [permCoordinates_apply,permCoordinates_apply] at hijx


open HermiteNodal

noncomputable def spinMatrix (σ₀ σ : Configuration N) (a : Fin N → ℕ)
    (x : Cartesian N) : Matrix (Fin N) (Fin N) ℝ :=
  fun j i => if σ i = σ₀ j then HermiteL2.normalized (a j) (x i) else 0

theorem seed_eq_det (σ₀ σ : Configuration N) (a : Fin N → ℕ) (x : Cartesian N) :
    seed σ₀ a σ x = (spinMatrix σ₀ σ a x).det := by
  rw [seed,Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro τ _
  by_cases h : σ ∘ τ.symm = σ₀
  · have hmatch := (SlaterModeMass.coefficient_pred_iff σ₀ σ τ).mp h
    rw [coefficient,if_pos h,productMode]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hi : σ i = σ₀ (τ i) := congrFun hmatch i
    simp [spinMatrix,hi]
  · have hn : ¬ ∀ i, σ i = σ₀ (τ i) := by
      intro he
      exact h ((SlaterModeMass.coefficient_pred_iff σ₀ σ τ).mpr (funext he))
    push_neg at hn
    obtain ⟨i,hi⟩ := hn
    have hz : ∏ k, spinMatrix σ₀ σ a x (τ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [spinMatrix,hi])
    rw [coefficient,if_neg h,hz,zero_mul,mul_zero]

theorem filling_seed_eq_spinSlater (U M : ℕ) (x : Cartesian (U+M)) :
    seed (fillingSpin U M) (fillingLabel U M) (fillingSpin U M) x =
      spinSlater (finSumFinEquiv : Fin U ⊕ Fin M ≃ Fin (U+M)) x := by
  rw [seed_eq_det]
  let e : Fin U ⊕ Fin M ≃ Fin (U+M) := finSumFinEquiv
  let A : Matrix (Fin U) (Fin U) ℝ :=
    Matrix.of fun i j => HermiteL2.normalized i (x (e (.inl j)))
  let D : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun i j => HermiteL2.normalized i (x (e (.inr j)))
  let B := spinMatrix (fillingSpin U M) (fillingSpin U M) (fillingLabel U M) x
  have he : Matrix.reindex e.symm e.symm B = Matrix.fromBlocks A 0 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.reindex_apply,B,A,D,e,spinMatrix,fillingSpin,fillingLabel]
  change B.det = _
  rw [← Matrix.det_reindex_self e.symm B,he,Matrix.det_fromBlocks_zero₂₁]
  unfold spinSlater slater
  rw [← Matrix.det_transpose A,← Matrix.det_transpose D]
  rfl


theorem filling_seed_nodes (U M : ℕ) (σ : Configuration (U+M))
    (hσ : weight σ = weight (fillingSpin U M)) (x : Cartesian (U+M))
    (hx : seed (fillingSpin U M) (fillingLabel U M) σ x = 0) :
    ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j := by
  apply seed_nodes_of_base hσ _ x hx
  intro y hy
  let e : Fin U ⊕ Fin M ≃ Fin (U+M) := finSumFinEquiv
  rw [filling_seed_eq_spinSlater] at hy
  change slater (fun i : Fin U => y (e (.inl i))) *
    slater (fun j : Fin M => y (e (.inr j))) = 0 at hy
  rcases mul_eq_zero.mp hy with h | h
  · obtain ⟨i,j,hij,hxy⟩ := (slater_zero_iff _).mp h
    exact ⟨e (.inl i),e (.inl j),fun he => hij (Sum.inl.inj (e.injective he)),
      by simp [e,fillingSpin],hxy⟩
  · obtain ⟨i,j,hij,hxy⟩ := (slater_zero_iff _).mp h
    exact ⟨e (.inr i),e (.inr j),fun he => hij (Sum.inr.inj (e.injective he)),
      by simp [e,fillingSpin],hxy⟩

theorem filling_seed_ae_ne_zero (U M : ℕ) (σ : Configuration (U+M))
    (hσ : weight σ = weight (fillingSpin U M)) :
    ∀ᵐ x : Cartesian (U+M) ∂volume, seed (fillingSpin U M) (fillingLabel U M) σ x ≠ 0 := by
  refine (ae_injective_coordinates (I := Fin (U+M))).mono fun x hi hz => ?_
  obtain ⟨i,j,hij,_,hxy⟩ := filling_seed_nodes U M σ hσ x hz
  exact hij (hi hxy)


theorem filling_seed_zero_iff (U M : ℕ) (σ : Configuration (U+M))
    (hσ : weight σ = weight (fillingSpin U M)) (x : Cartesian (U+M)) :
    seed (fillingSpin U M) (fillingLabel U M) σ x = 0 ↔
      ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j := by
  constructor
  · exact filling_seed_nodes U M σ hσ x
  · rintro ⟨i,j,hij,hs,hxy⟩
    have hf := pointAntisym_of_continuous
      (fun ρ => Complex.continuous_ofReal.comp
        (seed_continuous (fillingSpin U M) (fillingLabel U M) ρ))
      (trial_antisymmetric (fillingSpin U M) (fillingLabel U M))
      (seed_represents_trial (fillingSpin U M) (fillingLabel U M))
    exact Complex.ofReal_injective (point_same_spin_wall_zero hf σ i j hij hs x hxy)

end MaYang.SlaterPointSeed
