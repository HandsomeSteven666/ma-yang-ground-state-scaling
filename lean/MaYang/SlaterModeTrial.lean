import MaYang.OscillatorModeGraph
import MaYang.PolarizedRepulsiveScaling
import MaYang.SpinExchange

/-! Actual antisymmetrization of a spin configuration and a tensor
oscillator mode, with an exact nonzero coefficient for a Pauli filling. -/
open MeasureTheory Filter
open scoped BigOperators Topology
namespace MaYang.SlaterModeTrial
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear FermionicSector PhysicalSpin
open HermiteProduct HermiteTensorComplete PauliCoefficients OscillatorBessel OscillatorModeGraph
variable {N : ℕ}
abbrev P (N : ℕ) := Equiv.Perm (Fin N)

theorem permPullback_mode (τ : P N) (a : Fin N → ℕ) :
    permPullback τ (complexMode a) = complexMode (a ∘ τ) := by
  apply Lp.ext
  have h := Lp.coeFn_compMeasurePreserving (complexMode a)
    (volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) τ)
  have hmp : MeasurePreserving (permCoordinates τ) :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ
  have hd := hmp.quasiMeasurePreserving.ae_eq_comp (complexMode_ae a)
  filter_upwards [h,hd,complexMode_ae (a ∘ τ)] with x hx hy hz
  change (permPullback τ (complexMode a)) x = complexMode a (permCoordinates τ x) at hx
  change complexMode a (permCoordinates τ x) = (productMode a (permCoordinates τ x) : ℂ) at hy
  rw [hx,hy,hz,perm_productMode]

noncomputable def coefficient (σ₀ σ : Configuration N) (τ : P N) : ℝ :=
  if σ ∘ τ.symm = σ₀ then exchangeSign τ else 0

noncomputable def trial (σ₀ : Configuration N) (a : Fin N → ℕ) (σ : Configuration N) :
    trappedSubmodule N :=
  ∑ τ : P N, coefficient σ₀ σ τ • graphMode (a ∘ τ)

theorem trial_state (σ₀ : Configuration N) (a : Fin N → ℕ) (σ : Configuration N) :
    (trial σ₀ a σ).val.1 = ∑ τ : P N, coefficient σ₀ σ τ • complexMode (a ∘ τ) := by
  change stateLinear N (∑ τ : P N, coefficient σ₀ σ τ • graphMode (a ∘ τ)) = _
  rw [map_sum]
  rfl

theorem sign_mul (π τ : P N) : exchangeSign (π*τ) = exchangeSign π * exchangeSign τ := by
  unfold exchangeSign
  rw [Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]

theorem sign_sq (τ : P N) : exchangeSign τ * exchangeSign τ = 1 := by
  rcases Int.units_eq_one_or τ.sign with h | h <;> norm_num [exchangeSign,h]

theorem trial_antisymmetric (σ₀ : Configuration N) (a : Fin N → ℕ) :
    (fun σ => (trial σ₀ a σ).val.1) ∈ antisymmetric := by
  intro τ
  funext σ
  change permPullback τ ((trial σ₀ a (σ ∘ τ.symm)).val.1) =
    exchangeSign τ • (trial σ₀ a σ).val.1
  rw [trial_state,trial_state,map_sum,Finset.smul_sum]
  simp_rw [map_smul, permPullback_mode]
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro π
  change coefficient σ₀ ((σ ∘ τ.symm)) π • complexMode ((a ∘ π) ∘ τ) =
    exchangeSign τ • (coefficient σ₀ σ (π*τ) • complexMode (a ∘ (π*τ)))
  have hσ : (σ ∘ τ.symm) ∘ π.symm = σ ∘ (π*τ).symm := rfl
  have ha : (a ∘ π) ∘ τ = a ∘ (π*τ) := rfl
  rw [ha,coefficient,coefficient,hσ]
  split_ifs
  · rw [smul_smul,sign_mul]
    congr 1
    linear_combination -exchangeSign π * sign_sq τ
  · simp

theorem trial_coefficient_self (σ₀ : Configuration N) (a : Fin N → ℕ)
    (hinj : Function.Injective (fun i => (σ₀ i,a i))) :
    @inner ℂ (Ltwo N) _ (complexMode a) (trial σ₀ a σ₀).val.1 = 1 := by
  classical
  rw [trial_state,inner_sum]
  have ho := orthonormal_iff_ite.mp (complexMode_orthonormal (N:=N))
  simp_rw [← Complex.coe_smul, inner_smul_right,ho]
  rw [Finset.sum_eq_single 1]
  · have h : a ∘ (1 : P N) = a := rfl
    simp [coefficient,exchangeSign,h]
  · intro τ _ hτ
    by_cases hσ : σ₀ ∘ τ.symm = σ₀
    · have hn : a ≠ a ∘ τ := by
        intro ha
        apply hτ
        apply Equiv.ext
        intro i
        change τ i = i
        have h₁ := congrFun hσ (τ i)
        have h₂ := congrFun ha i
        simp only [Function.comp_apply,Equiv.symm_apply_apply] at h₁ h₂
        exact hinj (Prod.ext h₁.symm h₂.symm)
      simp [hn]
    · simp [coefficient,hσ]
  · simp

theorem level_perm (a : Fin N → ℕ) (τ : P N) : level (a ∘ τ) = level a := by
  unfold level
  exact Fintype.sum_equiv τ _ _ (fun _ => rfl)


theorem trial_spinZ (σ₀ : Configuration N) (a : Fin N → ℕ) :
    spinZ (fun σ => (trial σ₀ a σ).val.1) =
      weight σ₀ • (fun σ => (trial σ₀ a σ).val.1) := by
  funext σ
  change weight σ • (trial σ₀ a σ).val.1 = weight σ₀ • (trial σ₀ a σ).val.1
  rw [trial_state,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases h : σ ∘ τ.symm = σ₀
  · have he := SpinExchange.perm_weight τ σ
    rw [h] at he
    rw [he]
  · simp [coefficient,h]

private theorem comp_swap {E : Type*} (a : Fin N → E) (i j : Fin N) (h : a i = a j) :
    a ∘ (Equiv.swap i j) = a := by
  funext k
  by_cases hi : k=i
  · subst k; simp [h]
  by_cases hj : k=j
  · subst k; simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem trial_duplicate_zero (σ₀ : Configuration N) (a : Fin N → ℕ)
    {i j : Fin N} (hne : i ≠ j) (hs : σ₀ i = σ₀ j) (ha : a i = a j)
    (σ : Configuration N) :
    (trial σ₀ a σ).val.1 = 0 := by
  let t := Equiv.swap i j
  have ht : t.symm = t := Equiv.symm_swap i j
  have hsign : exchangeSign t = -1 := by
    unfold t exchangeSign
    rw [Equiv.Perm.sign_swap hne]
    norm_num
  have hz (τ : P N) : coefficient σ₀ σ (t*τ) = -coefficient σ₀ σ τ := by
    have he : (σ ∘ (t*τ).symm = σ₀) ↔ (σ ∘ τ.symm = σ₀) := by
      have hc : σ ∘ (t*τ).symm = (σ ∘ τ.symm) ∘ t.symm := rfl
      rw [hc,ht]
      constructor
      · intro h
        have hh := congrArg (fun f : Configuration N => f ∘ t) h
        change ((σ ∘ τ.symm) ∘ t) ∘ t = σ₀ ∘ t at hh
        rw [comp_swap σ₀ i j hs] at hh
        convert hh using 1
        funext k
        simp [t]
      · intro h
        rw [h,comp_swap σ₀ i j hs]
    by_cases h : σ ∘ τ.symm = σ₀ <;> simp [coefficient,he,h,sign_mul,hsign]
  have hsum : (trial σ₀ a σ).val.1 = -(trial σ₀ a σ).val.1 := by
    rw [trial_state,← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.mulLeft t)
    intro τ
    change coefficient σ₀ σ τ • complexMode (a ∘ τ) =
      -(coefficient σ₀ σ (t*τ) • complexMode (a ∘ (t*τ)))
    have hc : a ∘ (t*τ) = (a ∘ t) ∘ τ := rfl
    rw [hc,comp_swap a i j ha,hz,neg_smul,neg_neg]
  let u := (trial σ₀ a σ).val.1
  change u = -u at hsum
  have hu : u + u = 0 := (congrArg (u + ·) hsum).trans (add_neg_cancel u)
  calc
    u = (1/2:ℝ) • (u+u) := by rw [← two_smul ℝ,smul_smul]; norm_num
    _ = 0 := by rw [hu,smul_zero]


private theorem flip_iff (v w : Configuration N) (k : Fin N) :
    (v k = true ∧ Function.update v k false = w) ↔
    (w k = false ∧ v = Function.update w k true) := by
  constructor
  · rintro ⟨hv,h⟩
    have hh := congrFun h k
    rw [Function.update_self] at hh
    refine ⟨hh.symm,?_⟩
    funext i
    by_cases hi : i=k
    · subst i; simp [hv]
    · simpa only [Function.update_of_ne hi] using congrFun h i
  · rintro ⟨hw,h⟩
    refine ⟨by rw [h,Function.update_self],?_⟩
    funext i
    by_cases hi : i=k
    · subst i; simp [hw]
    · simpa only [Function.update_of_ne hi] using congrFun h i

private theorem raise_term (σ₀ σ : Configuration N) (a : Fin N → ℕ)
    (τ : P N) (i : Fin N) :
    (if σ i then coefficient σ₀ (Function.update σ i false) τ • complexMode (a ∘ τ) else 0) =
    (if σ₀ (τ i) = false then
      coefficient (Function.update σ₀ (τ i) true) σ τ • complexMode (a ∘ τ) else 0) := by
  have he := flip_iff (σ ∘ τ.symm) σ₀ (τ i)
  rw [SpinExchange.perm_update τ σ i false] at he
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at he
  by_cases h : σ i = true ∧ (Function.update σ i false) ∘ τ.symm = σ₀
  · have hh := he.mp h
    simp [h.1,h.2,hh.1,hh.2,coefficient]
  · have hh : ¬ (σ₀ (τ i) = false ∧ σ ∘ τ.symm = Function.update σ₀ (τ i) true) :=
      fun h' => h (he.mpr h')
    by_cases h₁ : σ i = true <;> by_cases h₂ : σ₀ (τ i) = false
    · have hn₁ : (Function.update σ i false) ∘ τ.symm ≠ σ₀ := fun e => h ⟨h₁,e⟩
      have hn₂ : σ ∘ τ.symm ≠ Function.update σ₀ (τ i) true := fun e => hh ⟨h₂,e⟩
      simp [h₁,h₂,coefficient,hn₁,hn₂]
    · have hn₁ : (Function.update σ i false) ∘ τ.symm ≠ σ₀ := fun e => h ⟨h₁,e⟩
      simp [h₁,h₂,coefficient,hn₁]
    · have hn₂ : σ ∘ τ.symm ≠ Function.update σ₀ (τ i) true := fun e => hh ⟨h₂,e⟩
      simp [h₁,h₂,coefficient,hn₂]
    · simp [h₁,h₂]

theorem trial_spinRaise_eq (σ₀ : Configuration N) (a : Fin N → ℕ)
    (σ : Configuration N) :
    spinRaise (fun ρ => (trial σ₀ a ρ).val.1) σ =
      ∑ j : Fin N, if σ₀ j = false then (trial (Function.update σ₀ j true) a σ).val.1 else 0 := by
  change (∑ i : Fin N, if σ i then (trial σ₀ a (Function.update σ i false)).val.1 else 0) = _
  have hsum (i : Fin N) :
      (if σ i then (trial σ₀ a (Function.update σ i false)).val.1 else 0) =
      ∑ τ : P N, if σ i then
        coefficient σ₀ (Function.update σ i false) τ • complexMode (a ∘ τ) else 0 := by
    cases h : σ i <;> simp [h,trial_state]
  simp_rw [hsum,raise_term]
  rw [Finset.sum_comm]
  calc
    _ = ∑ τ : P N, ∑ j : Fin N, if σ₀ j = false then
          coefficient (Function.update σ₀ j true) σ τ • complexMode (a ∘ τ) else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : σ₀ j = false <;> simp [h,trial_state]

theorem trial_highest (σ₀ : Configuration N) (a : Fin N → ℕ)
    (hpair : ∀ j, σ₀ j = false → ∃ i, σ₀ i = true ∧ a i = a j) :
    (fun σ => (trial σ₀ a σ).val.1) ∈ highestWeight (weight σ₀) := by
  refine ⟨trial_spinZ σ₀ a,?_⟩
  funext σ
  rw [trial_spinRaise_eq]
  show _ = (0 : Ltwo N)
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : σ₀ j = false
  · obtain ⟨i,hi,ha⟩ := hpair j hj
    have hne : i ≠ j := by
      intro h
      subst i
      simp [hi] at hj
    rw [if_pos hj]
    exact trial_duplicate_zero _ _ hne (by simp [Function.update_of_ne hne,hi]) ha σ
  · simp [hj]


def fillingSpin (U M : ℕ) : Configuration (U+M) :=
  Fin.addCases (fun _ : Fin U => true) (fun _ : Fin M => false)
def fillingLabel (U M : ℕ) : Fin (U+M) → ℕ :=
  Fin.addCases (fun i : Fin U => i.val) (fun i : Fin M => i.val)

theorem filling_injective (U M : ℕ) :
    Function.Injective (fun i => (fillingSpin U M i,fillingLabel U M i)) := by
  intro i j h
  revert h
  refine Fin.addCases (m:=U) (n:=M) ?_ ?_ i
  all_goals
    intro i
    refine Fin.addCases (m:=U) (n:=M) ?_ ?_ j
    all_goals
      intro j h
      simp only [fillingSpin,fillingLabel,Fin.addCases_left,Fin.addCases_right,
        Prod.mk.injEq] at h
      first
      | exfalso; simpa using h.1
      | have hh : i = j := Fin.ext h.2
        subst j
        rfl

theorem filling_pairs (U M : ℕ) (hM : M ≤ U) (j : Fin (U+M))
    (hj : fillingSpin U M j = false) :
    ∃ i, fillingSpin U M i = true ∧ fillingLabel U M i = fillingLabel U M j := by
  revert hj
  refine Fin.addCases (m:=U) (n:=M) ?_ ?_ j
  · intro k hk
    simp [fillingSpin] at hk
  · intro k _
    let i : Fin U := ⟨k.val, lt_of_lt_of_le k.isLt hM⟩
    refine ⟨Fin.castAdd M i,?_⟩
    simp only [fillingSpin,fillingLabel,Fin.addCases_left,Fin.addCases_right,true_and]
    rfl

theorem filling_level (U M : ℕ) :
    level (fillingLabel U M) = ((U:ℝ)^2+(M:ℝ)^2)/2 := by
  unfold level
  rw [Fin.sum_univ_add]
  simp only [fillingLabel,Fin.addCases_left,Fin.addCases_right]
  have hf (k : ℕ) : (∑ i : Fin k, ((i.val:ℝ)+1/2)) = (k:ℝ)^2/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j:ℝ)+1/2), MaYang.oscillator_filling_sum]
  rw [hf,hf]
  ring

theorem filling_weight (U M : ℕ) :
    weight (fillingSpin U M) = ((U+M:ℕ):ℝ)/2-M := by
  unfold weight
  rw [Fin.sum_univ_add]
  simp only [fillingSpin,Fin.addCases_left,Fin.addCases_right,if_pos rfl,
    Bool.false_eq_true,if_false,if_true,Finset.sum_const,Fintype.card_fin,Finset.card_univ,
    nsmul_eq_mul,Nat.cast_add]
  ring

open PhysicalLadderEnergy PhysicalSpinDecomposition OscillatorFreeLower RepulsivePenalty

/-- Exact original free energy for every admissible total spin. -/
theorem full_energy_zero_eq (n M : ℕ) (hM : 2*M ≤ n+2) :
    sInf (fullQuotients (n:=n) ((n+2:ℝ)/2-M) 0) = freeBound n M := by
  apply le_antisymm _ (full_energy_zero_lower n M hM)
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
  have hL : level a = freeBound n M := by
    have h : level a = level (fillingLabel U M) := Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h,filling_level]
    rfl
  have hjoint : jointSector J J u := by
    refine (top_sector_iff _ _).2 ⟨trial_antisymmetric _ _,?_⟩
    rw [← hw]
    apply trial_highest
    intro j hj
    obtain ⟨i,hi,hai⟩ := filling_pairs U M (by dsimp [U]; omega) (e j) hj
    exact ⟨e.symm i,by simpa [σ₀] using hi,by simpa [a] using hai⟩
  have hu : states u σ₀ ≠ 0 := by
    have h := trial_coefficient_self σ₀ a ((filling_injective U M).comp e.injective)
    intro hz
    change (u σ₀).val.1 = 0 at hz
    change @inner ℂ (Ltwo (n+2)) _ (complexMode a) (u σ₀).val.1 = 1 at h
    rw [hz,inner_zero_right] at h
    norm_num at h
  have hm : 0 < totalMass u :=
    (sq_pos_of_pos (norm_pos_iff.mpr hu)).trans_le
      (Finset.single_le_sum (f := fun σ => ‖states u σ‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ σ₀))
  have hr : rayleigh 0 u = freeBound n M := by
    apply spinor_sum_rayleigh_zero
    · intro τ _
      rw [level_perm,hL]
    · exact hm
  rw [full_top_infimum _ _ M hJ rfl (quotients_nonempty n M hM 0), ← hr]
  apply csInf_le
  · refine ⟨freeBound n M,?_⟩
    rintro x ⟨p,hp,hm',rfl⟩
    exact rayleigh_zero_lower p M hp hm'
  · exact ⟨u,hjoint,hm,rfl⟩


open PolarizedRepulsiveScaling

theorem normalized_energy_zero (n M : ℕ) (hM : 2*M ≤ n+2) :
    originalEnergy n M 0/(n+2:ℝ)^2 = 1/4 + spinFraction n M ^ 2 := by
  rw [originalEnergy,full_energy_zero_eq n M hM]
  have hnat : M ≤ n+2 := by omega
  have hn : (n+2:ℝ) ≠ 0 := by positivity
  unfold freeBound spinFraction
  rw [Nat.cast_sub hnat, Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

/-- The original t=0 scaling value for every admissible spin sequence. -/
theorem tendsto_original_scaling_zero (n M : ℕ → ℕ) (b : ℝ)
    (hM : ∀ k, 2*M k ≤ n k+2)
    (hb : Tendsto (fun k => spinFraction (n k) (M k)) atTop (𝓝 b)) :
    Tendsto (fun k => originalEnergy (n k) (M k) 0/(n k+2:ℝ)^2)
      atTop (𝓝 (1/4+b^2)) := by
  simp_rw [normalized_energy_zero _ _ (hM _)]
  exact (tendsto_const_nhds (x := (1/4:ℝ))).add (hb.pow 2)

end MaYang.SlaterModeTrial
