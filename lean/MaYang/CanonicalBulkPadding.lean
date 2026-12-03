import MaYang.CanonicalAttractiveBulkRay

/-! A uniform kinetic price for padding a physical Dirichlet interval
with any finite number of particles of any spin configuration. -/
open Set Function
open scoped ContDiff BigOperators
namespace MaYang.CanonicalBulkPadding
open PhysicalSpin ManyBodyCoordinates SmoothTrappedTrial TrappedGraphLinear
  CanonicalHomogeneousDirichlet CanonicalHomogeneousGraph CanonicalBoxLowerLift
  CanonicalIntervalMeasures CanonicalBoxScaling CanonicalBoxAffine
  CanonicalDirichletWhole CanonicalDirichletPush CanonicalMultiboxDirichlet
  CanonicalBulkSpinRelabel CanonicalRepulsiveBulkRay CanonicalAttractiveBulkRay
variable {m k d : ℕ}

theorem weight_appendConfiguration (σ : Configuration m) (τ : Configuration k) :
    weight (appendConfiguration σ τ) = weight σ + weight τ := by
  simp only [weight, appendConfiguration, Fin.sum_univ_add, Function.comp_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr]

theorem downCount_appendConfiguration (σ : Configuration m) (τ : Configuration k) :
    SpinWeights.downCount (appendConfiguration σ τ) =
      SpinWeights.downCount σ + SpinWeights.downCount τ := by
  have h := weight_appendConfiguration σ τ
  simp only [SpinWeights.weight_eq_count,Nat.cast_add] at h
  have h' : (SpinWeights.downCount (appendConfiguration σ τ):ℝ) =
      (SpinWeights.downCount σ : ℝ) + (SpinWeights.downCount τ : ℝ) := by linarith
  exact_mod_cast h'

/-- A fixed nonzero smooth Dirichlet bump in one particle has kinetic
quotient scaled by exactly L⁻² under translation and dilation. -/
theorem energy_one_le_scaled {v : Cartesian 1 → ℂ} (hv : ContDiff ℝ 1 v)
    (hcv : HasCompactSupport v)
    (hi : tsupport v ⊆ intervalBox (fun _ : Fin 1 => Ioo (0:ℝ) 1))
    (hm : 0 < boxMass 0 1 v)
    (a L c : ℝ) (hL : 0 < L) (σ : Configuration 1) :
    energy a L c σ ≤ (boxKinetic 0 1 v / boxMass 0 1 v) / L^2 := by
  let u := push a L v
  have hu : ContDiff ℝ 1 u := smooth_push a L hv
  have hcu : HasCompactSupport u := compact_push a L hL hcv
  have hs : tsupport u ⊆ intervalBox (fun _ : Fin 1 => Ioo a (a+L)) :=
    interior_push a L hL hcv hi
  have hs' : tsupport u ⊆ intervalBox (fun _ : Fin 1 => Icc a (a+L)) :=
    fun _ hx i hidx => Ioo_subset_Icc_self (hs hx i hidx)
  have he : u ∘ affBox a L hL 1 = v := push_pull a L hL v
  have hmass := mass_pull a L hL u
  have hkin := kinetic_pull a L hL (hu.differentiable le_rfl)
  rw [he,boxMass_eq_graph hu hcu a L hs',pow_one] at hmass
  rw [he,boxKinetic_eq_graph hu hcu a L hs',pow_one] at hkin
  have hmass' : 0 < ‖stateLinear 1 (fromSmooth hu hcu)‖^2 := by
    rw [hmass] at hm
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hL)).mp hm
  have hmem : homogeneous c (fromSmooth hu hcu) / ‖stateLinear 1 (fromSmooth hu hcu)‖^2
      ∈ values a L c σ :=
    ⟨u,hu,hcu,hs,(fun i j hij => (hij (Subsingleton.elim i j)).elim),hmass',rfl⟩
  apply (csInf_le (values_bddBelow a L c hL σ) hmem).trans
  rw [homogeneous_small c (by norm_num),hmass,hkin]
  unfold kinetic
  apply le_of_eq
  field_simp [hL.ne',hmass'.ne']
  ring

/-- A universal nonnegative kinetic budget for one particle at unit length. -/
noncomputable def paddingConstant : ℝ :=
  boxKinetic 0 1 (CanonicalBoxTrial.trial (d := 1)) /
    boxMass 0 1 (CanonicalBoxTrial.trial (d := 1))

theorem padding_trial_mass_pos :
    0 < boxMass 0 1 (CanonicalBoxTrial.trial (d := 1)) := by
  let v : Cartesian 1 → ℂ := CanonicalBoxTrial.trial
  have hi : tsupport v ⊆ intervalBox (fun _ : Fin 1 => Icc (0:ℝ) (0+1)) := by
    intro x hx i hi
    simpa only [zero_add] using Ioo_subset_Icc_self (CanonicalBoxTrial.trial_interior (d := 1) hx i hi)
  rw [boxMass_eq_graph CanonicalBoxTrial.trial_smooth CanonicalBoxTrial.trial_compact 0 1 hi]
  obtain ⟨x,_,hx⟩ := CanonicalBoxTrial.trial_nonzero_in_unit (d := 1)
  have hv : v ≠ 0 := by
    intro he
    exact hx (congrFun he x)
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (fromSmooth_state_ne_zero CanonicalBoxTrial.trial_smooth CanonicalBoxTrial.trial_compact hv))

theorem paddingConstant_nonneg : 0 ≤ paddingConstant := by
  apply div_nonneg _ padding_trial_mass_pos.le
  unfold boxKinetic boxIntegral
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)

theorem energy_one_le_padding (a L c : ℝ) (hL : 0 < L) (σ : Configuration 1) :
    energy a L c σ ≤ paddingConstant / L^2 :=
  energy_one_le_scaled CanonicalBoxTrial.trial_smooth CanonicalBoxTrial.trial_compact
    CanonicalBoxTrial.trial_interior padding_trial_mass_pos a L c hL σ

theorem energy_adjacent_append (σ : Configuration m) (τ : Configuration k)
    (h : 2 ≤ m+k) (a L R c : ℝ) (hL : 0 < L) (hR : 0 < R) :
    energy a (L+R) c (appendConfiguration σ τ) ≤ energy a L c σ + energy (a+L) R c τ := by
  have el : StrictMono (fun i : Fin m => (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m+k)) (.inl i)) := by
    intro i j hij
    exact hij
  have er : StrictMono (fun i : Fin k => (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m+k)) (.inr i)) := by
    intro i j hij
    exact Nat.add_lt_add_left hij _
  simpa [appendConfiguration, Function.comp_def] using
    energy_adjacent_of_le h finSumFinEquiv el er (appendConfiguration σ τ) a L R c hL hR

/-- Place the particles in adjacent length-L cells with one particle per
cell: the exact physical interaction terms do not contribute to the bound. -/
theorem energy_padding_linear (d : ℕ) (hd : 0 < d) (a L c : ℝ)
    (hL : 0 < L) (σ : Configuration d) :
    energy a ((d:ℝ)*L) c σ ≤ (d:ℝ) * (paddingConstant / L^2) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases d with _ | d
    · simpa using energy_one_le_padding a L c hL σ
    have hN : 2 ≤ (d+1)+1 := by omega
    let e : Fin (d+1) ⊕ Fin 1 ≃ Fin ((d+1)+1) := finSumFinEquiv
    have el : StrictMono (fun i : Fin (d+1) => e (.inl i)) := by
      intro i j hij
      exact hij
    have er : StrictMono (fun i : Fin 1 => e (.inr i)) := by
      intro i j hij
      exact (hij.ne (Subsingleton.elim i j)).elim
    have hℓ : 0 < ((d+1 : ℕ):ℝ)*L :=
      mul_pos (Nat.cast_pos.mpr (by omega)) hL
    have ha := energy_adjacent_of_le hN e el er σ a (((d+1:ℕ):ℝ)*L) L c hℓ hL
    have h₁ := ih (by omega) (fun i => σ (e (.inl i)))
    have h₂ := energy_one_le_padding (a+((d+1:ℕ):ℝ)*L) L c hL (fun i => σ (e (.inr i)))
    rw [show (((d+1+1 : ℕ):ℝ)*L) = (((d+1:ℕ):ℝ)*L)+L by push_cast; ring]
    apply ha.trans ((add_le_add h₁ h₂).trans_eq _)
    push_cast
    ring

theorem energy_padding_bound (d : ℕ) (hd : 0 < d) (a R c : ℝ)
    (hR : 0 < R) (σ : Configuration d) :
    energy a R c σ ≤ paddingConstant * (d:ℝ)^3 / R^2 := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have h := energy_padding_linear d hd a (R/(d:ℝ)) c (div_pos hR hd') σ
  rw [show (d:ℝ)*(R/(d:ℝ)) = R by field_simp [hd'.ne']] at h
  apply h.trans_eq
  field_simp [hd'.ne',hR.ne']
  ring

/-- A quantitative comparison across any bulk configurations whenever the
second one is obtained by padding both spin populations and adding room. -/
theorem energy_le_of_padding (σ : Configuration m) (τ : Configuration k)
    (ρ : Configuration (m+k)) (hmk : 2 ≤ m+k) (hk : 0 < k)
    (hρ : weight ρ = weight σ + weight τ)
    (a L R c : ℝ) (hL : 0 < L) (hR : 0 < R) :
    energy a (L+R) c ρ ≤ energy a L c σ + paddingConstant * (k:ℝ)^3 / R^2 := by
  rw [energy_of_same_weight a (L+R) c hmk ρ (appendConfiguration σ τ)
    (hρ.trans (weight_appendConfiguration σ τ).symm)]
  exact (energy_adjacent_append σ τ hmk a L R c hL hR).trans
    (add_le_add_left (energy_padding_bound k hk (a+L) R c hR τ) _)

theorem exists_downCount (d b : ℕ) (hb : b ≤ d) :
    ∃ τ : Configuration d, SpinWeights.downCount τ = b := by
  have he : b+(d-b)=d := Nat.add_sub_of_le hb
  let σ : Configuration b := fun _ => false
  let τ : Configuration (d-b) := fun _ => true
  let ρ : Configuration d := he ▸ appendConfiguration σ τ
  have hσ : SpinWeights.downCount σ = b := by simp [SpinWeights.downCount,σ]
  have hτ : SpinWeights.downCount τ = 0 := by simp [SpinWeights.downCount,τ]
  refine ⟨ρ,?_⟩
  have hc (p q : ℕ) (h : p = q) (s : Configuration p) :
      SpinWeights.downCount (h ▸ s : Configuration q) = SpinWeights.downCount s := by
    subst q
    rfl
  rw [show SpinWeights.downCount ρ = SpinWeights.downCount (appendConfiguration σ τ) from
    hc _ _ he _, downCount_appendConfiguration,hσ,hτ,add_zero]

/-- Counts-only version, with no assumption on the ordering of spin sites. -/
theorem energy_le_of_counts_padding (σ : Configuration m) (ρ : Configuration (m+k))
    (hmk : 2 ≤ m+k) (hk : 0 < k)
    (hl : SpinWeights.downCount σ ≤ SpinWeights.downCount ρ)
    (hu : SpinWeights.downCount ρ ≤ SpinWeights.downCount σ + k)
    (a L R c : ℝ) (hL : 0 < L) (hR : 0 < R) :
    energy a (L+R) c ρ ≤ energy a L c σ + paddingConstant * (k:ℝ)^3 / R^2 := by
  obtain ⟨τ,hτ⟩ := exists_downCount k
    (SpinWeights.downCount ρ-SpinWeights.downCount σ) (by omega)
  have h : SpinWeights.downCount ρ = SpinWeights.downCount σ + SpinWeights.downCount τ := by omega
  have hc : (SpinWeights.downCount ρ : ℝ) =
      (SpinWeights.downCount σ : ℝ) + (SpinWeights.downCount τ : ℝ) := by exact_mod_cast h
  apply energy_le_of_padding σ τ ρ hmk hk _ a L R c hL hR
  simp only [SpinWeights.weight_eq_count,Nat.cast_add]
  linarith


/-- A patch with at least ℓ units of room per new particle has linear
padding cost, uniformly at every signed physical coupling. -/
theorem energy_le_of_counts_padding_linear (σ : Configuration m)
    (ρ : Configuration (m+k)) (hmk : 2 ≤ m+k) (hk : 0 < k)
    (hl : SpinWeights.downCount σ ≤ SpinWeights.downCount ρ)
    (hu : SpinWeights.downCount ρ ≤ SpinWeights.downCount σ + k)
    (a L R c ℓ : ℝ) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hR : ℓ * (k:ℝ) ≤ R) :
    energy a (L+R) c ρ ≤ energy a L c σ + (paddingConstant / ℓ^2) * (k:ℝ) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hR' : 0 < R := (mul_pos hℓ hk').trans_le hR
  apply (energy_le_of_counts_padding σ ρ hmk hk hl hu a L R c hL hR').trans
  apply add_le_add_left
  have hsq : (ℓ * (k:ℝ))^2 ≤ R^2 :=
    pow_le_pow_left₀ (by positivity) hR 2
  have hnum : 0 ≤ paddingConstant * (k:ℝ)^3 :=
    mul_nonneg paddingConstant_nonneg (pow_nonneg hk'.le _)
  apply (div_le_div_of_nonneg_left hnum (sq_pos_of_pos (mul_pos hℓ hk')) hsq).trans_eq
  field_simp [hℓ.ne',hk'.ne']
  ring


/-- Including an empty patch with any nonnegative spare room. -/
theorem energy_le_of_counts_padding_patch (σ : Configuration m)
    (ρ : Configuration (m+k)) (hm : 2 ≤ m)
    (hl : SpinWeights.downCount σ ≤ SpinWeights.downCount ρ)
    (hu : SpinWeights.downCount ρ ≤ SpinWeights.downCount σ + k)
    (a L R c ℓ : ℝ) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hR : ℓ * (k:ℝ) ≤ R) :
    energy a (L+R) c ρ ≤ energy a L c σ + (paddingConstant / ℓ^2) * (k:ℝ) := by
  by_cases hk : k = 0
  · subst k
    have he : SpinWeights.downCount ρ = SpinWeights.downCount σ := by omega
    have hw : weight ρ = weight σ := by simp only [SpinWeights.weight_eq_count, Nat.add_zero, he]
    have hr : 0 ≤ R := by simpa using hR
    rw [energy_of_same_weight a (L+R) c hm ρ σ hw]
    simpa only [Nat.cast_zero, mul_zero, add_zero] using
      energy_mono_interval a a L (L+R) c hL (by linarith) le_rfl (by linarith) σ
  · exact energy_le_of_counts_padding_linear σ ρ (by omega) (Nat.pos_of_ne_zero hk)
      hl hu a L R c ℓ hL hℓ hR


/-- Ordered particle populations in two physical lengths, without a
dependent cast in the statement at the caller. -/
theorem energy_le_of_population_inclusion {N : ℕ} (σ : Configuration m)
    (ρ : Configuration N) (hm : 2 ≤ m)
    (htot : m ≤ N)
    (hDown : SpinWeights.downCount σ ≤ SpinWeights.downCount ρ)
    (hUp : m - SpinWeights.downCount σ ≤ N - SpinWeights.downCount ρ)
    (a L R c ℓ : ℝ) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hR : ℓ * ((N-m:ℕ):ℝ) ≤ R-L) :
    energy a R c ρ ≤ energy a L c σ + (paddingConstant / ℓ^2) * ((N-m:ℕ):ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htot
  have hs := downCount_le σ
  have ht := downCount_le ρ
  have hUp' : SpinWeights.downCount ρ ≤ SpinWeights.downCount σ + k := by omega
  simp only [Nat.add_sub_cancel_left] at hR ⊢
  have h := energy_le_of_counts_padding_patch σ ρ hm hDown hUp'
    a L (R-L) c ℓ hL hℓ hR
  rwa [show L+(R-L) = R by ring] at h


end MaYang.CanonicalBulkPadding
