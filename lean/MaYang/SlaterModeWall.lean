import MaYang.SlaterModeMass
import MaYang.OscillatorModeContact

/-! Represent the Slater trial's contact amplitudes by wall-mode sums. -/
open Filter MeasureTheory
namespace MaYang.SlaterModeWall
open ManyBodyCoordinates CartesianContactSum CartesianTraceLinear PhysicalSpin FermionicSector
open OscillatorModeContact SlaterModeTrial SlaterModeMass

variable {n : ℕ}
private noncomputable abbrev WallL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Cartesian n × ℝ))

private theorem coe_sum_ae {I : Type*} (s : Finset I) (u : I → WallL2 n) :
    (⇑(∑ i ∈ s, u i) : Cartesian n × ℝ → ℂ) =ᵐ[volume] fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian n × ℝ)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j),ih] with x h₁ h₂
    simpa only [Pi.add_apply,h₂] using h₁

noncomputable def trialWall (σ₀ σ : Configuration (n+2)) (a : Fin (n+2) → ℕ) (p : Pair n)
    (w : Cartesian n × ℝ) : ℝ :=
  ∑ τ : P (n+2), coefficient σ₀ σ τ * wallMode (a ∘ τ) p.1 (secondIndex p) w

theorem trial_trace_ae (σ₀ σ : Configuration (n+2)) (a : Fin (n+2) → ℕ) (p : Pair n)
    (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    (⇑(traceLinear p (trial σ₀ a σ)) : Cartesian n × ℝ → ℂ) =ᵐ[volume]
      fun w => (trialWall σ₀ σ a p w : ℂ) := by
  let V (τ : P (n+2)) := traceLinear p (OscillatorModeGraph.graphMode (a ∘ τ))
  let c := coefficient σ₀ σ
  have hE (τ : P (n+2)) : (⇑(c τ • V τ) : Cartesian n × ℝ → ℂ) =ᵐ[volume]
      fun w => (c τ * wallMode (a ∘ τ) p.1 (secondIndex p) w : ℝ) := by
    filter_upwards [Lp.coeFn_smul (c τ) (V τ),graphMode_trace_ae (a ∘ τ) p hp] with w h₁ h₂
    rw [h₁,Pi.smul_apply, show V τ w = (wallMode (a ∘ τ) p.1 (secondIndex p) w : ℂ) from h₂]
    rw [Complex.real_smul,Complex.ofReal_mul]
  have hs := coe_sum_ae Finset.univ (fun τ => c τ • V τ)
  have hmap : traceLinear p (trial σ₀ a σ) = ∑ τ : P (n+2), c τ • V τ := by
    unfold trial
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [hmap]
  filter_upwards [hs,ae_all_iff.2 hE] with w hw hV
  rw [hw]
  simp only [hV,trialWall,c,Complex.ofReal_sum]

/-- Outside the two colliding labels, equality of the spectator level and
spin data pins down the two permuted Slater labels individually. -/
theorem spectator_perm_eq (σ₀ σ : Configuration (n+2)) (a : Fin (n+2) → ℕ)
    (hinj : Function.Injective (fun k => (σ₀ k,a k))) (τ π : P (n+2))
    (hτ : σ = σ₀ ∘ τ) (hπ : σ = σ₀ ∘ π)
    (i : Fin (n+2)) (j : Fin (n+1))
    (hs : spectatorLevels (a ∘ τ) i j = spectatorLevels (a ∘ π) i j)
    (k : Fin (n+2)) (hi : k ≠ i) (hj : k ≠ i.succAbove j) : τ k = π k := by
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hi
  have hj' : l ≠ j := by
    intro h
    exact hj (hl.symm.trans (congrArg i.succAbove h))
  obtain ⟨m,hm⟩ := Fin.exists_succAbove_eq hj'
  have he : i.succAbove (j.succAbove m) = k := (congrArg i.succAbove hm).trans hl
  apply hinj
  apply Prod.ext
  · exact (congrFun hτ k).symm.trans (congrFun hπ k)
  · simpa only [spectatorLevels,Function.comp_apply,he] using congrFun hs m


private theorem perm_images_pair {N : ℕ} (τ π : P N) (i j k : Fin N)
    (hk : k=i ∨ k=j)
    (hfix : ∀ t, t≠i → t≠j → τ t=π t) :
    π k=τ i ∨ π k=τ j := by
  let t := τ.symm (π k)
  have ht : τ t=π k := τ.apply_symm_apply _
  by_cases hi : t=i
  · left
    rw [← hi]
    exact ht.symm
  by_cases hj : t=j
  · right
    rw [← hj]
    exact ht.symm
  have he : t=k := π.injective ((hfix t hi hj).symm.trans ht)
  exact False.elim (hk.elim (fun h => hi (he.trans h)) (fun h => hj (he.trans h)))

/-- At unlike-spin contact, spectator equality permits no off-diagonal
permutation, since transposing the two remaining labels swaps their spins. -/
theorem unlike_spectator_perm_eq (σ₀ σ : Configuration (n+2)) (a : Fin (n+2) → ℕ)
    (hinj : Function.Injective (fun k => (σ₀ k,a k))) (τ π : P (n+2))
    (hτ : σ = σ₀ ∘ τ) (hπ : σ = σ₀ ∘ π)
    (i : Fin (n+2)) (j : Fin (n+1)) (hu : σ i ≠ σ (i.succAbove j))
    (hs : spectatorLevels (a ∘ τ) i j = spectatorLevels (a ∘ π) i j) :
    τ = π := by
  let k := i.succAbove j
  have hfix := spectator_perm_eq σ₀ σ a hinj τ π hτ hπ i j hs
  apply Equiv.ext
  intro t
  by_cases hi : t=i
  · subst t
    rcases perm_images_pair τ π i k i (.inl rfl) hfix with h|h
    · exact h.symm
    · exact (hu (by
        rw [show σ i = σ₀ (π i) from congrFun hπ i,
          show σ (i.succAbove j) = σ₀ (τ k) from congrFun hτ k,h])).elim
  by_cases hj : t=k
  · subst t
    rcases perm_images_pair τ π i k k (.inr rfl) hfix with h|h
    · exact (hu (by
        rw [show σ i = σ₀ (τ i) from congrFun hτ i,
          show σ (i.succAbove j) = σ₀ (π k) from congrFun hπ k,h])).elim
    · exact h.symm
  · exact hfix t hi hj

theorem coefficient_eq_if (σ₀ σ : Configuration (n+2)) (τ : P (n+2)) :
    coefficient σ₀ σ τ = if σ = σ₀ ∘ τ then exchangeSign τ else 0 := by
  simp only [coefficient,coefficient_pred_iff]

private theorem wallMode_swap (a : Fin (n+2) → ℕ) (i : Fin (n+2)) (j : Fin (n+1))
    (w : Cartesian n × ℝ) :
    wallMode (a ∘ Equiv.swap i (i.succAbove j)) i j w = wallMode a i j w := by
  unfold wallMode
  rw [productMode_relative,productMode_relative]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    zero_div, add_zero, sub_zero]
  have h (k : Fin n) : Equiv.swap i (i.succAbove j) (i.succAbove (j.succAbove k)) =
      i.succAbove (j.succAbove k) :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _)
      (fun he => (Fin.succAbove_ne j k) (Fin.succAbove_right_injective he))
  simp only [h]
  ring

/-- No contact amplitude for two equal-spin labels. -/
theorem trialWall_like (σ₀ σ : Configuration (n+2)) (a : Fin (n+2) → ℕ) (p : Pair n)
    (hl : σ p.1 = σ (p.1.succAbove (secondIndex p))) (w : Cartesian n × ℝ) :
    trialWall σ₀ σ a p w = 0 := by
  classical
  let i := p.1
  let j := secondIndex p
  let k := i.succAbove j
  let t : P (n+2) := Equiv.swap i k
  have hσ : σ ∘ t = σ := by
    funext b
    change σ (t b) = σ b
    by_cases hb : b=i
    · simpa [hb,t] using hl.symm
    by_cases hc : b=k
    · simpa [hc,t] using hl
    · rw [show t b=b from Equiv.swap_apply_of_ne_of_ne hb hc]
  have hsign : exchangeSign t = -1 := by
    unfold t exchangeSign
    rw [Equiv.Perm.sign_swap (Fin.succAbove_ne i j).symm]
    norm_num
  let f (τ : P (n+2)) := coefficient σ₀ σ τ * wallMode (a ∘ τ) i j w
  have hf (τ : P (n+2)) : f τ = -f (τ*t) := by
    have he : (σ = σ₀ ∘ (τ*t)) ↔ (σ = σ₀ ∘ τ) := by
      have hh : σ ∘ t.symm = σ := by rwa [show t.symm=t from Equiv.symm_swap i k]
      constructor
      · intro h
        calc
          σ = σ ∘ t.symm := hh.symm
          _ = σ₀ ∘ τ := by rw [h]; funext b; simp [Equiv.Perm.mul_apply]
      · intro h
        calc
          σ = σ ∘ t := hσ.symm
          _ = σ₀ ∘ (τ*t) := by rw [h]; rfl
    have hc : coefficient σ₀ σ (τ*t) = -coefficient σ₀ σ τ := by
      simp only [coefficient_eq_if,he]
      split_ifs <;> simp [SlaterModeTrial.sign_mul,hsign]
    have hw : wallMode (a ∘ (τ*t)) i j w = wallMode (a ∘ τ) i j w :=
      wallMode_swap (a ∘ τ) i j w
    dsimp only [f]
    rw [hc,hw]
    ring
  have heq : (∑ τ, f τ) = -∑ τ, f τ := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.mulRight t) f (fun τ => -f τ) hf
  change (∑ τ, f τ) = 0
  linarith

/-- Trace integrability follows from the original bounded trace map. -/
theorem wallMode_memLp (a : Fin (n+2) → ℕ) (p : Pair n)
    (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    MemLp (wallMode a p.1 (secondIndex p)) 2 volume := by
  have h := (memLp_congr_ae (graphMode_trace_ae a p hp)).1
    (Lp.memLp (traceLinear p (OscillatorModeGraph.graphMode a)))
  simpa only [Function.comp_apply,Complex.ofReal_re] using Complex.reCLM.comp_memLp' h

noncomputable def modeOverlap (a : Fin (n+2) → ℕ) (i k : Fin (n+2)) : ℝ :=
  ∫ x : ℝ, (HermiteL2.normalized (a i) x * HermiteL2.normalized (a k) x)^2

theorem modeOverlap_comm (a : Fin (n+2) → ℕ) (i k : Fin (n+2)) :
    modeOverlap a i k = modeOverlap a k i := by
  unfold modeOverlap
  simp only [mul_comm]

theorem trialWall_unlike (σ₀ σ : Configuration (n+2)) (a : Fin (n+2) → ℕ)
    (hinj : Function.Injective (fun k => (σ₀ k,a k))) (p : Pair n)
    (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) (hu : σ p.1 ≠ σ p.2) :
    (∫ w, (trialWall σ₀ σ a p w)^2) =
      ∑ τ : P (n+2), coefficient σ₀ σ τ ^ 2 * modeOverlap a (τ p.1) (τ p.2) := by
  classical
  let i := p.1
  let j := secondIndex p
  have hj : i.succAbove j = p.2 := secondIndex_spec hp
  have hu' : σ i ≠ σ (i.succAbove j) := by rwa [hj]
  let c := coefficient σ₀ σ
  let g (τ : P (n+2)) (w : Cartesian n × ℝ) := c τ * wallMode (a ∘ τ) i j w
  have hm (τ : P (n+2)) : MemLp (g τ) 2 volume :=
    (wallMode_memLp (a ∘ τ) p hp).const_mul (c τ)
  have hi (τ π : P (n+2)) : Integrable (fun w => g τ w * g π w) volume :=
    (hm τ).integrable_mul (hm π)
  have he (w : Cartesian n × ℝ) : (trialWall σ₀ σ a p w)^2 =
      ∑ τ : P (n+2), ∑ π : P (n+2), g τ w * g π w := by
    change (∑ τ, g τ w)^2 = _
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [he]
  rw [integral_finset_sum _ (fun τ _ => integrable_finset_sum _ (fun π _ => hi τ π))]
  simp_rw [integral_finset_sum _ (fun π _ => hi _ π)]
  have hpair (τ π : P (n+2)) : (∫ w, g τ w * g π w) =
      if τ=π then c τ ^ 2 * modeOverlap a (τ p.1) (τ p.2) else 0 := by
    have hg (w : Cartesian n × ℝ) : g τ w * g π w =
        (c τ * c π) * (wallMode (a ∘ τ) i j w * wallMode (a ∘ π) i j w) := by
      dsimp only [g]
      ring
    simp_rw [hg]
    rw [integral_const_mul,wallMode_pair_integral]
    by_cases h : τ=π
    · subst π
      simp [modeOverlap,hj,i,pow_two]
    · rw [if_neg h]
      by_cases hτ : σ = σ₀ ∘ τ
      · by_cases hπ : σ = σ₀ ∘ π
        · have hs : spectatorLevels (a ∘ τ) i j ≠ spectatorLevels (a ∘ π) i j :=
            fun hs => h (unlike_spectator_perm_eq σ₀ σ a hinj τ π hτ hπ i j hu' hs)
          simp [hs]
        · simp [c,coefficient_eq_if,hπ]
      · simp [c,coefficient_eq_if,hτ]
  simp_rw [hpair]
  simp [c]

theorem trialWall_norm_sq (σ₀ σ : Configuration (n+2)) (a : Fin (n+2) → ℕ)
    (p : Pair n) (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    ‖traceLinear p (trial σ₀ a σ)‖^2 = ∫ w, (trialWall σ₀ σ a p w)^2 := by
  let v := traceLinear p (trial σ₀ a σ)
  change ‖v‖^2 = _
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ v,L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  refine (trial_trace_ae σ₀ σ a p hp).mono (fun w hw => ?_)
  have hv : v w = (trialWall σ₀ σ a p w : ℂ) := hw
  simp [hv,inner_self_eq_norm_sq_to_K,Complex.sq_norm,Complex.normSq_apply,pow_two]

open PhysicalLadderEnergy

noncomputable def unlikeOverlap (σ₀ : Configuration (n+2)) (a : Fin (n+2) → ℕ)
    (p : Pair n) : ℝ :=
  if σ₀ p.1 = σ₀ p.2 then 0 else modeOverlap a p.1 p.2

theorem sum_spin_wall (σ₀ : Configuration (n+2)) (a : Fin (n+2) → ℕ)
    (hinj : Function.Injective (fun k => (σ₀ k,a k))) (p : Pair n)
    (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    (∑ σ : Configuration (n+2), ‖traceLinear p (trial σ₀ a σ)‖^2) =
      ∑ τ : P (n+2), unlikeOverlap σ₀ a (τ p.1,τ p.2) := by
  classical
  let F (σ : Configuration (n+2)) (τ : P (n+2)) : ℝ :=
    if σ=σ₀ ∘ τ then unlikeOverlap σ₀ a (τ p.1,τ p.2) else 0
  have ht (σ : Configuration (n+2)) :
      ‖traceLinear p (trial σ₀ a σ)‖^2 = ∑ τ : P (n+2), F σ τ := by
    rw [trialWall_norm_sq σ₀ σ a p hp]
    by_cases hu : σ p.1 = σ p.2
    · have he := trialWall_like σ₀ σ a p (by rw [secondIndex_spec hp]; exact hu)
      simp only [he, zero_pow (by decide : (2:ℕ) ≠ 0), integral_zero]
      symm
      apply Finset.sum_eq_zero
      intro τ _
      by_cases hσ : σ=σ₀ ∘ τ
      · have hh : σ₀ (τ p.1) = σ₀ (τ p.2) := by simpa [hσ,Function.comp_apply] using hu
        simp [F,hσ,unlikeOverlap,hh]
      · simp [F,hσ]
    · rw [trialWall_unlike σ₀ σ a hinj p hp hu]
      apply Finset.sum_congr rfl
      intro τ _
      by_cases hσ : σ=σ₀ ∘ τ
      · have hh : σ₀ (τ p.1) ≠ σ₀ (τ p.2) := by simpa [hσ,Function.comp_apply] using hu
        simp [F,hσ,unlikeOverlap,hh,coefficient_eq_if,pow_two,SlaterModeTrial.sign_sq]
      · simp [F,hσ,coefficient_eq_if]
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp [F]

theorem unlikeOverlap_perm_sum (σ₀ : Configuration (n+2)) (a : Fin (n+2) → ℕ)
    (τ : P (n+2)) :
    (∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), unlikeOverlap σ₀ a (τ p.1,τ p.2)) =
      ∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), unlikeOverlap σ₀ a p := by
  let f := unlikeOverlap σ₀ a
  let g : Pair n → ℝ := fun p => f (τ p.1,τ p.2)
  have hf (p : Pair n) : f p.swap = f p := by
    simp only [f,unlikeOverlap,Prod.fst_swap,Prod.snd_swap]
    by_cases h : σ₀ p.1 = σ₀ p.2
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h,modeOverlap_comm a p.2 p.1]
  have hg (p : Pair n) : g p.swap = g p := hf (τ p.1,τ p.2)
  have hd (i : Fin (n+2)) : f (i,i) = 0 := by simp [f,unlikeOverlap]
  have hperm : (∑ p : Pair n, g p) = ∑ p : Pair n, f p :=
    Fintype.sum_equiv (Equiv.prodCongr τ τ) g f (fun _ => rfl)
  rw [PairAccounting.sum_pair_twice g hg (fun i => hd (τ i)),
    PairAccounting.sum_pair_twice f hf hd] at hperm
  change (∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), g p) = _
  linarith only [hperm]

/-- Exact original contact weight of the unnormalized, spin-resolved
oscillator Slater state: each unlike orbital pair is counted once. -/
theorem trial_contact_sum (σ₀ : Configuration (n+2)) (a : Fin (n+2) → ℕ)
    (hinj : Function.Injective (fun k => (σ₀ k,a k))) :
    (∑ σ : Configuration (n+2), ∑ p ∈ PairAccounting.pairIndices (Fin (n+2)),
       ‖traceLinear p (trial σ₀ a σ)‖^2) =
      totalMass (trial σ₀ a) *
        ∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), unlikeOverlap σ₀ a p := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), ∑ τ : P (n+2),
        unlikeOverlap σ₀ a (τ p.1,τ p.2) :=
      Finset.sum_congr rfl (fun p hp => sum_spin_wall σ₀ a hinj p hp)
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [unlikeOverlap_perm_sum σ₀ a]
      rw [trial_totalMass σ₀ a hinj]
      simp [nsmul_eq_mul]

theorem trial_penalty_eq (σ₀ : Configuration (n+2)) (a : Fin (n+2) → ℕ)
    (hinj : Function.Injective (fun k => (σ₀ k,a k))) :
    RepulsivePenalty.penalty (trial σ₀ a) =
      ∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), unlikeOverlap σ₀ a p := by
  unfold RepulsivePenalty.penalty
  rw [trial_contact_sum σ₀ a hinj]
  have hm : totalMass (trial σ₀ a) ≠ 0 := by
    rw [trial_totalMass σ₀ a hinj]
    exact_mod_cast Fintype.card_ne_zero
  exact mul_div_cancel_left₀ _ hm

open HermiteBand HermiteL2

private theorem modePair_integrable (i j : ℕ) :
    Integrable (fun x : ℝ => (normalized i x * normalized j x)^2) := by
  let C := 2*Real.sqrt (2*((i+1:ℕ):ℝ))
  have hle (x : ℝ) : normalized i x ^ 2 ≤ C := by
    let k : Fin (i+1) := ⟨i,by omega⟩
    have h := Finset.single_le_sum (f := fun k : Fin (i+1) => normalized k.val x ^ 2)
      (fun j _ => sq_nonneg (normalized j.val x)) (Finset.mem_univ k)
    exact h.trans (filled_density_le (i+1) x)
  have hj : Integrable (fun x : ℝ => normalized j x ^ 2) := by
    simpa [pow_two] using (normalized_memLp j).integrable_mul (normalized_memLp j)
  apply (hj.const_mul C).mono'
    (((normalized_continuous i).mul (normalized_continuous j)).pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
  exact mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _)

theorem filled_overlap_sum (U M : ℕ) :
    (∑ i : Fin U, ∑ j : Fin M, ∫ x : ℝ, (normalized i.val x * normalized j.val x)^2) =
      ∫ x, filledDensity U x * filledDensity M x := by
  unfold filledDensity
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => by
    simpa only [mul_pow] using modePair_integrable i.val j.val))]
  simp only [mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  symm
  exact integral_finset_sum _ (fun j _ => by
    simpa only [mul_pow] using modePair_integrable i.val j.val)

theorem filling_unlikeOverlap (U M : ℕ) (e : Fin (n+2) ≃ Fin (U+M)) :
    (∑ p ∈ PairAccounting.pairIndices (Fin (n+2)),
       unlikeOverlap (fillingSpin U M ∘ e) (fillingLabel U M ∘ e) p) =
      ∫ x, filledDensity U x * filledDensity M x := by
  classical
  let f (q : Fin (U+M) × Fin (U+M)) : ℝ :=
    if fillingSpin U M q.1 = fillingSpin U M q.2 then 0 else
      ∫ x : ℝ, (normalized (fillingLabel U M q.1) x * normalized (fillingLabel U M q.2) x)^2
  let g := unlikeOverlap (fillingSpin U M ∘ e) (fillingLabel U M ∘ e)
  have hf (q : Fin (U+M) × Fin (U+M)) : f q.swap = f q := by
    simp only [f,Prod.fst_swap,Prod.snd_swap]
    by_cases h : fillingSpin U M q.1 = fillingSpin U M q.2
    · rw [if_pos h.symm,if_pos h]
    · rw [if_neg (Ne.symm h),if_neg h]
      simp only [mul_comm]
  have hg (p : Pair n) : g p.swap = g p := hf (e p.1,e p.2)
  have hd (i : Fin (n+2)) : g (i,i) = 0 := by simp [g,unlikeOverlap]
  have hperm : (∑ p : Pair n, g p) = ∑ q : Fin (U+M) × Fin (U+M), f q :=
    Fintype.sum_equiv (Equiv.prodCongr e e) g f (fun _ => rfl)
  rw [PairAccounting.sum_pair_twice g hg hd,Fintype.sum_prod_type,Fin.sum_univ_add] at hperm
  simp_rw [Fin.sum_univ_add (a:=U) (b:=M)] at hperm
  simp only [f,fillingSpin,fillingLabel,Fin.addCases_left,Fin.addCases_right,
    Bool.true_eq_false,Bool.false_eq_true,if_true,if_false,Finset.sum_const_zero,zero_add,add_zero] at hperm
  have hc :
      (∑ i : Fin M, ∑ j : Fin U, ∫ x : ℝ, (normalized i.val x * normalized j.val x)^2) =
      ∑ j : Fin U, ∑ i : Fin M, ∫ x : ℝ, (normalized j.val x * normalized i.val x)^2 := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [hc,filled_overlap_sum] at hperm
  change (∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), g p) = _
  linarith only [hperm]

end MaYang.SlaterModeWall
