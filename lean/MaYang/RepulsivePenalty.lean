import MaYang.HardCoreGraph

/-! Uniform estimates for actual fixed-N repulsive near minimizers. -/
open Set MeasureTheory
open scoped BigOperators
namespace MaYang.RepulsivePenalty
open PhysicalSpin PhysicalLadderEnergy CartesianContactSum CartesianTraceLinear
open HardCoreGraph GatedRayleigh
variable {n : ℕ}

noncomputable def oscillator (u : Configuration (n+2) → D n) : ℝ :=
  ((1/2:ℝ) * kineticIntegral u + (1/2:ℝ) * trapIntegral u) / totalMass u

noncomputable def penalty (u : Configuration (n+2) → D n) : ℝ :=
  (∑ σ, ∑ q ∈ PairAccounting.pairIndices (Fin (n+2)), ‖traceLinear q (u σ)‖^2) /
    totalMass u

theorem oscillator_nonneg (u : Configuration (n+2) → D n) (hm : 0 < totalMass u) :
    0 ≤ oscillator u := by
  unfold oscillator
  rw [kinetic_eq_norm,trap_eq_norm]
  positivity

theorem penalty_nonneg (u : Configuration (n+2) → D n) (hm : 0 < totalMass u) :
    0 ≤ penalty u := by unfold penalty; positivity

theorem rayleigh_eq_oscillator_penalty (c : ℝ) (u : Configuration (n+2) → D n)
    (hm : 0 < totalMass u) :
    rayleigh c u = oscillator u + c * penalty u := by
  rw [rayleigh_eq_original c u hm]
  simp only [form,Finset.sum_add_distrib,← Finset.mul_sum,
    totalKinetic_eq_integral,totalTrap_eq_integral]
  unfold oscillator penalty contacts
  simp only [traceLinear_norm_sq, add_div,mul_div_assoc]

set_option maxHeartbeats 900000 in
theorem normalized_trace_sq_le_penalty (u : Configuration (n+2) → D n)
    (hm : 0 < totalMass u) (σ : Configuration (n+2)) (q : Pair n)
    (hq : q ∈ PairAccounting.pairIndices (Fin (n+2))) :
    ‖traceLinear q (u σ)‖^2 / totalMass u ≤ penalty u := by
  unfold penalty
  apply div_le_div_of_nonneg_right _ hm.le
  let A (σ : Configuration (n+2)) := ∑ j ∈ PairAccounting.pairIndices (Fin (n+2)),
    ‖traceLinear j (u σ)‖^2
  have h1 : ‖traceLinear q (u σ)‖^2 ≤ A σ :=
    Finset.single_le_sum (f := fun j => ‖traceLinear j (u σ)‖^2)
      (fun j _ => sq_nonneg ‖traceLinear j (u σ)‖) hq
  have h2 : A σ ≤ ∑ τ, A τ :=
    Finset.single_le_sum (f := A) (fun τ _ => Finset.sum_nonneg
      (fun j _ => sq_nonneg ‖traceLinear j (u τ)‖)) (Finset.mem_univ σ)
  exact h1.trans h2

theorem quotients_nonempty (n M : ℕ) (hM : 2*M ≤ n+2) (c : ℝ) :
    (quotients (n:=n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c).Nonempty := by
  obtain ⟨e,he,_⟩ := top_quotient_lt_oscillator_add n M hM c 1 zero_lt_one
  exact ⟨e,he⟩

theorem repulsive_infimum_bounds (n M : ℕ) (hM : 2*M ≤ n+2) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ sInf (quotients (n:=n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c) ∧
      sInf (quotients (n:=n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c) ≤ (n+2:ℝ)^2/2 := by
  refine ⟨le_csInf (quotients_nonempty n M hM c) ?_, top_infimum_le_oscillator n M hM c⟩
  rintro e ⟨u,_,hm,rfl⟩
  rw [rayleigh_eq_oscillator_penalty c u hm]
  exact add_nonneg (oscillator_nonneg u hm) (mul_nonneg hc (penalty_nonneg u hm))

theorem repulsive_infimum_monotone (n M : ℕ) (hM : 2*M ≤ n+2)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    sInf (quotients (n:=n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c) ≤
    sInf (quotients (n:=n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) d) := by
  apply le_csInf (quotients_nonempty n M hM d)
  rintro e ⟨u,hu,hm,rfl⟩
  have hb : BddBelow (quotients (n:=n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c) := by
    use 0
    rintro e ⟨p,_,hp,rfl⟩
    rw [rayleigh_eq_oscillator_penalty c p hp]
    exact add_nonneg (oscillator_nonneg p hp) (mul_nonneg hc (penalty_nonneg p hp))
  apply (csInf_le hb (show rayleigh c u ∈ quotients _ _ c from ⟨u,hu,hm,rfl⟩)).trans
  rw [rayleigh_eq_oscillator_penalty c u hm,rayleigh_eq_oscillator_penalty d u hm]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hcd (penalty_nonneg u hm)) _

theorem repulsive_near_minimizer (n M : ℕ) (hM : 2*M ≤ n+2)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    let J := (n+2:ℝ)/2-M
    let E := sInf (quotients (n:=n) J J c)
    ∃ u : Configuration (n+2) → D n,
      jointSector J J u ∧ 0 < totalMass u ∧
      rayleigh c u < E + δ ∧ oscillator u ≤ E + δ ∧
        penalty u ≤ (E+δ)/c := by
  dsimp only
  let J : ℝ := (n+2:ℝ)/2-M
  let Q := quotients (n:=n) J J c
  let E := sInf Q
  obtain ⟨e,he,heδ⟩ := exists_lt_of_csInf_lt
    (quotients_nonempty n M hM c) (lt_add_of_pos_right E hδ)
  obtain ⟨u,hu,hm,rfl⟩ := he
  have hsum : oscillator u + c * penalty u < E + δ :=
    (rayleigh_eq_oscillator_penalty c u hm) ▸ heδ
  refine ⟨u,hu,hm,heδ,?_,?_⟩
  · exact (le_add_of_nonneg_right (mul_nonneg hc.le (penalty_nonneg u hm))).trans hsum.le
  · apply (le_div_iff₀ hc).2
    rw [mul_comm]
    exact (le_add_of_nonneg_left (oscillator_nonneg u hm)).trans hsum.le


open TrappedGraphLinear FermionicSector SpinAlgebra

theorem states_smul (a : ℝ) (u : Configuration (n+2) → D n) :
    states (a • u) = a • states u := by
  funext σ
  exact map_smul (stateLinear (n+2)) a (u σ)

theorem sector_smul {J m : ℝ} {u : Configuration (n+2) → D n}
    (hu : jointSector J m u) (a : ℝ) : jointSector J m (a • u) := by
  rcases hu with ⟨hA,hZ,hS⟩
  have hz (w : Configuration (n+2) → CartesianWeakGraph.Ltwo (n+2)) :
      spinZ (a • w) = a • spinZ w := by
    funext σ
    exact smul_comm (weight σ) a (w σ)
  have hc (w : Configuration (n+2) → CartesianWeakGraph.Ltwo (n+2)) :
      spinCasimir (a • w) = a • spinCasimir w := by
    simp only [spinCasimir, spinRaise_smul, spinLower_smul, hz, smul_add]
  refine ⟨?_,?_,?_⟩
  · intro τ
    change exchange τ (states (a • u)) = _
    rw [states_smul]
    calc
      exchange τ (a • states u) = a • exchange τ (states u) := by
        funext σ
        exact map_smul (permPullback τ) a _
      _ = exchangeSign τ • (a • states u) := (congrArg (a • ·) (hA τ)).trans
        (smul_comm a (exchangeSign τ) _)
  · rw [states_smul,hz,hZ,smul_comm a m]
  · rw [states_smul,hc,hS,smul_comm a (J*(J+1))]

theorem totalMass_smul (a : ℝ) (u : Configuration (n+2) → D n) :
    totalMass (a • u) = a^2 * totalMass u := by
  simp only [totalMass,states_smul,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,Finset.mul_sum]

theorem oscillator_smul (a : ℝ) (ha : a ≠ 0) (u : Configuration (n+2) → D n) :
    oscillator (a • u) = oscillator u := by
  have hK : kineticIntegral (a • u) = a^2 * kineticIntegral u := by
    simp only [kinetic_eq_norm,Pi.smul_apply,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,Finset.mul_sum]
  have hT : trapIntegral (a • u) = a^2 * trapIntegral u := by
    simp only [trap_eq_norm,Pi.smul_apply,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,Finset.mul_sum]
  unfold oscillator
  rw [totalMass_smul,hK,hT]
  have he : (1/2:ℝ)*(a^2*kineticIntegral u)+(1/2:ℝ)*(a^2*trapIntegral u) =
      a^2*((1/2:ℝ)*kineticIntegral u+(1/2:ℝ)*trapIntegral u) := by ring
  rw [he, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

theorem penalty_smul (a : ℝ) (ha : a ≠ 0) (u : Configuration (n+2) → D n) :
    penalty (a • u) = penalty u := by
  unfold penalty
  simp only [totalMass_smul,Pi.smul_apply,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,← Finset.mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero _ ha)

theorem repulsive_normalized_near_minimizer (n M : ℕ) (hM : 2*M ≤ n+2)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    let J := (n+2:ℝ)/2-M
    let E := sInf (quotients (n:=n) J J c)
    ∃ u : Configuration (n+2) → D n,
      jointSector J J u ∧ totalMass u = 1 ∧
      rayleigh c u < E + δ ∧ oscillator u ≤ E + δ ∧
      ∀ σ q, q ∈ PairAccounting.pairIndices (Fin (n+2)) →
        ‖traceLinear q (u σ)‖^2 ≤ (E+δ)/c := by
  dsimp only
  obtain ⟨u,hu,hm,hR,hO,hP⟩ := repulsive_near_minimizer n M hM hc hδ
  let a := (Real.sqrt (totalMass u))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  let p := a • u
  have hp : totalMass p = 1 := by
    change totalMass (a • u) = 1
    rw [totalMass_smul]
    unfold a
    rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  have hm' : 0 < totalMass p := by rw [hp]; exact zero_lt_one
  have hO' : oscillator p = oscillator u := oscillator_smul a ha.ne' u
  have hP' : penalty p = penalty u := penalty_smul a ha.ne' u
  refine ⟨p,sector_smul hu a,hp,?_,hO'.trans_le hO,?_⟩
  · rwa [rayleigh_eq_oscillator_penalty c p hm', hO',hP',
      ← rayleigh_eq_oscillator_penalty c u hm]
  · intro σ q hq
    have H := normalized_trace_sq_le_penalty p hm' σ q hq
    rw [hp,div_one,hP'] at H
    exact H.trans hP


open Filter SlaterCutoff
open scoped Topology

/-- Bounded actual oscillator energies and vanishing physical unordered
    traces, with mass fixed to one, along a concrete unbounded repulsive
    coupling sequence. No compactness assertion is made here. -/
theorem repulsive_minimizing_packets (n M : ℕ) (hM : 2*M ≤ n+2) :
    let J := (n+2:ℝ)/2-M
    let E := (n+2:ℝ)^2/2
    ∃ u : ℕ → Configuration (n+2) → D n,
      (∀ k, jointSector J J (u k) ∧ totalMass (u k) = 1 ∧
        rayleigh (radius k) (u k) <
          sInf (quotients (n:=n) J J (radius k)) + (radius k)⁻¹ ∧
        oscillator (u k) ≤ E+1) ∧
      ∀ σ q, q ∈ PairAccounting.pairIndices (Fin (n+2)) →
        Tendsto (fun k => ‖traceLinear q (u k σ)‖) atTop (𝓝 0) := by
  dsimp only
  let J : ℝ := (n+2:ℝ)/2-M
  let E : ℝ := (n+2:ℝ)^2/2
  let infE (k : ℕ) := sInf (quotients (n:=n) J J (radius k))
  have H (k : ℕ) := repulsive_normalized_near_minimizer n M hM (radius_pos k)
    (inv_pos.mpr (radius_pos k))
  choose u hU using H
  have hB (k : ℕ) : infE k + (radius k)⁻¹ ≤ E+1 :=
    add_le_add (top_infimum_le_oscillator n M hM _) ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using radius_inverse_norm k))
  refine ⟨u,fun k => ⟨(hU k).1,(hU k).2.1,(hU k).2.2.1,
    (hU k).2.2.2.1.trans (hB k)⟩,?_⟩
  intro σ q hq
  have huSq (k : ℕ) : ‖traceLinear q (u k σ)‖^2 ≤ (E+1)*(radius k)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact ((hU k).2.2.2.2 σ q hq).trans
      (div_le_div_of_nonneg_right (hB k) (radius_pos k).le)
  have hSq : Tendsto (fun k => ‖traceLinear q (u k σ)‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) huSq
    simpa only [mul_zero] using (tendsto_const_nhds (x := E+1)).mul radius_inverse_tendsto
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  change Tendsto (fun k => Real.sqrt (‖traceLinear q (u k σ)‖^2)) atTop
    (𝓝 (Real.sqrt 0)) at h
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h

end MaYang.RepulsivePenalty
