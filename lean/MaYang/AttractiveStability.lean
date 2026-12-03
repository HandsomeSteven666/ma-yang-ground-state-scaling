import MaYang.AttractiveBlock
import MaYang.WeakRepulsiveScaling

/-! The spin-resolved attractive form bound on the weak trapped graph. -/
open Set Filter MeasureTheory
open scoped BigOperators
namespace MaYang.AttractiveStability
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear
open PhysicalSpin FermionicSector SpinSmoothDensity SmoothTrappedTrial
open AttractiveBlock RankShiftGraph CartesianContactSum CartesianTraceLinear TrappedTrace
open SpinWeights PhysicalLadderEnergy PhysicalSpinDecomposition RepulsivePenalty
open PolarizedEnergy OscillatorFreeLower HardCoreGraph GatedRayleigh

variable {n m k : ℕ}

theorem contactSq_continuous : Continuous (contactSq (n:=n)) := by
  unfold contactSq
  apply continuous_finset_sum
  intro p hp
  exact (traceCLM p (ne_of_gt (Finset.mem_filter.mp hp).2)).continuous.norm.pow 2

theorem kineticSq_continuous : Continuous (kineticSq (n:=n)) :=
  continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val))).norm.pow 2

theorem massSq_continuous : Continuous (massSq (n:=n)) :=
  (continuous_fst.comp continuous_subtype_val).norm.pow 2

set_option maxHeartbeats 1200000 in
theorem component_lower (e : Fin (m+2) ⊕ Fin (k+1) ≃ Fin (n+2))
    (q : Configuration (n+2) → D n) (hq : states q ∈ antisymmetric)
    (σ : Configuration (n+2))
    (hL : ∀ i, σ (e (.inl i))=true) (hR : ∀ j, σ (e (.inr j))=false)
    {a θ : ℝ} (ha : 0<a) (hθ : 0<θ) :
    (θ/2)*kineticSq (q σ)-a*contactSq (q σ) ≥
      -((2/3)*(k+1:ℝ)*a^2/θ+(k:ℝ)*(4*a^2/θ))*massSq (q σ) := by
  let C := (2/3)*(k+1:ℝ)*a^2/θ+(k:ℝ)*(4*a^2/θ)
  have hC : IsClosed {p : Configuration (n+2) → D n |
      -C*massSq (p σ) ≤ (θ/2)*kineticSq (p σ)-a*contactSq (p σ)} := by
    apply isClosed_le
    · exact continuous_const.mul (massSq_continuous.comp (continuous_apply σ))
    · exact (continuous_const.mul (kineticSq_continuous.comp (continuous_apply σ))).sub
        (continuous_const.mul (contactSq_continuous.comp (continuous_apply σ)))
  refine closure_minimal ?_ hC (graph_mem_closure hq)
  rintro q' ⟨f,hf,hc,hp,rfl⟩
  have h := smooth_component_lower e hp hf hc σ hL hR ha hθ hθ
  let p := (fromSmooth (hf σ) (hc σ))
  have hS : (∑ i : Fin (m+2), ‖derivativeLinear (e (.inl i)) p‖^2) +
      (∑ j : Fin (k+1), ‖derivativeLinear (e (.inr j)) p‖^2) = kineticSq p := by
    have he := Fintype.sum_equiv e
      (fun l => ‖derivativeLinear (e l) p‖^2) (fun l => ‖derivativeLinear l p‖^2) (fun _ => rfl)
    rwa [Fintype.sum_sum_type] at he
  change -C*massSq p ≤
    (θ/2)*(∑ i : Fin (m+2), ‖derivativeLinear (e (.inl i)) p‖^2) +
    (θ/2)*(∑ j : Fin (k+1), ‖derivativeLinear (e (.inr j)) p‖^2) -
    a*contactSq p at h
  change -C*massSq p ≤ (θ/2)*kineticSq p-a*contactSq p
  exact h.trans_eq (by rw [← mul_add,hS])

theorem spin_partition {N U M : ℕ} (σ : Configuration N)
    (hM : downCount σ=M) (hU : N-M=U) :
    ∃ e : Fin U ⊕ Fin M ≃ Fin N,
      (∀ i, σ (e (.inl i))=true) ∧ (∀ j, σ (e (.inr j))=false) := by
  classical
  let P (i : Fin N) : Prop := σ i=false
  have hcD : Fintype.card {i : Fin N // P i} = M := by
    rw [Fintype.card_subtype]
    exact hM
  have hcU : Fintype.card {i : Fin N // ¬P i} = U := by
    rw [Fintype.card_subtype_compl,hcD,Fintype.card_fin,hU]
  let l := (Fintype.equivFinOfCardEq hcU).symm
  let r := (Fintype.equivFinOfCardEq hcD).symm
  let e := (Equiv.sumCongr l r).trans
    ((Equiv.sumComm {i : Fin N // ¬P i} {i : Fin N // P i}).trans (Equiv.sumCompl P))
  refine ⟨e,?_,?_⟩
  · intro i
    change σ (l i).val = true
    have h := (l i).property
    cases hh : σ (l i).val
    · exact (h hh).elim
    · rfl
  · intro j
    exact (r j).property

/-- Uniform attractive stability of the genuine highest-weight state.
The exceptional two-particle sector is treated separately below. -/
theorem top_stability_large (n M : ℕ) (hN : 0<n) (hM : 0<M) (hA : 2*M≤n+2)
    (q : Configuration (n+2) → D n)
    (hq : jointSector ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) q)
    {a θ : ℝ} (ha : 0<a) (hθ : 0<θ) :
    (θ/2)*kineticIntegral q -
      a*(∑ σ, contactSq (q σ)) ≥ -((14/3)*(M:ℝ)*a^2/θ)*totalMass q := by
  let U := n+2-M
  let m := U-2
  let k := M-1
  have hU : m+2=U := by dsimp [m,U]; omega
  have hK : k+1=M := by dsimp [k]; omega
  let C : ℝ := (14/3)*(M:ℝ)*a^2/θ
  have hunit (σ : Configuration (n+2)) :
      -C*massSq (q σ) ≤ (θ/2)*kineticSq (q σ)-a*contactSq (q σ) := by
    by_cases h : downCount σ=M
    · obtain ⟨e,hL,hR⟩ := spin_partition σ (h.trans hK.symm)
        (show n+2-(k+1)=m+2 by rw [hK,hU])
      have hb := component_lower e q hq.1 σ hL hR ha hθ
      apply le_trans _ hb
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply neg_le_neg
      have hk : (k:ℝ) ≤ M := by exact_mod_cast (show k≤M by omega)
      have he : ((k:ℝ)+1) = M := by exact_mod_cast hK
      change (2/3)*(k+1:ℝ)*a^2/θ+(k:ℝ)*(4*a^2/θ) ≤ C
      rw [he]
      have H := mul_le_mul_of_nonneg_right hk (by positivity : 0≤4*a^2/θ)
      dsimp [C]
      have he' : (14/3)*(M:ℝ)*a^2/θ =
          (2/3)*(M:ℝ)*a^2/θ+(M:ℝ)*(4*a^2/θ) := by ring
      rw [he']
      exact add_le_add_left H _
    · rw [absent_component_of_downCount_ne M q hq.2.1 σ h]
      simp [massSq,kineticSq,contactSq]
  have H := Finset.sum_le_sum (s:=(Finset.univ : Finset (Configuration (n+2))))
    (fun σ _ => hunit σ)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at H
  have hm : (∑ σ, massSq (q σ)) = totalMass q := rfl
  have hk : (∑ σ, kineticSq (q σ)) = kineticIntegral q := (HardCoreGraph.kinetic_eq_norm q).symm
  rwa [hm,hk] at H

open CartesianFormComplete in
theorem two_component_stability (u : D 0) {a θ : ℝ} (ha : 0<a) (hθ : 0<θ) :
    (θ/2)*kineticSq u-a*contactSq u ≥ -((14/3)*a^2/θ)*massSq u := by
  have h := contacts_infinitesimal (Lp.memLp u.val.1) (fun i => Lp.memLp (u.val.2.1 i))
    (fun k => u.property.1 k) (ε:=θ/a) (by positivity)
  have hc : (PairAccounting.pairIndices (Fin 2)).card = 1 := by
    have h := PairAccounting.pairIndices_card (I:=Fin 2)
    simp at h
    omega
  have H : contactSq u ≤ (θ/a)*((1/2)*kineticSq u)+(3/(8*(θ/a)))*massSq u := by
    convert h using 1
    · simp [contactSq,traceLinear_norm_sq,contacts]
    · rw [kinetic_graph,mass_lp]
      norm_num [hc,massSq,kineticSq]
      rfl
  have H' := mul_le_mul_of_nonneg_left H ha.le
  have hE : a*((θ/a)*((1/2)*kineticSq u)+(3/(8*(θ/a)))*massSq u) =
      (θ/2)*kineticSq u+(3/8)*a^2/θ*massSq u := by field_simp; ring
  rw [hE] at H'
  have hP : 0 ≤ a^2/θ*massSq u := by unfold massSq; positivity
  rw [show (3/8)*a^2/θ*massSq u = (3/8)*(a^2/θ*massSq u) by ring] at H'
  rw [show -((14/3)*a^2/θ)*massSq u = -(14/3)*(a^2/θ*massSq u) by ring]
  linarith only [H',hP]

theorem top_stability (n M : ℕ) (hA : 2*M≤n+2)
    (q : Configuration (n+2) → D n)
    (hq : jointSector ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) q)
    {a θ : ℝ} (ha : 0<a) (hθ : 0<θ) :
    (θ/2)*kineticIntegral q -
      a*(∑ σ, contactSq (q σ)) ≥ -((14/3)*(M:ℝ)*a^2/θ)*totalMass q := by
  by_cases hM : M=0
  · subst M
    have hq' : jointSector ((n+2:ℝ)/2) ((n+2:ℝ)/2) q := by simpa using hq
    have z := full_polarized_zeroContact q hq'
    have hz (σ : Configuration (n+2)) : contactSq (q σ)=0 := by
      unfold contactSq
      apply Finset.sum_eq_zero
      intro p hp
      have he : traceLinear p (q σ) = 0 := by
        apply Lp.ext
        have hh := traceLinear_eq_cartesian_ae p (q σ)
        have hh' := z σ p.1 (secondIndex p)
        rw [secondIndex_spec hp] at hh'
        exact hh.trans (hh'.trans (Lp.coeFn_zero _ _ _).symm)
      rw [he]
      norm_num
    simp only [hz,Finset.sum_const_zero,mul_zero,sub_zero,Nat.cast_zero,zero_mul,zero_div,neg_zero]
    rw [HardCoreGraph.kinetic_eq_norm]
    positivity
  by_cases hN : n=0
  · subst n
    have hM' : M=1 := by omega
    subst M
    have H := Finset.sum_le_sum (s:=(Finset.univ : Finset (Configuration 2)))
      (fun σ _ => two_component_stability (q σ) ha hθ)
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at H
    have hm : (∑ σ, massSq (q σ)) = totalMass q := rfl
    have hk : (∑ σ, kineticSq (q σ)) = kineticIntegral q := (HardCoreGraph.kinetic_eq_norm q).symm
    rw [hm,hk] at H
    simpa only [Nat.cast_one,mul_one] using H
  · exact top_stability_large n M (by omega) (by omega) hA q hq ha hθ

end MaYang.AttractiveStability
