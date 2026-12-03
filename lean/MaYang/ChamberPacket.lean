import MaYang.SpinTrial
import MaYang.SmoothTrappedTrial
import MaYang.PhysicalSpinDecomposition
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! Construction of a smooth antisymmetric spin trial from a chamber bump. -/
open MeasureTheory Filter Set
open scoped ContDiff BigOperators
namespace MaYang.ChamberPacket
open ManyBodyCoordinates PhysicalSpin FermionicSector SmoothTrappedTrial TrappedGraphLinear
variable {N : ℕ}

noncomputable def center (N : ℕ) : Cartesian N := fun i => 3 * (i.val : ℝ)

noncomputable def bump (N : ℕ) : ContDiffBump (center N) where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def spatial (N : ℕ) (x : Cartesian N) : ℂ := (bump N x : ℝ)

theorem spatial_center (N : ℕ) : spatial N (center N) = 1 := by
  unfold spatial
  rw [(bump N).one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [bump]))]
  simp

private theorem permCoordinates_near_center {τ : Equiv.Perm (Fin N)} (ht : τ ≠ 1) :
    1 ≤ dist (permCoordinates τ (center N)) (center N) := by
  obtain ⟨i,hi⟩ : ∃ i, τ.symm i ≠ i := by
    by_contra! h
    apply ht
    have hs : τ.symm = 1 := Equiv.ext h
    simpa using congrArg Equiv.symm hs
  have hnorm : ‖permCoordinates τ (center N) i - center N i‖ ≤
      dist (permCoordinates τ (center N)) (center N) := by
    rw [dist_eq_norm]
    exact norm_le_pi_norm (permCoordinates τ (center N) - center N) i
  have hh : 1 ≤ ‖permCoordinates τ (center N) i - center N i‖ := by
    rw [permCoordinates_apply,center,center,Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hi with h | h
    · have h' : ((τ.symm i).val : ℝ) + 1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (i.val : ℝ) + 1 ≤ (τ.symm i).val := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonneg (by linarith)]
      linarith
  exact hh.trans hnorm

theorem spatial_perm_center_zero {τ : Equiv.Perm (Fin N)} (ht : τ ≠ 1) :
    spatial N (permCoordinates τ (center N)) = 0 := by
  have h := permCoordinates_near_center ht
  have hmem : permCoordinates τ (center N) ∉ Function.support (bump N) := by
    rw [(bump N).support_eq]
    exact fun hB => (not_lt_of_ge h) hB
  have hz := not_ne_iff.mp hmem
  simp [spatial,hz]

private noncomputable def permCL (τ : Equiv.Perm (Fin N)) : Cartesian N ≃L[ℝ] Cartesian N :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) τ

private theorem permCL_eq (τ : Equiv.Perm (Fin N)) : ⇑(permCL τ) = permCoordinates τ := rfl

noncomputable def packet (v : Configuration N → ℝ) (σ : Configuration N)
    (x : Cartesian N) : ℂ :=
  ∑ τ : Equiv.Perm (Fin N), (exchangeSign τ * v (σ ∘ τ.symm)) • spatial N (permCoordinates τ x)

theorem packet_smooth (v : Configuration N → ℝ) (σ : Configuration N) :
    ContDiff ℝ 1 (packet v σ) := by
  unfold packet
  apply ContDiff.sum
  intro τ _
  rw [← permCL_eq]
  exact ((Complex.ofRealCLM.contDiff.comp (bump N).contDiff).comp
    (permCL τ).toContinuousLinearMap.contDiff).const_smul _

theorem packet_compact (v : Configuration N → ℝ) (σ : Configuration N) :
    HasCompactSupport (packet v σ) := by
  classical
  let V (τ : Equiv.Perm (Fin N)) (x : Cartesian N) :=
    (exchangeSign τ * v (σ ∘ τ.symm)) • spatial N (permCoordinates τ x)
  have hV (τ : Equiv.Perm (Fin N)) : HasCompactSupport (V τ) := by
    have hC : HasCompactSupport (spatial N) :=
      (ContDiffBump.hasCompactSupport (bump N)).comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
    have hP := hC.comp_isClosedEmbedding ((permCL τ).toHomeomorph.isClosedEmbedding)
    change HasCompactSupport (spatial N ∘ ⇑(permCL τ)) at hP
    rw [permCL_eq] at hP
    exact hP.smul_left (f := fun _ : Cartesian N => exchangeSign τ * v (σ ∘ τ.symm))
  have hs (s : Finset (Equiv.Perm (Fin N))) : HasCompactSupport (fun x => ∑ τ ∈ s, V τ x) := by
    induction s using Finset.induction_on with
    | empty =>
      change HasCompactSupport (fun x => ∑ τ ∈ (∅ : Finset (Equiv.Perm (Fin N))), V τ x)
      simpa only [Finset.sum_empty] using (HasCompactSupport.zero : HasCompactSupport (0 : Cartesian N → ℂ))
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi,Pi.add_apply] using (hV i).add ih
  exact hs Finset.univ

theorem packet_center (v : Configuration N → ℝ) (σ : Configuration N) :
    packet v σ (center N) = (v σ : ℂ) := by
  unfold packet
  rw [Finset.sum_eq_single 1]
  · have hp : permCoordinates (1 : Equiv.Perm (Fin N)) (center N) = center N := by
      funext i
      rw [permCoordinates_apply]
      rfl
    rw [hp,spatial_center]
    simp [exchangeSign,Complex.real_smul]
  · intro τ _ hτ
    rw [spatial_perm_center_zero hτ,smul_zero]
  · simp

theorem packet_antisym (v : Configuration N → ℝ) (τ : Equiv.Perm (Fin N))
    (σ : Configuration N) (x : Cartesian N) :
    packet v (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ • packet v σ x := by
  unfold packet
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro π
  change (exchangeSign π * v ((σ ∘ τ.symm) ∘ π.symm)) •
      spatial N (permCoordinates π (permCoordinates τ x)) =
    exchangeSign τ • ((exchangeSign (π*τ) * v (σ ∘ (π*τ).symm)) •
      spatial N (permCoordinates (π*τ) x))
  have hσ : (σ ∘ τ.symm) ∘ π.symm = σ ∘ (π*τ).symm := rfl
  have hx : permCoordinates π (permCoordinates τ x) = permCoordinates (π*τ) x := by
    funext i
    simp only [permCoordinates_apply]
    rfl
  have hs : exchangeSign (π*τ) = exchangeSign π * exchangeSign τ := by
    unfold exchangeSign
    rw [Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]
  have hτ : exchangeSign τ * exchangeSign τ = 1 := by
    rcases Int.units_eq_one_or τ.sign with h | h <;> norm_num [exchangeSign,h]
  rw [hσ,hx,smul_smul,hs]
  congr 1
  linear_combination - exchangeSign π * v (σ ∘ (π*τ).symm) * hτ

theorem packet_highest (J : ℝ) (v : Configuration N → ℝ) (hv : v ∈ highestWeight J)
    (x : Cartesian N) : (fun σ => packet v σ x) ∈ highestWeight J := by
  refine ⟨?_,?_⟩
  · funext σ
    change weight σ • packet v σ x = J • packet v σ x
    simp only [packet,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    have h := congrFun hv.1 (σ ∘ τ.symm)
    change weight (σ ∘ τ.symm) * v (σ ∘ τ.symm) = J * v (σ ∘ τ.symm) at h
    rw [SpinExchange.perm_weight] at h
    simp only [smul_smul]
    congr 1
    linear_combination exchangeSign τ * h
  · funext σ
    change (∑ i, if σ i then packet v (Function.update σ i false) x else 0) = 0
    have hsum (i : Fin N) : (if σ i then packet v (Function.update σ i false) x else 0) =
        ∑ τ : Equiv.Perm (Fin N), (exchangeSign τ *
          (if σ i then v ((Function.update σ i false) ∘ τ.symm) else 0)) •
            spatial N (permCoordinates τ x) := by
      cases hi : σ i <;> simp [packet,hi]
    simp_rw [hsum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro τ _
    rw [← Finset.sum_smul,← Finset.mul_sum]
    have hV : (∑ i, if σ i then v ((Function.update σ i false) ∘ τ.symm) else 0) = 0 := by
      have hv0 := congrFun hv.2 (σ ∘ τ.symm)
      change (∑ i, if σ (τ.symm i) then v (Function.update (σ ∘ τ.symm) i false) else 0) = 0 at hv0
      refine Eq.trans ?_ hv0
      apply Fintype.sum_equiv τ
      intro i
      simp only [Equiv.symm_apply_apply,SpinExchange.perm_update]
    rw [hV,mul_zero,zero_smul]

open CartesianWeakGraph PhysicalLadderEnergy PhysicalSpinDecomposition

noncomputable def packetGraph (v : Configuration N → ℝ) (σ : Configuration N) :
    trappedSubmodule N :=
  fromSmooth (packet_smooth v σ) (packet_compact v σ)

theorem packetGraph_state_ae (v : Configuration N → ℝ) (σ : Configuration N) :
    (⇑(stateLinear N (packetGraph v σ)) : Cartesian N → ℂ) =ᵐ[volume] packet v σ :=
  fromSmooth_state_ae (packet_smooth v σ) (packet_compact v σ)

theorem packetGraph_fermionic (v : Configuration N → ℝ) :
    (fun σ => stateLinear N (packetGraph v σ)) ∈ antisymmetric := by
  intro τ
  funext σ
  apply Lp.ext
  let u := fun σ => stateLinear N (packetGraph v σ)
  have ha := exchange_apply_ae τ u σ
  have hmp : MeasurePreserving (permCoordinates τ) :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ
  have hb := hmp.quasiMeasurePreserving.ae_eq_comp (packetGraph_state_ae v (σ ∘ τ.symm))
  filter_upwards [ha,hb,Lp.coeFn_smul (exchangeSign τ) (u σ),packetGraph_state_ae v σ]
    with x h1 h2 h3 h4
  change exchange τ u σ x = (exchangeSign τ • u σ) x
  rw [h1,h3,Pi.smul_apply,h4]
  rw [← funext (permCoordinates_apply τ x)]
  change u (σ ∘ τ.symm) (permCoordinates τ x) = packet v (σ ∘ τ.symm) (permCoordinates τ x) at h2
  rw [h2,packet_antisym]

private theorem coe_sum_ae {I : Type*} (s : Finset I) (u : I → Ltwo N) :
    (⇑(∑ i ∈ s, u i) : Cartesian N → ℂ) =ᵐ[volume] fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian N)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j),ih] with x h₁ h₂
    simpa only [Pi.add_apply,h₂] using h₁

theorem packetGraph_highest (J : ℝ) (v : Configuration N → ℝ) (hv : v ∈ highestWeight J) :
    (fun σ => stateLinear N (packetGraph v σ)) ∈ highestWeight J := by
  let u := fun σ => stateLinear N (packetGraph v σ)
  refine ⟨?_,?_⟩
  · funext σ
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (weight σ) (u σ),Lp.coeFn_smul J (u σ),
      packetGraph_state_ae v σ] with x h1 h2 h3
    change (weight σ • u σ) x = (J • u σ) x
    rw [h1,h2,Pi.smul_apply,Pi.smul_apply]
    change u σ x = packet v σ x at h3
    rw [h3]
    exact congrFun (packet_highest J v hv x).1 σ
  · funext σ
    apply Lp.ext
    let A (i : Fin N) := if σ i then u (Function.update σ i false) else 0
    have hA (i : Fin N) : (⇑(A i) : Cartesian N → ℂ) =ᵐ[volume]
        (fun x => if σ i then packet v (Function.update σ i false) x else 0) := by
      cases hi : σ i
      · simpa [A,hi] using (Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian N)))
      · simpa [A,hi,u] using packetGraph_state_ae v (Function.update σ i false)
    have hh := ae_all_iff.2 hA
    filter_upwards [coe_sum_ae Finset.univ A,hh,Lp.coeFn_zero ℂ 2
      (volume : Measure (Cartesian N))] with x h1 h2 h3
    change (↑(∑ i, A i) : Cartesian N → ℂ) x = (0 : Ltwo N) x
    rw [h1,h3]
    simp only [h2]
    exact congrFun (packet_highest J v hv x).2 σ

theorem nonempty_top_quotients (n M : ℕ) (c : ℝ) (hM : 2*M ≤ n+2) :
    (quotients (n := n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c).Nonempty := by
  obtain ⟨v,hv,hn⟩ := SpinTrial.physical_spin_exists (n+2) M hM
  let u := packetGraph v
  refine ⟨rayleigh c u,u,?_,?_,rfl⟩
  · apply (top_sector_iff _ u).2
    push_cast at hv
    exact ⟨packetGraph_fermionic v,packetGraph_highest _ v hv⟩
  · obtain ⟨σ,hs⟩ : ∃ σ, v σ ≠ 0 := by
      by_contra hNo
      apply hn
      funext j
      by_contra h0
      exact hNo ⟨j,h0⟩
    have hP : packet v σ ≠ 0 := by
      intro he
      have hz := congrFun he (center (n+2))
      rw [packet_center] at hz
      exact hs (Complex.ofReal_eq_zero.mp hz)
    have hQ : states u σ ≠ 0 :=
      fromSmooth_state_ne_zero (packet_smooth v σ) (packet_compact v σ) hP
    have hnorm := norm_pos_iff.mpr hQ
    exact (sq_pos_of_pos hnorm).trans_le
      (Finset.single_le_sum (f := fun τ => ‖states u τ‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ σ))

theorem physical_spin_infima_eq (n M : ℕ) (c : ℝ) (hM : 2*M ≤ n+2) :
    sInf (fullQuotients (n := n) ((n+2:ℝ)/2-M) c) =
      sInf (quotients (n := n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c) := by
  refine full_top_infimum _ c M ?_ rfl (nonempty_top_quotients n M c hM)
  have h : (2:ℝ)*M ≤ (n+2:ℝ) := by exact_mod_cast hM
  linarith

theorem spatial_zero_collision {i j : Fin N} (hij : i ≠ j) (x : Cartesian N)
    (hx : x i = x j) : spatial N x = 0 := by
  have hm : x ∉ Function.support (bump N) := by
    rw [(bump N).support_eq]
    intro h
    have ht : ‖x-center N‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm,bump] using h
    have hi0 : ‖(x-center N) i‖ < 1 := (norm_le_pi_norm (x-center N) i).trans_lt ht
    have hj0 : ‖(x-center N) j‖ < 1 := (norm_le_pi_norm (x-center N) j).trans_lt ht
    change ‖x i - center N i‖ < 1 at hi0
    change ‖x j - center N j‖ < 1 at hj0
    rw [Real.norm_eq_abs,abs_lt] at hi0 hj0
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
      simp only [center] at hi0 hj0
      linarith only [hi0.2,hj0.1,hx,h']
    · have h' : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
      simp only [center] at hi0 hj0
      linarith only [hi0.1,hj0.2,hx,h']
  have he := not_ne_iff.mp hm
  simp [spatial,he]

theorem packet_zero_collision (v : Configuration N → ℝ) (σ : Configuration N)
    {i j : Fin N} (hij : i ≠ j) (x : Cartesian N) (hx : x i = x j) :
    packet v σ x = 0 := by
  unfold packet
  apply Finset.sum_eq_zero
  intro τ _
  have hh : permCoordinates τ x (τ i) = permCoordinates τ x (τ j) := by
    rw [permCoordinates_apply,permCoordinates_apply,τ.symm_apply_apply,τ.symm_apply_apply]
    exact hx
  rw [spatial_zero_collision (fun he => hij (τ.injective he)) _ hh,smul_zero]

theorem packet_trace_zero {n : ℕ} (v : Configuration (n+2) → ℝ) (σ : Configuration (n+2))
    (p : CartesianContactSum.Pair n) (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    CartesianTraceLinear.traceLinear p (packetGraph v σ) = 0 := by
  exact fromSmooth_trace_zero (packet_smooth v σ) (packet_compact v σ)
    (fun k hk x hx => packet_zero_collision v σ hk x hx) p hp

theorem packet_rayleigh_coupling_independent {n : ℕ}
    (v : Configuration (n+2) → ℝ) (c d : ℝ) (h : 0 < totalMass (packetGraph v)) :
    rayleigh c (packetGraph v) = rayleigh d (packetGraph v) := by
  have hz (σ : Configuration (n+2)) :
      CartesianContactSum.contacts (packetGraph v σ).val.1
        (fun k => ⇑((packetGraph v σ).val.2.1 k)) = 0 := by
    unfold CartesianContactSum.contacts
    apply Finset.sum_eq_zero
    intro p hp
    rw [← CartesianTraceLinear.traceLinear_norm_sq p (packetGraph v σ),
      packet_trace_zero v σ p hp, norm_zero, zero_pow (by norm_num)]
  rw [rayleigh_eq_original c (packetGraph v) h,rayleigh_eq_original d (packetGraph v) h]
  simp only [CartesianContactSum.form,hz,mul_zero,add_zero]

end MaYang.ChamberPacket
