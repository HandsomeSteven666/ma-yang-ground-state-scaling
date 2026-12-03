import MaYang.ChamberPacket

/-! Compact smooth chamber seed superposition in the physical graph. -/
open MeasureTheory Filter Set
open scoped ContDiff BigOperators
namespace MaYang.SmoothChamber
open ManyBodyCoordinates PhysicalSpin FermionicSector SmoothTrappedTrial TrappedGraphLinear
variable {N : ℕ}

private noncomputable def permCL (τ : Equiv.Perm (Fin N)) : Cartesian N ≃L[ℝ] Cartesian N :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) τ

private theorem permCL_eq (τ : Equiv.Perm (Fin N)) : ⇑(permCL τ) = permCoordinates τ := rfl

noncomputable def packet (A : Cartesian N → ℂ) (v : Configuration N → ℝ) (σ : Configuration N)
    (x : Cartesian N) : ℂ :=
  ∑ τ : Equiv.Perm (Fin N), (exchangeSign τ * v (σ ∘ τ.symm)) • A (permCoordinates τ x)

theorem packet_antisym (A : Cartesian N → ℂ) (v : Configuration N → ℝ) (τ : Equiv.Perm (Fin N))
    (σ : Configuration N) (x : Cartesian N) :
    packet A v (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ • packet A v σ x := by
  unfold packet
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro π
  change (exchangeSign π * v ((σ ∘ τ.symm) ∘ π.symm)) •
      A (permCoordinates π (permCoordinates τ x)) =
    exchangeSign τ • ((exchangeSign (π*τ) * v (σ ∘ (π*τ).symm)) •
      A (permCoordinates (π*τ) x))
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

theorem packet_highest (A : Cartesian N → ℂ) (J : ℝ) (v : Configuration N → ℝ) (hv : v ∈ highestWeight J)
    (x : Cartesian N) : (fun σ => packet A v σ x) ∈ highestWeight J := by
  refine ⟨?_,?_⟩
  · funext σ
    change weight σ • packet A v σ x = J • packet A v σ x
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
    change (∑ i, if σ i then packet A v (Function.update σ i false) x else 0) = 0
    have hsum (i : Fin N) : (if σ i then packet A v (Function.update σ i false) x else 0) =
        ∑ τ : Equiv.Perm (Fin N), (exchangeSign τ *
          (if σ i then v ((Function.update σ i false) ∘ τ.symm) else 0)) •
            A (permCoordinates τ x) := by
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

theorem packet_compact (A : Cartesian N → ℂ) (hA : HasCompactSupport A)
    (v : Configuration N → ℝ) (σ : Configuration N) :
    HasCompactSupport (packet A v σ) := by
  classical
  let V (τ : Equiv.Perm (Fin N)) (x : Cartesian N) :=
    (exchangeSign τ * v (σ ∘ τ.symm)) • A (permCoordinates τ x)
  have hV (τ : Equiv.Perm (Fin N)) : HasCompactSupport (V τ) := by
    have hC := hA
    have hP := hC.comp_isClosedEmbedding ((permCL τ).toHomeomorph.isClosedEmbedding)
    change HasCompactSupport (A ∘ ⇑(permCL τ)) at hP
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

theorem packet_zero_collision (A : Cartesian N → ℂ)
    (hA : ∀ {i j : Fin N}, i ≠ j → ∀ x : Cartesian N, x i = x j → A x = 0)
    (v : Configuration N → ℝ) (σ : Configuration N)
    {i j : Fin N} (hij : i ≠ j) (x : Cartesian N) (hx : x i = x j) :
    packet A v σ x = 0 := by
  unfold packet
  apply Finset.sum_eq_zero
  intro τ _
  have hh : permCoordinates τ x (τ i) = permCoordinates τ x (τ j) := by
    rw [permCoordinates_apply,permCoordinates_apply,τ.symm_apply_apply,τ.symm_apply_apply]
    exact hx
  rw [hA (fun he => hij (τ.injective he)) _ hh,smul_zero]


open CartesianWeakGraph PhysicalLadderEnergy PhysicalSpinDecomposition

theorem packet_smooth (A : Cartesian N → ℂ) (hA : ContDiff ℝ 1 A)
    (v : Configuration N → ℝ) (σ : Configuration N) : ContDiff ℝ 1 (packet A v σ) := by
  unfold packet
  apply ContDiff.sum
  intro τ _
  rw [← permCL_eq]
  exact (hA.comp (permCL τ).toContinuousLinearMap.contDiff).const_smul _

noncomputable def packetGraph (A : Cartesian N → ℂ) (hA : ContDiff ℝ 1 A)
    (hAc : HasCompactSupport A) (v : Configuration N → ℝ) (σ : Configuration N) :
    trappedSubmodule N := fromSmooth (packet_smooth A hA v σ) (packet_compact A hAc v σ)

theorem packetGraph_state_ae (A : Cartesian N → ℂ) (hA : ContDiff ℝ 1 A)
    (hAc : HasCompactSupport A) (v : Configuration N → ℝ) (σ : Configuration N) :
    (⇑(stateLinear N (packetGraph A hA hAc v σ)) : Cartesian N → ℂ) =ᵐ[volume] packet A v σ :=
  fromSmooth_state_ae (packet_smooth A hA v σ) (packet_compact A hAc v σ)

theorem packet_trace_zero {n : ℕ} (A : Cartesian (n+2) → ℂ) (hA : ContDiff ℝ 1 A)
    (hAc : HasCompactSupport A)
    (hWall : ∀ {i j : Fin (n+2)}, i ≠ j → ∀ x : Cartesian (n+2), x i = x j → A x = 0)
    (v : Configuration (n+2) → ℝ) (σ : Configuration (n+2))
    (p : CartesianContactSum.Pair n) (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    CartesianTraceLinear.traceLinear p (packetGraph A hA hAc v σ) = 0 := by
  exact fromSmooth_trace_zero (packet_smooth A hA v σ) (packet_compact A hAc v σ)
    (fun k hk x hx => packet_zero_collision A hWall v σ hk x hx) p hp

theorem packetGraph_fermionic (A : Cartesian N → ℂ) (hA : ContDiff ℝ 1 A)
    (hAc : HasCompactSupport A) (v : Configuration N → ℝ) :
    (fun σ => stateLinear N (packetGraph A hA hAc v σ)) ∈ antisymmetric := by
  intro τ
  funext σ
  apply Lp.ext
  let u := fun σ => stateLinear N (packetGraph A hA hAc v σ)
  have ha := exchange_apply_ae τ u σ
  have hmp : MeasurePreserving (permCoordinates τ) :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ
  have hb := hmp.quasiMeasurePreserving.ae_eq_comp (packetGraph_state_ae A hA hAc v (σ ∘ τ.symm))
  filter_upwards [ha,hb,Lp.coeFn_smul (exchangeSign τ) (u σ),packetGraph_state_ae A hA hAc v σ]
    with x h1 h2 h3 h4
  change exchange τ u σ x = (exchangeSign τ • u σ) x
  rw [h1,h3,Pi.smul_apply,h4]
  rw [← funext (permCoordinates_apply τ x)]
  change u (σ ∘ τ.symm) (permCoordinates τ x) = packet A v (σ ∘ τ.symm) (permCoordinates τ x) at h2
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

theorem packetGraph_highest (A₀ : Cartesian N → ℂ) (hA : ContDiff ℝ 1 A₀)
    (hAc : HasCompactSupport A₀) (J : ℝ) (v : Configuration N → ℝ) (hv : v ∈ highestWeight J) :
    (fun σ => stateLinear N (packetGraph A₀ hA hAc v σ)) ∈ highestWeight J := by
  let u := fun σ => stateLinear N (packetGraph A₀ hA hAc v σ)
  refine ⟨?_,?_⟩
  · funext σ
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (weight σ) (u σ),Lp.coeFn_smul J (u σ),
      packetGraph_state_ae A₀ hA hAc v σ] with x h1 h2 h3
    change (weight σ • u σ) x = (J • u σ) x
    rw [h1,h2,Pi.smul_apply,Pi.smul_apply]
    change u σ x = packet A₀ v σ x at h3
    rw [h3]
    exact congrFun (packet_highest A₀ J v hv x).1 σ
  · funext σ
    apply Lp.ext
    let A (i : Fin N) := if σ i then u (Function.update σ i false) else 0
    have hA (i : Fin N) : (⇑(A i) : Cartesian N → ℂ) =ᵐ[volume]
        (fun x => if σ i then packet A₀ v (Function.update σ i false) x else 0) := by
      cases hi : σ i
      · simpa [A,hi] using (Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian N)))
      · simpa [A,hi,u] using packetGraph_state_ae A₀ hA hAc v (Function.update σ i false)
    have hh := ae_all_iff.2 hA
    filter_upwards [coe_sum_ae Finset.univ A,hh,Lp.coeFn_zero ℂ 2
      (volume : Measure (Cartesian N))] with x h1 h2 h3
    change (↑(∑ i, A i) : Cartesian N → ℂ) x = (0 : Ltwo N) x
    rw [h1,h3]
    simp only [h2]
    exact congrFun (packet_highest A₀ J v hv x).2 σ


end MaYang.SmoothChamber
