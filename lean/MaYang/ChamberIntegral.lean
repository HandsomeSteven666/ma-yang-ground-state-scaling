import MaYang.PacketNorm

/-! A.e. ordered-chamber partition and integration of symmetric densities. -/
open MeasureTheory Set
open scoped BigOperators ContDiff
namespace MaYang.ChamberIntegral
open ManyBodyCoordinates FermionicSector PacketNorm
variable {N : ℕ}

def ordered (N : ℕ) : Set (Cartesian N) := {x | StrictMono x}

theorem measurableSet_ordered (N : ℕ) : MeasurableSet (ordered N) := by
  have he : ordered N = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i < j, {x | x i < x j} := by
    ext x
    simp [ordered, StrictMono]
  rw [he]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))
  exact MeasurableSet.iInter (fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))

theorem existsUnique_ordering {x : Cartesian N} (hx : Function.Injective x) :
    ∃! τ : Equiv.Perm (Fin N), permCoordinates τ x ∈ ordered N := by
  have form (ρ : Equiv.Perm (Fin N)) : permCoordinates ρ x = x ∘ ρ.symm :=
    funext (permCoordinates_apply ρ x)
  let p : Equiv.Perm (Fin N) := (Tuple.sort x).symm
  have hp : StrictMono (x ∘ p.symm) :=
    (Tuple.monotone_sort x).strictMono_iff_injective.mpr (hx.comp (Tuple.sort x).injective)
  have hp' : permCoordinates p x ∈ ordered N := by
    change StrictMono (permCoordinates p x)
    rw [form p]
    exact hp
  refine ⟨p, hp', fun τ hτ => ?_⟩
  have ht : StrictMono (x ∘ τ.symm) := form τ ▸ hτ
  have he := Tuple.unique_monotone ht.monotone hp.monotone
  have hs : τ.symm = p.symm := Equiv.ext (fun i => hx (congrFun he i))
  simpa using congrArg Equiv.symm hs

theorem ordered_sum_ae (q : Cartesian N → ℝ)
    (hqperm : ∀ τ x, q (permCoordinates τ x) = q x) :
    (fun x => ∑ τ : Equiv.Perm (Fin N),
      (ordered N).indicator q (permCoordinates τ x)) =ᵐ[volume] q := by
  classical
  filter_upwards [MaYang.ae_injective_coordinates (I := Fin N)] with x hx
  obtain ⟨p, hp, hu⟩ := existsUnique_ordering hx
  rw [Finset.sum_eq_single p]
  · rw [indicator_of_mem hp, hqperm]
  · intro b _ hb
    exact indicator_of_not_mem (fun hm => hb (hu b hm)) _
  · simp

theorem integral_ordered_mul (q : Cartesian N → ℝ)
    (hq : Integrable q volume) (hqperm : ∀ τ x, q (permCoordinates τ x) = q x) :
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (∫ x in ordered N, q x) = ∫ x, q x := by
  rw [← integral_indicator (measurableSet_ordered N),
      ← integral_perm_sum _ (hq.indicator (measurableSet_ordered N))]
  exact integral_congr_ae (ordered_sum_ae q hqperm)


noncomputable def cutoffSlater (cut : Cartesian N → ℝ) (x : Cartesian N) : ℂ :=
  (cut x * SlaterTrial.slater N x : ℝ)

theorem cutoffSlater_smooth {cut : Cartesian N → ℝ} (hc : ContDiff ℝ 1 cut) :
    ContDiff ℝ 1 (cutoffSlater cut) :=
  Complex.ofRealCLM.contDiff.comp (hc.mul (SlaterGates.slater_smooth N))

theorem cutoffSlater_permute (cut : Cartesian N → ℝ)
    (hcut : ∀ τ x, cut (permCoordinates τ x) = cut x)
    (τ : Equiv.Perm (Fin N)) (x : Cartesian N) :
    cutoffSlater cut (permCoordinates τ x) = exchangeSign τ • cutoffSlater cut x := by
  unfold cutoffSlater
  rw [hcut, SlaterTrial.slater_permute, Complex.real_smul]
  push_cast
  ring

theorem cutoffSlater_mass_permute (cut : Cartesian N → ℝ)
    (hcut : ∀ τ x, cut (permCoordinates τ x) = cut x)
    (τ : Equiv.Perm (Fin N)) (x : Cartesian N) :
    ‖cutoffSlater cut (permCoordinates τ x)‖ ^ 2 = ‖cutoffSlater cut x‖ ^ 2 := by
  have hn := signed_norm_sq τ 1 (cutoffSlater cut x)
  rw [cutoffSlater_permute cut hcut]
  simpa using hn

theorem cutoffSlater_gradient_permute (cut : Cartesian N → ℝ) (hc : ContDiff ℝ 1 cut)
    (hcut : ∀ τ x, cut (permCoordinates τ x) = cut x)
    (τ : Equiv.Perm (Fin N)) (x w : Cartesian N) :
    fderiv ℝ (cutoffSlater cut) (permCoordinates τ x) (permCoordinates τ w) =
      exchangeSign τ • fderiv ℝ (cutoffSlater cut) x w := by
  have ha := (cutoffSlater_smooth hc).differentiable (by norm_num)
  have hcomp : (fun y => cutoffSlater cut (coordinatePerm τ y)) =
      fun y => exchangeSign τ • cutoffSlater cut y := by
    funext y
    rw [coordinatePerm_eq]
    exact cutoffSlater_permute cut hcut τ y
  have h1 := (ha (coordinatePerm τ x)).hasFDerivAt.comp x
    (coordinatePerm τ).toContinuousLinearMap.hasFDerivAt
  have h2 := ((ha x).hasFDerivAt.const_smul (exchangeSign τ))
  have h := congrArg (fun f : Cartesian N → ℂ => fderiv ℝ f x w) hcomp
  change fderiv ℝ (cutoffSlater cut ∘ ⇑(coordinatePerm τ)) x w =
    fderiv ℝ (fun y => exchangeSign τ • cutoffSlater cut y) x w at h
  rw [h1.fderiv, h2.fderiv] at h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearEquiv.coe_coe, coordinatePerm_eq] using h

theorem cutoffSlater_kinetic_permute (cut : Cartesian N → ℝ) (hc : ContDiff ℝ 1 cut)
    (hcut : ∀ τ x, cut (permCoordinates τ x) = cut x)
    (τ : Equiv.Perm (Fin N)) (x : Cartesian N) :
    (∑ k : Fin N, ‖fderiv ℝ (cutoffSlater cut) (permCoordinates τ x) (Pi.single k 1)‖ ^ 2) =
      ∑ k : Fin N, ‖fderiv ℝ (cutoffSlater cut) x (Pi.single k 1)‖ ^ 2 := by
  calc
    _ = ∑ k : Fin N,
        ‖fderiv ℝ (cutoffSlater cut) (permCoordinates τ x) (Pi.single (τ k) 1)‖ ^ 2 :=
      (Fintype.sum_equiv τ _ _ (fun _ => rfl)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← coordinatePerm_single]
      rw [cutoffSlater_gradient_permute cut hc hcut]
      simpa using signed_norm_sq τ 1 (fderiv ℝ (cutoffSlater cut) x (Pi.single k 1))


open PhysicalSpin SmoothChamber SlaterGates TrappedGraphLinear SmoothTrappedTrial

theorem gatedGraph_mass_density_ae (ε : ℝ) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut) (v : Configuration N → ℝ) :
    (fun x => ∑ σ : Configuration N, ‖stateLinear N (gatedGraph ε hc hcc v σ) x‖ ^ 2)
       =ᵐ[volume] (fun x => ∑ σ : Configuration N, ‖packet (seed ε cut) v σ x‖ ^ 2) := by
  have h (σ : Configuration N) :
      (fun x => stateLinear N (gatedGraph ε hc hcc v σ) x)
        =ᵐ[volume] packet (seed ε cut) v σ :=
    packetGraph_state_ae _ (seed_smooth ε hc) (seed_compact ε hcc) v σ
  filter_upwards [ae_all_iff.2 h] with x hx
  simp_rw [hx]

theorem gatedGraph_kinetic_density_ae (ε : ℝ) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut) (v : Configuration N → ℝ) :
    (fun x => ∑ σ : Configuration N, ∑ k : Fin N,
      ‖derivativeLinear k (gatedGraph ε hc hcc v σ) x‖ ^ 2) =ᵐ[volume]
    (fun x => ∑ σ : Configuration N, ∑ k : Fin N,
      ‖fderiv ℝ (packet (seed ε cut) v σ) x (Pi.single k 1)‖ ^ 2) := by
  have h (σ : Configuration N) (k : Fin N) :
      (fun x => derivativeLinear k (gatedGraph ε hc hcc v σ) x) =ᵐ[volume]
        (fun x => fderiv ℝ (packet (seed ε cut) v σ) x (Pi.single k 1)) :=
    fromSmooth_derivative_ae (packet_smooth _ (seed_smooth ε hc) v σ)
      (packet_compact _ (seed_compact ε hcc) v σ) k
  filter_upwards [ae_all_iff.2 (fun σ => ae_all_iff.2 (h σ))] with x hx
  simp_rw [hx]

end MaYang.ChamberIntegral
