import MaYang.SmoothChamber
import MaYang.SlaterTrial
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Fin.Tuple.Sort

/-! Concrete strict-chamber gates for the truncated oscillator determinant. -/
open MeasureTheory Set
open scoped ContDiff BigOperators
namespace MaYang.SlaterGates
open ManyBodyCoordinates PhysicalSpin CartesianWeakGraph FermionicSector
variable {N : ℕ}

private theorem smooth_prod {ι : Type*} (s : Finset ι) (F : ι → Cartesian N → ℝ)
    (h : ∀ i ∈ s, ContDiff ℝ 1 (F i)) :
    ContDiff ℝ 1 (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).mul
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

noncomputable def gate (ε : ℝ) (x : Cartesian N) : ℝ :=
  ∏ p : Fin N × Fin N, if p.1 < p.2 then
    Real.smoothTransition ((x p.2 - x p.1) / ε - 1) else 1

theorem gate_smooth (ε : ℝ) : ContDiff ℝ 1 (gate (N := N) ε) := by
  unfold gate
  apply smooth_prod
  intro p _
  split
  · exact Real.smoothTransition.contDiff.comp (((contDiff_apply ℝ ℝ p.2).sub
      (contDiff_apply ℝ ℝ p.1)).div_const ε |>.sub contDiff_const)
  · exact contDiff_const

theorem gate_nonneg (ε : ℝ) (x : Cartesian N) : 0 ≤ gate ε x := by
  apply Finset.prod_nonneg
  intro p _
  split
  · exact Real.smoothTransition.nonneg _
  · norm_num

theorem gate_le_one (ε : ℝ) (x : Cartesian N) : gate ε x ≤ 1 := by
  apply Finset.prod_le_one
  · intro p _
    split
    · exact Real.smoothTransition.nonneg _
    · norm_num
  · intro p _
    split
    · exact Real.smoothTransition.le_one _
    · norm_num

theorem gate_zero_of_gap {ε : ℝ} (hε : 0 < ε) {x : Cartesian N} {i j : Fin N}
    (hij : i < j) (hgap : x j - x i ≤ ε) : gate ε x = 0 := by
  unfold gate
  apply Finset.prod_eq_zero (i := (i,j)) (Finset.mem_univ _)
  rw [if_pos hij]
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hε).2 (by linarith)))

theorem gate_one_of_gaps {ε : ℝ} (hε : 0 < ε) {x : Cartesian N}
    (hgap : ∀ i j, i < j → 2*ε ≤ x j - x i) : gate ε x = 1 := by
  apply Finset.prod_eq_one
  intro p _
  split
  · apply Real.smoothTransition.one_of_one_le
    have h : 2 ≤ (x p.2 - x p.1) / ε := (le_div_iff₀ hε).2 (hgap _ _ ‹_›)
    linarith
  · rfl

theorem gate_nonzero_strictMono {ε : ℝ} (hε : 0 < ε) {x : Cartesian N}
    (h : gate ε x ≠ 0) : StrictMono x := by
  intro i j hij
  by_contra! hnot
  exact h (gate_zero_of_gap hε hij (by linarith))

theorem gate_single_perm {ε : ℝ} (hε : 0 < ε) {x : Cartesian N}
    {π τ : Equiv.Perm (Fin N)} (hπ : gate ε (permCoordinates π x) ≠ 0)
    (hτ : gate ε (permCoordinates τ x) ≠ 0) : π = τ := by
  have eq (ρ : Equiv.Perm (Fin N)) : permCoordinates ρ x = x ∘ ρ.symm :=
    funext (permCoordinates_apply ρ x)
  have a : StrictMono (x ∘ π.symm) := eq π ▸ gate_nonzero_strictMono hε hπ
  have b : StrictMono (x ∘ τ.symm) := eq τ ▸ gate_nonzero_strictMono hε hτ
  have hx : Function.Injective x := by
    intro i j hij
    exact π.injective (a.injective (show (x ∘ π.symm) (π i) = (x ∘ π.symm) (π j) from by simpa))
  have h := Tuple.unique_monotone a.monotone b.monotone
  have hst : π.symm = τ.symm := Equiv.ext (fun i => hx (congrFun h i))
  simpa using congrArg Equiv.symm hst

theorem slater_smooth (N : ℕ) : ContDiff ℝ 1 (SlaterTrial.slater N) := by
  rw [SlaterTrial.slater_eq_sum]
  apply ContDiff.sum
  intro τ _
  apply ContDiff.mul contDiff_const
  unfold HermiteProduct.productMode
  apply smooth_prod
  intro i _
  have hn : ContDiff ℝ 1 (HermiteL2.normalized (SlaterTrial.labels τ i)) :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (HermiteL2.normalized_hasDeriv _ x).differentiableAt,
      HermiteL2.normalized_deriv_continuous _⟩
  exact hn.comp (contDiff_apply ℝ ℝ i)

noncomputable def seed (ε : ℝ) (cut : Cartesian N → ℝ) (x : Cartesian N) : ℂ :=
  (cut x * gate ε x * SlaterTrial.slater N x : ℝ)

theorem seed_smooth (ε : ℝ) {cut : Cartesian N → ℝ} (hc : ContDiff ℝ 1 cut) :
    ContDiff ℝ 1 (seed ε cut) :=
  Complex.ofRealCLM.contDiff.comp ((hc.mul (gate_smooth ε)).mul (slater_smooth N))

theorem seed_compact (ε : ℝ) {cut : Cartesian N → ℝ} (hc : HasCompactSupport cut) :
    HasCompactSupport (seed ε cut) := by
  have h : HasCompactSupport (fun x => cut x * gate ε x * SlaterTrial.slater N x) :=
    (hc.mul_right (f' := gate ε)).mul_right (f' := SlaterTrial.slater N)
  exact h.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)

theorem seed_zero_collision (ε : ℝ) (cut : Cartesian N → ℝ) {i j : Fin N} (hij : i ≠ j)
    (x : Cartesian N) (hx : x i = x j) : seed ε cut x = 0 := by
  simp [seed,SlaterTrial.slater_zero_on_wall hij x hx]


theorem seed_single_perm {ε : ℝ} (hε : 0 < ε) (cut : Cartesian N → ℝ) (x : Cartesian N)
    (π : Equiv.Perm (Fin N)) (hπ : gate ε (permCoordinates π x) ≠ 0)
    (v : Configuration N → ℝ) (σ : Configuration N) :
    SmoothChamber.packet (seed ε cut) v σ x =
      (exchangeSign π * v (σ ∘ π.symm)) • seed ε cut (permCoordinates π x) := by
  unfold SmoothChamber.packet
  apply Finset.sum_eq_single π
  · intro τ _ hτ
    have hz : gate ε (permCoordinates τ x) = 0 := by
      by_contra ht
      exact hτ (gate_single_perm hε ht hπ)
    simp [seed, hz]
  · simp

open TrappedGraphLinear PhysicalLadderEnergy

noncomputable def gatedGraph (ε : ℝ) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut) (v : Configuration N → ℝ)
    (σ : Configuration N) : trappedSubmodule N :=
  SmoothChamber.packetGraph (seed ε cut) (seed_smooth ε hc) (seed_compact ε hcc) v σ

theorem gatedGraph_fermionic (ε : ℝ) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut) (v : Configuration N → ℝ) :
    (fun σ => stateLinear N (gatedGraph ε hc hcc v σ)) ∈ antisymmetric :=
  SmoothChamber.packetGraph_fermionic _ _ _ _

theorem gatedGraph_highest (ε J : ℝ) {cut : Cartesian N → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut) (v : Configuration N → ℝ)
    (hv : v ∈ highestWeight J) :
    (fun σ => stateLinear N (gatedGraph ε hc hcc v σ)) ∈ highestWeight J :=
  SmoothChamber.packetGraph_highest _ _ _ _ _ hv

theorem gatedGraph_contact_zero {n : ℕ} (ε : ℝ) {cut : Cartesian (n+2) → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut) (v : Configuration (n+2) → ℝ)
    (σ : Configuration (n+2)) (p : CartesianContactSum.Pair n)
    (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    CartesianTraceLinear.traceLinear p (gatedGraph ε hc hcc v σ) = 0 :=
  SmoothChamber.packet_trace_zero _ _ _ (fun hij x hx =>
    seed_zero_collision ε cut hij x hx) _ _ _ hp


open SpectatorProjection in
theorem gatedGraph_ordered_trace_zero {n : ℕ} (ε : ℝ) {cut : Cartesian (n+2) → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut) (v : Configuration (n+2) → ℝ)
    (σ : Configuration (n+2)) (i : Fin (n+2)) (j : Fin (n+1)) :
    cartesianTrace i j (gatedGraph ε hc hcc v σ).val.1
      (fun x => (1/2:ℝ) • ((gatedGraph ε hc hcc v σ).val.2.1 i x -
        (gatedGraph ε hc hcc v σ).val.2.1 (i.succAbove j) x)) =ᵐ[volume] 0 := by
  unfold gatedGraph SmoothChamber.packetGraph
  apply SmoothTrappedTrial.fromSmooth_ordered_trace_zero
  exact SmoothChamber.packet_zero_collision _ (fun hij x hx =>
    seed_zero_collision ε cut hij x hx) v σ (Fin.succAbove_ne _ _).symm

end MaYang.SlaterGates
