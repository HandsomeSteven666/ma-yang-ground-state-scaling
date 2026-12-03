import MaYang.CartesianFormComplete

/-! Finite spin-half components and their highest-weight constraints.
No equivalence to the full fixed-Casimir variational problem is asserted yet. -/

open Filter
open scoped BigOperators Topology
namespace MaYang.PhysicalSpin

abbrev Configuration (N : ℕ) := Fin N → Bool

/-- True is spin up, false spin down, in units where ℏ = 1. -/
noncomputable def weight {N : ℕ} (σ : Configuration N) : ℝ :=
  ∑ i, if σ i then (1/2 : ℝ) else -(1/2 : ℝ)

variable {N : ℕ} {H : Type*} [AddCommGroup H] [Module ℝ H]

noncomputable def spinZ (u : Configuration N → H) : Configuration N → H :=
  fun σ => weight σ • u σ

/-- Component convention: a destination up at site i receives its
coefficient from the source with down at site i. -/
def spinRaise (u : Configuration N → H) : Configuration N → H :=
  fun σ => ∑ i, if σ i then u (Function.update σ i false) else 0

def spinLower (u : Configuration N → H) : Configuration N → H :=
  fun σ => ∑ i, if σ i then 0 else u (Function.update σ i true)

noncomputable def spinCasimir (u : Configuration N → H) : Configuration N → H :=
  spinLower (spinRaise u) + spinZ (spinZ u) + spinZ u

def highestWeight (J : ℝ) : Set (Configuration N → H) :=
  {u | spinZ u = J • u ∧ spinRaise u = 0}

section Continuity
variable [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousConstSMul ℝ H]

omit [IsTopologicalAddGroup H] in
theorem spinZ_continuous : Continuous (spinZ : (Configuration N → H) → Configuration N → H) := by
  apply continuous_pi
  intro σ
  exact (continuous_apply σ).const_smul (weight σ)

omit [Module ℝ H] [ContinuousConstSMul ℝ H] in
theorem spinRaise_continuous : Continuous (spinRaise : (Configuration N → H) → Configuration N → H) := by
  apply continuous_pi
  intro σ
  apply continuous_finset_sum
  intro i _
  by_cases h : σ i = true
  · simpa [h] using (continuous_apply (Function.update σ i false) :
      Continuous (fun u : Configuration N → H => u (Function.update σ i false)))
  · simpa [h] using (continuous_const : Continuous (fun _ : Configuration N → H => (0 : H)))

theorem highestWeight_closed [T2Space H] (J : ℝ) : IsClosed (highestWeight (N := N) (H := H) J) :=
  (isClosed_eq spinZ_continuous (continuous_id.const_smul J)).inter
    (isClosed_eq spinRaise_continuous continuous_const)

end Continuity

theorem highestWeight_casimir (J : ℝ) {u : Configuration N → H}
    (hu : u ∈ highestWeight J) : spinCasimir u = (J * (J+1)) • u := by
  have hz : spinZ u = J • u := hu.1
  have hr : spinRaise u = 0 := hu.2
  have hl : spinLower (0 : Configuration N → H) = 0 := by
    funext σ
    simp [spinLower]
  rw [spinCasimir,hr,hl,zero_add]
  have hh : spinZ (J • u) = J • spinZ u := by
    funext σ
    simp only [spinZ, Pi.smul_apply]
    exact smul_comm (weight σ) J (u σ)
  calc
    spinZ (spinZ u) + spinZ u = J • (J • u) + J • u := by
      calc
        _ = spinZ (J • u) + spinZ u := congrArg (fun w => spinZ w + spinZ u) hz
        _ = _ := by rw [hh,hz]
    _ = _ := by rw [smul_smul, ← add_smul, mul_add, mul_one]

open CartesianWeakGraph CartesianFormComplete

/-- Highest-weight equations on the L² state itself, prior to imposing
simultaneous exchange of position and spin. -/
def highestWeightGraph (N : ℕ) (J : ℝ) : Set (Configuration N → trappedGraph N) :=
  {u | (fun σ => (u σ).val.1) ∈ highestWeight (H := Ltwo N) J}

theorem highestWeightGraph_closed (N : ℕ) (J : ℝ) :
    IsClosed (highestWeightGraph N J) := by
  apply (highestWeight_closed (N := N) (H := Ltwo N) J).preimage
  exact continuous_pi (fun σ => (continuous_fst.comp continuous_subtype_val).comp
    (continuous_apply σ))

theorem highestWeight_shifted_cauchy {n : ℕ} (J c : ℝ)
    (f : ℕ → Configuration (n+2) → trappedGraph (n+2))
    (hW : ∀ i, f i ∈ highestWeightGraph (n+2) J)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
      (∑ k, shifted c ((f i k).val - (f j k).val)) < ε) :
    ∃ p ∈ highestWeightGraph (n+2) J, Tendsto f atTop (𝓝 p) ∧
      Tendsto (fun i => ∑ k, shifted c ((f i k).val - (p k).val)) atTop (𝓝 0) := by
  obtain ⟨p,hp,hQ⟩ := finite_component_shifted_cauchy c f hf
  exact ⟨p,(highestWeightGraph_closed (n+2) J).mem_of_tendsto hp
    (Eventually.of_forall hW),hp,hQ⟩

end MaYang.PhysicalSpin
