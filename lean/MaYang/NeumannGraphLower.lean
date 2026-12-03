import MaYang.NeumannSmoothLower
import MaYang.BoundedLtwoWeight
import MaYang.HardCoreGraph
import MaYang.SpinSmoothDensity

/-! Localized box energies on the original weak Cartesian graph. -/
open Filter Set MeasureTheory
open scoped BigOperators Topology
namespace MaYang.NeumannGraphLower
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear
  NeumannGatedLower NeumannCosineSeed NeumannSmoothLower SmoothTrappedTrial
  RankShiftSmoothIntegrable BoundedLtwoWeight

private def cube (L : ℝ) (n : ℕ) : Set (Cartesian n) :=
  (Set.univ : Set (Fin n)).pi fun _ => Icc 0 L

private noncomputable def boxWeight (L : ℝ) (n : ℕ) (x : Cartesian n) : ℝ :=
  (cube L n).indicator (fun _ => (1:ℝ)) x

private theorem cube_measurable (L : ℝ) (n : ℕ) : MeasurableSet (cube L n) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

private theorem boxWeight_measurable (L : ℝ) (n : ℕ) : Measurable (boxWeight L n) :=
  measurable_const.indicator (cube_measurable L n)

private theorem boxWeight_abs_le (L : ℝ) (n : ℕ) (x : Cartesian n) :
    |boxWeight L n x| ≤ 1 := by
  by_cases hx : x ∈ cube L n <;> simp [boxWeight, hx]

/-- The actual restricted L² energy of a Cartesian graph component. -/
noncomputable def boxMass {n : ℕ} (L : ℝ) (u : Ltwo n) : ℝ :=
  ∫ x, ‖u x‖^2 ∂boxVolume L n

theorem boxMass_continuous {n : ℕ} (L : ℝ) : Continuous (boxMass (n := n) L) := by
  have H (u : Ltwo n) : boxMass L u =
      ‖weightCLM (boxWeight_measurable L n) zero_le_one (boxWeight_abs_le L n) u‖^2 := by
    rw [weightCLM_norm_sq, boxMass, boxVolume_eq_restrict]
    change (∫ x in cube L n, ‖u x‖^2) = _
    rw [← integral_indicator (cube_measurable L n)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ cube L n <;> simp [boxWeight, hx]
  rw [show boxMass (n := n) L = _ from funext H]
  exact (weightCLM _ _ _).continuous.norm.pow 2

def inequalitySet {n : ℕ} (L : ℝ) : Set (trappedSubmodule n) :=
    {q |
      NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) n *
        boxMass L (stateLinear n q) ≤
        (1/2:ℝ) * ∑ i, boxMass L (derivativeLinear i q)}

theorem box_formula_closed {n : ℕ} (L : ℝ) : IsClosed (inequalitySet (n := n) L) := by
  have hM : Continuous (fun q : trappedSubmodule n => boxMass L (stateLinear n q)) :=
    (boxMass_continuous L).comp (continuous_fst.comp continuous_subtype_val)
  have hK (i : Fin n) : Continuous (fun q : trappedSubmodule n => boxMass L (derivativeLinear i q)) :=
    (boxMass_continuous L).comp ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  exact isClosed_le (continuous_const.mul hM)
    (continuous_const.mul (continuous_finset_sum _ (fun i _ => hK i)))

/-- Identify the localization on a representative from the physical smooth
graph, without altering either the form or the measure by a boundary rule. -/
theorem box_fromSmooth_lower {n : ℕ} {L : ℝ} (hL : 0 < L)
    {u : Cartesian (n+2) → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hwalls : ∀ (i j : Fin (n+2)), i ≠ j → ∀ x, x i = x j → u x = 0) :
    NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) (n+2) *
      boxMass L (stateLinear (n+2) (fromSmooth hu hc)) ≤
      (1/2:ℝ) * ∑ i, boxMass L (derivativeLinear i (fromSmooth hu hc)) := by
  have hm : boxVolume L (n+2) ≤ volume := by
    rw [boxVolume_eq_restrict]
    exact Measure.restrict_le_self
  have to_box {a b : Cartesian (n+2) → ℂ} (h : a =ᵐ[volume] b) :
      (∫ x, ‖a x‖^2 ∂boxVolume L (n+2)) = ∫ x, ‖b x‖^2 ∂boxVolume L (n+2) := by
    have H : a =ᵐ[boxVolume L (n+2)] b := ae_mono hm h
    exact integral_congr_ae (H.mono (fun _ hz => congrArg (fun z : ℂ => ‖z‖^2) hz))
  rw [show boxMass L (stateLinear (n+2) (fromSmooth hu hc)) =
      ∫ x, ‖u x‖^2 ∂boxVolume L (n+2) from to_box (fromSmooth_state_ae hu hc)]
  simp_rw [show ∀ i : Fin (n+2), boxMass L (derivativeLinear i (fromSmooth hu hc)) =
      ∫ x, ‖partialAt u i x‖^2 ∂boxVolume L (n+2) from
        fun i => to_box (fromSmooth_derivative_ae hu hc i)]
  exact smooth_kinetic_lower hL hu hc hwalls

open PhysicalSpin PhysicalLadderEnergy FermionicSector

/-- The fully polarized component of the real fermionic weak graph obeys the
free box bound. The ambient packet may have other spin components. -/
theorem sameSpin_component_lower {n : ℕ} {L : ℝ} (hL : 0 < L)
    {p : Configuration (n+2) → trappedSubmodule (n+2)}
    (hp : (fun σ => (p σ).val.1) ∈ antisymmetric)
    (σ : Configuration (n+2)) (hs : ∀ i j, σ i=σ j) :
    NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) (n+2) *
      boxMass L (stateLinear (n+2) (p σ)) ≤
      (1/2:ℝ) * ∑ i, boxMass L (derivativeLinear i (p σ)) := by
  have K := SpinSmoothDensity.graph_mem_closure hp
  have hC : IsClosed {q : Configuration (n+2) → trappedSubmodule (n+2) |
      NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) (n+2) *
        boxMass L (stateLinear (n+2) (q σ)) ≤
        (1/2:ℝ) * ∑ i, boxMass L (derivativeLinear i (q σ))} := by
    change IsClosed ((fun q : Configuration (n+2) → trappedSubmodule (n+2) => q σ) ⁻¹'
      inequalitySet (n := n+2) L)
    exact (box_formula_closed (n := n+2) L).preimage (continuous_apply σ)
  refine closure_minimal ?_ hC K
  rintro q ⟨f, hf, hc, ha, rfl⟩
  exact box_fromSmooth_lower hL (hf σ) (hc σ)
    (fun i j hij x hx => SpinSmoothDensity.point_same_spin_wall_zero ha σ i j hij (hs i j) x hx)

/-- A component of the actual physical zero-contact weak graph also obeys the
same local box energy without assuming it has only one spin species. -/
theorem zeroContact_component_lower {n : ℕ} {L J : ℝ} (hL : 0 < L)
    {p : Configuration (n+2) → D n} (hp : p ∈ physicalGraph (n+2) J)
    (hz : HardCoreGraph.zeroContact p) (σ : Configuration (n+2)) :
    NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) (n+2) *
      boxMass L (stateLinear (n+2) (p σ)) ≤
      (1/2:ℝ) * ∑ i, boxMass L (derivativeLinear i (p σ)) := by
  have K := SmoothGraphCore.zeroContact_mem_closure_smoothWallFree J hp hz
  have hC : IsClosed {q : Configuration (n+2) → trappedSubmodule (n+2) |
      NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) (n+2) *
        boxMass L (stateLinear (n+2) (q σ)) ≤
        (1/2:ℝ) * ∑ i, boxMass L (derivativeLinear i (q σ))} := by
    change IsClosed ((fun q : Configuration (n+2) → trappedSubmodule (n+2) => q σ) ⁻¹'
      inequalitySet (n := n+2) L)
    exact (box_formula_closed (n := n+2) L).preimage (continuous_apply σ)
  refine closure_minimal ?_ hC K
  rintro q ⟨f, hf, hc, ha, rfl⟩
  apply box_fromSmooth_lower hL (hf σ) (hc σ)
  intro i j hij x hx
  by_contra h
  exact hij (ha σ x (subset_closure h) hx)

end MaYang.NeumannGraphLower
