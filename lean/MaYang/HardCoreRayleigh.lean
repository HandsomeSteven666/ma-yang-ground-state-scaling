import MaYang.HardCoreLower
import MaYang.GatedRayleigh

/-! Hard-core bound in the original particle and spin form, on the wall-free test core. -/
open MeasureTheory Set Filter
open scoped BigOperators
namespace MaYang.HardCoreRayleigh
open ManyBodyCoordinates HardCoreDrift GatedRayleigh SmoothTrappedTrial
open PhysicalSpin PhysicalLadderEnergy TrappedGraphLinear PacketNorm
variable {n : ℕ}

/-- The wall-free oscillator estimate in homogeneous (unnormalized) form. -/
theorem quadratic_lower_wall_free
    {u : Configuration (n+2) → Cartesian (n+2) → ℂ}
    (hu : ∀ σ, ContDiff ℝ 1 (u σ)) (hc : ∀ σ, HasCompactSupport (u σ))
    (hs : ∀ σ x, x ∈ tsupport (u σ) → Function.Injective x) :
    let w := fun σ => fromSmooth (hu σ) (hc σ)
    ((n+2 : ℕ) : ℝ)^2 * massIntegral w ≤ kineticIntegral w + trapIntegral w := by
  let w : Configuration (n+2) → D n := fun σ => fromSmooth (hu σ) (hc σ)
  have hsat : ∀ᵐ x : Cartesian (n+2) ∂volume, ∀ σ,
      stateLinear (n+2) (w σ) x = u σ x :=
    ae_all_iff.mpr (fun σ => fromSmooth_state_ae (hu σ) (hc σ))
  have hdat : ∀ᵐ x : Cartesian (n+2) ∂volume, ∀ σ i,
      derivativeLinear i (w σ) x = fderiv ℝ (u σ) x (Pi.single i 1) :=
    ae_all_iff.mpr (fun σ => ae_all_iff.mpr (fun i => fromSmooth_derivative_ae (hu σ) (hc σ) i))
  let K (x : Cartesian (n+2)) := ∑ σ, ∑ i, ‖derivativeLinear i (w σ) x‖ ^ 2
  let M (x : Cartesian (n+2)) := ∑ σ, ‖stateLinear (n+2) (w σ) x‖ ^ 2
  let V (x : Cartesian (n+2)) := trapWeight x * M x
  have hK : Integrable K :=
    integrable_finset_sum _ fun σ _ => integrable_finset_sum _ fun i _ =>
      (Lp.memLp (derivativeLinear i (w σ))).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hM : Integrable M :=
    integrable_finset_sum _ fun σ _ =>
      (Lp.memLp (stateLinear (n+2) (w σ))).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hV : Integrable V := by
    have hB : Integrable (fun x => ∑ σ, ∑ i, ‖multiplierLinear i (w σ) x‖ ^ 2) :=
      integrable_finset_sum _ fun σ _ => integrable_finset_sum _ fun i _ =>
        (Lp.memLp (multiplierLinear i (w σ))).integrable_norm_pow (by norm_num : 2 ≠ 0)
    apply hB.congr
    have he : ∀ᵐ x : Cartesian (n+2) ∂volume, ∀ σ i,
        multiplierLinear i (w σ) x = x i • stateLinear (n+2) (w σ) x :=
      ae_all_iff.mpr (fun σ => ae_all_iff.mpr (fun i => (w σ).property.2 i))
    filter_upwards [he] with x hx
    simp only [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, V, M, trapWeight,
      Finset.mul_sum, Finset.sum_mul]
  have ha : (fun x => ∑ σ, hardCoreExcess (u σ) x) =ᵐ[volume]
      (fun x => K x + V x - ((n+2 : ℕ) : ℝ)^2 * M x) := by
    filter_upwards [hsat,hdat] with x h1 h2
    simp only [hardCoreExcess,K,V,M,trapWeight,h1,h2,Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  have hl := smooth_spin_hardCore_lower (m := n+1) hu hc hs
  let d : ℝ := ((n+2 : ℕ) : ℝ)^2
  have hi : (∫ x, K x + V x - d * M x) =
      (∫ x, K x) + (∫ x, V x) - d * (∫ x, M x) := calc
    _ = (∫ x, K x + V x) - (∫ x, d * M x) :=
      integral_sub (f := fun x => K x + V x) (g := fun x => d * M x)
        (hK.add hV) (hM.const_mul d)
    _ = _ := by rw [integral_add hK hV, integral_const_mul]
  rw [integral_congr_ae ha] at hl
  change 0 ≤ ∫ x, K x + V x - d * M x at hl
  rw [hi] at hl
  change 0 ≤ kineticIntegral w + trapIntegral w -
    ((n+2 : ℕ) : ℝ)^2 * massIntegral w at hl
  change ((n+2 : ℕ) : ℝ)^2 * massIntegral w ≤ kineticIntegral w + trapIntegral w
  linarith

/-- In the original weak trapped graph, any nonzero compact C¹ spin packet
    supported away from coincidences has Rayleigh energy at least N²/2. -/
theorem rayleigh_lower_wall_free (c : ℝ)
    {u : Configuration (n+2) → Cartesian (n+2) → ℂ}
    (hu : ∀ σ, ContDiff ℝ 1 (u σ)) (hc : ∀ σ, HasCompactSupport (u σ))
    (hs : ∀ σ x, x ∈ tsupport (u σ) → Function.Injective x)
    (hm : 0 < totalMass (fun σ => fromSmooth (hu σ) (hc σ))) :
    ((n+2 : ℕ) : ℝ)^2 / 2 ≤ rayleigh c (fun σ => fromSmooth (hu σ) (hc σ)) := by
  let w : Configuration (n+2) → D n := fun σ => fromSmooth (hu σ) (hc σ)
  have hz : ∀ σ p, p ∈ PairAccounting.pairIndices (Fin (n+2)) →
      CartesianTraceLinear.traceLinear p (w σ) = 0 := by
    intro σ p hp
    apply fromSmooth_trace_zero (hu σ) (hc σ) _ p hp
    intro q hq x hx
    by_contra hne
    exact hq (hs σ x (subset_closure (show x ∈ Function.support (u σ) from hne)) hx)
  have hl := quadratic_lower_wall_free hu hc hs
  change ((n+2 : ℕ) : ℝ)^2 * massIntegral w ≤ kineticIntegral w + trapIntegral w at hl
  change ((n+2 : ℕ) : ℝ)^2 / 2 ≤ rayleigh c w
  change 0 < totalMass w at hm
  have hMp : 0 < massIntegral w := (totalMass_eq_integral w) ▸ hm
  rw [rayleigh_eq_integrals_of_trace_zero c w hm hz, le_div_iff₀ hMp]
  nlinarith

end MaYang.HardCoreRayleigh
