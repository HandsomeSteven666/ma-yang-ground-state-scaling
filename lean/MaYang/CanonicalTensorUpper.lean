import MaYang.CanonicalTensorEnergy
import MaYang.CanonicalTensorSpin

/-! Two separated boxes as one trial in the original fixed-spin infimum. -/
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalTensorUpper
open ManyBodyCoordinates SmoothTrappedTrial TrappedGraphLinear
  CanonicalIntervalMeasures CanonicalTensorTrial CanonicalTensorEnergy CanonicalTensorSpin
  CartesianContactSum PhysicalSpin FermionicSector CanonicalOrbitTrial
variable {m k n : ℕ}

theorem pairwise_blockInterval {I J : Set ℝ} (hIJ : Disjoint I J) :
    Pairwise fun a b => Disjoint (blockInterval I J a) (blockInterval I J b) := by
  intro a b h
  cases a <;> cases b
  · contradiction
  · exact hIJ
  · exact hIJ.symm
  · contradiction

theorem original_spin_two_box_upper (M : ℕ) (hM : 2*M ≤ n+2)
    (e : Fin (m+2) ⊕ Fin (k+2) ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    (σ : Configuration (n+2))
    (hσ : weight σ = (n+2:ℝ)/2-(M:ℝ))
    {u : Cartesian (m+2) → ℂ} {v : Cartesian (k+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hl : ∀ i j, i ≠ j → σ (e (.inl i)) = σ (e (.inl j)) →
      ∀ x, u (permCoordinates (Equiv.swap i j) x) = -u x)
    (hr : ∀ i j, i ≠ j → σ (e (.inr i)) = σ (e (.inr j)) →
      ∀ y, v (permCoordinates (Equiv.swap i j) y) = -v y)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ)
    (hm : 0 < ‖stateLinear (m+2) (fromSmooth hu hcu)‖^2)
    (hk : 0 < ‖stateLinear (k+2) (fromSmooth hv hcv)‖^2) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) ≤
      formGraph c (fromSmooth hu hcu) / ‖stateLinear (m+2) (fromSmooth hu hcu)‖^2 +
      formGraph c (fromSmooth hv hcv) / ‖stateLinear (k+2) (fromSmooth hv hcv)‖^2 := by
  have hT : 0 < ‖stateLinear (n+2)
      (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 := by
    rw [tensor_graph_mass e hu hv hcu hcv]
    exact mul_pos hm hk
  have H := original_spin_infimum_le_supported_trial n M hM σ (blockOf e) hσ
    (tensor_diff e hu hv) (tensor_compact e hcu hcv) (tensor_support_blockOf e hI hJ)
    (pairwise_blockInterval hIJ) (tensor_internal_swap e σ hl hr) c hT
  rw [formGraph_quotient_eq_shifted c _ hT,
    tensor_formGraph_quotient e el er hu hv hcu hcv hI hJ hIJ c hm hk] at H
  exact H

end MaYang.CanonicalTensorUpper
