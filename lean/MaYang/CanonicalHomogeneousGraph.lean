import MaYang.CanonicalGeneralTwoBox
import MaYang.CanonicalMultiboxTrial

/-! Exact homogeneous form on compactly supported graph trials. -/
open Set Function
open scoped ContDiff BigOperators
namespace MaYang.CanonicalHomogeneousGraph
open ManyBodyCoordinates TrappedGraphLinear SmoothTrappedTrial CanonicalTensorTrial
  CanonicalTensorEnergy CanonicalGeneralTwoBox CanonicalIntervalMeasures
  CanonicalDirichletWhole CanonicalBoxScaling
variable {m k N d n : ℕ}

noncomputable def trap (v : trappedSubmodule d) : ℝ :=
  1/2 * ∑ i : Fin d, ‖multiplierLinear i v‖^2

noncomputable def kinetic (v : trappedSubmodule d) : ℝ :=
  1/2 * ∑ i : Fin d, ‖derivativeLinear i v‖^2

noncomputable def homogeneous (c : ℝ) (v : trappedSubmodule d) : ℝ := blockForm c v - trap v

theorem oneBody_split (v : trappedSubmodule d) : oneBody v = kinetic v + trap v := by
  unfold oneBody kinetic trap
  rw [Finset.sum_add_distrib, mul_add]

theorem homogeneous_components (c : ℝ) (v : trappedSubmodule (n+2)) :
    homogeneous c v = kinetic v + c * contactsGraph v := by
  simp only [homogeneous,blockForm,formGraph_components,oneBody_split]
  ring

theorem homogeneous_small (c : ℝ) {d : ℕ} (hd : d ≤ 1) (v : trappedSubmodule d) :
    homogeneous c v = kinetic v := by
  rcases d with _ | _ | d
  · simp only [homogeneous,blockForm,oneBody_split,add_sub_cancel_right]
  · simp only [homogeneous,blockForm,oneBody_split,add_sub_cancel_right]
  · omega

theorem homogeneous_eq_box (c a L : ℝ) {u : Cartesian (n+2) → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hI : tsupport u ⊆ intervalBox (fun _ => Icc a (a+L))) :
    homogeneous c (fromSmooth hd hc) = boxEnergy a L c u := by
  rw [homogeneous_components, boxEnergy, boxKinetic_eq_graph hd hc a L hI,
    boxContact_eq_graph hd hc a L hI]
  rfl

theorem tensor_trap (e : Fin m ⊕ Fin k ≃ Fin N)
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) :
    trap (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) =
      trap (fromSmooth hu hcu) * ‖stateLinear k (fromSmooth hv hcv)‖^2 +
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * trap (fromSmooth hv hcv) := by
  unfold trap
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp_rw [tensor_graph_multiplier_left e hu hv hcu hcv,
    tensor_graph_multiplier_right e hu hv hcu hcv, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem tensor_homogeneous (e : Fin m ⊕ Fin k ≃ Fin N)
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ) :
    homogeneous c (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) =
      homogeneous c (fromSmooth hu hcu) * ‖stateLinear k (fromSmooth hv hcv)‖^2 +
      ‖stateLinear m (fromSmooth hu hcu)‖^2 * homogeneous c (fromSmooth hv hcv) := by
  unfold homogeneous
  rw [tensor_blockForm_all e el er hu hv hcu hcv hI hJ hIJ c, tensor_trap e hu hv hcu hcv]
  ring

theorem tensor_homogeneous_quotient (e : Fin m ⊕ Fin k ≃ Fin N)
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    {u : Cartesian m → ℂ} {v : Cartesian k → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    {I J : Set ℝ} (hI : tsupport u ⊆ intervalBox (fun _ => I))
    (hJ : tsupport v ⊆ intervalBox (fun _ => J)) (hIJ : Disjoint I J) (c : ℝ)
    (hm : 0 < ‖stateLinear m (fromSmooth hu hcu)‖^2)
    (hk : 0 < ‖stateLinear k (fromSmooth hv hcv)‖^2) :
    homogeneous c (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv)) /
        ‖stateLinear N (fromSmooth (tensor_diff e hu hv) (tensor_compact e hcu hcv))‖^2 =
      homogeneous c (fromSmooth hu hcu) / ‖stateLinear m (fromSmooth hu hcu)‖^2 +
      homogeneous c (fromSmooth hv hcv) / ‖stateLinear k (fromSmooth hv hcv)‖^2 := by
  rw [tensor_homogeneous e el er hu hv hcu hcv hI hJ hIJ c,
    tensor_graph_mass e hu hv hcu hcv]
  field_simp [hm.ne',hk.ne']
  ring

end MaYang.CanonicalHomogeneousGraph
