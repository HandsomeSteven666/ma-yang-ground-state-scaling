import MaYang.CanonicalHomogeneousOrbit
import MaYang.CanonicalMultiboxDirichlet

/-! The smooth, physical, homogeneous Dirichlet infima at arbitrary length. -/
open Set Function
open scoped ContDiff BigOperators
namespace MaYang.CanonicalHomogeneousDirichlet
open ManyBodyCoordinates TrappedGraphLinear SmoothTrappedTrial CanonicalHomogeneousGraph
  CanonicalBoxLowerLift CanonicalIntervalMeasures CanonicalDirichletPush
  CanonicalDirichletWhole CanonicalBoxScaling CanonicalBoxAffine CanonicalBoxVariational
  CanonicalMultiboxDirichlet PhysicalSpin
variable {d n : ℕ}

def values (a L c : ℝ) (σ : Configuration d) : Set ℝ :=
  {E | ∃ (u : Cartesian d → ℂ) (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u),
    tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L)) ∧ blockAntisym σ u ∧
    0 < ‖stateLinear d (fromSmooth hd hc)‖^2 ∧
    E = homogeneous c (fromSmooth hd hc) / ‖stateLinear d (fromSmooth hd hc)‖^2}

noncomputable def energy (a L c : ℝ) (σ : Configuration d) : ℝ := sInf (values a L c σ)

theorem values_nonempty (a L c : ℝ) (hL : 0 < L) (σ : Configuration d) :
    (values a L c σ).Nonempty := by
  let v : Cartesian d → ℂ := CanonicalBoxTrial.trial
  let u := push a L v
  have hd : ContDiff ℝ 1 u := smooth_push a L CanonicalBoxTrial.trial_smooth
  have hc : HasCompactSupport u := compact_push a L hL CanonicalBoxTrial.trial_compact
  have hi := interior_push a L hL (d := d) CanonicalBoxTrial.trial_compact CanonicalBoxTrial.trial_interior
  have ha := antisym_push a L (CanonicalBoxTrial.trial_antisym σ)
  obtain ⟨x,_,hx⟩ := CanonicalBoxTrial.trial_nonzero_in_unit (d := d)
  have hu : u ≠ 0 := by
    intro hu
    apply hx
    have he := congrFun (push_pull a L hL v) x
    change u (affBox a L hL d x) = v x at he
    rw [hu] at he
    exact he.symm
  exact ⟨_,u,hd,hc,hi,ha,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (fromSmooth_state_ne_zero hd hc hu)),rfl⟩

theorem pull_eq_push (a L : ℝ) (hL : 0 < L) (u : Cartesian d → ℂ) :
    u ∘ affBox a L hL d = push (-(a/L)) (L⁻¹) u := by
  funext x
  unfold push
  simp only [Function.comp_apply]
  congr 1
  funext i
  rw [affBox_apply, affine_apply, div_inv_eq_mul]
  field_simp [hL.ne']
  exact mul_comm _ _

theorem interior_pull (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hi : tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L))) :
    tsupport (u ∘ affBox a L hL d) ⊆ intervalBox (fun _ => Ioo (0:ℝ) 1) := by
  have hcont : Continuous (affBox a L hL d) :=
    continuous_iff_continuousAt.mpr fun x => (affBox_derivative a L hL x).continuousAt
  have hs : tsupport (u ∘ affBox a L hL d) ⊆ (affBox a L hL d) ⁻¹' tsupport u :=
    closure_minimal (fun _ hp => subset_closure hp) (isClosed_closure.preimage hcont)
  intro x hx i him
  have hh := hi (hs hx) i him
  change affBox a L hL d x i ∈ Ioo a (a+L) at hh
  rw [affBox_apply,affine_apply] at hh
  exact ⟨(mul_pos_iff_of_pos_left hL).mp (by linarith [hh.1]),
    (mul_lt_mul_left hL).mp (by simpa only [mul_one] using (show L*x i < L by linarith [hh.2]))⟩

set_option maxHeartbeats 1500000 in
theorem dirichlet_le_value (a L c : ℝ) (hL : 0 < L) (σ : Configuration (n+2))
    {E : ℝ} (hE : E ∈ values a L c σ) : dirichletUnit (L*c) σ / L^2 ≤ E := by
  obtain ⟨u,hd,hc,hs,ha,hm,rfl⟩ := hE
  have hs' : tsupport u ⊆ intervalBox (fun _ => Icc a (a+L)) :=
    fun _ hx i hi => Ioo_subset_Icc_self (hs hx i hi)
  let v := u ∘ affBox a L hL (n+2)
  have hv : ContDiff ℝ 1 v := by
    dsimp only [v]
    rw [pull_eq_push a L hL]
    exact smooth_push _ _ hd
  have hcv : HasCompactSupport v := by
    dsimp only [v]
    rw [pull_eq_push a L hL]
    exact compact_push _ _ (inv_pos.mpr hL) hc
  have hm' : 0 < boxMass 0 1 v := by
    dsimp only [v]
    rw [mass_pull a L hL,boxMass_eq_graph hd hc a L hs']
    exact mul_pos (pow_pos (inv_pos.mpr hL) _) hm
  have hl := csInf_le (dirichletValues_bddBelow (L*c) σ)
    (show boxEnergy 0 1 (L*c) v / boxMass 0 1 v ∈ dirichletValues (L*c) σ from
      ⟨v,hv,hcv,interior_pull a L hL hs,antisym_pull a L hL ha,hm',rfl⟩)
  dsimp only [v] at hl
  rw [energy_pull a L c hL (hd.differentiable le_rfl),mass_pull a L hL,
    boxMass_eq_graph hd hc a L hs'] at hl
  have heq : (L⁻¹^(n+2)*L^2) * boxEnergy a L c u /
      (L⁻¹^(n+2) * ‖stateLinear (n+2) (fromSmooth hd hc)‖^2) =
      L^2 * (boxEnergy a L c u / ‖stateLinear (n+2) (fromSmooth hd hc)‖^2) := by
    field_simp [hL.ne',hm.ne']
  rw [heq] at hl
  rw [homogeneous_eq_box c a L hd hc hs']
  exact (div_le_iff₀ (sq_pos_of_pos hL)).mpr (by simpa only [mul_comm] using hl)

set_option maxHeartbeats 1500000 in
theorem values_bddBelow (a L c : ℝ) (hL : 0 < L) (σ : Configuration d) :
    BddBelow (values a L c σ) := by
  rcases d with _ | _ | n
  · refine ⟨0,?_⟩
    rintro _ ⟨u,hd,hc,_,_,hm,rfl⟩
    rw [homogeneous_small c (by omega)]
    apply div_nonneg _ hm.le
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · refine ⟨0,?_⟩
    rintro _ ⟨u,hd,hc,_,_,hm,rfl⟩
    rw [homogeneous_small c (by omega)]
    apply div_nonneg _ hm.le
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · exact ⟨_,fun _ h => dirichlet_le_value a L c hL σ h⟩

theorem energy_eq_unit (a L c : ℝ) (hL : 0 < L) (σ : Configuration (n+2)) :
    energy a L c σ = dirichletUnit (L*c) σ / L^2 := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨u,hd,hc,hs,ha,hm,hE⟩ :=
      physical_trial_approx a L c hL σ (mul_pos hε (sq_pos_of_pos hL))
    have hs' : tsupport u ⊆ intervalBox (fun _ => Icc a (a+L)) :=
      fun _ hx i hi => Ioo_subset_Icc_self (hs hx i hi)
    have hm' := boxMass_eq_graph hd hc a L hs' ▸ hm
    have hb := csInf_le (values_bddBelow a L c hL σ)
      (show homogeneous c (fromSmooth hd hc) / ‖stateLinear (n+2) (fromSmooth hd hc)‖^2
        ∈ values a L c σ from ⟨u,hd,hc,hs,ha,hm',rfl⟩)
    rw [homogeneous_eq_box c a L hd hc hs',← boxMass_eq_graph hd hc a L hs'] at hb
    have hh := hb.trans ((div_lt_iff₀ hm).mpr hE).le
    have hR : (dirichletUnit (L*c) σ + ε*L^2) / L^2 = dirichletUnit (L*c) σ / L^2 + ε := by
      field_simp [hL.ne']
    exact hR ▸ hh
  · exact le_csInf (values_nonempty a L c hL σ) fun _ h => dirichlet_le_value a L c hL σ h

end MaYang.CanonicalHomogeneousDirichlet
