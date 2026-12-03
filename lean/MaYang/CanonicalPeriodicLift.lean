import MaYang.CanonicalHomogeneousDirichlet
import MaYang.CanonicalBoxScaling
import Mathlib.Algebra.BigOperators.Finprod

/-! Lattice periodization of smooth trials supported strictly inside a cell.
The local finite-sum proof treats the seam as an ordinary neighborhood. -/
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
namespace MaYang.CanonicalPeriodicLift
open ManyBodyCoordinates CanonicalIntervalMeasures FermionicSector CanonicalBoxLowerLift
  CanonicalBoxScaling CanonicalBoxAffine CanonicalDirichletWhole CanonicalBoxStability
  CanonicalHomogeneousGraph TrappedGraphLinear SmoothTrappedTrial PhysicalSpin
  RankShiftSmoothIntegrable PairAccounting WallPermutation CanonicalCellPartition
variable {d : ℕ}

noncomputable def lattice (L : ℝ) (k : Fin d → ℤ) (x : Cartesian d) : Cartesian d :=
  x + fun i => L * (k i : ℝ)

noncomputable def lift (L : ℝ) (u : Cartesian d → ℂ) (x : Cartesian d) : ℂ :=
  ∑ᶠ k : Fin d → ℤ, u (lattice L k x)

private theorem smooth_lattice (L : ℝ) (k : Fin d → ℤ) : ContDiff ℝ 1 (lattice L k) :=
  contDiff_id.add contDiff_const

theorem local_finite (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hu : tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L))) (x : Cartesian d) :
    ∃ S : Finset (Fin d → ℤ), ∀ᶠ y in 𝓝 x,
      support (fun k => u (lattice L k y)) ⊆ ↑S := by
  classical
  obtain ⟨M,hM⟩ := exists_nat_gt ((|a|+L+‖x‖+1)/L)
  let K : Set (Fin d → ℤ) := univ.pi (fun _ => Icc (-(M : ℤ)) (M : ℤ))
  have hK : K.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine ⟨hK.toFinset, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy k hk
  change k ∈ hK.toFinset
  rw [Set.Finite.mem_toFinset]
  intro i _
  have hz := hu (subset_closure hk) i (mem_univ _)
  change a < y i + L * (k i : ℝ) ∧ y i + L * (k i : ℝ) < a+L at hz
  have hv : |y i - x i| < 1 := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y x i).trans_lt (Metric.mem_ball.mp hy)
  have hx : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using dist_le_pi_dist x (0 : Cartesian d) i
  have hB : |a|+L+‖x‖+1 < (M : ℝ)*L := (div_lt_iff₀ hL).mp hM
  have hv1 := (abs_lt.mp hv).1
  have hv2 := (abs_lt.mp hv).2
  have ha1 := neg_abs_le a
  have ha2 := le_abs_self a
  have hx1 := (abs_le.mp hx).1
  have hx2 := (abs_le.mp hx).2
  have hpos : (k i : ℝ) < (M : ℝ) := by
    apply (mul_lt_mul_right hL).mp
    linarith [hz.2]
  have hneg : -(M : ℝ) < (k i : ℝ) := by
    apply (mul_lt_mul_right hL).mp
    linarith [hz.1]
  exact ⟨by exact_mod_cast hneg.le, by exact_mod_cast hpos.le⟩

theorem smooth_lift (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u)
    (hu : tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L))) :
    ContDiff ℝ 1 (lift L u) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨S,hS⟩ := local_finite a L hL hu x
  apply (ContDiff.sum (s := S) (fun k _ => hd.comp (smooth_lattice L k))).contDiffAt.congr_of_eventuallyEq
  filter_upwards [hS] with y hy
  exact finsum_eq_sum_of_support_subset _ hy

theorem periodic_lift (L : ℝ) (u : Cartesian d → ℂ) (k : Fin d → ℤ) (x : Cartesian d) :
    lift L u (lattice L k x) = lift L u x := by
  have he (j : Fin d → ℤ) : lattice L j (lattice L k x) = lattice L (j+k) x := by
    funext i
    change x i + L * (k i : ℝ) + L * (j i : ℝ) = x i + L * ((j i + k i : ℤ) : ℝ)
    push_cast
    ring
  unfold lift
  simp_rw [he]
  exact finsum_comp_equiv (Equiv.addRight k) (f := fun j => u (lattice L j x))

private theorem not_tsupport_shift (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hu : tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L)))
    {x : Cartesian d} (hx : x ∈ intervalBox (fun _ => Icc a (a+L)))
    {k : Fin d → ℤ} (hk : k ≠ 0) : lattice L k x ∉ tsupport u := by
  intro h
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! hc
    exact hk (funext hc)
  have hb := hx i (mem_univ _)
  change a ≤ x i ∧ x i ≤ a+L at hb
  have hz := hu h i (mem_univ _)
  change a < x i + L * (k i : ℝ) ∧ x i + L * (k i : ℝ) < a+L at hz
  rcases lt_or_gt_of_ne hi with h | h
  · have h' : (k i : ℝ) ≤ -1 := by exact_mod_cast (show k i ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left h' hL.le, hz.1, hb.2]
  · have h' : (1 : ℝ) ≤ k i := by exact_mod_cast (show 1 ≤ k i by omega)
    linarith [mul_le_mul_of_nonneg_left h' hL.le, hz.2, hb.1]

theorem lift_eventuallyEq (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hu : tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L)))
    {x : Cartesian d} (hx : x ∈ intervalBox (fun _ => Icc a (a+L))) :
    lift L u =ᶠ[𝓝 x] u := by
  classical
  obtain ⟨S,hS⟩ := local_finite a L hL hu x
  have hs : ∀ᶠ y in 𝓝 x, ∀ k : S, (k : Fin d → ℤ) ≠ 0 → u (lattice L k y) = 0 := by
    rw [eventually_all]
    intro k
    by_cases hk : (k : Fin d → ℤ) = 0
    · exact Eventually.of_forall (fun _ hn => (hn hk).elim)
    have hmem := not_tsupport_shift a L hL hu hx hk
    have H : (tsupport u)ᶜ ∈ 𝓝 (lattice L k x) :=
      isClosed_closure.isOpen_compl.mem_nhds hmem
    filter_upwards [(smooth_lattice L k).continuous.continuousAt.preimage_mem_nhds H] with y hy _
    by_contra hc
    exact hy (subset_closure hc)
  filter_upwards [hS,hs] with y hy hz
  unfold lift
  rw [finsum_eq_single _ 0]
  · congr 1
    funext i
    simp [lattice]
  intro k hk
  by_cases hks : k ∈ S
  · exact hz ⟨k,hks⟩ hk
  · apply not_not.mp
    intro hn
    exact hks (hy (show k ∈ support (fun j => u (lattice L j y)) from hn))

theorem antisym_lift (L : ℝ) {u : Cartesian d → ℂ} {σ : PhysicalSpin.Configuration d}
    (hu : blockAntisym σ u) : blockAntisym σ (lift L u) := by
  intro i j hij hσ x
  let τ := Equiv.swap i j
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.piCongrLeft (fun _ => ℤ) τ
  unfold lift
  rw [← finsum_comp_equiv e]
  simp_rw [← finsum_neg_distrib]
  congr 1
  funext k
  have he : lattice L (e k) (permCoordinates τ x) = permCoordinates τ (lattice L k x) := by
    funext i
    simp only [permCoordinates_apply, lattice, Pi.add_apply]
    rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  rw [he]
  exact hu i j hij hσ _


private theorem measurable_cellBox (a L : ℝ) (d : ℕ) :
    MeasurableSet (intervalBox (fun _ : Fin d => Icc a (a+L))) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)

theorem lift_mass (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hu : tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L))) :
    boxMass a L (lift L u) = boxMass a L u := by
  unfold boxMass boxIntegral
  apply setIntegral_congr_fun (measurable_cellBox a L d)
  intro x hx
  dsimp only
  rw [(lift_eventuallyEq a L hL hu hx).eq_of_nhds]

theorem lift_kinetic (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hu : tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L))) :
    boxKinetic a L (lift L u) = boxKinetic a L u := by
  unfold boxKinetic boxIntegral
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun (measurable_cellBox a L d)
  intro x hx
  unfold partialAt
  dsimp only
  rw [(lift_eventuallyEq a L hL hu hx).fderiv_eq]

theorem lift_contact (a L : ℝ) (hL : 0 < L) {n : ℕ} {u : Cartesian (n+2) → ℂ}
    (hu : tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L))) :
    boxContact a L (lift L u) = boxContact a L u := by
  unfold boxContact wallIntegral
  apply Finset.sum_congr rfl
  intro p _
  apply setIntegral_congr_fun (measurable_wallPoint p (measurable_cellBox a L (n+2)))
  intro w hw
  dsimp only
  rw [(lift_eventuallyEq a L hL hu hw).eq_of_nhds]

/-- Physical energy on a fundamental period cell, with empty contact sums
for zero or one particle. For at least two particles the shared collision
coordinate is measured once, by the original pinned trace convention. -/
noncomputable def cellEnergy (a L c : ℝ) :
    (d : ℕ) → (Cartesian d → ℂ) → ℝ
  | 0, u => boxKinetic a L u
  | 1, u => boxKinetic a L u
  | n+2, u => @boxEnergy n a L c u

theorem lift_energy (a L c : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hu : tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L))) :
    cellEnergy a L c d (lift L u) = cellEnergy a L c d u := by
  rcases d with _ | _ | n
  · exact lift_kinetic a L hL hu
  · exact lift_kinetic a L hL hu
  · simp only [cellEnergy,boxEnergy,lift_kinetic a L hL hu,lift_contact a L hL hu]

def IsPeriodic (L : ℝ) (u : Cartesian d → ℂ) : Prop :=
  ∀ (k : Fin d → ℤ) (x : Cartesian d), u (lattice L k x) = u x

noncomputable def values (a L c : ℝ) (σ : Configuration d) : Set ℝ :=
  {E | ∃ u : Cartesian d → ℂ, ContDiff ℝ 1 u ∧ IsPeriodic L u ∧ blockAntisym σ u ∧
    0 < boxMass a L u ∧ E = cellEnergy a L c d u / boxMass a L u}

noncomputable def energy (a L c : ℝ) (σ : Configuration d) : ℝ := sInf (values a L c σ)

theorem dirichlet_subset_periodic (a L c : ℝ) (hL : 0 < L) (σ : Configuration d) :
    CanonicalHomogeneousDirichlet.values a L c σ ⊆ values a L c σ := by
  rintro _ ⟨u,hd,hc,hi,ha,hm,rfl⟩
  have hI : tsupport u ⊆ intervalBox (fun _ => Icc a (a+L)) :=
    fun _ hx i hmem => Ioo_subset_Icc_self (hi hx i hmem)
  have hm' := boxMass_eq_graph hd hc a L hI
  have he : cellEnergy a L c d u = homogeneous c (fromSmooth hd hc) := by
    rcases d with _ | _ | n
    · rw [homogeneous_small c (by decide)]
      exact boxKinetic_eq_graph hd hc a L hI
    · rw [homogeneous_small c (by decide)]
      exact boxKinetic_eq_graph hd hc a L hI
    · exact (homogeneous_eq_box c a L hd hc hI).symm
  refine ⟨lift L u,smooth_lift a L hL hd hi,periodic_lift L u,antisym_lift L ha,?_,?_⟩
  · rwa [lift_mass a L hL hi,hm']
  · rw [lift_energy a L c hL hi,lift_mass a L hL hi,hm',he]

theorem values_nonempty (a L c : ℝ) (hL : 0 < L) (σ : Configuration d) :
    (values a L c σ).Nonempty :=
  (CanonicalHomogeneousDirichlet.values_nonempty a L c hL σ).mono
    (dirichlet_subset_periodic a L c hL σ)

theorem values_bddBelow (a L c : ℝ) (hL : 0 < L) (σ : Configuration d) :
    BddBelow (values a L c σ) := by
  rcases d with _ | _ | n
  · refine ⟨0,?_⟩
    rintro _ ⟨u,_,_,_,hm,rfl⟩
    exact div_nonneg (boxKinetic_nonneg a L u) hm.le
  · refine ⟨0,?_⟩
    rintro _ ⟨u,_,_,_,hm,rfl⟩
    exact div_nonneg (boxKinetic_nonneg a L u) hm.le
  · let C := -((|L*c| * pairs n) * (5 + 4*(|L*c| * pairs n)))
    refine ⟨C / L^2,?_⟩
    rintro _ ⟨u,hu,_,_,hm,rfl⟩
    let v := u ∘ affBox a L hL (n+2)
    have hd : ContDiff ℝ 1 v := by
      apply hu.comp
      have hA : (⇑(affBox a L hL (n+2)) : Cartesian (n+2) → Cartesian (n+2)) =
          (fun q : Cartesian (n+2) => L • q + fun _ : Fin (n+2) => a) := by
        funext q i
        exact affine_apply a L hL (q i)
      rw [hA]
      exact (contDiff_const.smul contDiff_id).add contDiff_const
    have H : C * boxMass 0 1 v ≤ boxEnergy 0 1 (L*c) v := boxEnergy_unit_stable _ hd
    dsimp only [v] at H
    rw [mass_pull a L hL,energy_pull a L c hL (hu.differentiable le_rfl)] at H
    have hK : 0 < L⁻¹^(n+2) := pow_pos (inv_pos.mpr hL) _
    have H' : L⁻¹^(n+2) * (C * boxMass a L u) ≤
        L⁻¹^(n+2) * (L^2 * boxEnergy a L c u) := by
      convert H using 1 <;> ring
    have HH := (mul_le_mul_left hK).mp H'
    change C / L^2 ≤ boxEnergy a L c u / boxMass a L u
    apply (div_le_div_iff₀ (sq_pos_of_pos hL) hm).mpr
    simpa only [mul_comm (boxEnergy a L c u) (L^2)] using HH

theorem periodic_le_dirichlet (a L c : ℝ) (hL : 0 < L) (σ : Configuration d) :
    energy a L c σ ≤ CanonicalHomogeneousDirichlet.energy a L c σ := by
  apply le_csInf (CanonicalHomogeneousDirichlet.values_nonempty a L c hL σ)
  exact fun _ h => csInf_le (values_bddBelow a L c hL σ)
    (dirichlet_subset_periodic a L c hL σ h)

end MaYang.CanonicalPeriodicLift
