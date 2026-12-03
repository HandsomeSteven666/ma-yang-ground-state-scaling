import MaYang.CanonicalMultiboxTrial
import MaYang.CanonicalTwoDirichlet

/-! Upper bounds by independently optimized physical Dirichlet cells. -/
open Set Function
open scoped ContDiff BigOperators
namespace MaYang.CanonicalMultiboxDirichlet
open ManyBodyCoordinates FermionicSector PhysicalSpin SmoothTrappedTrial TrappedGraphLinear
  CanonicalIntervalMeasures CanonicalBoxLowerLift CanonicalBoxVariational CanonicalTwoDirichlet
  CanonicalMultiboxTrial CanonicalGeneralTwoBox
variable {d : ℕ} {S : Set ℝ}

/-- A physical trial family matches a prescribed local spin configuration and
can approach the prescribed upper budget with arbitrarily small positive slack. -/
def Approaches (c : ℝ) (σ : Configuration d) (S : Set ℝ) (E : ℝ) : Prop :=
  ∀ ε > 0, ∃ t : Tree d S, configuration t = σ ∧ summedQuotients c t < E + ε

def appendConfiguration {m k : ℕ} (σ : Configuration m) (τ : Configuration k) :
    Configuration (m+k) :=
  Sum.elim σ τ ∘ finSumFinEquiv.symm

theorem approaches_append {c E F : ℝ} {m k : ℕ} {I J : Set ℝ}
    {σ : Configuration m} {τ : Configuration k} (hIJ : Disjoint I J)
    (hσ : Approaches c σ I E) (hτ : Approaches c τ J F) :
    Approaches c (appendConfiguration σ τ) (I ∪ J) (E+F) := by
  intro ε hε
  have h : 0 < ε/2 := by linarith
  obtain ⟨l, hl, hE⟩ := hσ (ε/2) h
  obtain ⟨r, hr, hF⟩ := hτ (ε/2) h
  refine ⟨Tree.append hIJ l r, ?_, ?_⟩
  · simp only [configuration, appendConfiguration, hl, hr]
  · change summedQuotients c l + summedQuotients c r < E+F+ε
    linarith only [hE,hF]

theorem approaches_dirichlet {n : ℕ} (c a L B : ℝ) (σ : Configuration (n+2))
    (hL : 0 < L) (hB : ∀ y ∈ Icc a (a+L), y^2 ≤ B) :
    Approaches c σ (Ioo a (a+L)) (cellBound (d := n+2) L B (dirichletUnit (L*c) σ)) := by
  intro ε hε
  obtain ⟨u,hd,hc,hs,ha,hm,he⟩ := local_trapped_trial a L c B hL hB σ hε
  exact ⟨Tree.cell σ u hd hc hs ha hm,rfl,he⟩

theorem approaches_vacant (c : ℝ) (σ : Configuration 0) (S : Set ℝ) :
    Approaches c σ S 0 := by
  let u : Cartesian 0 → ℂ := fun _ => 1
  have hd : ContDiff ℝ 1 u := contDiff_const
  have hc : HasCompactSupport u := by
    have h : IsCompact (Set.univ : Set (Cartesian 0)) := by
      apply Set.Subsingleton.isCompact
      intro x _ y _
      funext i
      exact Fin.elim0 i
    exact HasCompactSupport.of_support_subset_isCompact h (subset_univ _)
  have hu : u ≠ 0 := by
    intro h
    simpa [u] using congrFun h (0 : Cartesian 0)
  have hm := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fromSmooth_state_ne_zero hd hc hu))
  let t : Tree 0 S := .cell σ u hd hc (fun _ _ i _ => Fin.elim0 i)
    (fun i => Fin.elim0 i) hm
  intro ε hε
  refine ⟨t,rfl,?_⟩
  simpa [t,summedQuotients] using hε

/-- The physical one-particle Dirichlet values on an interval, with the
original harmonic potential and no interaction. -/
def singletonValues (I : Set ℝ) : Set ℝ :=
  {E | ∃ (u : Cartesian 1 → ℂ) (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u),
    tsupport u ⊆ intervalBox (fun _ => I) ∧
    0 < ‖stateLinear 1 (fromSmooth hd hc)‖^2 ∧
    E = CanonicalTensorTrial.oneBody (fromSmooth hd hc) / ‖stateLinear 1 (fromSmooth hd hc)‖^2}

set_option maxHeartbeats 1200000 in
theorem singletonValues_bddBelow (I : Set ℝ) : BddBelow (singletonValues I) := by
  refine ⟨0, ?_⟩
  rintro E ⟨u,hd,hc,hs,hm,rfl⟩
  apply div_nonneg _ hm.le
  exact mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    (Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

set_option maxHeartbeats 1200000 in
theorem singletonValues_nonempty (a L : ℝ) (hL : 0 < L) :
    (singletonValues (Ioo a (a+L))).Nonempty := by
  let v : Cartesian 1 → ℂ := CanonicalBoxTrial.trial
  let u := CanonicalDirichletPush.push a L v
  have hd : ContDiff ℝ 1 u :=
    CanonicalDirichletPush.smooth_push a L CanonicalBoxTrial.trial_smooth
  have hc : HasCompactSupport u :=
    CanonicalDirichletPush.compact_push a L hL CanonicalBoxTrial.trial_compact
  have hs : tsupport u ⊆ intervalBox (fun _ => Ioo a (a+L)) :=
    CanonicalDirichletPush.interior_push a L hL CanonicalBoxTrial.trial_compact CanonicalBoxTrial.trial_interior
  obtain ⟨x,_,hx⟩ := CanonicalBoxTrial.trial_nonzero_in_unit (d := 1)
  have hu : u ≠ 0 := by
    intro hu
    apply hx
    have he := congrFun (CanonicalDirichletPush.push_pull a L hL v) x
    change u (CanonicalBoxAffine.affBox a L hL 1 x) = v x at he
    rw [hu] at he
    exact he.symm
  exact ⟨_,u,hd,hc,hs,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fromSmooth_state_ne_zero hd hc hu)),rfl⟩

set_option maxHeartbeats 1200000 in
theorem approaches_singleton (c a L : ℝ) (σ : Configuration 1) (hL : 0 < L) :
    Approaches c σ (Ioo a (a+L)) (sInf (singletonValues (Ioo a (a+L)))) := by
  intro ε hε
  obtain ⟨E,⟨u,hd,hc,hs,hm,rfl⟩,hE⟩ := exists_lt_of_csInf_lt
    (singletonValues_nonempty a L hL) (lt_add_of_pos_right _ hε)
  exact ⟨.cell σ u hd hc hs (fun i j hij => (hij (Subsingleton.elim i j)).elim) hm,rfl,hE⟩

theorem original_spin_le_approaching (n M : ℕ) (hM : 2*M ≤ n+2)
    {c E : ℝ} {σ : Configuration (n+2)}
    (hσ : weight σ = (n+2:ℝ)/2-(M:ℝ)) (ht : Approaches c σ S E) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) ≤ E := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨t, hEq, hE⟩ := ht ε hε
  exact (original_spin_le_multibox_trials n M hM t (hEq ▸ hσ) c).trans hE.le

/-- An arbitrary finite hierarchy of mutually disjoint cells. Leaves carry
physical spin data and independent exact cell infima. -/
inductive DirichletCells (c : ℝ) : {d : ℕ} → Configuration d → Set ℝ → ℝ → Prop
  | cell {n : ℕ} (a L B : ℝ) (σ : Configuration (n+2))
      (hL : 0 < L) (hB : ∀ y ∈ Icc a (a+L), y^2 ≤ B) :
      DirichletCells c σ (Ioo a (a+L)) (cellBound (d := n+2) L B (dirichletUnit (L*c) σ))
  | vacant (σ : Configuration 0) (S : Set ℝ) : DirichletCells c σ S 0
  | singleton (a L : ℝ) (σ : Configuration 1) (hL : 0 < L) :
      DirichletCells c σ (Ioo a (a+L)) (sInf (singletonValues (Ioo a (a+L))))
  | append {m k : ℕ} {I J : Set ℝ} {E F : ℝ} {σ : Configuration m} {τ : Configuration k}
      (h : Disjoint I J) (l : DirichletCells c σ I E) (r : DirichletCells c τ J F) :
      DirichletCells c (appendConfiguration σ τ) (I ∪ J) (E+F)

theorem DirichletCells.approaches {c E : ℝ} {σ : Configuration d}
    (t : DirichletCells c σ S E) : Approaches c σ S E := by
  induction t with
  | cell a L B σ hL hB => exact approaches_dirichlet c a L B σ hL hB
  | vacant σ S => exact approaches_vacant c σ S
  | singleton a L σ hL => exact approaches_singleton c a L σ hL
  | append h _ _ hl hr => exact approaches_append h hl hr

theorem original_spin_le_dirichlet_cells (n M : ℕ) (hM : 2*M ≤ n+2)
    {c E : ℝ} {σ : Configuration (n+2)}
    (hσ : weight σ = (n+2:ℝ)/2-(M:ℝ)) (t : DirichletCells c σ S E) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) ≤ E :=
  original_spin_le_approaching n M hM hσ t.approaches

end MaYang.CanonicalMultiboxDirichlet
