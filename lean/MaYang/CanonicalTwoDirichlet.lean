import MaYang.CanonicalTensorUpper
import MaYang.CanonicalDirichletPush

/-! Dirichlet energies of two disjoint cells bound the physical fixed-spin infimum. -/
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalTwoDirichlet
open ManyBodyCoordinates SmoothTrappedTrial TrappedGraphLinear
  CanonicalIntervalMeasures CanonicalTensorTrial CanonicalTensorEnergy CanonicalTensorUpper
  CanonicalDirichletPush CanonicalDirichletWhole CanonicalBoxVariational CanonicalBoxLowerLift
  CartesianContactSum PhysicalSpin FermionicSector PhysicalLadderEnergy
variable {m k n : ℕ}

noncomputable def cellBound {d : ℕ} (D : ℝ) (B : ℝ) (E : ℝ) : ℝ :=
  E / D^2 + (1/2 : ℝ) * d * B

theorem local_trapped_trial (a L c B : ℝ) (hL : 0 < L)
    (hB : ∀ y ∈ Icc a (a+L), y^2 ≤ B) (s : Configuration (n+2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : Cartesian (n+2) → ℂ) (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u),
      tsupport u ⊆ intervalBox (fun _ : Fin (n+2) => Ioo a (a+L)) ∧
      blockAntisym s u ∧ 0 < ‖stateLinear (n+2) (fromSmooth hd hc)‖^2 ∧
      formGraph c (fromSmooth hd hc) / ‖stateLinear (n+2) (fromSmooth hd hc)‖^2 <
        cellBound (d := n+2) L B (dirichletUnit (L*c) s) + ε := by
  obtain ⟨u,hd,hc,hi,hs,hm,hE⟩ :=
    physical_trial_approx a L c hL s (mul_pos hε (sq_pos_of_pos hL))
  have hi' : tsupport u ⊆ intervalBox (fun _ : Fin (n+2) => Icc a (a+L)) :=
    fun _ hx i hiu => Ioo_subset_Icc_self (hi hx i hiu)
  have hM := boxMass_eq_graph hd hc a L hi'
  have hp : 0 < ‖stateLinear (n+2) (fromSmooth hd hc)‖^2 := hM ▸ hm
  refine ⟨u,hd,hc,hi,hs,hp,?_⟩
  have hR : (dirichletUnit (L*c) s + ε*L^2) / L^2 =
      dirichletUnit (L*c) s / L^2 + ε := by
    field_simp [hL.ne']
  rw [hR,hM] at hE
  have hb := trapped_box_bound hd hc a L c B hi' hB
  dsimp only at hb
  rw [hM] at hb
  rw [← formGraph_quotient_eq_shifted c _ hp]
  apply (sub_lt_iff_lt_add).2
  apply (div_lt_iff₀ hp).2
  unfold cellBound
  push_cast
  linarith only [hb,hE]

theorem original_spin_two_dirichlet_upper (M : ℕ) (hM : 2*M ≤ n+2)
    (e : Fin (m+2) ⊕ Fin (k+2) ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    (σ : Configuration (n+2)) (hσ : weight σ = (n+2:ℝ)/2-(M:ℝ))
    (a b L R B C c : ℝ) (hL : 0 < L) (hR : 0 < R)
    (hB : ∀ y ∈ Icc a (a+L), y^2 ≤ B) (hC : ∀ y ∈ Icc b (b+R), y^2 ≤ C)
    (hIJ : Disjoint (Ioo a (a+L)) (Ioo b (b+R))) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) ≤
      cellBound (d := m+2) L B (dirichletUnit (L*c) (fun i => σ (e (.inl i)))) +
      cellBound (d := k+2) R C (dirichletUnit (R*c) (fun i => σ (e (.inr i)))) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hhalf : 0 < ε/2 := by linarith
  obtain ⟨u,hu,hcu,hI,hl,hm,he₁⟩ :=
    local_trapped_trial a L c B hL hB (fun i => σ (e (.inl i))) hhalf
  obtain ⟨v,hv,hcv,hJ,hr,hk,he₂⟩ :=
    local_trapped_trial b R c C hR hC (fun i => σ (e (.inr i))) hhalf
  have H := original_spin_two_box_upper M hM e el er σ hσ hu hv hcu hcv
    hl hr hI hJ hIJ c hm hk
  linarith only [H, he₁, he₂]

theorem square_le_max_endpoints {a b y : ℝ} (hy : y ∈ Icc a b) :
    y^2 ≤ max (a^2) (b^2) := by
  by_cases hp : 0 ≤ y
  · apply le_trans _ (le_max_right _ _)
    exact pow_le_pow_left₀ hp hy.2 2
  · apply le_trans _ (le_max_left _ _)
    have h := pow_le_pow_left₀ (show 0 ≤ -y by linarith) (neg_le_neg hy.1) 2
    simpa only [neg_sq] using h

theorem original_spin_adjacent_dirichlet_upper (M : ℕ) (hM : 2*M ≤ n+2)
    (e : Fin (m+2) ⊕ Fin (k+2) ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    (σ : Configuration (n+2)) (hσ : weight σ = (n+2:ℝ)/2-(M:ℝ))
    (a b L R c : ℝ) (hL : 0 < L) (hR : 0 < R) (hab : a+L ≤ b) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-(M:ℝ)) c) ≤
      cellBound (d := m+2) L (max (a^2) ((a+L)^2))
        (dirichletUnit (L*c) (fun i => σ (e (.inl i)))) +
      cellBound (d := k+2) R (max (b^2) ((b+R)^2))
        (dirichletUnit (R*c) (fun i => σ (e (.inr i)))) := by
  apply original_spin_two_dirichlet_upper M hM e el er σ hσ a b L R _ _ c hL hR
    (fun _ hy => square_le_max_endpoints hy) (fun _ hy => square_le_max_endpoints hy)
  exact Set.disjoint_left.2 fun _ hx hy => (not_lt_of_ge hab) (hy.1.trans hx.2)

end MaYang.CanonicalTwoDirichlet
