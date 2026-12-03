import MaYang.CanonicalBoxTrial

/-! Finite, nonempty quotients of the actual smooth unit-box forms.
Their Neumann-realized lower bound is transported to the trapped cells. -/
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace MaYang.CanonicalBoxVariational
open ManyBodyCoordinates CanonicalIntervalMeasures CanonicalBoxScaling
  CanonicalBoxStability CanonicalBoxTrial CanonicalBoxLowerLift CanonicalIntervalLower
  PhysicalSpin CanonicalCellPartition TrappedGraphLinear SmoothTrappedTrial
  CartesianTraceLinear PairAccounting

variable {n : ℕ}

noncomputable def dirichletValues (c : ℝ) (s : Configuration (n+2)) : Set ℝ :=
  {v | ∃ u : Cartesian (n+2) → ℂ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
    tsupport u ⊆ intervalBox (fun _ : Fin (n+2) => Ioo (0:ℝ) 1) ∧
    blockAntisym s u ∧ 0 < boxMass 0 1 u ∧ v = boxEnergy 0 1 c u / boxMass 0 1 u}

noncomputable def neumannUnit (c : ℝ) (s : Configuration (n+2)) : ℝ :=
  sInf (neumannValues 0 1 c s)

noncomputable def dirichletUnit (c : ℝ) (s : Configuration (n+2)) : ℝ :=
  sInf (dirichletValues c s)

theorem dirichlet_subset_neumann (c : ℝ) (s : Configuration (n+2)) :
    dirichletValues c s ⊆ neumannValues 0 1 c s := by
  rintro _ ⟨u,hu,hc,_,hs,hm,rfl⟩
  exact ⟨u,hu,hc,hs,hm,rfl⟩

theorem dirichletValues_nonempty (c : ℝ) (s : Configuration (n+2)) :
    (dirichletValues c s).Nonempty :=
  ⟨_,trial,trial_smooth,trial_compact,trial_interior,trial_antisym s,trial_mass_pos,rfl⟩

theorem dirichletValues_bddBelow (c : ℝ) (s : Configuration (n+2)) :
    BddBelow (dirichletValues c s) :=
  (neumannValues_unit_bddBelow c s).mono (dirichlet_subset_neumann c s)

theorem neumann_le_dirichlet (c : ℝ) (s : Configuration (n+2)) :
    neumannUnit c s ≤ dirichletUnit c s := by
  apply le_csInf (dirichletValues_nonempty c s)
  intro b hb
  exact csInf_le (neumannValues_unit_bddBelow c s) (dirichlet_subset_neumann c s hb)

theorem trial_approx_dirichlet (c : ℝ) (s : Configuration (n+2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Cartesian (n+2) → ℂ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      tsupport u ⊆ intervalBox (fun _ : Fin (n+2) => Ioo (0:ℝ) 1) ∧
      blockAntisym s u ∧ 0 < boxMass 0 1 u ∧
      boxEnergy 0 1 c u < (dirichletUnit c s + ε) * boxMass 0 1 u := by
  have hlt : sInf (dirichletValues c s) < dirichletUnit c s + ε := lt_add_of_pos_right _ hε
  obtain ⟨y,hy,hl⟩ := exists_lt_of_csInf_lt (dirichletValues_nonempty c s) hlt
  obtain ⟨u,hu,hc,hi,hs,hm,rfl⟩ := hy
  exact ⟨u,hu,hc,hi,hs,hm,(div_lt_iff₀ hm).1 hl⟩

theorem neumannUnit_lower (c : ℝ) (s : Configuration (n+2))
    {u : Cartesian (n+2) → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : blockAntisym s u) :
    neumannUnit c s * boxMass 0 1 u ≤ boxEnergy 0 1 c u := by
  rcases eq_or_lt_of_le (boxMass_nonneg 0 1 u) with h|h
  · have hh := boxEnergy_unit_stable c hu
    simpa only [← h, mul_zero] using hh
  · exact (le_div_iff₀ h).mp
      (csInf_le (neumannValues_unit_bddBelow c s) ⟨u,hu,hc,hs,h,rfl⟩)

theorem neumannUnit_floor (c : ℝ) (s : Configuration (n+2)) :
    -((|c| * pairs n) * (5+4*(|c| * pairs n))) ≤ neumannUnit c s := by
  apply le_csInf (neumannValues_unit_nonempty c s)
  rintro _ ⟨u,hu,_,_,hm,rfl⟩
  exact (le_div_iff₀ hm).2 (boxEnergy_unit_stable c hu)

theorem physical_halfopen_neumann_lower
    {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (label : ℝ → κ) (j : κ) (a L c : ℝ) (hL : 0 < L)
    (hcell : CanonicalCellProduct.fiber label j = Ico a (a+L))
    (s : Configuration (n+2))
    {u : Cartesian (n+2) → ℂ} (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : blockAntisym s u) :
    (neumannUnit (L*c) s / L^2) * bulkSquare label (fun _ : Fin (n+2) => j)
        (stateLinear (n+2) (fromSmooth hd hc)) ≤
      (1/2 : ℝ) * (∑ i : Fin (n+2), bulkSquare label (fun _ : Fin (n+2) => j)
          (derivativeLinear i (fromSmooth hd hc))) +
      c * (∑ p ∈ pairIndices (Fin (n+2)), wallSquare label (fun _ : Fin (n+2) => j)
          p (fromSmooth hd hc)) :=
  canonical_halfopen_lower_from_unit label j a L hcell c _ hL s
    (fun _ h₁ h₂ h₃ => neumannUnit_lower (L*c) s h₁ h₂ h₃) hd hc hs

open CanonicalCellCounting FermionicSector CartesianFormComplete PhysicalLadderEnergy

theorem weak_label_neumann_lower {m k : ℕ}
    {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {label : ℝ → κ} (hl : Measurable label) (a : Fin (n+2) → κ) (b : κ)
    (left L c : ℝ) (hL : 0 < L)
    (hcell : CanonicalCellProduct.fiber label b = Ico left (left+L))
    (hm : (labelSites a b).card = m+2) (hk : (labelSites a b)ᶜ.card = k)
    (σ : Configuration (n+2))
    {u : Configuration (n+2) → D n}
    (hu : (fun τ => (u τ).val.1) ∈ antisymmetric) :
    (neumannUnit (L*c) (σ ∘ orderedSplit (labelSites a b) hm hk ∘ Sum.inl) / L^2) *
      bulkSquare label a (stateLinear (n+2) (u σ)) ≤ labelEnergy label a b c (u σ) :=
  labelEnergy_lower_from_canonical hl a b hm hk σ c _
    (fun _ hd hc hs => physical_halfopen_neumann_lower label b left L c hL hcell _ hd hc hs) hu

end MaYang.CanonicalBoxVariational
