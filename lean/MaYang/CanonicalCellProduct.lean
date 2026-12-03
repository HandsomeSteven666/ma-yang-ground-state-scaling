import MaYang.CanonicalCellPartition
import MaYang.MinoritySlices

/-! Exact product measures for finite cells and their same-cell contact walls. -/
open MeasureTheory Set Function
namespace MaYang.CanonicalCellProduct
open ManyBodyCoordinates CanonicalCellPartition CartesianContactSum WallPermutation MinoritySlices
set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
variable {d n m k N : ℕ}

def fiber (label : ℝ → κ) (i : κ) : Set ℝ := label ⁻¹' {i}

theorem cell_eq_pi (label : ℝ → κ) (a : Fin d → κ) :
    cell label a = (univ : Set (Fin d)).pi (fun i => fiber label (a i)) := by
  ext x
  change assignment label x = a ↔ _
  rw [funext_iff]
  simp [assignment,fiber]

theorem volume_cell_eq_pi (label : ℝ → κ) (a : Fin d → κ) :
    (volume : Measure (Cartesian d)).restrict (cell label a) =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (fiber label (a i))) := by
  rw [cell_eq_pi,volume_pi,Measure.restrict_pi_pi]

theorem wallCell_eq_prod (label : ℝ → κ) {p : Pair n} (hp : p.2 ≠ p.1)
    {a : Fin (n+2) → κ} (ha : a p.1 = a p.2) :
    wallCell label p a = cell label (a ∘ spectator p) ×ˢ fiber label (a p.1) := by
  ext w
  rw [mem_wallCell_iff label hp]
  change _ ↔ assignment label w.1 = a ∘ spectator p ∧ label w.2 = a p.1
  rw [funext_iff]
  simp [ha,assignment,and_comm]

theorem volume_wallCell_eq_prod (label : ℝ → κ) {p : Pair n} (hp : p.2 ≠ p.1)
    {a : Fin (n+2) → κ} (ha : a p.1 = a p.2) :
    (volume : Measure (Cartesian n × ℝ)).restrict (wallCell label p a) =
      (Measure.pi (fun i => (volume : Measure ℝ).restrict (fiber label (a (spectator p i))))).prod
      ((volume : Measure ℝ).restrict (fiber label (a p.1))) := by
  rw [wallCell_eq_prod label hp ha]
  change ((volume : Measure (Cartesian n)).prod (volume : Measure ℝ)).restrict
    (cell label (a ∘ spectator p) ×ˢ fiber label (a p.1)) = _
  rw [← Measure.prod_restrict, volume_cell_eq_pi]
  rfl

theorem join_cell_preimage (e : Fin m ⊕ Fin k ≃ Fin N) (label : ℝ → κ)
    (a : Fin N → κ) :
    joinMeas e ⁻¹' cell label a =
      cell label (a ∘ e ∘ Sum.inl) ×ˢ cell label (a ∘ e ∘ Sum.inr) := by
  ext x
  change assignment label (joinMeas e x) = a ↔
    assignment label x.1 = a ∘ e ∘ Sum.inl ∧ assignment label x.2 = a ∘ e ∘ Sum.inr
  simp only [funext_iff,assignment,Function.comp_apply,joinMeas_eq]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [join_left] using h (e (.inl i)),
      fun j => by simpa only [join_right] using h (e (.inr j))⟩
  · rintro ⟨hl,hr⟩ i
    obtain ⟨q,rfl⟩ := e.surjective i
    cases q with
    | inl j => simpa only [join_left] using hl j
    | inr j => simpa only [join_right] using hr j

theorem join_cell_volume (e : Fin m ⊕ Fin k ≃ Fin N) (label : ℝ → κ)
    (a : Fin N → κ) :
    MeasurePreserving (joinMeas e)
      (((volume : Measure (Cartesian m)).restrict (cell label (a ∘ e ∘ Sum.inl))).prod
        ((volume : Measure (Cartesian k)).restrict (cell label (a ∘ e ∘ Sum.inr))))
      ((volume : Measure (Cartesian N)).restrict (cell label a)) := by
  refine ⟨(joinMeas e).measurable,?_⟩
  rw [Measure.prod_restrict, ← join_cell_preimage, ← (joinMeas e).restrict_map]
  change ((volume : Measure (Cartesian m × Cartesian k)).map (joinMeas e)).restrict _ = _
  exact congrArg (fun μ : Measure (Cartesian N) => μ.restrict (cell label a)) (join_volume e).map_eq

end MaYang.CanonicalCellProduct
