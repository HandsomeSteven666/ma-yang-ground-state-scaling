import MaYang.CanonicalCellCounting

/-! Endpoint conventions for the actual position and pinned contact-wall measures. -/
open MeasureTheory Set Function
namespace MaYang.CanonicalIntervalMeasures
open ManyBodyCoordinates CanonicalCellPartition CanonicalCellProduct
open CartesianContactSum WallPermutation MinoritySlices

variable {d n : ℕ}

def intervalBox (I : Fin d → Set ℝ) : Set (Cartesian d) :=
  (univ : Set (Fin d)).pi I

def intervalWall (I : Fin (n+2) → Set ℝ) (p : Pair n) :
    Set (Cartesian n × ℝ) := wallPoint p ⁻¹' intervalBox I

theorem box_measure (I : Fin d → Set ℝ) :
    (volume : Measure (Cartesian d)).restrict (intervalBox I) =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (I i)) := by
  rw [intervalBox, volume_pi, Measure.restrict_pi_pi]

theorem box_measure_congr {I J : Fin d → Set ℝ}
    (h : ∀ i, (volume : Measure ℝ).restrict (I i) = volume.restrict (J i)) :
    (volume : Measure (Cartesian d)).restrict (intervalBox I) =
      volume.restrict (intervalBox J) := by
  rw [box_measure, box_measure, funext h]

theorem box_Ico_Icc (l r : Fin d → ℝ) :
    (volume : Measure (Cartesian d)).restrict (intervalBox fun i => Ico (l i) (r i)) =
      volume.restrict (intervalBox fun i => Icc (l i) (r i)) :=
  box_measure_congr fun _ => restrict_Ico_eq_restrict_Icc

theorem box_Ioo_Icc (l r : Fin d → ℝ) :
    (volume : Measure (Cartesian d)).restrict (intervalBox fun i => Ioo (l i) (r i)) =
      volume.restrict (intervalBox fun i => Icc (l i) (r i)) :=
  box_measure_congr fun _ => restrict_Ioo_eq_restrict_Icc

theorem wall_eq_prod (I : Fin (n+2) → Set ℝ) {p : Pair n} (hp : p.2 ≠ p.1) :
    intervalWall I p =
      intervalBox (I ∘ spectator p) ×ˢ (I p.1 ∩ I p.2) := by
  ext w
  change (∀ i, i ∈ (univ : Set (Fin (n+2))) → wallPoint p w i ∈ I i) ↔
    (∀ j, j ∈ (univ : Set (Fin n)) → w.1 j ∈ (I ∘ spectator p) j) ∧
      w.2 ∈ I p.1 ∩ I p.2
  simp only [mem_univ, true_implies, Function.comp_apply, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun j => by simpa only [wallPoint_spectator] using h (spectator p j),
      by simpa only [wallPoint_first] using h p.1,
      by simpa only [wallPoint_second p hp] using h p.2⟩
  · rintro ⟨hs,h₁,h₂⟩ i
    by_cases h : i = p.1
    · subst i
      rwa [wallPoint_first]
    by_cases h' : i = p.2
    · subst i
      rwa [wallPoint_second p hp]
    obtain ⟨j,rfl⟩ := exists_spectator p hp h h'
    rw [wallPoint_spectator]
    exact hs j

theorem wall_measure (I : Fin (n+2) → Set ℝ) {p : Pair n} (hp : p.2 ≠ p.1) :
    (volume : Measure (Cartesian n × ℝ)).restrict (intervalWall I p) =
      (Measure.pi (fun i => (volume : Measure ℝ).restrict (I (spectator p i)))).prod
        (volume.restrict (I p.1 ∩ I p.2)) := by
  rw [wall_eq_prod I hp]
  change ((volume : Measure (Cartesian n)).prod (volume : Measure ℝ)).restrict
    (intervalBox (I ∘ spectator p) ×ˢ (I p.1 ∩ I p.2)) = _
  rw [← Measure.prod_restrict, box_measure]
  rfl

theorem wall_measure_congr {I J : Fin (n+2) → Set ℝ}
    (h : ∀ i, I i =ᵐ[(volume : Measure ℝ)] J i)
    {p : Pair n} (hp : p.2 ≠ p.1) :
    (volume : Measure (Cartesian n × ℝ)).restrict (intervalWall I p) =
      volume.restrict (intervalWall J p) := by
  rw [wall_measure I hp, wall_measure J hp]
  congr 1
  · exact congrArg Measure.pi (funext fun i =>
      Measure.restrict_congr_set (h (spectator p i)))
  · apply Measure.restrict_congr_set
    filter_upwards [h p.1, h p.2] with x h₁ h₂
    change (I p.1 x ∧ I p.2 x) = (J p.1 x ∧ J p.2 x)
    rw [h₁,h₂]

theorem wall_Ico_Icc (l r : Fin (n+2) → ℝ) {p : Pair n} (hp : p.2 ≠ p.1) :
    (volume : Measure (Cartesian n × ℝ)).restrict
      (intervalWall (fun i => Ico (l i) (r i)) p) =
      volume.restrict (intervalWall (fun i => Icc (l i) (r i)) p) :=
  wall_measure_congr (fun _ => Ico_ae_eq_Icc) hp

theorem wall_Ioo_Icc (l r : Fin (n+2) → ℝ) {p : Pair n} (hp : p.2 ≠ p.1) :
    (volume : Measure (Cartesian n × ℝ)).restrict
      (intervalWall (fun i => Ioo (l i) (r i)) p) =
      volume.restrict (intervalWall (fun i => Icc (l i) (r i)) p) :=
  wall_measure_congr (fun _ => Ioo_ae_eq_Icc) hp

end MaYang.CanonicalIntervalMeasures
