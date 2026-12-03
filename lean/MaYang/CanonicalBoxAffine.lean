import MaYang.CanonicalIntervalMeasures

/-! Affine changes of physical bulk and pinned wall measures. The wall has one
fewer independent real coordinate, including for translated closed boxes. -/
open MeasureTheory Set Function
open scoped ENNReal NNReal BigOperators
namespace MaYang.CanonicalBoxAffine
open ManyBodyCoordinates CanonicalIntervalMeasures CartesianContactSum WallPermutation

/-- Map unit-box coordinates to physical coordinates. -/
noncomputable def affine (a L : ℝ) (hL : 0 < L) : ℝ ≃ᵐ ℝ :=
  (Homeomorph.mulLeft₀ L hL.ne').toMeasurableEquiv.trans (MeasurableEquiv.addRight a)

theorem affine_apply (a L : ℝ) (hL : 0 < L) (x : ℝ) :
    affine a L hL x = L*x+a := rfl

noncomputable def affBox (a L : ℝ) (hL : 0 < L) (d : ℕ) :
    Cartesian d ≃ᵐ Cartesian d :=
  MeasurableEquiv.piCongrRight fun _ : Fin d => affine a L hL

noncomputable def affWall (a L : ℝ) (hL : 0 < L) (n : ℕ) :
    (Cartesian n × ℝ) ≃ᵐ (Cartesian n × ℝ) :=
  (affBox a L hL n).prodCongr (affine a L hL)

theorem affBox_apply (a L : ℝ) (hL : 0 < L) {d : ℕ} (x : Cartesian d) (i : Fin d) :
    affBox a L hL d x i = affine a L hL (x i) := rfl

theorem map_volume_affine (a L : ℝ) (hL : 0 < L) :
    Measure.map (affine a L hL) volume = ENNReal.ofReal L⁻¹ • volume := by
  change Measure.map ((· + a) ∘ (L * ·)) volume = _
  rw [← Measure.map_map (measurable_add_const a) (measurable_const_mul L),
    Real.map_volume_mul_left hL.ne', Measure.map_smul, map_add_right_eq_self,
    abs_of_pos (inv_pos.mpr hL)]

theorem map_volume_affBox (a L : ℝ) (hL : 0 < L) (d : ℕ) :
    Measure.map (affBox a L hL d) volume =
      (ENNReal.ofReal L⁻¹)^d • (volume : Measure (Cartesian d)) := by
  let c : ℝ≥0 := (L⁻¹).toNNReal
  let μ : Fin d → Measure ℝ := fun _ => c • volume
  have h : Measure.map (affBox a L hL d) (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) =
      Measure.pi μ :=
    (measurePreserving_pi _ μ (fun _ => ⟨(affine a L hL).measurable, by
      rw [map_volume_affine]; rfl⟩)).map_eq
  rw [volume_pi, h]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi]
  change (c : ℝ≥0∞)^d * (∏ i, (volume : Measure ℝ) (s i)) =
    ∏ i, (c : ℝ≥0∞) * (volume : Measure ℝ) (s i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem map_volume_affWall (a L : ℝ) (hL : 0 < L) (n : ℕ) :
    Measure.map (affWall a L hL n) volume =
      (ENNReal.ofReal L⁻¹)^(n+1) • (volume : Measure (Cartesian n × ℝ)) := by
  change Measure.map (Prod.map (affBox a L hL n) (affine a L hL))
    ((volume : Measure (Cartesian n)).prod (volume : Measure ℝ)) = _
  rw [← Measure.map_prod_map _ _ (affBox a L hL n).measurable (affine a L hL).measurable,
    map_volume_affBox, map_volume_affine]
  let c : ℝ≥0 := (L⁻¹).toNNReal
  change (((c : ℝ≥0∞)^n) • (volume : Measure (Cartesian n))).prod
    ((c : ℝ≥0∞) • (volume : Measure ℝ)) = _
  rw [← ENNReal.coe_pow]
  change ((c^n) • (volume : Measure (Cartesian n))).prod
    (c • (volume : Measure ℝ)) = _
  apply Measure.prod_eq
  intro s t hs ht
  change (c : ℝ≥0∞)^(n+1) *
      ((volume : Measure (Cartesian n)).prod (volume : Measure ℝ)) (s ×ˢ t) =
    (((c : ℝ≥0∞)^n) * (volume : Measure (Cartesian n)) s) *
      ((c : ℝ≥0∞) * (volume : Measure ℝ) t)
  rw [Measure.prod_prod]
  rw [pow_succ]
  ac_rfl

theorem preimage_Icc (a L : ℝ) (hL : 0 < L) :
    (affine a L hL) ⁻¹' Icc a (a+L) = Icc 0 1 := by
  ext x
  change (a ≤ L*x+a ∧ L*x+a ≤ a+L) ↔ (0 ≤ x ∧ x ≤ 1)
  constructor
  · rintro ⟨h,k⟩
    constructor
    · by_contra! hn
      have := mul_neg_of_pos_of_neg hL hn
      linarith
    · by_contra! hn
      have := mul_lt_mul_of_pos_left hn hL
      linarith
  · rintro ⟨h,k⟩
    have hz := mul_nonneg hL.le h
    have hw := mul_le_mul_of_nonneg_left k hL.le
    constructor <;> linarith

theorem preimage_box (a L : ℝ) (hL : 0 < L) (d : ℕ) :
    (affBox a L hL d) ⁻¹' intervalBox (fun _ : Fin d => Icc a (a+L)) =
      intervalBox (fun _ : Fin d => Icc 0 1) := by
  ext x
  change (∀ i, i ∈ (univ : Set (Fin d)) → affine a L hL (x i) ∈ Icc a (a+L)) ↔ _
  have h (i : Fin d) : affine a L hL (x i) ∈ Icc a (a+L) ↔ x i ∈ Icc 0 1 := by
    change x i ∈ ((affine a L hL) ⁻¹' Icc a (a+L)) ↔ _
    rw [preimage_Icc]
  simp only [h, intervalBox, Set.mem_pi]

theorem wallPoint_aff (a L : ℝ) (hL : 0 < L) {n : ℕ} {p : Pair n} (hp : p.2 ≠ p.1)
    (w : Cartesian n × ℝ) :
    wallPoint p (affWall a L hL n w) = affBox a L hL (n+2) (wallPoint p w) := by
  funext i
  rw [affBox_apply]
  by_cases h : i = p.1
  · subst i
    rw [wallPoint_first, wallPoint_first]
    rfl
  by_cases k : i = p.2
  · subst i
    rw [wallPoint_second p hp, wallPoint_second p hp]
    rfl
  obtain ⟨j,rfl⟩ := exists_spectator p hp h k
  rw [wallPoint_spectator,wallPoint_spectator]
  rfl

theorem preimage_wall (a L : ℝ) (hL : 0 < L) {n : ℕ} {p : Pair n} (hp : p.2 ≠ p.1) :
    (affWall a L hL n) ⁻¹' intervalWall (fun _ : Fin (n+2) => Icc a (a+L)) p =
      intervalWall (fun _ : Fin (n+2) => Icc 0 1) p := by
  ext w
  change wallPoint p (affWall a L hL n w) ∈ intervalBox (fun _ => Icc a (a+L)) ↔ _
  rw [wallPoint_aff a L hL hp]
  change wallPoint p w ∈ ((affBox a L hL (n+2)) ⁻¹' intervalBox (fun _ => Icc a (a+L))) ↔ _
  rw [preimage_box]
  rfl

theorem map_box (a L : ℝ) (hL : 0 < L) (d : ℕ) :
    Measure.map (affBox a L hL d)
      (volume.restrict (intervalBox (fun _ : Fin d => Icc 0 1))) =
    (ENNReal.ofReal L⁻¹)^d • (volume.restrict (intervalBox (fun _ : Fin d => Icc a (a+L)))) := by
  rw [← preimage_box a L hL d,
    ← (affBox a L hL d).restrict_map, map_volume_affBox, Measure.restrict_smul]

theorem map_wall (a L : ℝ) (hL : 0 < L) {n : ℕ} {p : Pair n} (hp : p.2 ≠ p.1) :
    Measure.map (affWall a L hL n)
      (volume.restrict (intervalWall (fun _ : Fin (n+2) => Icc 0 1) p)) =
    (ENNReal.ofReal L⁻¹)^(n+1) •
      (volume.restrict (intervalWall (fun _ : Fin (n+2) => Icc a (a+L)) p)) := by
  rw [← preimage_wall a L hL hp,
    ← (affWall a L hL n).restrict_map, map_volume_affWall, Measure.restrict_smul]

end MaYang.CanonicalBoxAffine
