import MaYang.CanonicalBulkUniform

/-! Extend the physical bulk convexity to the vacuum and polarized axes
without treating the interior-only auxiliary definition as a boundary value. -/
open Set Filter
open scoped Topology
namespace MaYang.CanonicalBulkClosedConvex
open CanonicalBulkConvexity CanonicalClosedQuadrantBulk CanonicalBulkUniform

theorem quadrant_convex : Convex ℝ quadrant :=
  (convex_Ici (0:ℝ)).prod (convex_Ici (0:ℝ))

theorem positiveDensities_subset_quadrant : positiveDensities ⊆ quadrant := by
  intro p hp
  exact ⟨le_of_lt hp.1,le_of_lt hp.2⟩

theorem quadrantBulk_eq_bulk_on_interior (c : ℝ) (p : ℝ × ℝ) (hp : p ∈ positiveDensities) :
    quadrantBulk c p.1 p.2 = bulk c p := by
  have h : 0 < p.1 ∧ 0 < p.2 := hp
  rw [quadrantBulk,if_neg h.1.ne',if_neg h.2.ne']

private theorem exists_positive_path (p : ℝ × ℝ) (hp : p ∈ quadrant) :
    ∃ P : ℕ → ℝ × ℝ, (∀ j, P j ∈ positiveDensities) ∧ Tendsto P atTop (𝓝 p) := by
  let r (j : ℕ) := (1:ℝ)/((j:ℝ)+1)
  refine ⟨fun j => (p.1+r j,p.2+r j),?_,?_⟩
  · intro j
    have h : 0 < r j := by dsimp [r]; positivity
    exact ⟨add_pos_of_nonneg_of_pos hp.1 h,add_pos_of_nonneg_of_pos hp.2 h⟩
  · have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero,Prod.mk.eta] using (hr.const_add p.1).prodMk_nhds (hr.const_add p.2)

private theorem quadrantBulk_path_limit (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ quadrant)
    {P : ℕ → ℝ × ℝ} (hP : Tendsto P atTop (𝓝 p)) (hPq : ∀ j, P j ∈ quadrant) :
    Tendsto (fun j => quadrantBulk c (P j).1 (P j).2) atTop (𝓝 (quadrantBulk c p.1 p.2)) := by
  have h : Tendsto (fun q : ℝ × ℝ => quadrantBulk c q.1 q.2) (𝓝[quadrant] p)
      (𝓝 (quadrantBulk c p.1 p.2)) := (quadrantBulk_continuousOn c) p hp
  exact h.comp (tendsto_nhdsWithin_iff.2 ⟨hP,Eventually.of_forall hPq⟩)

theorem quadrantBulk_convexOn (c : ℝ) :
    ConvexOn ℝ quadrant (fun p : ℝ × ℝ => quadrantBulk c p.1 p.2) := by
  refine ⟨quadrant_convex,?_⟩
  intro p hp q hq a b ha hb hab
  obtain ⟨P,hP,hPlim⟩ := exists_positive_path p hp
  obtain ⟨Q,hQ,hQlim⟩ := exists_positive_path q hq
  let R (j : ℕ) := a • P j + b • Q j
  have hR (j : ℕ) : R j ∈ positiveDensities :=
    (bulk_convexOn c).1 (hP j) (hQ j) ha hb hab
  have hRlim : Tendsto R atTop (𝓝 (a • p + b • q)) :=
    (hPlim.const_smul a).add (hQlim.const_smul b)
  have hpq := quadrant_convex hp hq ha hb hab
  have hL := quadrantBulk_path_limit c hpq hRlim
    (fun j => positiveDensities_subset_quadrant (hR j))
  have h1 := quadrantBulk_path_limit c hp hPlim (fun j => positiveDensities_subset_quadrant (hP j))
  have h2 := quadrantBulk_path_limit c hq hQlim (fun j => positiveDensities_subset_quadrant (hQ j))
  refine le_of_tendsto_of_tendsto hL ((h1.const_mul a).add (h2.const_mul b)) ?_
  apply Eventually.of_forall
  intro j
  change quadrantBulk c (R j).1 (R j).2 ≤
    a * quadrantBulk c (P j).1 (P j).2 + b * quadrantBulk c (Q j).1 (Q j).2
  rw [quadrantBulk_eq_bulk_on_interior c _ (hR j),quadrantBulk_eq_bulk_on_interior c _ (hP j),
    quadrantBulk_eq_bulk_on_interior c _ (hQ j)]
  exact (bulk_convexOn c).2 (hP j) (hQ j) ha hb hab

end MaYang.CanonicalBulkClosedConvex
