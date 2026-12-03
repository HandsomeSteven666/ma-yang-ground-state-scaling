import MaYang.CanonicalClosedQuadrantBulk

/-! Local and compact-uniform thermodynamic convergence at fixed physical
coupling on the closed density quadrant. This is a physical Dirichlet result. -/
open Filter Set
open scoped Topology BigOperators
namespace MaYang.CanonicalBulkUniform
open PhysicalSpin SpinWeights CanonicalHomogeneousDirichlet CanonicalBulkInterior
  CanonicalBulkRationalRay CanonicalAttractiveBulkRay CanonicalBulkPadding CanonicalBulkConvexity CanonicalClosedQuadrantBulk
variable {d : ℕ}

def quadrant : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

noncomputable def boxDensities (L : ℝ) (σ : Configuration d) : ℝ × ℝ :=
  ((downCount σ:ℝ)/L, (upCount σ:ℝ)/L)

theorem boxDensities_mem {L : ℝ} (hL : 0 < L) (σ : Configuration d) :
    boxDensities L σ ∈ quadrant :=
  ⟨div_nonneg (Nat.cast_nonneg _) hL.le, div_nonneg (Nat.cast_nonneg _) hL.le⟩

theorem boxDensities_limit {D U : ℝ} (P : DensityPath D U) :
    Tendsto (fun j => boxDensities (P.V j) (P.spin j)) atTop (𝓝 (D,U)) :=
  P.down_limit.prodMk_nhds P.up_limit

private theorem pathRadius_pos (j : ℕ) : 0 < (1:ℝ)/((j:ℝ)+1) := by positivity

theorem closed_path_with_volume (D U : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (V : ℕ → ℝ) (hV : ∀ j, 0 < V j) (hv : Tendsto V atTop atTop) :
    ∃ P : DensityPath D U, P.V = V := by
  classical
  let k (j : ℕ) := ⌊D*V j⌋₊
  let l (j : ℕ) := ⌊U*V j⌋₊
  have hr (A : ℝ) (hA : 0 ≤ A) : Tendsto (fun j => (⌊A*V j⌋₊ : ℝ)/V j) atTop (𝓝 A) := by
    apply floor_div_length hv
    · apply tendsto_const_nhds.congr
      intro j
      field_simp [(hV j).ne']
    · exact Eventually.of_forall (fun j => mul_nonneg hA (hV j).le)
  choose σ hσ using (fun j => exists_downCount (k j+l j) (k j) (Nat.le_add_right _ _))
  refine ⟨⟨V,hV,hv,fun j => k j+l j,σ,?_,?_⟩,rfl⟩
  · simpa only [hσ] using hr D hD
  · have he (j : ℕ) : upCount (σ j) = l j := by rw [upCount,hσ,Nat.add_sub_cancel_left]
    simpa only [he] using hr U hU

theorem local_bulk_estimate (c : ℝ) (p : ℝ × ℝ) (hp : p ∈ quadrant)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η R : ℝ, 0 < η ∧ 0 < R ∧
      ∀ (d : ℕ) (σ : Configuration d) (L x : ℝ), R ≤ L →
        dist (boxDensities L σ) p < η →
        dist (energy x L c σ / L) (quadrantBulk c p.1 p.2) < ε := by
  classical
  by_contra! h
  have hw (j : ℕ) : ∃ (d : ℕ) (σ : Configuration d) (L x : ℝ), (j:ℝ)+1 ≤ L ∧
      dist (boxDensities L σ) p < (1:ℝ)/((j:ℝ)+1) ∧
      ε ≤ dist (energy x L c σ / L) (quadrantBulk c p.1 p.2) := by
    exact h _ _ (pathRadius_pos j) (by positivity)
  choose N σ V x hV hpay hbad using hw
  have hv (j : ℕ) : 0 < V j := (by positivity : (0:ℝ)<(j:ℝ)+1).trans_le (hV j)
  have hVinf : Tendsto V atTop atTop := tendsto_atTop_mono hV (by simpa using volume_atTop_linear 1 one_pos)
  have hdens : Tendsto (fun j => boxDensities (V j) (σ j)) atTop (𝓝 p) := by
    apply Metric.tendsto_nhds.2
    intro a ha
    have ht := Metric.tendsto_nhds.1 tendsto_one_div_add_atTop_nhds_zero_nat a ha
    refine ht.mono fun j hj => (hpay j).trans ?_
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (pathRadius_pos j).le] using hj
  let P : DensityPath p.1 p.2 :=
    ⟨V,hv,hVinf,N,σ,continuous_fst.continuousAt.tendsto.comp hdens,
      continuous_snd.continuousAt.tendsto.comp hdens⟩
  have he := tendsto_quadrantBulk_translated hp.1 hp.2 P x c
  have he' := (Metric.tendsto_nhds.1 he ε hε).and (Eventually.of_forall hbad)
  obtain ⟨j,hj⟩ := he'.exists
  exact (not_lt_of_ge hj.2) hj.1

theorem quadrantBulk_continuousOn (c : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => quadrantBulk c p.1 p.2) quadrant := by
  apply Metric.continuousOn_iff.2
  intro p hp ε hε
  obtain ⟨η,R,hη,hR,hest⟩ := local_bulk_estimate c p hp (half_pos hε)
  refine ⟨η/2,half_pos hη,?_⟩
  intro q hq hpq
  obtain ⟨Q⟩ : Nonempty (DensityPath q.1 q.2) := by
    obtain ⟨Q,_⟩ := closed_path_with_volume q.1 q.2 hq.1 hq.2
      (fun j => (j:ℝ)+1) (fun j => by positivity) (by simpa using volume_atTop_linear 1 one_pos)
    exact ⟨Q⟩
  have hden := Metric.tendsto_nhds.1 (boxDensities_limit Q) (η/2) (half_pos hη)
  have hE := Metric.tendsto_nhds.1 (tendsto_quadrantBulk hq.1 hq.2 Q c) (ε/2) (half_pos hε)
  have hlarge := Q.volume_atTop.eventually (eventually_ge_atTop R)
  obtain ⟨j,hdenj,hEj,hLj⟩ := (hden.and (hE.and hlarge)).exists
  have hclose : dist (boxDensities (Q.V j) (Q.spin j)) p < η :=
    (dist_triangle _ q _).trans_lt (by linarith only [hdenj,hpq])
  have h := hest _ (Q.spin j) (Q.V j) 0 hLj hclose
  have ht := dist_triangle (quadrantBulk c q.1 q.2) (Q.normalized c j) (quadrantBulk c p.1 p.2)
  rw [dist_comm (Q.normalized c j)] at hEj
  change dist (Q.normalized c j) _ < ε/2 at h
  linarith only [h,hEj,ht]

theorem compact_uniform_bulk_estimate (c : ℝ) (K : Set (ℝ × ℝ))
    (hK : IsCompact K) (hs : K ⊆ quadrant) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (d : ℕ) (σ : Configuration d) (L x : ℝ), R ≤ L →
      boxDensities L σ ∈ K →
      dist (energy x L c σ/L)
        (quadrantBulk c (boxDensities L σ).1 (boxDensities L σ).2) < ε := by
  classical
  let F : ℝ × ℝ → ℝ := fun p => quadrantBulk c p.1 p.2
  have hlocal (p : K) := local_bulk_estimate c p.1 (hs p.2) (half_pos hε)
  choose η R hη hR he using hlocal
  have hcont (p : K) := Metric.continuousOn_iff.1 (quadrantBulk_continuousOn c)
    p.1 (hs p.2) (ε/2) (half_pos hε)
  choose δ hδ hh using hcont
  let Ball (p : K) := Metric.ball p.1 (min (η p) (δ p))
  have hcov : K ⊆ ⋃ p : K, Ball p := by
    intro p hp
    refine mem_iUnion.mpr ⟨⟨p,hp⟩,?_⟩
    exact Metric.mem_ball_self (lt_min (hη ⟨p,hp⟩) (hδ ⟨p,hp⟩))
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover Ball (fun _ => Metric.isOpen_ball) hcov
  let T : ℝ := 1 + ∑ p ∈ t, R p
  have hsum : 0 ≤ ∑ p ∈ t, R p := Finset.sum_nonneg (fun p _ => (hR p).le)
  refine ⟨T,by dsimp only [T]; linarith,?_⟩
  intro d σ L x hL hρ
  let q := boxDensities L σ
  obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hρ)
  obtain ⟨hpt,hpq⟩ := mem_iUnion.mp hp
  have hr : R p ≤ T := by
    have := Finset.single_le_sum (f := R) (fun i _ => (hR i).le) hpt
    dsimp only [T]
    linarith
  have hdist : dist q p.1 < min (η p) (δ p) := hpq
  have ha := he p d σ L x (hr.trans hL) (hdist.trans_le (min_le_left _ _))
  have hb : dist (F q) (F p.1) < ε/2 :=
    hh p q (hs hρ) (hdist.trans_le (min_le_right _ _))
  have htri := dist_triangle (energy x L c σ/L) (F p.1) (F q)
  rw [dist_comm (F p.1)] at htri
  change dist (energy x L c σ/L) (F q) < ε
  linarith only [ha,hb,htri]

end MaYang.CanonicalBulkUniform
