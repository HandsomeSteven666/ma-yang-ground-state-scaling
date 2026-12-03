import MaYang.CanonicalBulkCoupling

/-! The actual bulk energy is jointly continuous in densities and coupling.
On compact density and coupling sets the physical Dirichlet convergence is
uniform simultaneously. -/
open Filter Set
open scoped Topology BigOperators
namespace MaYang.CanonicalBulkJoint
open PhysicalSpin CanonicalHomogeneousDirichlet CanonicalBulkInterior CanonicalBulkConvexity
  CanonicalBulkPadding CanonicalBulkRationalRay CanonicalClosedQuadrantBulk CanonicalBulkUniform
  CanonicalBulkCoupling CanonicalVacuumBulk
variable {d : ℕ}

theorem bulk_coupling_lipschitz {B R D U c c' : ℝ} (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hR : D+U < R) (hc : -B ≤ c) (hc' : -B ≤ c') :
    dist (quadrantBulk c' D U) (quadrantBulk c D U) ≤ couplingSlope B R * dist c' c := by
  obtain ⟨P,_⟩ := closed_path_with_volume D U hD hU
    (fun j => (j:ℝ)+1) (fun j => by positivity) (by simpa using volume_atTop_linear 1 one_pos)
  have ht := (tendsto_quadrantBulk hD hU P c').dist (tendsto_quadrantBulk hD hU P c)
  apply le_of_tendsto ht
  filter_upwards [(total_density_limit P).eventually (gt_mem_nhds hR)] with j hj
  exact normalized_coupling_lipschitz B R hB 0 (P.V j) (P.volume_pos j) (P.spin j) hj.le hc hc'

theorem joint_bulk_continuous :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => quadrantBulk z.1 z.2.1 z.2.2)
      (univ ×ˢ quadrant) := by
  apply Metric.continuousOn_iff.2
  intro p hp ε hε
  have hpq : p.2 ∈ quadrant := hp.2
  let B := |p.1|+1
  let R := p.2.1+p.2.2+3
  let M := couplingSlope B R
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; linarith only [hpq.1,hpq.2]
  have hM : 0 ≤ M := couplingSlope_nonneg hR
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousOn_iff.1 (quadrantBulk_continuousOn p.1)
    p.2 hpq (ε/2) (half_pos hε)
  let ζ := min δ (min 1 (ε/(2*(M+1))))
  have hζ : 0 < ζ := lt_min hδ (lt_min zero_lt_one (div_pos hε (by positivity)))
  refine ⟨ζ,hζ,?_⟩
  intro q hq hpqclose
  have hqq : q.2 ∈ quadrant := hq.2
  have hn : dist (q.1,q.2) (p.1,p.2) < ζ := hpqclose
  rw [Prod.dist_eq,max_lt_iff] at hn
  have hy := hcont q.2 hqq (hn.2.trans_le (min_le_left _ _))
  have hc1 : dist q.1 p.1 < 1 :=
    hn.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc : -B ≤ p.1 := by dsimp [B]; linarith only [neg_abs_le p.1]
  have hc' : -B ≤ q.1 := by
    rw [Real.dist_eq,abs_lt] at hc1
    dsimp [B]
    linarith only [hc1.1,neg_abs_le p.1]
  have hnum : q.2.1+q.2.2 < R := by
    have hsmall : dist q.2 p.2 < 1 :=
      hn.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt] at hsmall
    dsimp [R]
    linarith only [hsmall.1.2,hsmall.2.2]
  have h := bulk_coupling_lipschitz hB hqq.1 hqq.2 hnum hc hc'
  have hsmall : dist q.1 p.1 < ε/(2*(M+1)) :=
    hn.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ha := (lt_div_iff₀ (show 0 < 2*(M+1) by positivity)).mp hsmall
  have hd : 0 ≤ dist q.1 p.1 := dist_nonneg
  change dist (quadrantBulk q.1 q.2.1 q.2.2) (quadrantBulk p.1 q.2.1 q.2.2) ≤ M * dist q.1 p.1 at h
  have hE := dist_triangle (quadrantBulk q.1 q.2.1 q.2.2) (quadrantBulk p.1 q.2.1 q.2.2)
    (quadrantBulk p.1 p.2.1 p.2.2)
  change dist (quadrantBulk q.1 q.2.1 q.2.2) (quadrantBulk p.1 p.2.1 p.2.2) < ε
  linarith only [h,ha,hd,hy,hE]

theorem boxDensities_sum {L : ℝ} (σ : Configuration d) :
    (boxDensities L σ).1+(boxDensities L σ).2 = (d:ℝ)/L := by
  have H : SpinWeights.downCount σ + upCount σ = d := by
    unfold upCount
    have h := CanonicalAttractiveBulkRay.downCount_le σ
    omega
  simp only [boxDensities,← add_div,← Nat.cast_add,H]

theorem compact_uniform_joint_bulk_estimate
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKq : K ⊆ quadrant)
    (I : Set ℝ) (hI : IsCompact I) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (d : ℕ) (σ : Configuration d) (L x c : ℝ), R₀ ≤ L →
      boxDensities L σ ∈ K → c ∈ I →
      dist (energy x L c σ/L)
        (quadrantBulk c (boxDensities L σ).1 (boxDensities L σ).2) < ε := by
  classical
  obtain ⟨R,hR⟩ := (hK.image (continuous_fst.add continuous_snd : Continuous (fun p : ℝ × ℝ => p.1+p.2))).bddAbove
  obtain ⟨B₀,hB₀⟩ := hI.bddBelow
  let B := max 0 (-B₀)
  let S := R+1
  have hB : 0 ≤ B := le_max_left _ _
  have hC (c : I) : -B ≤ c.1 :=
    (by simpa only [neg_neg] using neg_le_neg (le_max_right (0:ℝ) (-B₀)) : -B ≤ B₀).trans (hB₀ c.2)
  let M := couplingSlope B S
  let η := ε/(3*(|M|+1))
  have hη : 0 < η := div_pos hε (by dsimp only [M]; positivity)
  have hf (c : I) := compact_uniform_bulk_estimate c.1 K hK hKq
    (show 0 < ε/3 by positivity)
  choose W hW hest using hf
  let ball (z : I) := Metric.ball z.1 η
  have hcov : I ⊆ ⋃ z : I, ball z :=
    fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self hη⟩
  obtain ⟨t,ht⟩ := hI.elim_finite_subcover ball (fun _ => Metric.isOpen_ball) hcov
  let T : ℝ := 1+∑ z ∈ t, W z
  have hsum : 0 ≤ ∑ z ∈ t, W z := Finset.sum_nonneg fun i _ => (hW i).le
  have hT : 0 < T := by dsimp [T]; linarith
  refine ⟨T,hT,?_⟩
  intro d σ L x c hL hρ hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hc)
  obtain ⟨hit,hic⟩ := mem_iUnion.mp hi
  have hWle : W i ≤ T := by
    have := Finset.single_le_sum (f := W) (fun j _ => (hW j).le) hit
    dsimp only [T]
    linarith
  have hL0 := hT.trans_le hL
  let p := boxDensities L σ
  have hp : p ∈ quadrant := hKq hρ
  have hs : p.1+p.2 < S :=
    (hR ⟨p,hρ,rfl⟩).trans_lt (by dsimp [S]; linarith)
  have hsL : (d:ℝ)/L ≤ S := by
    change (boxDensities L σ).1+(boxDensities L σ).2 < S at hs
    rw [boxDensities_sum] at hs
    exact hs.le
  have hc0 : -B ≤ c := hC ⟨c,hc⟩
  have hcap : M*dist c i.1 < ε/3 := by
    have hi' : dist c i.1 < η := hic
    have h := (lt_div_iff₀ (show 0 < 3*(|M|+1) by positivity)).mp hi'
    have hab := mul_le_mul_of_nonneg_right (le_abs_self M) (dist_nonneg : 0 ≤ dist c i.1)
    nlinarith only [h,hab,(dist_nonneg : 0 ≤ dist c i.1)]
  have h1 := normalized_coupling_lipschitz B S hB x L hL0 σ hsL (hC i) hc0
  have h2 := hest i d σ L x (hWle.trans hL) hρ
  have h3 := bulk_coupling_lipschitz hB hp.1 hp.2 hs (hC i) hc0
  let e₀ := energy x L c σ/L
  let e₁ := energy x L i.1 σ/L
  let f₀ := quadrantBulk c p.1 p.2
  let f₁ := quadrantBulk i.1 p.1 p.2
  change dist e₀ f₀ < ε
  have ha : dist e₀ e₁ ≤ M*dist c i.1 := h1
  have hb : dist e₁ f₁ < ε/3 := h2
  have hd : dist f₀ f₁ ≤ M*dist c i.1 := h3
  have hr := dist_triangle e₀ e₁ f₀
  have hx := dist_triangle e₁ f₁ f₀
  rw [dist_comm f₁ f₀] at hx
  linarith only [ha,hb,hd,hr,hx,hcap]

end MaYang.CanonicalBulkJoint
