import MaYang.CanonicalBulkConvexity

/-! Minority-sensitive attractive stability on the genuine homogeneous
Dirichlet form, retaining a freely chosen fraction of the free energy. -/
open Set Filter
open scoped Topology ContDiff BigOperators
namespace MaYang.CanonicalBulkMinority
open PhysicalSpin ManyBodyCoordinates SmoothTrappedTrial TrappedGraphLinear
  CanonicalHomogeneousDirichlet CanonicalHomogeneousGraph
  CanonicalBoxLowerLift CanonicalSmoothScalar CanonicalRepulsiveBulkRay
  CanonicalAttractiveBulkRay SpinOrbitComponent SpinWeights AttractiveStability
  RankShiftGraph FermionicSector ScalarSameSpinTrace CanonicalBulkRationalRay
  CanonicalBulkInterior CanonicalBulkConvexity
variable {d n : ℕ}

def minorityCount (σ : Configuration d) : ℕ := min (downCount σ) (upCount σ)

theorem minority_eq_down {σ : Configuration d} (h : 2*downCount σ ≤ d) :
    minorityCount σ = downCount σ := by
  unfold minorityCount upCount
  apply min_eq_left
  omega

theorem minority_eq_flip_down {σ : Configuration d} (h : ¬2*downCount σ ≤ d) :
    minorityCount σ = downCount (flip σ) := by
  rw [minorityCount,flip_downCount,upCount,min_eq_right (by omega)]

theorem stability_oriented {σ : Configuration (n+2)} {u : Cartesian (n+2) → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hs : blockAntisym σ u)
    (hσ : 2*downCount σ ≤ n+2) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    -((14/3)*(downCount σ:ℝ)*a^2/θ)*massSq (fromSmooth hd hc) ≤
      (θ/2)*kineticSq (fromSmooth hd hc) - a*contactSq (fromSmooth hd hc) := by
  let v := fromSmooth hd hc
  have hm : 0 ≤ massSq v := sq_nonneg _
  have hpc := fromSmooth_scalarSector hd hc hs
  by_cases hz : downCount σ = 0
  · have hcontact : contactSq v = 0 := by
      unfold contactSq
      apply Finset.sum_eq_zero
      intro p hp
      rw [same_spin_trace_zero hpc p hp
        ((true_of_count_zero σ hz p.1).trans (true_of_count_zero σ hz p.2).symm)]
      simp
    change _ ≤ (θ/2)*kineticSq v - a*contactSq v
    rw [hcontact,hz]
    simp only [Nat.cast_zero,mul_zero,zero_mul,zero_div,neg_zero,sub_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases n with _ | n
  · have hOne : downCount σ = 1 := by omega
    rw [hOne]
    simpa only [Nat.cast_one,mul_one] using two_component_stability v ha hθ
  let M := downCount σ
  let U := n+1+2-M
  let m := U-2
  let k := M-1
  have hU : m+2=U := by dsimp [m,U,M]; omega
  have hK : k+1=M := by dsimp [k,M]; omega
  obtain ⟨e,hL,hR⟩ := spin_partition σ (show downCount σ = k+1 from hK.symm)
    (show n+1+2-(k+1)=m+2 by rw [hK,hU])
  have hb := component_lower e (extend σ v) (extend_fermionic hpc) σ hL hR ha hθ
  rw [extend_base hpc] at hb
  change -((14/3)*(M:ℝ)*a^2/θ)*massSq v ≤ _
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_right _ hm
  apply neg_le_neg
  have hkr : (M:ℝ) = (k:ℝ)+1 := by exact_mod_cast hK.symm
  rw [hkr]
  apply (le_div_iff₀ hθ).2
  calc
    _ = (2/3)*((k:ℝ)+1)*a^2 + (k:ℝ)*(4*a^2) := by field_simp [hθ.ne']; ring
    _ ≤ (14/3)*((k:ℝ)+1)*a^2 := by nlinarith only [sq_nonneg a]

theorem stability {σ : Configuration (n+2)} {u : Cartesian (n+2) → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hs : blockAntisym σ u)
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    -((14/3)*(minorityCount σ:ℝ)*a^2/θ)*massSq (fromSmooth hd hc) ≤
      (θ/2)*kineticSq (fromSmooth hd hc) - a*contactSq (fromSmooth hd hc) := by
  by_cases h : 2*downCount σ ≤ n+2
  · rw [minority_eq_down h]
    exact stability_oriented hd hc hs h ha hθ
  · rw [minority_eq_flip_down h]
    exact stability_oriented hd hc ((flip_antisym σ u).2 hs)
      (by rw [flip_downCount]; omega) ha hθ

set_option maxHeartbeats 1200000 in
theorem attractive_energy_lower (x L : ℝ) (hL : 0 < L) (σ : Configuration (n+2))
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (1-θ)*energy x L 0 σ - (14/3)*(minorityCount σ:ℝ)*a^2/θ ≤ energy x L (-a) σ := by
  apply le_csInf (values_nonempty x L (-a) hL σ)
  rintro E ⟨u,hd,hc,hi,hs,hm,rfl⟩
  let v := fromSmooth hd hc
  have hb := stability hd hc hs ha hθ
  have he := csInf_le (values_bddBelow x L 0 hL σ)
    (show homogeneous 0 v / ‖stateLinear (n+2) v‖^2 ∈ values x L 0 σ from
      ⟨u,hd,hc,hi,hs,hm,rfl⟩)
  change energy x L 0 σ ≤ homogeneous 0 v / ‖stateLinear (n+2) v‖^2 at he
  rw [homogeneous_components,zero_mul,add_zero] at he
  have he' := (le_div_iff₀ hm).mp he
  change energy x L 0 σ * massSq v ≤ (1/2)*kineticSq v at he'
  have hp := mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hθ1)
  change _ ≤ homogeneous (-a) v / ‖stateLinear (n+2) v‖^2
  apply (le_div_iff₀ hm).2
  rw [homogeneous_components]
  change ((1-θ)*energy x L 0 σ - (14/3)*(minorityCount σ:ℝ)*a^2/θ)*massSq v ≤
    (1/2)*kineticSq v + (-a)*contactSq v
  change _ ≤ (θ/2)*kineticSq v - a*contactSq v at hb
  calc
    _ = (1-θ)*(energy x L 0 σ * massSq v) +
        (-((14/3)*(minorityCount σ:ℝ)*a^2/θ)*massSq v) := by ring
    _ ≤ (1-θ)*((1/2)*kineticSq v) +
        ((θ/2)*kineticSq v - a*contactSq v) := add_le_add hp hb
    _ = _ := by ring

theorem minority_density_limit {D U : ℝ} (P : DensityPath D U) :
    Tendsto (fun j => (minorityCount (P.spin j):ℝ)/P.V j) atTop (𝓝 (min D U)) := by
  apply (P.down_limit.min P.up_limit).congr
  intro j
  rw [minorityCount,Nat.cast_min]
  have h : Monotone (fun z : ℝ => z/P.V j) :=
    fun _ _ h => div_le_div_of_nonneg_right h (P.volume_pos j).le
  exact h.map_min.symm

theorem normalized_attractive_lower {D U : ℝ} (P : DensityPath D U)
    (j : ℕ) (hj : 2 ≤ P.N j) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (1-θ)*P.normalized 0 j - ((14/3)*a^2/θ)*((minorityCount (P.spin j):ℝ)/P.V j)
      ≤ P.normalized (-a) j := by
  have hn : ∃ n, P.N j = n+2 := ⟨P.N j-2, by omega⟩
  obtain ⟨n,hn⟩ := hn
  have h (N : ℕ) (hN : N = n+2) (σ : Configuration N) :
      (1-θ)*energy 0 (P.V j) 0 σ - (14/3)*(minorityCount σ:ℝ)*a^2/θ ≤
        energy 0 (P.V j) (-a) σ := by
    subst N
    exact attractive_energy_lower 0 (P.V j) (P.volume_pos j) σ ha hθ hθ1
  have hb := div_le_div_of_nonneg_right (h _ hn (P.spin j)) (P.volume_pos j).le
  dsimp only [DensityPath.normalized]
  convert hb using 1
  rw [sub_div]
  ring

theorem attractive_bulk_lower (D U : ℝ) (hD : 0 < D) (hU : 0 < U)
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (1-θ)*bulk 0 (D,U) - ((14/3)*a^2/θ)*min D U ≤ bulk (-a) (D,U) := by
  obtain ⟨P⟩ := positive_densityPath_nonempty D U hD hU
  refine le_of_tendsto_of_tendsto
    (((tendsto_bulk 0 D U hD hU P).const_mul (1-θ)).sub
      ((minority_density_limit P).const_mul ((14/3)*a^2/θ)))
    (tendsto_bulk (-a) D U hD hU P) ?_
  exact (population_atTop P hD).mono fun j hj =>
    normalized_attractive_lower P j hj ha hθ hθ1

theorem energy_mono_coupling (x L : ℝ) (hL : 0 < L) (σ : Configuration d)
    {c c' : ℝ} (hcc' : c ≤ c') : energy x L c σ ≤ energy x L c' σ := by
  apply le_csInf (values_nonempty x L c' hL σ)
  rintro E ⟨u,hd,hc,hi,hs,hm,rfl⟩
  let v := fromSmooth hd hc
  have he := csInf_le (values_bddBelow x L c hL σ)
    (show homogeneous c v / ‖stateLinear d v‖^2 ∈ values x L c σ from
      ⟨u,hd,hc,hi,hs,hm,rfl⟩)
  change energy x L c σ ≤ homogeneous c v / ‖stateLinear d v‖^2 at he
  apply le_trans he
  apply div_le_div_of_nonneg_right _ hm.le
  rcases d with _ | _ | d
  · rw [homogeneous_small c (by omega),homogeneous_small c' (by omega)]
  · rw [homogeneous_small c (by omega),homogeneous_small c' (by omega)]
  · rw [homogeneous_components,homogeneous_components]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hcc' (Finset.sum_nonneg
      (fun _ _ => sq_nonneg _))) _

theorem bulk_mono_coupling (D U : ℝ) (hD : 0 < D) (hU : 0 < U)
    {c c' : ℝ} (hcc' : c ≤ c') : bulk c (D,U) ≤ bulk c' (D,U) := by
  obtain ⟨P⟩ := positive_densityPath_nonempty D U hD hU
  apply le_of_tendsto_of_tendsto (tendsto_bulk c D U hD hU P)
    (tendsto_bulk c' D U hD hU P)
  exact Eventually.of_forall fun j => div_le_div_of_nonneg_right
    (energy_mono_coupling 0 (P.V j) (P.volume_pos j) (P.spin j) hcc') (P.volume_pos j).le

/-- On an actual density path with a vanishing minority density, fixed
attraction has the same limiting energy as the free system whenever the
free Dirichlet energy has a limit. -/
theorem tendsto_attractive_of_free_dilute {D U F a : ℝ}
    (P : DensityPath D U) (hN : ∀ᶠ j in atTop, 2 ≤ P.N j)
    (hM : min D U = 0) (ha : 0 < a)
    (hF : Tendsto (P.normalized 0) atTop (𝓝 F)) :
    Tendsto (P.normalized (-a)) atTop (𝓝 F) := by
  apply tendsto_order.2
  constructor
  · intro z hz
    let θ : ℝ := min (1/2) ((F-z)/(2*(|F|+1)))
    have hA : 0 < |F|+1 := by positivity
    have hθ : 0 < θ := lt_min (by norm_num) (div_pos (sub_pos.mpr hz) (by positivity))
    have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hθ2 : θ ≤ (F-z)/(2*(|F|+1)) := min_le_right _ _
    have hθ3 := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hA)).mp hθ2
    have hθF := mul_le_mul_of_nonneg_left (le_abs_self F) hθ.le
    have hzF : z < (1-θ)*F := by nlinarith only [hθ3,hθF,hθ.le,hz]
    have hlim := (hF.const_mul (1-θ)).sub
      ((minority_density_limit P).const_mul ((14/3)*a^2/θ))
    rw [hM,mul_zero,sub_zero] at hlim
    exact ((hlim.eventually (lt_mem_nhds hzF)).and hN).mono fun j hj =>
      hj.1.trans_le (normalized_attractive_lower P j hj.2 ha hθ hθ1)
  · intro z hz
    refine (hF.eventually (gt_mem_nhds hz)).mono fun j hj => ?_
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (energy_mono_coupling 0 (P.V j) (P.volume_pos j) (P.spin j) (neg_nonpos.mpr ha.le))
      (P.volume_pos j).le) hj

end MaYang.CanonicalBulkMinority
