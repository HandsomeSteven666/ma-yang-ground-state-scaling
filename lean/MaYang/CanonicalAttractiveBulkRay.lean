import MaYang.CanonicalRepulsiveBulkRay
import MaYang.AttractiveStability
import MaYang.ScalarSameSpinTrace

/-! Stability and the homogeneous Dirichlet ray limit at fixed attraction. -/
open Set Function Filter
open scoped Topology BigOperators
namespace MaYang.CanonicalAttractiveBulkRay
open PhysicalSpin ManyBodyCoordinates SmoothTrappedTrial TrappedGraphLinear
  CanonicalHomogeneousDirichlet CanonicalHomogeneousGraph CanonicalTensorEnergy
  CanonicalBoxLowerLift CanonicalSmoothScalar CanonicalRepulsiveBulkRay
  CanonicalBulkSpinRelabel SpinOrbitComponent SpinWeights AttractiveStability
  RankShiftGraph FermionicSector ScalarSameSpinTrace
variable {d n : ℕ}

def flip (σ : Configuration d) : Configuration d := fun i => !σ i

theorem flip_eq_iff (σ : Configuration d) (i j : Fin d) :
    flip σ i = flip σ j ↔ σ i = σ j := by
  cases hi : σ i <;> cases hj : σ j <;> simp [flip,hi,hj]

theorem flip_antisym (σ : Configuration d) (u : Cartesian d → ℂ) :
    blockAntisym (flip σ) u ↔ blockAntisym σ u := by
  constructor
  · intro h i j hij hs
    exact h i j hij ((flip_eq_iff σ i j).2 hs)
  · intro h i j hij hs
    exact h i j hij ((flip_eq_iff σ i j).1 hs)

theorem flip_downCount (σ : Configuration d) :
    downCount (flip σ) = d - downCount σ := by
  classical
  let P (i : Fin d) : Prop := σ i = false
  have hp : Fintype.card {i : Fin d // P i} = downCount σ := by
    rw [Fintype.card_subtype]
    rfl
  have hq : Fintype.card {i : Fin d // ¬P i} = d - downCount σ := by
    rw [Fintype.card_subtype_compl,hp,Fintype.card_fin]
  rw [Fintype.card_subtype] at hq
  rw [← hq]
  unfold downCount
  congr 1
  ext i
  cases hi : σ i <;> simp [P,flip,hi]

theorem downCount_le (σ : Configuration d) : downCount σ ≤ d := by
  unfold downCount
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin d))) (p := fun i => σ i = false)

theorem true_of_count_zero (σ : Configuration d) (h : downCount σ = 0) (i : Fin d) :
    σ i = true := by
  cases hi : σ i
  · have hm : i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => σ i = false) := by
      simp [hi]
    unfold downCount at h
    rw [Finset.card_eq_zero.mp h] at hm
    exact (Finset.not_mem_empty _ hm).elim
  · rfl

theorem component_stability_oriented {σ : Configuration (n+2)} {u : Cartesian (n+2) → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hs : blockAntisym σ u)
    (hσ : 2*downCount σ ≤ n+2) {a : ℝ} (ha : 0 < a) :
    -(5 * ((n+2 : ℕ) : ℝ) * a^2) * massSq (fromSmooth hd hc) ≤
      (1/2)*kineticSq (fromSmooth hd hc) - a*contactSq (fromSmooth hd hc) := by
  let v := fromSmooth hd hc
  have hnon : 0 ≤ massSq v := sq_nonneg _
  have hpc := fromSmooth_scalarSector hd hc hs
  rcases n with _ | n
  · have hb := two_component_stability v ha (by norm_num : (0:ℝ) < 1)
    simp only [div_one] at hb
    change -(5 * ((0+2 : ℕ) : ℝ) * a^2) * massSq v ≤ _
    calc
      _ ≤ -((14/3)*a^2) * massSq v := by
        apply mul_le_mul_of_nonneg_right _ hnon
        push_cast
        nlinarith [sq_nonneg a]
      _ ≤ _ := hb
  by_cases hz : downCount σ = 0
  · have hcontact : contactSq v = 0 := by
      unfold contactSq
      apply Finset.sum_eq_zero
      intro p hp
      rw [same_spin_trace_zero hpc p hp
        ((true_of_count_zero σ hz p.1).trans (true_of_count_zero σ hz p.2).symm)]
      simp
    rw [show contactSq (fromSmooth hd hc) = 0 from hcontact,mul_zero,sub_zero]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hnon)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  let M := downCount σ
  let U := n+1+2-M
  let m := U-2
  let k := M-1
  have hU : m+2=U := by dsimp [m,U,M]; omega
  have hK : k+1=M := by dsimp [k,M]; omega
  obtain ⟨e,hL,hR⟩ := spin_partition σ (show downCount σ = k+1 from hK.symm)
    (show n+1+2-(k+1)=m+2 by rw [hK,hU])
  have hb := component_lower e (extend σ v) (extend_fermionic hpc)
    σ hL hR ha (by norm_num : (0:ℝ) < 1)
  rw [extend_base hpc] at hb
  simp only [div_one] at hb
  change -(5 * ((n+1+2 : ℕ) : ℝ) * a^2) * massSq v ≤ _
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_right _ hnon
  apply neg_le_neg
  have hk : ((k:ℕ):ℝ)+1 ≤ ((n+1+2:ℕ):ℝ) := by
    exact_mod_cast (show k+1 ≤ n+1+2 by rw [hK]; dsimp [M]; omega)
  have hh := mul_le_mul_of_nonneg_right hk (sq_nonneg a)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg a), sq_nonneg a]

theorem component_stability {σ : Configuration (n+2)} {u : Cartesian (n+2) → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hs : blockAntisym σ u)
    {a : ℝ} (ha : 0 < a) :
    -(5 * ((n+2 : ℕ) : ℝ) * a^2) * massSq (fromSmooth hd hc) ≤
      homogeneous (-a) (fromSmooth hd hc) := by
  have hb : -(5 * ((n+2 : ℕ) : ℝ) * a^2) * massSq (fromSmooth hd hc) ≤
      (1/2)*kineticSq (fromSmooth hd hc) - a*contactSq (fromSmooth hd hc) := by
    by_cases h : 2*downCount σ ≤ n+2
    · exact component_stability_oriented hd hc hs h ha
    · apply component_stability_oriented hd hc ((flip_antisym σ u).2 hs) _ ha
      rw [flip_downCount]
      omega
  rw [homogeneous_components]
  change _ ≤ (1/2)*kineticSq (fromSmooth hd hc) + (-a) * contactSq (fromSmooth hd hc)
  simpa [sub_eq_add_neg] using hb

theorem energy_stability (x L c : ℝ) (hL : 0 < L)
    (σ : Configuration d) : -(5 * (d:ℝ) * c^2) ≤ energy x L c σ := by
  by_cases h : 0 ≤ c
  · exact (neg_nonpos.mpr (by positivity)).trans (energy_nonneg x L c hL h σ)
  have hc' : 0 < -c := neg_pos.mpr (lt_of_not_ge h)
  apply le_csInf (values_nonempty x L c hL σ)
  rintro _ ⟨u,hd,hcu,_,hs,hm,rfl⟩
  apply (le_div_iff₀ hm).2
  rcases d with _ | _ | n
  · rw [homogeneous_small c (by omega)]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hm.le)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · rw [homogeneous_small c (by omega)]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hm.le)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [neg_neg,neg_sq] using component_stability hd hcu hs hc'

theorem rayEnergy_normalized_bddBelow_all (hd : 2 ≤ d) (σ : Configuration d) (L c : ℝ)
    (hL : 0 < L) :
    BddBelow (range fun m => rayEnergy (show 0 < d by omega) σ L c m / (m:ℝ)) := by
  refine ⟨-(5 * (d:ℝ) * c^2),?_⟩
  rintro _ ⟨m,rfl⟩
  by_cases hm : m=0
  · simpa [hm,rayEnergy] using (neg_nonpos.mpr (show 0 ≤ 5 * (d:ℝ) * c^2 by positivity))
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  change -(5 * (d:ℝ) * c^2) ≤ rayEnergy (show 0 < d by omega) σ L c m / (m:ℝ)
  rw [rayEnergy,if_neg hm,le_div_iff₀ hm']
  have h := energy_stability 0 ((m:ℝ)*L) c (mul_pos hm' hL)
    (repeatSpin (show 0 < d by omega) σ m)
  convert h using 1
  push_cast
  ring

theorem rayEnergy_perLength_tendsto_all (hd : 2 ≤ d) (σ : Configuration d) (L c : ℝ)
    (hL : 0 < L) :
    Tendsto (fun m : ℕ => rayEnergy (show 0 < d by omega) σ L c m / ((m:ℝ)*L)) atTop
      (𝓝 ((rayEnergy_subadditive hd σ L c hL).lim / L)) := by
  have h := (rayEnergy_subadditive hd σ L c hL).tendsto_lim
    (rayEnergy_normalized_bddBelow_all hd σ L c hL)
  simpa only [div_div] using h.div_const L

/-- Genuine homogeneous Dirichlet limits at all real couplings, translated
arbitrarily and along any ordering of exactly repeated spin populations. -/
theorem bulk_perLength_tendsto_of_weight_all (hd : 2 ≤ d) (σ : Configuration d)
    (L c : ℝ) (hL : 0 < L) (x : ℕ → ℝ)
    (τ : (m : ℕ) → Configuration (m*d))
    (hτ : ∀ m, weight (τ m) = (m:ℝ) * weight σ) :
    Tendsto (fun m : ℕ => energy (x m) ((m:ℝ)*L) c (τ m) / ((m:ℝ)*L)) atTop
      (𝓝 ((rayEnergy_subadditive hd σ L c hL).lim / L)) := by
  apply (rayEnergy_perLength_tendsto_all hd σ L c hL).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have hm' : 0 < (m:ℝ)*L := mul_pos (Nat.cast_pos.mpr hm) hL
  have hN := block_count_le hd hm
  have he := energy_of_same_weight 0 ((m:ℝ)*L) c hN
    (repeatSpin (show 0 < d by omega) σ m) (τ m) ((repeatSpin_weight _ σ m).trans (hτ m).symm)
  simp only [rayEnergy, if_neg (show m ≠ 0 by omega), he,
    energy_translation 0 (x m) _ c hm' hN]

/-- Enlarging the interval never raises the physical Dirichlet infimum. -/
theorem energy_mono_interval (x y L R c : ℝ) (hL : 0 < L) (hR : 0 < R)
    (hxy : y ≤ x) (hRight : x+L ≤ y+R) (σ : Configuration d) :
    energy y R c σ ≤ energy x L c σ := by
  apply le_csInf (values_nonempty x L c hL σ)
  intro q hq
  apply csInf_le (values_bddBelow y R c hR σ)
  rcases hq with ⟨u,hd,hc,hs,ha,hm,rfl⟩
  refine ⟨u,hd,hc,?_,ha,hm,rfl⟩
  intro v hv i hi
  have h := hs hv i hi
  exact ⟨hxy.trans_lt h.1,h.2.trans_le hRight⟩

theorem ray_limit_infimum (hd : 2 ≤ d) (σ : Configuration d) (L c : ℝ)
    (hL : 0 < L) :
    (rayEnergy_subadditive hd σ L c hL).lim =
      sInf ((fun m : ℕ => rayEnergy (show 0 < d by omega) σ L c m / (m:ℝ)) '' Ici 1) := by
  rw [Subadditive.lim]

/-- Extensive stability survives passage to the actual bulk limit. -/
theorem ray_limit_stability (hd : 2 ≤ d) (σ : Configuration d) (L c : ℝ)
    (hL : 0 < L) :
    -(5 * (d:ℝ) * c^2) / L ≤ (rayEnergy_subadditive hd σ L c hL).lim / L := by
  apply (le_div_iff₀ hL).2
  rw [div_mul_cancel₀ _ hL.ne']
  rw [ray_limit_infimum hd σ L c hL]
  apply le_csInf
  · exact (nonempty_Ici (a := (1:ℕ))).image _
  rintro _ ⟨m,hm,rfl⟩
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  change -(5 * (d:ℝ) * c^2) ≤ rayEnergy (show 0 < d by omega) σ L c m / (m:ℝ)
  rw [rayEnergy,if_neg (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm)),le_div_iff₀ hm']
  have h := energy_stability 0 ((m:ℝ)*L) c (mul_pos hm' hL)
    (repeatSpin (show 0 < d by omega) σ m)
  convert h using 1
  push_cast
  ring


end MaYang.CanonicalAttractiveBulkRay
