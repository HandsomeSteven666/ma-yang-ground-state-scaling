import MaYang.AttractiveSite
import MaYang.NearestGapAccounting

/-! Attractive contact estimate on a majority slice with fixed minority sites.
The final bound contains no chosen intervals or sorting function. -/
open MeasureTheory Filter Set
open scoped BigOperators Interval NNReal
namespace MaYang.AttractiveMajority
open ManyBodyCoordinates CartesianWeakGraph FermionicSector
open RankShiftSmoothIntegrable CoordinateOccupation DoubleOccupation
open AttractiveSite IntervalOrbital AttractiveTent NearestGapAccounting MinorityHardy HardCoreDrift

variable {m k : ℕ}

noncomputable def siteK (u : Cartesian (m+2) → ℂ) (i : Fin (m+2)) (c d : ℝ) : ℝ :=
  ∫ w : Cartesian (m+1), ∫ r in (c-d)..(c+d), ‖partialAt u i (i.insertNth r w)‖^2

noncomputable def siteD (u : Cartesian (m+2) → ℂ) (i : Fin (m+2)) (c : ℝ) : ℝ :=
  ∫ w : Cartesian (m+1), ‖u (i.insertNth c w)‖^2

theorem sum_siteK_le {u : Cartesian (m+2) → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (i : Fin (m+2)) (c d : Fin (k+1) → ℝ)
    (hd : ∀ j, 0<d j) (hdis : ∀ j l, j≠l →
      Disjoint (Ioc (c j-d j) (c j+d j)) (Ioc (c l-d l) (c l+d l))) :
    (∑ j, siteK u i (c j) (d j)) ≤ ∫ x, ‖partialAt u i x‖^2 := by
  classical
  let J := joinCoordinate i
  let F (x : Cartesian (m+2)) := ‖partialAt u i x‖^2
  let B (p : Cartesian (m+1) × ℝ) := F (J p)
  let I (j : Fin (k+1)) : Set (Cartesian (m+1) × ℝ) := {p | p.2∈Ioc (c j-d j) (c j+d j)}
  have hK : Integrable F := by
    have hP : Continuous (partialAt u i) :=
      (hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
    exact (hP.norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp))
  have hB : Integrable B (volume.prod volume) :=
    ((joinCoordinate_volume i).integrable_comp_emb J.measurableEmbedding).2 hK
  have hI (j : Fin (k+1)) : Integrable ((I j).indicator B) (volume.prod volume) :=
    hB.indicator (measurable_snd measurableSet_Ioc)
  have hsite (j : Fin (k+1)) :
      siteK u i (c j) (d j) = ∫ p, (I j).indicator B p ∂(volume.prod volume) := by
    rw [integral_prod _ (hI j)]
    unfold siteK
    apply integral_congr_ae
    filter_upwards with w
    rw [intervalIntegral.integral_of_le (by linarith [hd j]),← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [hsite]
  rw [← integral_finset_sum _ (fun j _ => hI j)]
  have hB_eq : (∫ p, B p ∂(volume.prod volume)) = ∫ x, F x :=
    (joinCoordinate_volume i).integral_comp J.measurableEmbedding F
  rw [← hB_eq]
  apply integral_mono (integrable_finset_sum _ (fun j _ => hI j)) hB
  intro p
  change (∑ j, (I j).indicator B p) ≤ B p
  by_cases h : ∃ j, p∈I j
  · obtain ⟨j,hj⟩ := h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j),indicator_of_mem hj]
    intro l _ hlj
    apply indicator_of_not_mem
    intro hl
    exact Set.disjoint_left.mp (hdis l j hlj) hl hj
  · have he (j : Fin (k+1)) : (I j).indicator B p = 0 :=
      indicator_of_not_mem (fun hj => h ⟨j,hj⟩) _
    simp only [he,Finset.sum_const_zero]
    exact sq_nonneg _

private theorem edge_real {x : Cartesian (k+1)} (hx : StrictMono x) (i : Fin k) :
    (inverseEdge x i : ℝ) = (x i.succ-x i.castSucc)⁻¹ :=
  Real.coe_toNNReal _ (inv_nonneg.2 (sub_nonneg.2 (hx (Fin.castSucc_lt_succ i)).le))

theorem sites_cost {x : Cartesian (k+1)} (hx : StrictMono x) {a α β : ℝ}
    (ha : 0<a) (hα : 0<α) (hβ : 0<β) :
    (∑ j : Fin (k+1), (a*(nearInv (inverseEdge x) j:ℝ)+2*a^2/(3*α))) ≤
      (2/3)*(k+1:ℝ)*a^2/α+(β/8)*orderedInverseSq x+(k:ℝ)*(4*a^2/β) := by
  have hn : (∑ j : Fin (k+1), (nearInv (inverseEdge x) j:ℝ)) ≤
      2*∑ i : Fin k, (inverseEdge x i:ℝ) := by
    exact_mod_cast sum_nearInv_le (inverseEdge x)
  have hna := mul_le_mul_of_nonneg_left hn ha.le
  have hq : (∑ i : Fin k, (inverseEdge x i:ℝ)^2) ≤ (1/2)*orderedInverseSq x := by
    simp_rw [edge_real hx]
    have he (i : Fin k) : ((x i.succ-x i.castSucc)⁻¹)^2 = invGap x i.castSucc i.succ ^ 2 := by
      unfold invGap
      rw [show x i.succ-x i.castSucc = -(x i.castSucc-x i.succ) by ring,inv_neg,neg_sq]
    simp_rw [he]
    exact adjacent_sq_le x
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun i _ => inverse_gap_lower β a (inverseEdge x i:ℝ) hβ)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at hs
  have hqa := mul_le_mul_of_nonneg_left hq (by positivity : 0≤β/4)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,Nat.cast_add,Nat.cast_one]
  rw [show ((k:ℝ)+1)*(2*a^2/(3*α)) = (2/3)*((k:ℝ)+1)*a^2/α by
    field_simp [hα.ne']; ring]
  nlinarith only [hna,hs,hqa]

theorem smooth_all_sorted_lower {u : Cartesian (m+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (v : Ltwo (m+2)) (hv : ⇑v =ᵐ[volume] u)
    (ho : ∀ i j : Fin (m+2), i≠j →
      (fun x => v (permCoordinates (Equiv.swap i j) x)) =ᵐ[volume] (fun x => -v x))
    (c : Cartesian (k+1)) (hs : StrictMono c) {a α β : ℝ} (ha : 0<a) (hα : 0<α) (hβ : 0<β) :
    (α/2)*(∑ i, ∫ x, ‖partialAt u i x‖^2) - a*(∑ j, ∑ i, siteD u i (c j)) ≥
      -((2/3)*(k+1:ℝ)*a^2/α+(β/8)*orderedInverseSq c+(k:ℝ)*(4*a^2/β))*‖v‖^2 := by
  let cap := 3*α/(2*a)
  let d := width c cap
  let B (j : Fin (k+1)) := a*(nearInv (inverseEdge c) j:ℝ)+2*a^2/(3*α)
  have hd (j) : 0<d j := width_pos c cap (by dsimp [cap]; positivity) j
  have hB (j) : 0≤B j := by dsimp [B]; positivity
  have hlo (j : Fin (k+1)) :
      (α/2)*(∑ i, siteK u i (c j) (d j)) - a*(∑ i, siteD u i (c j)) ≥ -B j*‖v‖^2 := by
    let P := fun i : Fin (m+2) => coordinateProj i (orbital_memLp (c j) (d j))
      (orbital_norm (c j) (d j) (hd j)) v
    have hP : (∑ i, ‖P i‖^2) ≤ ‖v‖^2 :=
      coordinate_occupation_le Finset.univ _ _ v (fun i _ l _ h => ho i l h)
    have hl (i : Fin (m+2)) : -B j*‖P i‖^2 ≤
        (α/2)*siteK u i (c j) (d j)-a*siteD u i (c j) := by
      exact (mul_le_mul_of_nonneg_right (neg_le_neg (coefficient_bound c ha hα j))
        (sq_nonneg _)).trans (smooth_site_lower hu hc v hv i (c j) (hd j) ha hα (width_le_cap c cap j))
    have HH := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hl i)
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at HH
    apply (mul_le_mul_of_nonpos_left hP (neg_nonpos.2 (hB j))).trans HH
  have HH := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hlo j)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_neg_distrib] at HH
  have hK : (∑ j, ∑ i, siteK u i (c j) (d j)) ≤ ∑ i, ∫ x, ‖partialAt u i x‖^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun i _ => sum_siteK_le hu hc i c d hd (fun _ _ h => intervals_disjoint hs cap h))
  have hK' := mul_le_mul_of_nonneg_left hK (by positivity : 0≤α/2)
  have hcost := mul_le_mul_of_nonneg_right (sites_cost hs ha hα hβ) (sq_nonneg ‖v‖)
  change (∑ j : Fin (k+1), B j)*‖v‖^2 ≤ _ at hcost
  linarith only [HH,hK',hcost]

theorem smooth_all_sites_lower {u : Cartesian (m+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (v : Ltwo (m+2)) (hv : ⇑v =ᵐ[volume] u)
    (ho : ∀ i j : Fin (m+2), i≠j →
      (fun x => v (permCoordinates (Equiv.swap i j) x)) =ᵐ[volume] (fun x => -v x))
    (z : Cartesian (k+1)) (hz : Function.Injective z) {a α β : ℝ} (ha : 0<a) (hα : 0<α) (hβ : 0<β) :
    (α/2)*(∑ i, ∫ x, ‖partialAt u i x‖^2) - a*(∑ j, ∑ i, siteD u i (z j)) ≥
      -((2/3)*(k+1:ℝ)*a^2/α+(β/8)*orderedInverseSq z+(k:ℝ)*(4*a^2/β))*‖v‖^2 := by
  let τ := (RankShiftDrift.rankPerm z hz).symm
  have h := smooth_all_sorted_lower hu hc v hv ho (z ∘ τ)
    (RankShiftPartition.sorted_strictMono z hz) ha hα hβ
  have he : (∑ j, ∑ i, siteD u i ((z ∘ τ) j)) = ∑ j, ∑ i, siteD u i (z j) :=
    Fintype.sum_equiv τ _ _ (fun _ => rfl)
  rwa [he,ordered_relabel] at h

end MaYang.AttractiveMajority
