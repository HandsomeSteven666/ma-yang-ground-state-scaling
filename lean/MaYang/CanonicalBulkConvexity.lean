import MaYang.CanonicalBulkInterior
import Mathlib.Analysis.Convex.Continuous

/-! Convexity of the actual homogeneous Dirichlet spin-density energy. -/
open Set Filter
open scoped Topology
namespace MaYang.CanonicalBulkConvexity
open PhysicalSpin SpinWeights CanonicalHomogeneousDirichlet CanonicalBulkInterior
  CanonicalBulkPadding CanonicalBulkRationalRay CanonicalRepulsiveBulkRay
  CanonicalMultiboxDirichlet CanonicalAttractiveBulkRay

theorem exists_path_with_volume (D U : ℝ) (hD : 0 < D) (hU : 0 < U)
    (V : ℕ → ℝ) (hV : ∀ j, 0 < V j) (hv : Tendsto V atTop atTop) :
    ∃ P : DensityPath D U, P.V = V := by
  classical
  let k (j : ℕ) := ⌊D*V j⌋₊
  let l (j : ℕ) := ⌊U*V j⌋₊
  have hr (A : ℝ) (hA : 0 < A) : Tendsto (fun j => (⌊A*V j⌋₊ : ℝ)/V j) atTop (𝓝 A) := by
    apply floor_div_length hv
    · apply tendsto_const_nhds.congr
      intro j
      field_simp [(hV j).ne']
    · exact Eventually.of_forall (fun j => mul_nonneg hA.le (hV j).le)
  choose σ hσ using (fun j => exists_downCount (k j+l j) (k j) (Nat.le_add_right _ _))
  refine ⟨⟨V,hV,hv,fun j => k j+l j,σ,?_,?_⟩,rfl⟩
  · simpa only [hσ] using hr D hD
  · have he (j : ℕ) : upCount (σ j) = l j := by rw [upCount,hσ,Nat.add_sub_cancel_left]
    simpa only [he] using hr U hU

theorem upCount_append (m k : ℕ) (σ : Configuration m) (τ : Configuration k) :
    upCount (appendConfiguration σ τ) = upCount σ + upCount τ := by
  have h := downCount_appendConfiguration σ τ
  have h1 := downCount_le σ
  have h2 := downCount_le τ
  simp only [upCount]
  omega

noncomputable def bulk (c : ℝ) (ρ : ℝ × ℝ) : ℝ :=
  if h : 0 < ρ.1 ∧ 0 < ρ.2 then
    Classical.choose (exists_positive_bulk_limit ρ.1 ρ.2 c h.1 h.2)
  else 0

theorem tendsto_bulk (c D U : ℝ) (hD : 0 < D) (hU : 0 < U)
    (P : DensityPath D U) :
    Tendsto (P.normalized c) atTop (𝓝 (bulk c (D,U))) := by
  unfold bulk
  rw [dif_pos (show 0 < (D,U).1 ∧ 0 < (D,U).2 from ⟨hD,hU⟩)]
  exact Classical.choose_spec (exists_positive_bulk_limit D U c hD hU) P

theorem volume_atTop_linear (a : ℝ) (ha : 0 < a) :
    Tendsto (fun j : ℕ => a*((j:ℝ)+1)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).eventually
    (eventually_ge_atTop (b/a))] with j hj
  have h := (div_le_iff₀ ha).mp hj
  nlinarith only [h,ha]

theorem population_atTop {D U : ℝ} (P : DensityPath D U) (hD : 0 < D) :
    ∀ᶠ j in atTop, 2 ≤ P.N j := by
  filter_upwards [(index_atTop_of_ratio P.volume_atTop P.down_limit hD).eventually
    (eventually_ge_atTop (2:ℕ))] with j hj
  exact hj.trans (downCount_le _)

theorem tendsto_bulk_translated (c D U : ℝ) (hD : 0 < D) (hU : 0 < U)
    (P : DensityPath D U) (x : ℕ → ℝ) :
    Tendsto (fun j => energy (x j) (P.V j) c (P.spin j)/P.V j)
      atTop (𝓝 (bulk c (D,U))) := by
  apply (tendsto_bulk c D U hD hU P).congr'
  filter_upwards [population_atTop P hD] with j hp
  dsimp only [DensityPath.normalized]
  rw [energy_translation 0 (x j) (P.V j) c (P.volume_pos j) hp]

theorem bulk_mix (c D U E F a b : ℝ) (hD : 0 < D) (hU : 0 < U)
    (hE : 0 < E) (hF : 0 < F) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    bulk c (a*D+b*E,a*U+b*F) ≤ a*bulk c (D,U)+b*bulk c (E,F) := by
  let V (j : ℕ) := (j:ℝ)+1
  have hV (j : ℕ) : 0 < V j := by dsimp only [V]; positivity
  obtain ⟨P,hP⟩ := exists_path_with_volume D U hD hU (fun j => a*V j)
    (fun j => mul_pos ha (hV j)) (volume_atTop_linear a ha)
  obtain ⟨Q,hQ⟩ := exists_path_with_volume E F hE hF (fun j => b*V j)
    (fun j => mul_pos hb (hV j)) (volume_atTop_linear b hb)
  have vP (j : ℕ) : P.V j = a*V j := congrFun hP j
  have vQ (j : ℕ) : Q.V j = b*V j := congrFun hQ j
  have vSum (j : ℕ) : P.V j + Q.V j = V j := by
    rw [vP,vQ,← add_mul,hab,one_mul]
  have scale (a d v : ℝ) (hv : 0 < v) (ha : 0 < a) :
      d/v = a*(d/(a*v)) := by field_simp [hv.ne',ha.ne']; ring
  let R : DensityPath (a*D+b*E) (a*U+b*F) := by
    refine ⟨V,hV,?_,fun j => P.N j + Q.N j,fun j => appendConfiguration (P.spin j) (Q.spin j),?_,?_⟩
    · simpa only [one_mul] using volume_atTop_linear 1 zero_lt_one
    · refine (P.down_limit.const_mul a |>.add (Q.down_limit.const_mul b)).congr ?_
      intro j
      simp only [downCount_appendConfiguration,Nat.cast_add,add_div]
      rw [vP,vQ,← scale a _ _ (hV j) ha,← scale b _ _ (hV j) hb]
    · refine (P.up_limit.const_mul a |>.add (Q.up_limit.const_mul b)).congr ?_
      intro j
      simp only [upCount_append,Nat.cast_add,add_div]
      rw [vP,vQ,← scale a _ _ (hV j) ha,← scale b _ _ (hV j) hb]
  refine le_of_tendsto_of_tendsto (tendsto_bulk c _ _ (by positivity) (by positivity) R)
    ((tendsto_bulk c D U hD hU P |>.const_mul a).add
      ((tendsto_bulk c E F hE hF Q).const_mul b)) ?_
  filter_upwards [population_atTop P hD,population_atTop Q hE] with j hp hq
  have hh := energy_adjacent_append (P.spin j) (Q.spin j) (show 2 ≤ P.N j + Q.N j by omega)
    0 (P.V j) (Q.V j) c (P.volume_pos j) (Q.volume_pos j)
  rw [vSum, zero_add, energy_translation (P.V j) 0 (Q.V j) c (Q.volume_pos j) hq] at hh
  have h := div_le_div_of_nonneg_right hh (hV j).le
  change energy 0 (V j) c (appendConfiguration (P.spin j) (Q.spin j))/V j ≤
    a*(energy 0 (P.V j) c (P.spin j)/P.V j) + b*(energy 0 (Q.V j) c (Q.spin j)/Q.V j)
  refine h.trans_eq ?_
  rw [add_div]
  congr 1
  · calc
      _ = a * (energy 0 (P.V j) c (P.spin j) / (a*V j)) := scale a _ _ (hV j) ha
      _ = _ := by rw [← vP]
  · calc
      _ = b * (energy 0 (Q.V j) c (Q.spin j) / (b*V j)) := scale b _ _ (hV j) hb
      _ = _ := by rw [← vQ]

def positiveDensities : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0

theorem bulk_convexOn (c : ℝ) : ConvexOn ℝ positiveDensities (bulk c) := by
  refine ⟨(convex_Ioi (0:ℝ)).prod (convex_Ioi (0:ℝ)),?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 < x.1 ∧ 0 < x.2 := hx
  have hy' : 0 < y.1 ∧ 0 < y.2 := hy
  rcases ha.eq_or_lt with h | ha'
  · have h0 : a = 0 := h.symm
    have h1 : b = 1 := by linarith
    simp [h0,h1]
  rcases hb.eq_or_lt with h | hb'
  · have h0 : b = 0 := h.symm
    have h1 : a = 1 := by linarith
    simp [h0,h1]
  exact bulk_mix c x.1 x.2 y.1 y.2 a b hx'.1 hx'.2 hy'.1 hy'.2 ha' hb' hab

theorem bulk_locallyLipschitzOn (c : ℝ) : LocallyLipschitzOn positiveDensities (bulk c) :=
  (bulk_convexOn c).locallyLipschitzOn (isOpen_Ioi.prod isOpen_Ioi)

theorem bulk_continuousOn (c : ℝ) : ContinuousOn (bulk c) positiveDensities :=
  (bulk_convexOn c).continuousOn (isOpen_Ioi.prod isOpen_Ioi)

end MaYang.CanonicalBulkConvexity
