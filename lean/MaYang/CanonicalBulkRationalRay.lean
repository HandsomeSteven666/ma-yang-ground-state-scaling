import MaYang.CanonicalBulkPadding
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter
open scoped Topology
namespace MaYang.CanonicalBulkRationalRay

theorem floor_div_length {f L : ℕ → ℝ} {q : ℝ}
    (hL : Tendsto L atTop atTop) (hq : Tendsto (fun j => f j / L j) atTop (𝓝 q))
    (hf : ∀ᶠ j in atTop, 0 ≤ f j) :
    Tendsto (fun j => (⌊f j⌋₊ : ℝ) / L j) atTop (𝓝 q) := by
  have hi := tendsto_inv_atTop_zero.comp hL
  have hl : Tendsto (fun j => f j / L j - (L j)⁻¹) atTop (𝓝 q) := by
    simpa only [Function.comp_def,sub_zero] using hq.sub hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hq ?_ ?_
  · filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with j hj
    rw [← one_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [Nat.lt_floor_add_one (f j)]) hj.le
  · filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),hf] with j hj hfj
    exact div_le_div_of_nonneg_right (Nat.floor_le hfj) hj.le

theorem ceil_div_length {f L : ℕ → ℝ} {q : ℝ}
    (hL : Tendsto L atTop atTop) (hq : Tendsto (fun j => f j / L j) atTop (𝓝 q))
    (hf : ∀ᶠ j in atTop, 0 ≤ f j) :
    Tendsto (fun j => (⌈f j⌉₊ : ℝ) / L j) atTop (𝓝 q) := by
  have hi := tendsto_inv_atTop_zero.comp hL
  have hu : Tendsto (fun j => f j / L j + (L j)⁻¹) atTop (𝓝 q) := by
    simpa only [Function.comp_def,add_zero] using hq.add hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq hu ?_ ?_
  · filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with j hj
    exact div_le_div_of_nonneg_right (Nat.le_ceil (f j)) hj.le
  · filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),hf] with j hj hfj
    rw [← one_div,← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hfj).le hj.le

theorem eventually_nonneg_of_ratio {f L : ℕ → ℝ} {q : ℝ}
    (hL : Tendsto L atTop atTop) (hq : Tendsto (fun j => f j / L j) atTop (𝓝 q))
    (hq' : 0 < q) : ∀ᶠ j in atTop, 0 ≤ f j := by
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),hq.eventually (lt_mem_nhds hq')]
    with j hj hfj
  simpa only [zero_mul] using ((lt_div_iff₀ hj).mp (show 0 < f j / L j from hfj)).le

theorem index_atTop_of_ratio {r : ℕ → ℕ} {L : ℕ → ℝ} {q : ℝ}
    (hL : Tendsto L atTop atTop) (hq : Tendsto (fun j => (r j:ℝ) / L j) atTop (𝓝 q))
    (hq' : 0 < q) : Tendsto r atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hL.eventually (eventually_gt_atTop (max 0 ((b:ℝ)/(q/2)))),
    hq.eventually (lt_mem_nhds (show q/2 < q by linarith))] with j hj hqj
  have h0 : 0 < L j := (le_max_left _ _).trans_lt hj
  have h1 : (b:ℝ) < L j * (q/2) :=
    (div_lt_iff₀ (by linarith : 0 < q/2)).mp ((le_max_right _ _).trans_lt hj)
  have h2 : (q/2)*L j < (r j:ℝ) :=
    (lt_div_iff₀ h0).mp (show q/2 < (r j:ℝ)/L j from hqj)
  exact_mod_cast (show (b:ℝ) ≤ (r j:ℝ) by linarith)

open PhysicalSpin CanonicalHomogeneousDirichlet CanonicalAttractiveBulkRay
  CanonicalRepulsiveBulkRay CanonicalBulkPadding SpinWeights
variable {d : ℕ}

def upCount {d : ℕ} (σ : Configuration d) : ℕ := d-downCount σ

theorem down_add_up {d : ℕ} (σ : Configuration d) :
    downCount σ + upCount σ = d := Nat.add_sub_of_le (downCount_le σ)

theorem repeat_upCount (hd : 0 < d) (σ : Configuration d) (m : ℕ) :
    upCount (repeatSpin hd σ m) = m * upCount σ := by
  rw [upCount,repeatSpin_downCount,upCount,Nat.mul_sub_left_distrib]

noncomputable def bulkRayLimit (hd : 2 ≤ d) (σ : Configuration d)
    (L c : ℝ) (hL : 0 < L) : ℝ :=
  (rayEnergy_subadditive hd σ L c hL).lim / L

theorem repeated_energy_scaled_limit (hd : 2 ≤ d) (σ : Configuration d)
    (L c : ℝ) (hL : 0 < L) (V : ℕ → ℝ) (hV : ∀ j, 0 < V j) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun j => (m j:ℝ)/V j) atTop (𝓝 L⁻¹)) :
    Tendsto (fun j => energy 0 ((m j:ℝ)*L) c (repeatSpin (show 0 < d by omega) σ (m j)) / V j)
      atTop (𝓝 (bulkRayLimit hd σ L c hL)) := by
  have h := (rayEnergy_perLength_tendsto_all hd σ L c hL).comp hm
  have hr' : Tendsto (fun j => ((m j:ℝ)*L) / V j) atTop (𝓝 1) := by
    convert hr.mul_const L using 1
    · funext j
      ring
    · congr 1
      exact (inv_mul_cancel₀ hL.ne').symm
  have hh : Tendsto (fun j => (rayEnergy (show 0 < d by omega) σ L c (m j) /
      ((m j:ℝ)*L))*(((m j:ℝ)*L)/V j)) atTop (𝓝 (bulkRayLimit hd σ L c hL)) := by
    simpa only [Function.comp_def,bulkRayLimit,mul_one] using h.mul hr'
  apply hh.congr'
  filter_upwards [hm.eventually (eventually_gt_atTop (0:ℕ))] with j hj
  have hm' : (m j:ℝ) ≠ 0 := (Nat.cast_pos.mpr hj : 0 < (m j:ℝ)).ne'
  rw [rayEnergy,if_neg hj.ne']
  field_simp [hm',hL.ne',(hV j).ne']

theorem tendsto_of_pad_sandwich (hd : 2 ≤ d) (σ : Configuration d)
    (L c ℓ : ℝ) (hL : 0 < L) (hℓ : 0 < ℓ) (V : ℕ → ℝ) (hV : ∀ j, 0 < V j)
    (N : ℕ → ℕ) (τ : (j : ℕ) → Configuration (N j))
    (hN : Tendsto (fun j => (N j:ℝ)/V j) atTop (𝓝 ((d:ℝ)/L)))
    (l u : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hu : Tendsto u atTop atTop)
    (hlr : Tendsto (fun j => (l j:ℝ)/V j) atTop (𝓝 L⁻¹))
    (hur : Tendsto (fun j => (u j:ℝ)/V j) atTop (𝓝 L⁻¹))
    (hlo : ∀ᶠ j in atTop, l j * downCount σ ≤ downCount (τ j) ∧
      l j * upCount σ ≤ upCount (τ j) ∧
      ℓ * ((N j:ℝ)-(l j:ℝ)*d) ≤ V j-(l j:ℝ)*L)
    (hhi : ∀ᶠ j in atTop, downCount (τ j) ≤ u j * downCount σ ∧
      upCount (τ j) ≤ u j * upCount σ ∧
      ℓ * ((u j:ℝ)*d-(N j:ℝ)) ≤ (u j:ℝ)*L-V j) :
    Tendsto (fun j => energy 0 (V j) c (τ j)/V j) atTop (𝓝 (bulkRayLimit hd σ L c hL)) := by
  have hd' : 0 < d := by omega
  let C := paddingConstant / ℓ^2
  have hRl := repeated_energy_scaled_limit hd σ L c hL V hV l hl hlr
  have hRu := repeated_energy_scaled_limit hd σ L c hL V hV u hu hur
  have hEl : Tendsto (fun j => C*((N j:ℝ)/V j - ((l j:ℝ)/V j)*d)) atTop (𝓝 0) := by
    have ht := (hN.sub (hlr.mul_const (d:ℝ))).const_mul C
    convert ht using 1
    · congr 1
      rw [div_eq_inv_mul,sub_self,mul_zero]
  have hEu : Tendsto (fun j => C*(((u j:ℝ)/V j)*d - (N j:ℝ)/V j)) atTop (𝓝 0) := by
    have ht := ((hur.mul_const (d:ℝ)).sub hN).const_mul C
    convert ht using 1
    · congr 1
      rw [div_eq_inv_mul,sub_self,mul_zero]
  have hlow := hRu.sub hEu
  have hupp := hRl.add hEl
  simp only [add_zero,sub_zero] at hlow hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hhi,hlo,hl.eventually (eventually_gt_atTop (0:ℕ))] with j hj hlj' hlj
    obtain ⟨hdn,hup,hroom⟩ := hj
    have hn : N j ≤ u j*d := by
      calc
        N j = downCount (τ j) + upCount (τ j) := (down_add_up _).symm
        _ ≤ u j*downCount σ + u j*upCount σ := add_le_add hdn hup
        _ = u j*d := by rw [← Nat.mul_add, down_add_up]
    have hsmall : 2 ≤ N j := by
      have hlower : 2 ≤ l j*d := block_count_le hd hlj
      apply hlower.trans
      calc
        l j*d = l j*downCount σ + l j*upCount σ := by rw [← Nat.mul_add, down_add_up]
        _ ≤ downCount (τ j) + upCount (τ j) := add_le_add hlj'.1 hlj'.2.1
        _ = N j := down_add_up _
    have hcast : ((u j*d - N j:ℕ):ℝ) = (u j:ℝ)*d-(N j:ℝ) := by
      rw [Nat.cast_sub hn,Nat.cast_mul]
    have ha := energy_le_of_population_inclusion (τ j) (repeatSpin hd' σ (u j))
      hsmall hn (by simpa [repeatSpin_downCount] using hdn)
      (by change upCount (τ j) ≤ upCount (repeatSpin hd' σ (u j)); rwa [repeat_upCount])
      0 (V j) ((u j:ℝ)*L) c ℓ (hV j) hℓ (by simpa [hcast] using hroom)
    rw [hcast] at ha
    have hb := div_le_div_of_nonneg_right ha (hV j).le
    dsimp only [C]
    rw [add_div] at hb
    have he : (paddingConstant / ℓ^2) * ((u j:ℝ)*d-(N j:ℝ)) / V j =
        paddingConstant / ℓ^2 * ((u j:ℝ)/V j*d-(N j:ℝ)/V j) := by ring
    rw [he] at hb
    linarith only [hb]
  · filter_upwards [hlo,hl.eventually (eventually_gt_atTop (0:ℕ))] with j hj hlj
    obtain ⟨hdn,hup,hroom⟩ := hj
    have hn : l j*d ≤ N j := by
      calc
        l j*d = l j*downCount σ + l j*upCount σ := by rw [← Nat.mul_add, down_add_up]
        _ ≤ downCount (τ j) + upCount (τ j) := add_le_add hdn hup
        _ = N j := down_add_up _
    have hcast : ((N j - l j*d:ℕ):ℝ) = (N j:ℝ)-(l j:ℝ)*d := by
      rw [Nat.cast_sub hn,Nat.cast_mul]
    have hl' : 0 < (l j:ℝ)*L := mul_pos (Nat.cast_pos.mpr hlj) hL
    have ha := energy_le_of_population_inclusion (repeatSpin hd' σ (l j)) (τ j)
      (block_count_le hd hlj) hn (by simpa [repeatSpin_downCount] using hdn)
      (by change upCount (repeatSpin hd' σ (l j)) ≤ upCount (τ j); rwa [repeat_upCount])
      0 ((l j:ℝ)*L) (V j) c ℓ hl' hℓ (by simpa [hcast] using hroom)
    rw [hcast] at ha
    have hb := div_le_div_of_nonneg_right ha (hV j).le
    dsimp only [C]
    rw [add_div] at hb
    have he : (paddingConstant / ℓ^2) * ((N j:ℝ)-(l j:ℝ)*d) / V j =
        paddingConstant / ℓ^2 * ((N j:ℝ)/V j-(l j:ℝ)/V j*d) := by ring
    rwa [he] at hb


/-- Arbitrary nearby integer populations with the same strictly positive
limiting densities as a rational ray have its physical Dirichlet limit.
No exact periodicity of the finite spin configurations is required. -/
theorem bulk_tendsto_of_positive_rational_density (hd : 2 ≤ d) (σ : Configuration d)
    (hdu : 0 < downCount σ) (huu : 0 < upCount σ)
    (L c : ℝ) (hL : 0 < L) (V : ℕ → ℝ) (hV : ∀ j, 0 < V j)
    (hVinfty : Tendsto V atTop atTop) (N : ℕ → ℕ) (τ : (j : ℕ) → Configuration (N j))
    (hD : Tendsto (fun j => (downCount (τ j):ℝ)/V j) atTop (𝓝 ((downCount σ:ℝ)/L)))
    (hU : Tendsto (fun j => (upCount (τ j):ℝ)/V j) atTop (𝓝 ((upCount σ:ℝ)/L))) :
    Tendsto (fun j => energy 0 (V j) c (τ j)/V j) atTop (𝓝 (bulkRayLimit hd σ L c hL)) := by
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hD0 : 0 < (downCount σ:ℝ) := Nat.cast_pos.mpr hdu
  have hU0 : 0 < (upCount σ:ℝ) := Nat.cast_pos.mpr huu
  have hN : Tendsto (fun j => (N j:ℝ)/V j) atTop (𝓝 ((d:ℝ)/L)) := by
    have he (j : ℕ) : (downCount (τ j):ℝ)+(upCount (τ j):ℝ)=(N j:ℝ) := by
      exact_mod_cast down_add_up (τ j)
    have he' : (downCount σ:ℝ)+(upCount σ:ℝ)=(d:ℝ) := by exact_mod_cast down_add_up σ
    simpa only [← add_div,he,he'] using hD.add hU
  let ℓ := L/(2*(d:ℝ))
  have hℓ : 0 < ℓ := div_pos hL (by positivity)
  let b := L-ℓ*(d:ℝ)
  have hbE : b=L/2 := by
    dsimp only [b,ℓ]
    field_simp [hd0.ne']
    ring
  have hb : 0 < b := by rw [hbE]; positivity
  let t1 : ℕ → ℝ := fun j => (downCount (τ j):ℝ)/(downCount σ:ℝ)
  let t2 : ℕ → ℝ := fun j => (upCount (τ j):ℝ)/(upCount σ:ℝ)
  let t3 : ℕ → ℝ := fun j => (V j-ℓ*(N j:ℝ))/b
  have ht1 : Tendsto (fun j => t1 j/V j) atTop (𝓝 L⁻¹) := by
    convert hD.div_const (downCount σ:ℝ) using 1
    · funext j
      dsimp only [t1]
      ring
    · congr 1
      field_simp [hD0.ne',hL.ne']
  have ht2 : Tendsto (fun j => t2 j/V j) atTop (𝓝 L⁻¹) := by
    convert hU.div_const (upCount σ:ℝ) using 1
    · funext j
      dsimp only [t2]
      ring
    · congr 1
      field_simp [hU0.ne',hL.ne']
  have ht3 : Tendsto (fun j => t3 j/V j) atTop (𝓝 L⁻¹) := by
    have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub (hN.const_mul ℓ)).div_const b
    convert ht using 1
    · funext j
      dsimp only [t3]
      field_simp [(hV j).ne',hb.ne']
      left
      ring
    · congr 1
      have he : b=L-ℓ*(d:ℝ) := rfl
      apply (eq_div_iff hb.ne').2
      rw [he]
      field_simp [hL.ne']
  let tlo : ℕ → ℝ := fun j => min (t1 j) (min (t2 j) (t3 j))
  let thi : ℕ → ℝ := fun j => max (t1 j) (max (t2 j) (t3 j))
  have hlr : Tendsto (fun j => tlo j/V j) atTop (𝓝 L⁻¹) := by
    have ht := ht1.min (ht2.min ht3)
    simp only [min_self] at ht
    apply ht.congr
    intro j
    simp only [tlo,min_div_div_right (hV j).le]
  have hur : Tendsto (fun j => thi j/V j) atTop (𝓝 L⁻¹) := by
    have ht := ht1.max (ht2.max ht3)
    simp only [max_self] at ht
    apply ht.congr
    intro j
    simp only [thi,max_div_div_right (hV j).le]
  let l : ℕ → ℕ := fun j => ⌊tlo j⌋₊
  let u : ℕ → ℕ := fun j => ⌈thi j⌉₊
  have hLi : 0 < L⁻¹ := inv_pos.mpr hL
  have hlo0 := eventually_nonneg_of_ratio hVinfty hlr hLi
  have hlu := floor_div_length hVinfty hlr hlo0
  have huu' := ceil_div_length hVinfty hur (eventually_nonneg_of_ratio hVinfty hur hLi)
  apply tendsto_of_pad_sandwich hd σ L c ℓ hL hℓ V hV N τ hN l u
    (index_atTop_of_ratio hVinfty hlu hLi) (index_atTop_of_ratio hVinfty huu' hLi) hlu huu'
  · filter_upwards [hlo0] with j hj
    have hj' : (l j:ℝ) ≤ tlo j := Nat.floor_le hj
    have h1 : (l j:ℝ) ≤ t1 j := hj'.trans (min_le_left _ _)
    have h2 : (l j:ℝ) ≤ t2 j := hj'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : (l j:ℝ) ≤ t3 j := hj'.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨?_,?_,?_⟩
    · exact_mod_cast ((le_div_iff₀ hD0).mp h1)
    · exact_mod_cast ((le_div_iff₀ hU0).mp h2)
    · have h := (le_div_iff₀ hb).mp h3
      dsimp only [b] at h
      linarith only [h, show (l j:ℝ)*(L-ℓ*(d:ℝ)) = (l j:ℝ)*L-ℓ*((l j:ℝ)*d) by ring]
  · apply Eventually.of_forall
    intro j
    have hj' : thi j ≤ (u j:ℝ) := Nat.le_ceil _
    have h1 : t1 j ≤ (u j:ℝ) := (le_max_left _ _).trans hj'
    have h2 : t2 j ≤ (u j:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hj'
    have h3 : t3 j ≤ (u j:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hj'
    refine ⟨?_,?_,?_⟩
    · exact_mod_cast ((div_le_iff₀ hD0).mp h1)
    · exact_mod_cast ((div_le_iff₀ hU0).mp h2)
    · have h := (div_le_iff₀ hb).mp h3
      dsimp only [b] at h
      linarith only [h, show (u j:ℝ)*(L-ℓ*(d:ℝ)) = (u j:ℝ)*L-ℓ*((u j:ℝ)*d) by ring]


/-- The same limit holds when the origin of each physical interval moves
arbitrarily. The finite infima at eventually ≥2 particles are translation invariant. -/
theorem bulk_tendsto_translated_of_positive_rational_density (hd : 2 ≤ d)
    (σ : Configuration d) (hdu : 0 < downCount σ) (huu : 0 < upCount σ)
    (L c : ℝ) (hL : 0 < L) (a V : ℕ → ℝ) (hV : ∀ j, 0 < V j)
    (hVinfty : Tendsto V atTop atTop) (N : ℕ → ℕ) (τ : (j : ℕ) → Configuration (N j))
    (hD : Tendsto (fun j => (downCount (τ j):ℝ)/V j) atTop (𝓝 ((downCount σ:ℝ)/L)))
    (hU : Tendsto (fun j => (upCount (τ j):ℝ)/V j) atTop (𝓝 ((upCount σ:ℝ)/L))) :
    Tendsto (fun j => energy (a j) (V j) c (τ j)/V j) atTop
      (𝓝 (bulkRayLimit hd σ L c hL)) := by
  apply (bulk_tendsto_of_positive_rational_density hd σ hdu huu L c hL V hV hVinfty N τ hD hU).congr'
  have hq : 0 < (downCount σ:ℝ)/L := div_pos (Nat.cast_pos.mpr hdu) hL
  have hs := index_atTop_of_ratio hVinfty hD hq
  filter_upwards [hs.eventually (eventually_ge_atTop (2:ℕ))] with j hj
  have hN : 2 ≤ N j := hj.trans (downCount_le (τ j))
  rw [energy_translation 0 (a j) (V j) c (hV j) hN]

end MaYang.CanonicalBulkRationalRay
