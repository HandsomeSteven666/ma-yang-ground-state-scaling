import MaYang.CanonicalBulkRationalRay

/-! Two-sided energy brackets when the exact repeat ray and the actual
limiting spin proportions need not coincide. -/
open Set Filter
open scoped Topology
namespace MaYang.CanonicalBulkInterior
open PhysicalSpin CanonicalHomogeneousDirichlet CanonicalAttractiveBulkRay
  CanonicalRepulsiveBulkRay CanonicalBulkPadding SpinWeights CanonicalBulkRationalRay
variable {d : ℕ}

theorem repeated_energy_scaled_limit_general (hd : 2 ≤ d) (σ : Configuration d)
    (L c : ℝ) (hL : 0 < L) (V : ℕ → ℝ) (hV : ∀ j, 0 < V j) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop)
    {κ : ℝ} (hr : Tendsto (fun j => (m j:ℝ)/V j) atTop (𝓝 κ)) :
    Tendsto (fun j => energy 0 ((m j:ℝ)*L) c (repeatSpin (show 0 < d by omega) σ (m j)) / V j)
      atTop (𝓝 (bulkRayLimit hd σ L c hL * (κ*L))) := by
  have h := (rayEnergy_perLength_tendsto_all hd σ L c hL).comp hm
  have hr' : Tendsto (fun j => ((m j:ℝ)*L) / V j) atTop (𝓝 (κ*L)) := by
    convert hr.mul_const L using 1
    funext j
    ring
  have hh : Tendsto (fun j => (rayEnergy (show 0 < d by omega) σ L c (m j) /
      ((m j:ℝ)*L))*(((m j:ℝ)*L)/V j)) atTop (𝓝 (bulkRayLimit hd σ L c hL * (κ*L))) := by
    simpa only [Function.comp_def,bulkRayLimit,mul_one] using h.mul hr'
  apply hh.congr'
  filter_upwards [hm.eventually (eventually_gt_atTop (0:ℕ))] with j hj
  have hm' : (m j:ℝ) ≠ 0 := (Nat.cast_pos.mpr hj : 0 < (m j:ℝ)).ne'
  rw [rayEnergy,if_neg hj.ne']
  field_simp [hm',hL.ne',(hV j).ne']

theorem bounds_of_pad_sandwich (hd : 2 ≤ d) (σ : Configuration d)
    (L c ℓ : ℝ) (hL : 0 < L) (hℓ : 0 < ℓ) (V : ℕ → ℝ) (hV : ∀ j, 0 < V j)
    (N : ℕ → ℕ) (τ : (j : ℕ) → Configuration (N j))
    (hN : Tendsto (fun j => (N j:ℝ)/V j) atTop (𝓝 ((d:ℝ)/L)))
    (l u : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hu : Tendsto u atTop atTop)
    {κl κu : ℝ} (hlr : Tendsto (fun j => (l j:ℝ)/V j) atTop (𝓝 κl))
    (hur : Tendsto (fun j => (u j:ℝ)/V j) atTop (𝓝 κu))
    (hlo : ∀ᶠ j in atTop, l j * downCount σ ≤ downCount (τ j) ∧
      l j * upCount σ ≤ upCount (τ j) ∧
      ℓ * ((N j:ℝ)-(l j:ℝ)*d) ≤ V j-(l j:ℝ)*L)
    (hhi : ∀ᶠ j in atTop, downCount (τ j) ≤ u j * downCount σ ∧
      upCount (τ j) ≤ u j * upCount σ ∧
      ℓ * ((u j:ℝ)*d-(N j:ℝ)) ≤ (u j:ℝ)*L-V j) :
    ∀ η > 0, ∀ᶠ j in atTop,
      bulkRayLimit hd σ L c hL * (κu*L) -
          (paddingConstant / ℓ^2) * (κu*d-(d:ℝ)/L) - η ≤ energy 0 (V j) c (τ j)/V j ∧
      energy 0 (V j) c (τ j)/V j ≤ bulkRayLimit hd σ L c hL * (κl*L) +
          (paddingConstant / ℓ^2) * ((d:ℝ)/L-κl*d) + η := by
  have hd' : 0 < d := by omega
  let C := paddingConstant / ℓ^2
  have hRl := repeated_energy_scaled_limit_general hd σ L c hL V hV l hl hlr
  have hRu := repeated_energy_scaled_limit_general hd σ L c hL V hV u hu hur
  have hEl : Tendsto (fun j => C*((N j:ℝ)/V j - ((l j:ℝ)/V j)*d)) atTop
      (𝓝 (C*((d:ℝ)/L-κl*d))) := (hN.sub (hlr.mul_const (d:ℝ))).const_mul C
  have hEu : Tendsto (fun j => C*(((u j:ℝ)/V j)*d - (N j:ℝ)/V j)) atTop
      (𝓝 (C*(κu*d-(d:ℝ)/L))) := ((hur.mul_const (d:ℝ)).sub hN).const_mul C
  have hlow := hRu.sub hEu
  have hupp := hRl.add hEl
  have h₁ : ∀ᶠ j in atTop,
      energy 0 ((u j:ℝ)*L) c (repeatSpin hd' σ (u j))/V j -
        C*((u j:ℝ)/V j*d-(N j:ℝ)/V j) ≤ energy 0 (V j) c (τ j)/V j := by
    filter_upwards [hhi,hlo,hl.eventually (eventually_gt_atTop (0:ℕ))] with j hj hlj' hlj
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
  have h₂ : ∀ᶠ j in atTop, energy 0 (V j) c (τ j)/V j ≤
      energy 0 ((l j:ℝ)*L) c (repeatSpin hd' σ (l j))/V j +
        C*((N j:ℝ)/V j-(l j:ℝ)/V j*d) := by
    filter_upwards [hlo,hl.eventually (eventually_gt_atTop (0:ℕ))] with j hj hlj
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


  intro η hη
  have h₃ := hlow.eventually (lt_mem_nhds (show
    bulkRayLimit hd σ L c hL * (κu*L) - C*(κu*d-(d:ℝ)/L) - η <
      bulkRayLimit hd σ L c hL * (κu*L) - C*(κu*d-(d:ℝ)/L) by linarith))
  have h₄ := hupp.eventually (gt_mem_nhds (show
    bulkRayLimit hd σ L c hL * (κl*L) + C*((d:ℝ)/L-κl*d) <
      bulkRayLimit hd σ L c hL * (κl*L) + C*((d:ℝ)/L-κl*d) + η by linarith))
  filter_upwards [h₁,h₂,h₃,h₄] with j hj₁ hj₂ hj₃ hj₄
  exact ⟨(LT.lt.le hj₃).trans hj₁, hj₂.trans (LT.lt.le hj₄)⟩

theorem bulk_bounds_with_reference_ray (hd : 2 ≤ d) (σ : Configuration d)
    (hdu : 0 < downCount σ) (huu : 0 < upCount σ)
    (L c : ℝ) (hL : 0 < L) (V : ℕ → ℝ) (hV : ∀ j, 0 < V j)
    (hVinfty : Tendsto V atTop atTop) (N : ℕ → ℕ) (τ : (j : ℕ) → Configuration (N j))
    (D U : ℝ) (hDpos : 0 < D) (hUpos : 0 < U) (hsum : D+U = (d:ℝ)/L)
    (hD : Tendsto (fun j => (downCount (τ j):ℝ)/V j) atTop (𝓝 D))
    (hU : Tendsto (fun j => (upCount (τ j):ℝ)/V j) atTop (𝓝 U)) :
    let ℓ := L/(2*(d:ℝ))
    let κl := min (D/(downCount σ:ℝ)) (min (U/(upCount σ:ℝ)) L⁻¹)
    let κu := max (D/(downCount σ:ℝ)) (max (U/(upCount σ:ℝ)) L⁻¹)
    ∀ η > 0, ∀ᶠ j in atTop,
      bulkRayLimit hd σ L c hL * (κu*L) -
          (paddingConstant / ℓ^2) * (κu*d-(d:ℝ)/L) - η ≤ energy 0 (V j) c (τ j)/V j ∧
      energy 0 (V j) c (τ j)/V j ≤ bulkRayLimit hd σ L c hL * (κl*L) +
          (paddingConstant / ℓ^2) * ((d:ℝ)/L-κl*d) + η := by
  dsimp only
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hD0 : 0 < (downCount σ:ℝ) := Nat.cast_pos.mpr hdu
  have hU0 : 0 < (upCount σ:ℝ) := Nat.cast_pos.mpr huu
  have hN : Tendsto (fun j => (N j:ℝ)/V j) atTop (𝓝 ((d:ℝ)/L)) := by
    have he (j : ℕ) : (downCount (τ j):ℝ)+(upCount (τ j):ℝ)=(N j:ℝ) := by
      exact_mod_cast down_add_up (τ j)
    simpa only [← add_div,he,hsum] using hD.add hU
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
  have ht1 : Tendsto (fun j => t1 j/V j) atTop (𝓝 (D/(downCount σ:ℝ))) := by
    convert hD.div_const (downCount σ:ℝ) using 1
    funext j
    dsimp only [t1]
    ring
  have ht2 : Tendsto (fun j => t2 j/V j) atTop (𝓝 (U/(upCount σ:ℝ))) := by
    convert hU.div_const (upCount σ:ℝ) using 1
    funext j
    dsimp only [t2]
    ring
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
  have hlr : Tendsto (fun j => tlo j/V j) atTop (𝓝 (min (D/(downCount σ:ℝ)) (min (U/(upCount σ:ℝ)) L⁻¹))) := by
    have ht := ht1.min (ht2.min ht3)
    apply ht.congr
    intro j
    simp only [tlo,min_div_div_right (hV j).le]
  have hur : Tendsto (fun j => thi j/V j) atTop (𝓝 (max (D/(downCount σ:ℝ)) (max (U/(upCount σ:ℝ)) L⁻¹))) := by
    have ht := ht1.max (ht2.max ht3)
    apply ht.congr
    intro j
    simp only [thi,max_div_div_right (hV j).le]
  let l : ℕ → ℕ := fun j => ⌊tlo j⌋₊
  let u : ℕ → ℕ := fun j => ⌈thi j⌉₊
  have hLi : 0 < L⁻¹ := inv_pos.mpr hL
  have hlox : 0 < min (D/(downCount σ:ℝ)) (min (U/(upCount σ:ℝ)) L⁻¹) :=
    lt_min (div_pos hDpos hD0) (lt_min (div_pos hUpos hU0) hLi)
  have hhix : 0 < max (D/(downCount σ:ℝ)) (max (U/(upCount σ:ℝ)) L⁻¹) :=
    hLi.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hlo0 := eventually_nonneg_of_ratio hVinfty hlr hlox
  have hlu := floor_div_length hVinfty hlr hlo0
  have huu' := ceil_div_length hVinfty hur (eventually_nonneg_of_ratio hVinfty hur hhix)
  apply bounds_of_pad_sandwich hd σ L c ℓ hL hℓ V hV N τ hN l u
    (index_atTop_of_ratio hVinfty hlu hlox) (index_atTop_of_ratio hVinfty huu' hhix) hlu huu'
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




theorem fraction_sample (p ε : ℝ) (hp : 0 < p) (hp1 : p < 1) (hε : 0 < ε) :
    ∃ (d k : ℕ), 2 ≤ d ∧ 0 < k ∧ k < d ∧ |(k:ℝ)/(d:ℝ)-p| < ε := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max 2 (max p⁻¹ ε⁻¹))
  have hd2 : 2 ≤ d := by
    exact_mod_cast (show (2:ℝ) ≤ (d:ℝ) from ((le_max_left _ _).trans_lt hd).le)
  have hdp : p⁻¹ < (d:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hd
  have hde : ε⁻¹ < (d:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hd
  have hd0 : 0 < (d:ℝ) := (inv_pos.mpr hp).trans hdp
  have hpd : 1 < p*(d:ℝ) := by
    have hh := mul_lt_mul_of_pos_left hdp hp
    rwa [mul_inv_cancel₀ hp.ne'] at hh
  let k : ℕ := ⌊p*(d:ℝ)⌋₊
  have hk : 0 < k := by
    have he : (⌊p*(d:ℝ)⌋₊ : ℝ)+1 > p*(d:ℝ) := Nat.lt_floor_add_one _
    by_contra! hn
    have hz : k=0 := by omega
    change (k:ℝ)+1 > p*(d:ℝ) at he
    simp [hz] at he
    linarith
  have hk' : (k:ℝ) ≤ p*(d:ℝ) := Nat.floor_le (mul_nonneg hp.le hd0.le)
  have hkd : k < d := by
    exact_mod_cast (show (k:ℝ) < (d:ℝ) from hk'.trans_lt (by nlinarith))
  refine ⟨d,k,hd2,hk,hkd,?_⟩
  have h0 : (k:ℝ)/(d:ℝ) ≤ p := (div_le_iff₀ hd0).mpr hk'
  rw [abs_of_nonpos (sub_nonpos.mpr h0)]
  have h1 : p-(k:ℝ)/(d:ℝ) < (d:ℝ)⁻¹ := by
    rw [← one_div,sub_lt_comm]
    apply lt_of_lt_of_le _ (le_refl _)
    have h := Nat.lt_floor_add_one (p*(d:ℝ))
    change p*(d:ℝ)<(k:ℝ)+1 at h
    apply (lt_div_iff₀ hd0).2
    have he : (p-1/(d:ℝ))*(d:ℝ) = p*(d:ℝ)-1 := by field_simp [hd0.ne']
    linarith only [h,he]
  have h2 : (d:ℝ)⁻¹ < ε := by
    rw [← one_div]
    apply (div_lt_iff₀ hd0).2
    have hh := mul_lt_mul_of_pos_left hde hε
    rwa [mul_inv_cancel₀ hε.ne'] at hh
  linarith only [h1,h2]

theorem reference_bracket_width (D U d a b L c E η C : ℝ)
    (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η)
    (hd : d/L = D+U) (hC : 0 ≤ C) (hρ0 : 0 ≤ D+U)
    (hD : |D-a/L| ≤ η*(a/L)) (hU : |U-b/L| ≤ η*(b/L))
    (hE : -5 * ((D+U)) * c^2 ≤ E) :
    let kl := min (D/a) (min (U/b) L⁻¹)
    let ku := max (D/a) (max (U/b) L⁻¹)
    (E*(kl*L)+C*(d/L-kl*d))-(E*(ku*L)-C*(ku*d-d/L)) ≤
      (2*η)*((C+5*c^2)*(D+U)) := by
  dsimp only
  let kl := min (D/a) (min (U/b) L⁻¹)
  let ku := max (D/a) (max (U/b) L⁻¹)
  have hLa : 0 < a/L := div_pos ha hL
  have hLb : 0 < b/L := div_pos hb hL
  have hD' := abs_le.mp hD
  have hU' := abs_le.mp hU
  have hdlo : (1-η)/L ≤ D/a := by
    apply (le_div_iff₀ ha).2
    have hh : (1-η)/L*a = (1-η)*(a/L) := by ring
    rw [hh]
    nlinarith only [hD'.1]
  have hulo : (1-η)/L ≤ U/b := by
    apply (le_div_iff₀ hb).2
    have hh : (1-η)/L*b = (1-η)*(b/L) := by ring
    rw [hh]
    nlinarith only [hU'.1]
  have hdhi : D/a ≤ (1+η)/L := by
    apply (div_le_iff₀ ha).2
    have hh : (1+η)/L*a = (1+η)*(a/L) := by ring
    rw [hh]
    nlinarith only [hD'.2]
  have huhi : U/b ≤ (1+η)/L := by
    apply (div_le_iff₀ hb).2
    have hh : (1+η)/L*b = (1+η)*(b/L) := by ring
    rw [hh]
    nlinarith only [hU'.2]
  have hlo : (1-η)/L ≤ kl := by
    apply le_min hdlo (le_min hulo _)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  have hhi : ku ≤ (1+η)/L := by
    apply max_le hdhi (max_le huhi _)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  have hkl : kl ≤ L⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hku : L⁻¹ ≤ ku := (le_max_right _ _).trans (le_max_right _ _)
  have hγ : 0 ≤ ku*L-kl*L :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hkl.trans hku) hL.le)
  have hγ' : ku*L-kl*L ≤ 2*η := by
    have h₁ := (le_div_iff₀ hL).mp hhi
    have h₂ := (div_le_iff₀ hL).mp hlo
    linarith only [h₁,h₂]
  have hρ : d=(D+U)*L := (div_eq_iff hL.ne').mp hd
  change (E*(kl*L)+C*(d/L-kl*d))-(E*(ku*L)-C*(ku*d-d/L)) ≤ _
  have hEq : (E*(kl*L)+C*(d/L-kl*d))-(E*(ku*L)-C*(ku*d-d/L)) =
      (ku*L-kl*L)*(C*(D+U)-E) := by rw [hρ]; field_simp [hL.ne']; ring
  rw [hEq]
  apply (mul_le_mul_of_nonneg_left _ hγ).trans
    (mul_le_mul_of_nonneg_right hγ' ?_)
  · nlinarith only [hE]
  · exact mul_nonneg (by positivity) hρ0

theorem exists_reference_density (D U ζ : ℝ) (hD : 0 < D) (hU : 0 < U) (hζ : 0 < ζ) :
    ∃ (d : ℕ) (σ : Configuration d) (L : ℝ),
      2 ≤ d ∧ 0 < downCount σ ∧ 0 < upCount σ ∧ 0 < L ∧
      (d:ℝ)/L = D+U ∧
      |D-(downCount σ:ℝ)/L| ≤ ζ*((downCount σ:ℝ)/L) ∧
      |U-(upCount σ:ℝ)/L| ≤ ζ*((upCount σ:ℝ)/L) := by
  let R := D+U
  have hR : 0 < R := add_pos hD hU
  let p := D/R
  have hp : 0 < p := div_pos hD hR
  have hp1 : p < 1 := (div_lt_one hR).2 (by dsimp [R]; linarith)
  let s := min p (1-p)
  have hs : 0 < s := lt_min hp (by linarith)
  have hs1 : s ≤ p := min_le_left _ _
  have hs2 : s ≤ 1-p := min_le_right _ _
  let ε := min (s/2) (ζ*(s/2))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨d,k,hd,hk,hkd,hq⟩ := fraction_sample p ε hp hp1 hε
  obtain ⟨σ,hσ⟩ := exists_downCount d k hkd.le
  let L := (d:ℝ)/R
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := div_pos hd0 hR
  have hu : upCount σ = d-k := by simp only [upCount,hσ]
  have hu' : 0 < upCount σ := by rw [hu]; omega
  have hTot : (d:ℝ)/L = R := by dsimp only [L]; field_simp [hR.ne',hd0.ne']
  let q := (k:ℝ)/(d:ℝ)
  have hqd : (downCount σ:ℝ)/L = R*q := by
    dsimp only [L,q]
    rw [hσ]
    field_simp [hR.ne',hd0.ne']
    ring
  have hqu : (upCount σ:ℝ)/L = R*(1-q) := by
    dsimp only [L,q]
    rw [hu,Nat.cast_sub hkd.le]
    field_simp [hR.ne',hd0.ne']
    ring
  have hDp : D=R*p := by dsimp only [p]; field_simp [hR.ne']
  have hUp : U=R*(1-p) := by
    dsimp only [p,R]
    field_simp [hR.ne']
  have hq1 : |q-p| < s/2 := hq.trans_le (min_le_left _ _)
  have hq2 : |q-p| ≤ ζ*(s/2) := hq.le.trans (min_le_right _ _)
  have hslo : s/2 ≤ q := by linarith only [(abs_lt.mp hq1).1,hs1]
  have hshi : s/2 ≤ 1-q := by linarith only [(abs_lt.mp hq1).2,hs2]
  have hDabs : |D-R*q| = R*|q-p| := by
    rw [hDp,← mul_sub,abs_mul,abs_of_pos hR,abs_sub_comm]
  have hUabs : |U-R*(1-q)| = R*|q-p| := by
    rw [hUp,← mul_sub,abs_mul,abs_of_pos hR]
    congr 2
    ring
  refine ⟨d,σ,L,hd,(by rwa [hσ]),hu',hL,hTot,?_ ,?_⟩
  · rw [hqd,hDabs]
    have h := mul_le_mul_of_nonneg_left (hq2.trans (mul_le_mul_of_nonneg_left hslo hζ.le)) hR.le
    convert h using 1
    ring
  · rw [hqu,hUabs]
    have h := mul_le_mul_of_nonneg_left (hq2.trans (mul_le_mul_of_nonneg_left hshi hζ.le)) hR.le
    convert h using 1
    ring

structure DensityPath (D U : ℝ) where
  V : ℕ → ℝ
  volume_pos : ∀ j, 0 < V j
  volume_atTop : Tendsto V atTop atTop
  N : ℕ → ℕ
  spin : (j : ℕ) → Configuration (N j)
  down_limit : Tendsto (fun j => (downCount (spin j):ℝ)/V j) atTop (𝓝 D)
  up_limit : Tendsto (fun j => (upCount (spin j):ℝ)/V j) atTop (𝓝 U)

noncomputable def DensityPath.normalized {D U : ℝ} (P : DensityPath D U)
    (c : ℝ) (j : ℕ) : ℝ := energy 0 (P.V j) c (P.spin j)/P.V j

theorem common_small_bracket (D U c δ : ℝ) (hD : 0 < D) (hU : 0 < U) (hδ : 0 < δ) :
    ∃ lo hi : ℝ, hi-lo < δ ∧ ∀ P : DensityPath D U, ∀ᶠ j in atTop,
      lo ≤ P.normalized c j ∧ P.normalized c j ≤ hi := by
  let R := D+U
  have hR : 0 < R := add_pos hD hU
  let ℓ := 1/(2*R)
  let C := paddingConstant / ℓ^2
  have hC : 0 ≤ C := div_nonneg paddingConstant_nonneg (sq_nonneg _)
  let A := (C+5*c^2)*R
  have hA : 0 ≤ A := mul_nonneg (add_nonneg hC (by positivity)) hR.le
  let ζ := δ/(8*(A+1))
  have hζ : 0 < ζ := div_pos hδ (by positivity)
  obtain ⟨d,σ,L,hd,hds,hus,hL,hTot,hDabs,hUabs⟩ := exists_reference_density D U ζ hD hU hζ
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ : L/(2*(d:ℝ)) = ℓ := by
    have he : (d:ℝ) = R*L := (div_eq_iff hL.ne').mp hTot
    rw [he]
    dsimp only [ℓ]
    field_simp [hR.ne',hL.ne']
    ring
  let kl := min (D/(downCount σ:ℝ)) (min (U/(upCount σ:ℝ)) L⁻¹)
  let ku := max (D/(downCount σ:ℝ)) (max (U/(upCount σ:ℝ)) L⁻¹)
  let e := bulkRayLimit hd σ L c hL
  have he : -5*R*c^2 ≤ e := by
    have h := ray_limit_stability hd σ L c hL
    have ht : (-(5*(d:ℝ)*c^2))/L = -5*R*c^2 := by
      have he := (div_eq_iff hL.ne').mp hTot
      rw [he]
      field_simp [hL.ne']
      ring
    rwa [ht] at h
  let low := e*(ku*L)-C*(ku*d-(d:ℝ)/L)
  let high := e*(kl*L)+C*((d:ℝ)/L-kl*d)
  have hW : high-low ≤ (2*ζ)*A :=
    reference_bracket_width D U d (downCount σ) (upCount σ) L c e ζ C hL
      (Nat.cast_pos.mpr hds) (Nat.cast_pos.mpr hus) hζ.le hTot hC hR.le hDabs hUabs he
  have hsmall : (2*ζ)*A < δ/2 := by
    dsimp only [ζ]
    have hh : A/(A+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hn : A+1 ≠ 0 := by positivity
    have he : (2*(δ/(8*(A+1))))*A = (δ/4)*(A/(A+1)) := by
      field_simp [hn]
      ring
    rw [he]
    exact (mul_le_of_le_one_right (by positivity) hh).trans_lt (by linarith)
  refine ⟨low-δ/8,high+δ/8,?_,?_⟩
  · calc
      _ = (high-low)+δ/4 := by ring
      _ ≤ (2*ζ)*A+δ/4 := add_le_add_right hW _
      _ < δ := lt_trans (add_lt_add_right hsmall _) (by linarith)
  intro P
  have ht := bulk_bounds_with_reference_ray hd σ hds hus L c hL P.V P.volume_pos
    P.volume_atTop P.N P.spin D U hD hU hTot.symm P.down_limit P.up_limit
  dsimp only at ht
  rw [hℓ] at ht
  exact ht (δ/8) (by positivity)

theorem cauchySeq_of_small_brackets {f : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ lo hi : ℝ, hi-lo < ε ∧ ∀ᶠ j in atTop, lo ≤ f j ∧ f j ≤ hi) :
    CauchySeq f := by
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  obtain ⟨lo,hi,hw,hf⟩ := h ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  refine ⟨N,fun n hn => ?_⟩
  have hn' := hN n hn
  have hN' := hN N le_rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hn'.1,hn'.2,hN'.1,hN'.2,hw]

/-- The homogeneous physical Dirichlet thermodynamic limit exists and
depends only on the two limiting strictly positive densities and the
signed coupling, not on the particular approximating configurations. -/
theorem exists_positive_bulk_limit (D U c : ℝ) (hD : 0 < D) (hU : 0 < U) :
    ∃ e : ℝ, ∀ P : DensityPath D U, Tendsto (P.normalized c) atTop (𝓝 e) := by
  classical
  have hp (P : DensityPath D U) : ∃ e, Tendsto (P.normalized c) atTop (𝓝 e) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_small_brackets
    intro ε hε
    obtain ⟨a,b,hab,h⟩ := common_small_bracket D U c ε hD hU hε
    exact ⟨a,b,hab,h P⟩
  by_cases H : Nonempty (DensityPath D U)
  · obtain ⟨P⟩ := H
    obtain ⟨e,he⟩ := hp P
    refine ⟨e,fun Q => ?_⟩
    obtain ⟨e',he'⟩ := hp Q
    have hEq : e'=e := by
      by_contra hn
      have hz : 0 < |e'-e| := abs_pos.mpr (sub_ne_zero.mpr hn)
      obtain ⟨a,b,hab,h⟩ := common_small_bracket D U c |e'-e| hD hU hz
      have ha : a ≤ e := ge_of_tendsto he ((h P).mono fun _ hj => hj.1)
      have hb : e ≤ b := le_of_tendsto he ((h P).mono fun _ hj => hj.2)
      have ha' : a ≤ e' := ge_of_tendsto he' ((h Q).mono fun _ hj => hj.1)
      have hb' : e' ≤ b := le_of_tendsto he' ((h Q).mono fun _ hj => hj.2)
      have hc : |e'-e| ≤ b-a := abs_le.mpr ⟨by linarith,by linarith⟩
      exact (not_lt_of_ge hc) hab
    exact hEq ▸ he'
  · exact ⟨0,fun P => (H ⟨P⟩).elim⟩


theorem positive_densityPath_nonempty (D U : ℝ) (hD : 0 < D) (hU : 0 < U) :
    Nonempty (DensityPath D U) := by
  classical
  let V : ℕ → ℝ := fun j => (j:ℝ)+1
  have hV (j : ℕ) : 0 < V j := by dsimp only [V]; positivity
  have hv := (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop)
  have hv' : Tendsto V atTop atTop :=
    tendsto_atTop_mono (fun j => by dsimp only [V]; linarith) hv
  let k (j : ℕ) := ⌊D*(V j)⌋₊
  let l (j : ℕ) := ⌊U*(V j)⌋₊
  have hr (A : ℝ) (hA : 0 < A) : Tendsto (fun j => (⌊A*(V j)⌋₊ : ℝ)/V j) atTop (𝓝 A) := by
    apply floor_div_length hv'
    · apply tendsto_const_nhds.congr
      intro j
      field_simp [(hV j).ne']
    · exact Eventually.of_forall (fun j => mul_nonneg hA.le (hV j).le)
  choose σ hσ using (fun j => exists_downCount (k j+l j) (k j) (Nat.le_add_right _ _))
  refine ⟨⟨V,hV,hv',fun j => k j+l j,σ,?_,?_⟩⟩
  · simpa only [hσ] using hr D hD
  · have he (j : ℕ) : upCount (σ j) = l j := by rw [upCount,hσ,Nat.add_sub_cancel_left]
    simpa only [he] using hr U hU

theorem exists_positive_bulk_limit_translated (D U c : ℝ) (hD : 0 < D) (hU : 0 < U) :
    ∃! e : ℝ, ∀ (P : DensityPath D U) (a : ℕ → ℝ),
      Tendsto (fun j => energy (a j) (P.V j) c (P.spin j)/P.V j) atTop (𝓝 e) := by
  obtain ⟨e,he⟩ := exists_positive_bulk_limit D U c hD hU
  have he' (P : DensityPath D U) (a : ℕ → ℝ) :
      Tendsto (fun j => energy (a j) (P.V j) c (P.spin j)/P.V j) atTop (𝓝 e) := by
    apply (he P).congr'
    have hs := index_atTop_of_ratio P.volume_atTop P.down_limit hD
    filter_upwards [hs.eventually (eventually_ge_atTop (2:ℕ))] with j hj
    have hn : 2 ≤ P.N j := hj.trans (downCount_le (P.spin j))
    dsimp only [DensityPath.normalized]
    rw [energy_translation 0 (a j) (P.V j) c (P.volume_pos j) hn]
  refine ⟨e,he',fun z hz => ?_⟩
  obtain ⟨P⟩ := positive_densityPath_nonempty D U hD hU
  exact tendsto_nhds_unique (hz P (fun _ => 0)) (he' P (fun _ => 0))

end MaYang.CanonicalBulkInterior
