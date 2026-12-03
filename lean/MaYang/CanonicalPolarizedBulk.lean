import MaYang.CanonicalFreeBulkLower

/-! A genuine one-component Dirichlet bulk limit for arbitrary growing
physical lengths; the cubic constant is characterized, not evaluated. -/
open Set Filter
open scoped Topology ContDiff BigOperators
namespace MaYang.CanonicalPolarizedBulk
open ManyBodyCoordinates PhysicalSpin TrappedGraphLinear SmoothTrappedTrial
  CanonicalBoxLowerLift CanonicalSmoothScalar CanonicalHomogeneousGraph CanonicalHomogeneousDirichlet
  CanonicalRepulsiveBulkRay CanonicalAttractiveBulkRay CanonicalMultiboxDirichlet
  CanonicalBulkPadding CanonicalBulkRationalRay CanonicalBulkInterior CanonicalBulkConvexity
  CanonicalFreeBulkLower CanonicalTensorEnergy ScalarSameSpinTrace AttractiveStability SpinWeights
variable {d : ℕ}

def pol (d : ℕ) : Configuration d := fun _ => true

theorem pol_down (d : ℕ) : downCount (pol d) = 0 := by
  simp [downCount,pol]

theorem append_pol (m n : ℕ) :
    appendConfiguration (pol m) (pol n) = pol (m+n) := by
  funext i
  change Sum.elim (pol m) (pol n) (finSumFinEquiv.symm i) = true
  cases (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).symm i <;> rfl

theorem homogeneous_pol_eq_free (c : ℝ) {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hs : blockAntisym (pol d) u) :
    homogeneous c (fromSmooth hd hc) = homogeneous 0 (fromSmooth hd hc) := by
  rcases d with _ | _ | d
  · rw [homogeneous_small c (by omega),homogeneous_small 0 (by omega)]
  · rw [homogeneous_small c (by omega),homogeneous_small 0 (by omega)]
  rw [homogeneous_components,homogeneous_components]
  have hpc := fromSmooth_scalarSector hd hc hs
  have hcontact : contactsGraph (fromSmooth hd hc) = 0 := by
    unfold contactsGraph
    apply Finset.sum_eq_zero
    intro p hp
    rw [same_spin_trace_zero hpc p hp (by rfl)]
    simp
  rw [hcontact,mul_zero,zero_mul]

theorem polarized_energy_eq_free (x L c : ℝ) (d : ℕ) :
    energy x L c (pol d) = energy x L 0 (pol d) := by
  unfold energy
  congr 1
  ext E
  constructor
  · rintro ⟨u,hd,hc,hi,hs,hm,hE⟩
    exact ⟨u,hd,hc,hi,hs,hm,by rwa [← homogeneous_pol_eq_free c hd hc hs]⟩
  · rintro ⟨u,hd,hc,hi,hs,hm,hE⟩
    exact ⟨u,hd,hc,hi,hs,hm,by rwa [homogeneous_pol_eq_free c hd hc hs]⟩

theorem polarized_add_one (m : ℕ) (hm : 2 ≤ m) :
    energy 0 ((m+1:ℕ):ℝ) 0 (pol (m+1)) ≤ energy 0 (m:ℝ) 0 (pol m) + paddingConstant := by
  have h := energy_le_of_population_inclusion (pol m) (pol (m+1)) hm (by omega)
    (by rw [pol_down,pol_down]) (by rw [pol_down,pol_down]; omega)
    0 (m:ℝ) ((m+1:ℕ):ℝ) 0 1 (by exact_mod_cast show 0 < m by omega)
    one_pos (by rw [show m+1-m=1 by omega]; push_cast; ring_nf; exact le_rfl)
  simpa only [Nat.add_sub_cancel_left,Nat.cast_one,one_pow,div_one,mul_one] using h

noncomputable def diag (m : ℕ) : ℝ :=
  if m=0 then 0 else if m=1 then paddingConstant else energy 0 (m:ℝ) 0 (pol m)

theorem diag_eq {m : ℕ} (hm : 2 ≤ m) : diag m = energy 0 (m:ℝ) 0 (pol m) := by
  simp [diag,show m≠0 by omega,show m≠1 by omega]

theorem diag_subadditive : Subadditive diag := by
  intro m n
  by_cases hm0 : m=0
  · subst m
    simp [show diag 0 = 0 by simp [diag]]
  by_cases hn0 : n=0
  · subst n
    simp [show diag 0 = 0 by simp [diag]]
  by_cases hm1 : m=1
  · subst m
    by_cases hn1 : n=1
    · subst n
      rw [diag_eq (by decide : 2 ≤ 1+1)]
      have h := energy_padding_linear 2 (by decide) 0 1 0 one_pos (pol 2)
      norm_num [diag] at h ⊢
      linarith
    have hn : 2 ≤ n := by omega
    rw [Nat.add_comm 1 n,diag_eq (by omega : 2 ≤ n+1),diag_eq hn,show diag 1 = paddingConstant by simp [diag],add_comm paddingConstant]
    exact polarized_add_one n hn
  by_cases hn1 : n=1
  · subst n
    have hm : 2 ≤ m := by omega
    rw [diag_eq (by omega : 2 ≤ m+1),diag_eq hm,show diag 1 = paddingConstant by simp [diag]]
    exact polarized_add_one m hm
  have hm : 2 ≤ m := by omega
  have hn : 2 ≤ n := by omega
  have hmr : 0 < (m:ℝ) := by exact_mod_cast show 0 < m by omega
  have hnr : 0 < (n:ℝ) := by exact_mod_cast show 0 < n by omega
  have hh := energy_adjacent_append (pol m) (pol n) (show 2 ≤ m+n by omega)
    0 (m:ℝ) (n:ℝ) 0 hmr hnr
  rw [append_pol,← Nat.cast_add,energy_translation (0+(m:ℝ)) 0 (n:ℝ) 0 hnr hn] at hh
  rw [diag_eq (by omega : 2 ≤ m+n),diag_eq hm,diag_eq hn]
  exact hh

theorem diag_normalized_bddBelow : BddBelow (range fun m : ℕ => diag m/(m:ℝ)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨m,rfl⟩
  apply div_nonneg _ (Nat.cast_nonneg _)
  by_cases hm0 : m=0
  · simp [diag,hm0]
  by_cases hm1 : m=1
  · simpa [diag,hm0,hm1] using paddingConstant_nonneg
  rw [diag_eq (by omega)]
  exact energy_nonneg 0 _ 0 (by exact_mod_cast show 0 < m by omega) le_rfl _

noncomputable def polarizedConstant : ℝ := diag_subadditive.lim

theorem polarized_diagonal_tendsto :
    Tendsto (fun m : ℕ => energy 0 (m:ℝ) 0 (pol m)/(m:ℝ)) atTop (𝓝 polarizedConstant) := by
  apply (diag_subadditive.tendsto_lim diag_normalized_bddBelow).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
  rw [diag_eq hm]

theorem energy_zero_sq (x y L R : ℝ) (hL : 0 < L) (hR : 0 < R)
    (n : ℕ) (hn : 2 ≤ n) (σ : Configuration n) :
    energy x L 0 σ * L^2 = energy y R 0 σ * R^2 := by
  rcases n with _ | _ | n
  · omega
  · omega
  rw [energy_eq_unit x L 0 hL,energy_eq_unit y R 0 hR,mul_zero,mul_zero,
    div_mul_cancel₀ _ (pow_ne_zero _ hL.ne'),div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]

theorem polarized_arbitrary_tendsto (c : ℝ) (x V : ℕ → ℝ) (N : ℕ → ℕ)
    {ρ : ℝ} (hV : ∀ j, 0 < V j)
    (hN : Tendsto N atTop atTop)
    (hρ : Tendsto (fun j => (N j:ℝ)/V j) atTop (𝓝 ρ)) :
    Tendsto (fun j => energy (x j) (V j) c (pol (N j))/V j) atTop
      (𝓝 (ρ^3*polarizedConstant)) := by
  have hdiag := polarized_diagonal_tendsto.comp hN
  apply ((hρ.pow 3).mul hdiag).congr'
  filter_upwards [hN.eventually (eventually_ge_atTop (2:ℕ))] with j hj
  have hNpos : (0:ℝ) < (N j:ℝ) := by exact_mod_cast show 0 < N j by omega
  have h := energy_zero_sq 0 (x j) (N j:ℝ) (V j) hNpos (hV j) (N j) hj (pol (N j))
  simp only [Function.comp_apply,polarized_energy_eq_free]
  field_simp [(hV j).ne',hNpos.ne']
  linear_combination (N j:ℝ)*(V j)*h

theorem polarizedConstant_lower : Real.pi^2/6 ≤ polarizedConstant := by
  have hV (j : ℕ) : 0 < (j:ℝ)+1 := by positivity
  have hvinf := volume_atTop_linear 1 zero_lt_one
  simp only [one_mul] at hvinf
  have hcnt : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j 1) tendsto_id
  have hρ : Tendsto (fun j : ℕ => ((j+1:ℕ):ℝ)/((j:ℝ)+1)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro j
    rw [Nat.cast_add,Nat.cast_one,div_self (hV j).ne']
  let P : DensityPath 0 1 := ⟨fun j => (j:ℝ)+1,hV,hvinf,fun j => j+1,fun j => pol (j+1),by
      simpa only [pol_down,Nat.cast_zero,zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)),
    by simpa only [upCount,pol_down,Nat.sub_zero] using hρ⟩
  have h := polarized_arbitrary_tendsto 0 (fun _ => 0) (fun j => (j:ℝ)+1) (fun j => j+1) hV hcnt hρ
  have hh := repulsive_limit_lower P (show (0:ℝ) ≤ 0 from le_rfl) h
  simpa [fermiDensity] using hh

theorem polarizedConstant_upper : polarizedConstant ≤ paddingConstant := by
  apply le_of_tendsto polarized_diagonal_tendsto
  filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
  have hpos : 0 < m := by omega
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hpos
  apply (div_le_iff₀ hm').2
  have hb := energy_padding_linear m hpos 0 1 0 one_pos (pol m)
  simpa only [mul_one,one_pow,div_one,mul_comm] using hb

theorem polarized_padding_upper (x L V c : ℝ) (hL : 0 < L) (σ : Configuration d)
    (hm : 2 ≤ upCount σ) (hR : (downCount σ:ℝ) ≤ V-L) :
    energy x V c σ ≤ energy x L c (pol (upCount σ)) + paddingConstant*(downCount σ:ℝ) := by
  have htot : upCount σ ≤ d := Nat.sub_le _ _
  have he : d-upCount σ = downCount σ := by
    unfold upCount
    have hh := downCount_le σ
    omega
  have h := energy_le_of_population_inclusion (pol (upCount σ)) σ hm htot
    (by rw [pol_down]; exact Nat.zero_le _)
    (by rw [pol_down,Nat.sub_zero]; exact le_rfl)
    x L V c 1 hL one_pos (by simpa only [he,one_mul] using hR)
  simpa only [he,one_pow,div_one] using h

theorem dilute_eventual_upper {U : ℝ} (P : DensityPath 0 U) (hU : 0 < U)
    (c : ℝ) {z : ℝ} (hz : U^3*polarizedConstant < z) :
    ∀ᶠ j in atTop, P.normalized c j < z := by
  let W (j : ℕ) := max 1 (P.V j-(downCount (P.spin j):ℝ))
  have hW (j : ℕ) : 0 < W j := zero_lt_one.trans_le (le_max_left _ _)
  have hinv : Tendsto (fun j => (P.V j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp P.volume_atTop
  have hWv : Tendsto (fun j => W j/P.V j) atTop (𝓝 1) := by
    have H := hinv.max ((tendsto_const_nhds (x := (1:ℝ))).sub P.down_limit)
    rw [sub_zero,max_eq_right zero_le_one] at H
    refine H.congr fun j => ?_
    have hm : Monotone (fun s : ℝ => s/P.V j) :=
      fun _ _ h => div_le_div_of_nonneg_right h (P.volume_pos j).le
    dsimp only [W]
    rw [hm.map_max,sub_div,div_self (P.volume_pos j).ne',one_div]
  have hcnt := index_atTop_of_ratio P.volume_atTop P.up_limit hU
  have hUp : Tendsto (fun j => (upCount (P.spin j):ℝ)/W j) atTop (𝓝 U) := by
    have H := P.up_limit.div hWv one_ne_zero
    rw [div_one] at H
    refine H.congr fun j => ?_
    field_simp [(P.volume_pos j).ne',(hW j).ne']
  have hpol := polarized_arbitrary_tendsto c (fun _ => 0) W
    (fun j => upCount (P.spin j)) hW hcnt hUp
  have hup := (hpol.mul hWv).add (P.down_limit.const_mul paddingConstant)
  rw [mul_one,mul_zero,add_zero] at hup
  filter_upwards [hup.eventually (gt_mem_nhds hz),
    P.down_limit.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    P.volume_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    hcnt.eventually (eventually_ge_atTop (2:ℕ))] with j hej hdj hvj hmj
  have hsmall : (downCount (P.spin j):ℝ) < (1/2:ℝ)*P.V j :=
    (div_lt_iff₀ (P.volume_pos j)).mp hdj
  have hw : W j = P.V j-(downCount (P.spin j):ℝ) := max_eq_right (by linarith)
  have hb := polarized_padding_upper 0 (W j) (P.V j) c (hW j) (P.spin j) hmj (by rw [hw]; linarith)
  have hx := div_le_div_of_nonneg_right hb (P.volume_pos j).le
  change P.normalized c j < z
  apply lt_of_le_of_lt hx
  convert hej using 1
  rw [add_div]
  field_simp [(P.volume_pos j).ne',(hW j).ne']

end MaYang.CanonicalPolarizedBulk
