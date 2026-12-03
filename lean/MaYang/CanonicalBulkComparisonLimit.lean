import MaYang.CanonicalBulkSmallCounts

/-! A conditional limit-passage lemma for a boundary comparison.
The hypotheses are the physical estimates that must be established for a
particular new form; this module does not assert periodic or Neumann IMS. -/
open Filter Set
open scoped Topology
namespace MaYang.CanonicalBulkComparisonLimit
open CanonicalHomogeneousDirichlet CanonicalBulkInterior CanonicalClosedQuadrantBulk
  CanonicalBulkUniform CanonicalBulkJoint CanonicalVacuumBulk SpinWeights CanonicalBulkRationalRay

private theorem smooth_fraction_limit {V : ℕ → ℝ}
    (hV : Tendsto V atTop atTop) :
    Tendsto (fun j => (Real.sqrt (V j))⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop.2
  intro a
  exact (hV.eventually (eventually_ge_atTop (a^2))).mono (fun _ h => Real.le_sqrt_of_sq_le h)

theorem scaled_bulk_limit {D U : ℝ} (hD : 0 ≤ D) (hU : 0 ≤ U)
    (P : DensityPath D U) (c : ℝ) (A q : ℕ → ℝ)
    (hA : Tendsto A atTop (𝓝 1)) (hq : Tendsto q atTop (𝓝 1))
    (ha : ∀ᶠ j in atTop, 0 < A j) :
    Tendsto (fun j => A j * quadrantBulk (c/q j)
      (((downCount (P.spin j):ℝ)/P.V j)/A j) (((upCount (P.spin j):ℝ)/P.V j)/A j))
      atTop (𝓝 (quadrantBulk c D U)) := by
  have hdq := P.down_limit.div hA one_ne_zero
  have huq := P.up_limit.div hA one_ne_zero
  have hcq := (tendsto_const_nhds (x := c) (f := (atTop : Filter ℕ))).div hq one_ne_zero
  simp only [div_one] at hdq huq hcq
  have ht := hcq.prodMk_nhds (hdq.prodMk_nhds huq)
  have hh : ∀ᶠ j in atTop, (c/q j,
      ((downCount (P.spin j):ℝ)/P.V j/A j, (upCount (P.spin j):ℝ)/P.V j/A j))
        ∈ (univ ×ˢ quadrant : Set (ℝ × (ℝ × ℝ))) := by
    filter_upwards [ha] with j hj
    exact ⟨mem_univ _,
      div_nonneg (div_nonneg (Nat.cast_nonneg _) (P.volume_pos j).le) hj.le,
      div_nonneg (div_nonneg (Nat.cast_nonneg _) (P.volume_pos j).le) hj.le⟩
  have hmem : (c,D,U) ∈ (univ ×ˢ quadrant : Set (ℝ × (ℝ × ℝ))) :=
    ⟨mem_univ _,hD,hU⟩
  have hf : Tendsto (fun z : ℝ × (ℝ × ℝ) => quadrantBulk z.1 z.2.1 z.2.2)
      (𝓝[univ ×ˢ quadrant] (c,D,U)) (𝓝 (quadrantBulk c D U)) :=
    joint_bulk_continuous _ hmem
  have h := hf.comp (tendsto_nhdsWithin_iff.2 ⟨ht,hh⟩)
  simpa only [one_mul,Function.comp_apply] using hA.mul h

/-- If a comparison energy per length admits a corrected sliding-cutoff
lower bound uniformly in the cutoff width, equality of its limit with the
Dirichlet bulk follows. This conditional statement includes all axes. -/
theorem tendsto_of_sliding_comparison {D U : ℝ} (hD : 0 ≤ D) (hU : 0 ≤ U)
    (P : DensityPath D U) (c C : ℝ) (F x : ℕ → ℝ)
    (hupper : ∀ᶠ j in atTop, F j ≤ energy (x j) (P.V j) c (P.spin j)/P.V j)
    (hlower : ∀ᶠ j in atTop, ∀ ε : ℝ, 0 < ε → ε < 1/6 →
      ∃ q : ℝ, 1-ε ≤ q ∧ q ≤ 1 ∧
        (1+2*ε)*quadrantBulk (c/q)
          (((downCount (P.spin j):ℝ)/P.V j)/(1+2*ε))
          (((upCount (P.spin j):ℝ)/P.V j)/(1+2*ε))
          - C*((P.N j:ℝ)/P.V j)/(ε^2*(P.V j)^2) ≤ F j) :
    Tendsto F atTop (𝓝 (quadrantBulk c D U)) := by
  classical
  let ε : ℕ → ℝ := fun j => (Real.sqrt (P.V j))⁻¹
  have hε := smooth_fraction_limit P.volume_atTop
  have hεpos (j : ℕ) : 0 < ε j := inv_pos.mpr (Real.sqrt_pos.2 (P.volume_pos j))
  have hεsmall := hε.eventually (gt_mem_nhds (show (0:ℝ)<1/6 by norm_num))
  let A : ℕ → ℝ := fun j => 1+2*ε j
  have hA : Tendsto A atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using (hε.const_mul (2:ℝ)).const_add (1:ℝ)
  have hApos : ∀ᶠ j in atTop, 0 < A j :=
    Eventually.of_forall fun j => by dsimp [A]; linarith [hεpos j]
  let Good (j : ℕ) (q : ℝ) := 1-ε j ≤ q ∧ q ≤ 1 ∧
    A j*quadrantBulk (c/q)
      (((downCount (P.spin j):ℝ)/P.V j)/A j) (((upCount (P.spin j):ℝ)/P.V j)/A j)
      - C*((P.N j:ℝ)/P.V j)/((ε j)^2*(P.V j)^2) ≤ F j
  have hex : ∀ᶠ j in atTop, ∃ q, Good j q :=
    (hlower.and hεsmall).mono fun j hj => hj.1 (ε j) (hεpos j) hj.2
  let q (j : ℕ) := if h : ∃ q, Good j q then Classical.choose h else 1
  have hz : ∀ᶠ j in atTop, Good j (q j) :=
    hex.mono fun j hj => by
      dsimp only [q]
      rw [dif_pos hj]
      exact Classical.choose_spec hj
  have h₁ : Tendsto (fun j => 1-ε j) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hε
  have hq' : Tendsto q atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁
    tendsto_const_nhds (hz.mono fun _ hj => hj.1) (hz.mono fun _ hj => hj.2.1)
  have hb := scaled_bulk_limit hD hU P c A q hA hq' hApos
  have herr : Tendsto (fun j => C*((P.N j:ℝ)/P.V j)/((ε j)^2*(P.V j)^2))
      atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp P.volume_atTop
    have h := ((total_density_limit P).const_mul C).mul hi
    rw [mul_zero] at h
    apply h.congr
    intro j
    have he : (ε j)^2*(P.V j)^2 = P.V j := by
      dsimp only [ε]
      rw [inv_pow,Real.sq_sqrt (P.volume_pos j).le]
      field_simp [(P.volume_pos j).ne']
      ring
    simp only [he,div_eq_mul_inv,Function.comp_apply]
  have hh := hb.sub herr
  rw [sub_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh
    (tendsto_quadrantBulk_translated hD hU P x c) (hz.mono fun _ hj => hj.2.2) hupper

end MaYang.CanonicalBulkComparisonLimit
