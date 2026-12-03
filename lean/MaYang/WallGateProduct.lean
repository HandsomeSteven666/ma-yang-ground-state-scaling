import MaYang.WallGate

/-! Permutation-invariant wavefunction cutoff near all physical coincidence walls. -/
open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
namespace MaYang.WallGate

open ManyBodyCoordinates GateEstimate CartesianWeak SpectatorProjection
variable {N : ℕ}

noncomputable def orderedFactor (a : ℝ) (p : Fin N × Fin N) (x : Cartesian N) : ℝ :=
  if p.1 = p.2 then 1 else factor p.1 p.2 a x

noncomputable def allWalls (a : ℝ) (x : Cartesian N) : ℝ :=
  ∏ p : Fin N × Fin N, orderedFactor a p x

theorem orderedFactor_contDiff (a : ℝ) (p : Fin N × Fin N) :
    ContDiff ℝ 1 (orderedFactor a p) := by
  unfold orderedFactor
  split
  · exact contDiff_const
  · exact factor_contDiff p.1 p.2 a

theorem orderedFactor_bounds (a : ℝ) (p : Fin N × Fin N) (x : Cartesian N) :
    0 ≤ orderedFactor a p x ∧ orderedFactor a p x ≤ 1 := by
  by_cases hp : p.1 = p.2 <;> simp [orderedFactor, hp, factor_bounds]

theorem allWalls_contDiff (a : ℝ) : ContDiff ℝ 1 (allWalls (N := N) a) := by
  let s : Finset (Fin N × Fin N) := Finset.univ
  have H (F : Finset (Fin N × Fin N)) :
      ContDiff ℝ 1 (fun x => ∏ p ∈ F, orderedFactor a p x) := by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1:ℝ)) :
        ContDiff ℝ 1 (fun _ : Cartesian N => (1:ℝ)))
    | insert p F hp ih =>
      simpa only [Finset.prod_insert hp] using (orderedFactor_contDiff a p).mul ih
  exact H s

theorem allWalls_bounds (a : ℝ) (x : Cartesian N) :
    0 ≤ allWalls a x ∧ allWalls a x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun p _ => (orderedFactor_bounds a p x).1),
    Finset.prod_le_one (fun p _ => (orderedFactor_bounds a p x).1)
      (fun p _ => (orderedFactor_bounds a p x).2)⟩

theorem allWalls_permute (a : ℝ) (π : Equiv.Perm (Fin N)) (x : Cartesian N) :
    allWalls a (FermionicSector.permCoordinates π x) = allWalls a x := by
  unfold allWalls
  apply Fintype.prod_equiv (Equiv.prodCongr π.symm π.symm)
  rintro ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simp [orderedFactor]
  · have hh : π.symm i ≠ π.symm j := fun he => h (π.symm.injective he)
    simp [orderedFactor, h, hh, factor, gapCL_apply, FermionicSector.permCoordinates_apply]

theorem allWalls_eq_zero {a : ℝ} (ha : 0 < a) {x : Cartesian N} {i j : Fin N}
    (hij : i ≠ j) (h : |x j - x i| ≤ a) : allWalls a x = 0 := by
  unfold allWalls
  apply Finset.prod_eq_zero (i := (i,j)) (Finset.mem_univ _)
  exact (if_neg hij).trans (factor_eq_zero i j ha (by simpa only [gapCL_apply] using h))

theorem allWalls_eq_one {a : ℝ} (ha : 0 < a) {x : Cartesian N}
    (h : ∀ i j, i ≠ j → 2*a ≤ |x j - x i|) : allWalls a x = 1 := by
  apply Finset.prod_eq_one
  rintro ⟨i,j⟩ _
  by_cases hij : i = j
  · exact if_pos hij
  · exact (if_neg hij).trans (factor_eq_one i j ha (by simpa only [gapCL_apply] using h i j hij))

theorem allWalls_deriv (a : ℝ) (x v : Cartesian N) :
    fderiv ℝ (allWalls a) x v =
      ∑ p : Fin N × Fin N,
        (∏ j ∈ (Finset.univ : Finset (Fin N × Fin N)).erase p, orderedFactor a j x) *
          fderiv ℝ (orderedFactor a p) x v := by
  unfold allWalls
  rw [(HasFDerivAt.finset_prod (u := Finset.univ) (fun p _ =>
    ((orderedFactor_contDiff a p).differentiable (by norm_num) x).hasFDerivAt)).fderiv,
    ContinuousLinearMap.sum_apply]
  simp [ContinuousLinearMap.smul_apply,smul_eq_mul]

private theorem multiplier_memLp {χ : Cartesian N → ℝ} (hχ : Continuous χ) {C : ℝ}
    (hBound : ∀ x, ‖χ x‖ ≤ C) {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => χ x • u x) 2 volume := by
  apply hu.of_le_mul (c := C) (hχ.aestronglyMeasurable.smul hu.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)

theorem orderedFactor_deriv_memLp (a : ℝ) (ha : 0 < a) (p : Fin N × Fin N)
    (v : Cartesian N) {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => fderiv ℝ (orderedFactor a p) x v • u x) 2 volume := by
  by_cases hp : p.1 = p.2
  · have he : orderedFactor a p = fun _ : Cartesian N => (1:ℝ) := by
      funext x; exact if_pos hp
    simp [he]
  · obtain ⟨C,hC,hB⟩ := factor_deriv_bound p.1 p.2
    apply multiplier_memLp
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((orderedFactor_contDiff a p).continuous_fderiv (by norm_num))) (C := C * ‖v‖ / a) _ hu
    intro x
    have hd := hB a ha x v
    have he : orderedFactor a p = factor p.1 p.2 a := by
      funext x; exact if_neg hp
    rw [he]
    split_ifs at hd
    · exact hd
    · exact hd.trans (div_nonneg (mul_nonneg hC (norm_nonneg _)) ha.le)

theorem allWalls_old_energy_tendsto {z : Cartesian N → ℂ} (hz : MemLp z 2 volume)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖(allWalls (a k) x - 1) • z x‖^2) atTop (𝓝 0) := by
  let E (k : ℕ) (x : Cartesian N) := (allWalls (a k) x - 1) • z x
  have hZ := hz.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hm (k) : AEStronglyMeasurable (E k) volume :=
    ((allWalls_contDiff (a k)).continuous.sub continuous_const).aestronglyMeasurable.smul
      hz.aestronglyMeasurable
  have hb : Tendsto (fun k => 2 * a k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ht
  have H : Tendsto (fun k => ∫ x, ‖E k x‖^2) atTop (𝓝 (∫ _x : Cartesian N, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖z x‖^2)
    · exact fun k => (hm k).norm.pow 2
    · exact hZ
    · intro k
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul]
      have h := allWalls_bounds (a k) x
      have h1 : ‖allWalls (a k) x - 1‖ ≤ 1 :=
        abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      apply pow_le_pow_left₀ (by positivity) _ _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (z x))
    · filter_upwards [ae_injective_coordinates (I := Fin N)] with x hx
      have hs : ∀ p : Fin N × Fin N,
          ∀ᶠ k in atTop, p.1 ≠ p.2 → 2 * a k ≤ |x p.2 - x p.1| := by
        intro p
        by_cases hp : p.1 = p.2
        · exact Filter.Eventually.of_forall fun _ hh => (hh hp).elim
        · have hgap : 0 < |x p.2 - x p.1| :=
            abs_pos.mpr (sub_ne_zero.mpr (fun hh => hp (hx hh.symm)))
          filter_upwards [hb.eventually (Iio_mem_nhds hgap)] with k hk _
          exact le_of_lt hk
      have he := Filter.eventually_all.2 hs
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [he] with k hk
      simp [E, allWalls_eq_one (ha k) (fun i j => hk (i,j))]
  simpa [E] using H


noncomputable def otherFactors (a : ℝ) (p : Fin N × Fin N) (x : Cartesian N) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin N × Fin N)).erase p, orderedFactor a j x

theorem otherFactors_bounds (a : ℝ) (p : Fin N × Fin N) (x : Cartesian N) :
    0 ≤ otherFactors a p x ∧ otherFactors a p x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun j _ => (orderedFactor_bounds a j x).1),
   Finset.prod_le_one (fun j _ => (orderedFactor_bounds a j x).1)
      (fun j _ => (orderedFactor_bounds a j x).2)⟩

private theorem otherFactors_continuous (a : ℝ) (p : Fin N × Fin N) :
    Continuous (otherFactors a p) :=
  continuous_finset_prod _ (fun j _ => (orderedFactor_contDiff a j).continuous)

theorem allWalls_memLp (a : ℝ) {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => allWalls a x • u x) 2 volume :=
  multiplier_memLp (allWalls_contDiff a).continuous (C := 1)
    (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (allWalls_bounds a x).1]; exact (allWalls_bounds a x).2) hu

private theorem allWalls_deriv_smul (a : ℝ) (x v : Cartesian N) (u : ℂ) :
    fderiv ℝ (allWalls a) x v • u =
      ∑ p : Fin N × Fin N, otherFactors a p x •
        (fderiv ℝ (orderedFactor a p) x v • u) := by
  rw [allWalls_deriv, Finset.sum_smul]
  simp only [otherFactors, smul_smul]

theorem allWalls_deriv_memLp (a : ℝ) (ha : 0 < a) (v : Cartesian N)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => fderiv ℝ (allWalls a) x v • u x) 2 volume := by
  simp_rw [allWalls_deriv_smul]
  apply memLp_finset_sum (Finset.univ : Finset (Fin N × Fin N))
    (f := fun p x => otherFactors a p x • (fderiv ℝ (orderedFactor a p) x v • u x))
  intro p _
  apply multiplier_memLp (otherFactors_continuous a p) (C := 1)
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (otherFactors_bounds a p x).1]
    exact (otherFactors_bounds a p x).2
  · exact orderedFactor_deriv_memLp a ha p v hu

/-- The additional product-rule derivative of the common wall cutoff
vanishes on actual zero-contact partial-derivative data. -/
theorem allWalls_error_energy_tendsto {n : ℕ}
    {u : Cartesian (n+2) → ℂ} {g : Fin (n+2) → Cartesian (n+2) → ℂ}
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ i, IsDirectionalWeak (Pi.single i 1) u (g i))
    (hz : ∀ (i : Fin (n+2)) (j : Fin (n+1)),
      cartesianTrace i j u (fun x => (1/2:ℝ) • (g i x - g (i.succAbove j) x)) =ᵐ[volume] 0)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : Tendsto a atTop (𝓝 0))
    (v : Cartesian (n+2)) :
    Tendsto (fun k => ∫ x, ‖fderiv ℝ (allWalls (a k)) x v • u x‖^2) atTop (𝓝 0) := by
  let R := Fin (n+2) × Fin (n+2)
  let e (k : ℕ) (p : R) (x : Cartesian (n+2)) :=
    fderiv ℝ (orderedFactor (a k) p) x v • u x
  have he (p : R) : Tendsto (fun k => ∫ x, ‖e k p x‖^2) atTop (𝓝 0) := by
    obtain ⟨i,j⟩ := p
    by_cases h : j = i
    · subst j
      have hF (k) : orderedFactor (a k) (i,i) = fun _ : Cartesian (n+2) => (1:ℝ) := by
        unfold orderedFactor; simp
      simp [e,hF, tendsto_const_nhds]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
      have hF (k) : orderedFactor (a k) (i,i.succAbove j) = factor i (i.succAbove j) (a k) := by
        funext x
        exact if_neg (Fin.succAbove_ne i j).symm
      have hG : MemLp (fun x => (1/2:ℝ) • (g i x - g (i.succAbove j) x)) 2 volume :=
        ((hg i).sub (hg (i.succAbove j))).const_smul _
      simpa only [e,hF] using
        factor_error_energy_tendsto i j hu hG (relative_from_partials i j hu hg hw)
          (hz i j) ha ht v
  let S (k : ℕ) (x : Cartesian (n+2)) := ∑ p : R, ‖e k p x‖^2
  let M : ℝ := Fintype.card R
  have hbound (k : ℕ) (x : Cartesian (n+2)) :
      ‖fderiv ℝ (allWalls (a k)) x v • u x‖^2 ≤ M * S k x := by
    have hm (p : R) : ‖otherFactors (a k) p x • e k p x‖ ≤ ‖e k p x‖ := by
      have h := otherFactors_bounds (a k) p x
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h.2 (norm_nonneg (e k p x))
    calc
      _ = ‖∑ p : R, otherFactors (a k) p x • e k p x‖^2 := by
        rw [allWalls_deriv_smul]
      _ ≤ (∑ p : R, ‖e k p x‖)^2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hm p)
      _ ≤ M * S k x := by
        simpa [M,S] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset R)
          (fun _ => (1:ℝ)) (fun p => ‖e k p x‖)
  have hi (k : ℕ) (p : R) : Integrable (fun x => ‖e k p x‖^2) :=
    (orderedFactor_deriv_memLp (a k) (ha k) p v hu).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hlim : Tendsto (fun k => M * ∑ p : R, ∫ x, ‖e k p x‖^2) atTop (𝓝 0) := by
    have H := tendsto_finset_sum (Finset.univ : Finset R) (fun p _ => he p)
    simpa using (tendsto_const_nhds (x := M)).mul H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro k
    exact integral_nonneg (fun _ => sq_nonneg _)
  · intro k
    change (∫ x, ‖fderiv ℝ (allWalls (a k)) x v • u x‖^2) ≤
      M * ∑ p : R, ∫ x, ‖e k p x‖^2
    rw [← integral_finset_sum _ (fun p _ => hi k p), ← integral_const_mul]
    exact integral_mono_ae
      ((allWalls_deriv_memLp (a k) (ha k) v hu).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
      ((integrable_finset_sum _ (fun p _ => hi k p)).const_mul M)
      (Filter.Eventually.of_forall (hbound k))


noncomputable def gatedSlope (a : ℝ) (u g : Cartesian N → ℂ) (v : Cartesian N)
    (x : Cartesian N) : ℂ :=
  allWalls a x • g x + fderiv ℝ (allWalls a) x v • u x

theorem gatedSlope_memLp (a : ℝ) (ha : 0 < a) (v : Cartesian N)
    {u g : Cartesian N → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) :
    MemLp (gatedSlope a u g v) 2 volume :=
  (allWalls_memLp a hg).add (allWalls_deriv_memLp a ha v hu)

theorem gatedSlope_weak (a : ℝ) (v : Cartesian N)
    {u g : Cartesian N → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : IsDirectionalWeak v u g) :
    IsDirectionalWeak v (fun x => allWalls a x • u x) (gatedSlope a u g v) :=
  directionalWeak_smul_multiplier hu hg hw (allWalls_contDiff a)

theorem gatedTrap_memLp (a : ℝ) (i : Fin N) {u : Cartesian N → ℂ}
    (hu : MemLp (fun x => x i • u x) 2 volume) :
    MemLp (fun x => x i • allWalls a x • u x) 2 volume := by
  simpa only [smul_comm (allWalls a _)] using allWalls_memLp a hu

private theorem energy_add_tendsto {u v : ℕ → Cartesian N → ℂ}
    (hu : ∀ k, MemLp (u k) 2 volume) (hv : ∀ k, MemLp (v k) 2 volume)
    (hU : Tendsto (fun k => ∫ x, ‖u k x‖^2) atTop (𝓝 0))
    (hV : Tendsto (fun k => ∫ x, ‖v k x‖^2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖u k x + v k x‖^2) atTop (𝓝 0) := by
  have h (k) (x : Cartesian N) : ‖u k x + v k x‖^2 ≤ 2*‖u k x‖^2 + 2*‖v k x‖^2 := by
    calc
      _ ≤ (‖u k x‖ + ‖v k x‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖u k x‖ - ‖v k x‖)]
  have hT : Tendsto (fun k => 2 * (∫ x, ‖u k x‖^2) + 2 * (∫ x, ‖v k x‖^2))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).mul hU).add
      ((tendsto_const_nhds (x := (2:ℝ))).mul hV)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
  · exact fun _ => integral_nonneg (fun _ => sq_nonneg _)
  · intro k
    change (∫ x, ‖u k x + v k x‖^2) ≤ 2 * (∫ x, ‖u k x‖^2) + 2 * (∫ x, ‖v k x‖^2)
    have hU' := ((hu k).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul (2:ℝ)
    have hV' := ((hv k).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul (2:ℝ)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hU' hV']
    exact integral_mono_ae (((hu k).add (hv k)).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
      (hU'.add hV') (Filter.Eventually.of_forall (h k))

/-- Full strong convergence of each physical Cartesian slope after cutting
out all collisions; the weak product rule uses the same gated state. -/
theorem gatedSlope_energy_tendsto {n : ℕ}
    {u : Cartesian (n+2) → ℂ} {g : Fin (n+2) → Cartesian (n+2) → ℂ}
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ i, IsDirectionalWeak (Pi.single i 1) u (g i))
    (hz : ∀ (i : Fin (n+2)) (j : Fin (n+1)),
      cartesianTrace i j u (fun x => (1/2:ℝ) • (g i x - g (i.succAbove j) x)) =ᵐ[volume] 0)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : Tendsto a atTop (𝓝 0)) (i : Fin (n+2)) :
    Tendsto (fun k => ∫ x, ‖gatedSlope (a k) u (g i) (Pi.single i 1) x - g i x‖^2)
      atTop (𝓝 0) := by
  have h := energy_add_tendsto
    (u := fun k x => (allWalls (a k) x - 1) • g i x)
    (v := fun k x => fderiv ℝ (allWalls (a k)) x (Pi.single i 1) • u x)
    (fun k => by simpa only [sub_smul,one_smul] using (allWalls_memLp (a k) (hg i)).sub (hg i))
    (fun k => allWalls_deriv_memLp (a k) (ha k) (Pi.single i 1) hu)
    (allWalls_old_energy_tendsto (hg i) ha ht)
    (allWalls_error_energy_tendsto hu hg hw hz ha ht (Pi.single i 1))
  simpa only [gatedSlope, sub_smul, one_smul, sub_add_eq_add_sub] using h

theorem gatedTrap_energy_tendsto (i : Fin N) {u : Cartesian N → ℂ}
    (hu : MemLp (fun x => x i • u x) 2 volume)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖x i • (allWalls (a k) x • u x) - x i • u x‖^2)
      atTop (𝓝 0) := by
  simpa only [sub_smul, one_smul, smul_comm (allWalls _ _)] using
    allWalls_old_energy_tendsto hu ha ht

end MaYang.WallGate
