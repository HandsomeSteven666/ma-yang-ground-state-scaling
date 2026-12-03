import MaYang.SameSpinGate

/-! Shrinking-strip norm control for only the same-spin walls. -/
open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
namespace MaYang.SameSpinGateError
open ManyBodyCoordinates GateEstimate CartesianWeak SpectatorProjection WallGate
  SameSpinGate PhysicalSpin
variable {N : ℕ}

theorem gate_deriv (σ : Configuration N) (a : ℝ) (x v : Cartesian N) :
    fderiv ℝ (gate σ a) x v =
      ∑ p : Fin N × Fin N,
        (∏ j ∈ (Finset.univ : Finset (Fin N × Fin N)).erase p, entry σ a j x) *
          fderiv ℝ (entry σ a p) x v := by
  unfold gate
  rw [(HasFDerivAt.finset_prod (u := Finset.univ) (fun p _ =>
    ((entry_contDiff σ a p).differentiable (by norm_num) x).hasFDerivAt)).fderiv,
    ContinuousLinearMap.sum_apply]
  simp [ContinuousLinearMap.smul_apply,smul_eq_mul]

private theorem multiplier_memLp {χ : Cartesian N → ℝ} (hχ : Continuous χ) {C : ℝ}
    (hBound : ∀ x, ‖χ x‖ ≤ C) {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => χ x • u x) 2 volume := by
  apply hu.of_le_mul (c := C) (hχ.aestronglyMeasurable.smul hu.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)

noncomputable def otherEntries (σ : Configuration N) (a : ℝ) (p : Fin N × Fin N) (x : Cartesian N) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin N × Fin N)).erase p, entry σ a j x

theorem otherEntries_bounds (σ : Configuration N) (a : ℝ) (p : Fin N × Fin N) (x : Cartesian N) :
    0 ≤ otherEntries σ a p x ∧ otherEntries σ a p x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun j _ => (entry_bounds σ a j x).1),
   Finset.prod_le_one (fun j _ => (entry_bounds σ a j x).1)
      (fun j _ => (entry_bounds σ a j x).2)⟩

private theorem otherEntries_continuous (σ : Configuration N) (a : ℝ) (p : Fin N × Fin N) :
    Continuous (otherEntries σ a p) :=
  continuous_finset_prod _ (fun j _ => (entry_contDiff σ a j).continuous)

private theorem gate_deriv_smul (σ : Configuration N) (a : ℝ) (x v : Cartesian N) (u : ℂ) :
    fderiv ℝ (gate σ a) x v • u =
      ∑ p : Fin N × Fin N, otherEntries σ a p x •
        (fderiv ℝ (entry σ a p) x v • u) := by
  rw [gate_deriv, Finset.sum_smul]
  simp only [otherEntries, smul_smul]

theorem entry_deriv_memLp (σ : Configuration N) (a : ℝ) (ha : 0<a)
    (p : Fin N × Fin N) (v : Cartesian N)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => fderiv ℝ (entry σ a p) x v • u x) 2 volume := by
  by_cases hs : σ p.1 = σ p.2
  · have he : entry σ a p = orderedFactor a p := by funext x; simp [entry,hs]
    rw [he]
    exact orderedFactor_deriv_memLp a ha p v hu
  · have he : entry σ a p = fun _ : Cartesian N => (1:ℝ) := by
      funext x; simp [entry,hs]
    simp [he]

theorem gate_deriv_memLp (σ : Configuration N) (a : ℝ) (ha : 0 < a) (v : Cartesian N)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => fderiv ℝ (gate σ a) x v • u x) 2 volume := by
  simp_rw [gate_deriv_smul]
  apply memLp_finset_sum (Finset.univ : Finset (Fin N × Fin N))
    (f := fun p x => otherEntries σ a p x • (fderiv ℝ (entry σ a p) x v • u x))
  intro p _
  apply multiplier_memLp (otherEntries_continuous σ a p) (C := 1)
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (otherEntries_bounds σ a p x).1]
    exact (otherEntries_bounds σ a p x).2
  · exact entry_deriv_memLp σ a ha p v hu

/-- The additional product-rule derivative of the common wall cutoff
vanishes on actual zero-contact partial-derivative data. -/
theorem gate_error_energy_tendsto {n : ℕ} (σ : Configuration (n+2))
    {u : Cartesian (n+2) → ℂ} {g : Fin (n+2) → Cartesian (n+2) → ℂ}
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ i, IsDirectionalWeak (Pi.single i 1) u (g i))
    (hz : ∀ (i : Fin (n+2)) (j : Fin (n+1)), σ i = σ (i.succAbove j) →
      cartesianTrace i j u (fun x => (1/2:ℝ) • (g i x - g (i.succAbove j) x)) =ᵐ[volume] 0)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : Tendsto a atTop (𝓝 0))
    (v : Cartesian (n+2)) :
    Tendsto (fun k => ∫ x, ‖fderiv ℝ (gate σ (a k)) x v • u x‖^2) atTop (𝓝 0) := by
  let R := Fin (n+2) × Fin (n+2)
  let e (k : ℕ) (p : R) (x : Cartesian (n+2)) :=
    fderiv ℝ (entry σ (a k) p) x v • u x
  have he (p : R) : Tendsto (fun k => ∫ x, ‖e k p x‖^2) atTop (𝓝 0) := by
    obtain ⟨i,j⟩ := p
    by_cases hspin : σ i = σ j
    · by_cases h : j = i
      · subst j
        have hF (k) : entry σ (a k) (i,i) = fun _ : Cartesian (n+2) => (1:ℝ) := by
          unfold entry orderedFactor; simp
        simp [e,hF,tendsto_const_nhds]
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
        have hF (k) : entry σ (a k) (i,i.succAbove j) = factor i (i.succAbove j) (a k) := by
          funext x
          simp [entry,orderedFactor,hspin,(Fin.succAbove_ne i j).symm]
        have hG : MemLp (fun x => (1/2:ℝ) • (g i x - g (i.succAbove j) x)) 2 volume :=
          ((hg i).sub (hg (i.succAbove j))).const_smul _
        simpa only [e,hF] using
          factor_error_energy_tendsto i j hu hG (relative_from_partials i j hu hg hw)
            (hz i j hspin) ha ht v
    · have hF (k) : entry σ (a k) (i,j) = fun _ : Cartesian (n+2) => (1:ℝ) := by
        funext x
        simp [entry,hspin]
      simp [e,hF,tendsto_const_nhds]
  let S (k : ℕ) (x : Cartesian (n+2)) := ∑ p : R, ‖e k p x‖^2
  let M : ℝ := Fintype.card R
  have hbound (k : ℕ) (x : Cartesian (n+2)) :
      ‖fderiv ℝ (gate σ (a k)) x v • u x‖^2 ≤ M * S k x := by
    have hm (p : R) : ‖otherEntries σ (a k) p x • e k p x‖ ≤ ‖e k p x‖ := by
      have h := otherEntries_bounds σ (a k) p x
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h.2 (norm_nonneg (e k p x))
    calc
      _ = ‖∑ p : R, otherEntries σ (a k) p x • e k p x‖^2 := by
        rw [gate_deriv_smul]
      _ ≤ (∑ p : R, ‖e k p x‖)^2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hm p)
      _ ≤ M * S k x := by
        simpa [M,S] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset R)
          (fun _ => (1:ℝ)) (fun p => ‖e k p x‖)
  have hi (k : ℕ) (p : R) : Integrable (fun x => ‖e k p x‖^2) :=
    (entry_deriv_memLp σ (a k) (ha k) p v hu).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hlim : Tendsto (fun k => M * ∑ p : R, ∫ x, ‖e k p x‖^2) atTop (𝓝 0) := by
    have H := tendsto_finset_sum (Finset.univ : Finset R) (fun p _ => he p)
    simpa using (tendsto_const_nhds (x := M)).mul H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro k
    exact integral_nonneg (fun _ => sq_nonneg _)
  · intro k
    change (∫ x, ‖fderiv ℝ (gate σ (a k)) x v • u x‖^2) ≤
      M * ∑ p : R, ∫ x, ‖e k p x‖^2
    rw [← integral_finset_sum _ (fun p _ => hi k p), ← integral_const_mul]
    exact integral_mono_ae
      ((gate_deriv_memLp σ (a k) (ha k) v hu).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
      ((integrable_finset_sum _ (fun p _ => hi k p)).const_mul M)
      (Filter.Eventually.of_forall (hbound k))


end MaYang.SameSpinGateError

