import MaYang.WallGateProduct

/-! A smooth exchange-invariant cutoff that does not suppress unlike-spin contacts. -/
open scoped ContDiff Topology
namespace MaYang.SameSpinGate
open ManyBodyCoordinates PhysicalSpin FermionicSector WallGate GateEstimate Filter
variable {N : ℕ}

noncomputable def entry (σ : Configuration N) (a : ℝ)
    (p : Fin N × Fin N) (x : Cartesian N) : ℝ :=
  if σ p.1 = σ p.2 then orderedFactor a p x else 1

noncomputable def gate (σ : Configuration N) (a : ℝ) (x : Cartesian N) : ℝ :=
  ∏ p : Fin N × Fin N, entry σ a p x

theorem entry_contDiff (σ : Configuration N) (a : ℝ) (p : Fin N × Fin N) :
    ContDiff ℝ 1 (entry σ a p) := by
  unfold entry
  split
  · exact orderedFactor_contDiff a p
  · exact contDiff_const

theorem entry_bounds (σ : Configuration N) (a : ℝ) (p : Fin N × Fin N)
    (x : Cartesian N) : 0 ≤ entry σ a p x ∧ entry σ a p x ≤ 1 := by
  by_cases h : σ p.1 = σ p.2
  · simpa only [entry,if_pos h] using orderedFactor_bounds a p x
  · simp [entry,h]

theorem gate_contDiff (σ : Configuration N) (a : ℝ) : ContDiff ℝ 1 (gate σ a) := by
  have H (F : Finset (Fin N × Fin N)) :
      ContDiff ℝ 1 (fun x => ∏ p ∈ F, entry σ a p x) := by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1:ℝ)) :
        ContDiff ℝ 1 (fun _ : Cartesian N => (1:ℝ)))
    | insert p F hp ih =>
      simpa only [Finset.prod_insert hp] using (entry_contDiff σ a p).mul ih
  exact H Finset.univ

theorem gate_bounds (σ : Configuration N) (a : ℝ) (x : Cartesian N) :
    0 ≤ gate σ a x ∧ gate σ a x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun p _ => (entry_bounds σ a p x).1),
    Finset.prod_le_one (fun p _ => (entry_bounds σ a p x).1)
      (fun p _ => (entry_bounds σ a p x).2)⟩

theorem gate_exchange (σ : Configuration N) (a : ℝ) (τ : Equiv.Perm (Fin N))
    (x : Cartesian N) :
    gate (σ ∘ τ.symm) a (permCoordinates τ x) = gate σ a x := by
  unfold gate
  apply Fintype.prod_equiv (Equiv.prodCongr τ.symm τ.symm)
  rintro ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simp [entry,orderedFactor]
  · have hh : τ.symm i ≠ τ.symm j := fun he => h (τ.symm.injective he)
    simp [entry,orderedFactor,h,hh,factor,gapCL_apply,permCoordinates_apply]

theorem gate_eq_zero {σ : Configuration N} {a : ℝ} (ha : 0 < a)
    {x : Cartesian N} {i j : Fin N} (hij : i ≠ j) (hσ : σ i = σ j)
    (h : |x j - x i| ≤ a) : gate σ a x = 0 := by
  unfold gate
  apply Finset.prod_eq_zero (i := (i,j)) (Finset.mem_univ _)
  simpa only [entry,if_pos hσ,orderedFactor,if_neg hij] using
    factor_eq_zero i j ha (by simpa only [gapCL_apply] using h)

theorem gate_eq_one {σ : Configuration N} {a : ℝ} (ha : 0 < a) {x : Cartesian N}
    (h : ∀ i j, i ≠ j → σ i = σ j → 2*a ≤ |x j - x i|) : gate σ a x = 1 := by
  apply Finset.prod_eq_one
  rintro ⟨i,j⟩ _
  by_cases hs : σ i = σ j
  · by_cases hij : i = j
    · simp [entry,orderedFactor,hs,hij]
    · simpa only [entry,if_pos hs,orderedFactor,if_neg hij] using
        factor_eq_one i j ha (by simpa only [gapCL_apply] using h i j hij hs)
  · simp [entry,hs]


noncomputable def seedSign (r : ℝ) : ℝ := if 0 < r then 1 else if r < 0 then -1 else 0

noncomputable def signedGate (σ : Configuration N) (a : ℝ)
    (Φ : Cartesian N → ℝ) (x : Cartesian N) : ℝ :=
  seedSign (Φ x) * gate σ a x

/-- On a neighborhood of every point, the sign can be frozen inside the
cutoff product. At a seed node the cutoff is identically zero nearby. -/
theorem signedGate_locally {σ : Configuration N} {a : ℝ} (ha : 0 < a)
    {Φ : Cartesian N → ℝ} (hΦ : Continuous Φ)
    (hnodes : ∀ x, Φ x = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j)
    (x : Cartesian N) :
    signedGate σ a Φ =ᶠ[𝓝 x] (fun y => seedSign (Φ x) * gate σ a y) := by
  rcases lt_trichotomy (Φ x) 0 with hx | hx | hx
  · have h : ∀ᶠ y in 𝓝 x, Φ y < 0 :=
      hΦ.continuousAt.eventually_lt continuous_const.continuousAt hx
    filter_upwards [h] with y hy
    simp [signedGate, seedSign, hy, hx, not_lt.mpr hy.le, not_lt.mpr hx.le]
  · obtain ⟨i,j,hij,hσ,hxij⟩ := hnodes x hx
    have hh : Continuous (fun y : Cartesian N => |y j - y i|) :=
      ((continuous_apply j).sub (continuous_apply i)).abs
    have h₀ : |x j - x i| < a := by simpa [hxij] using ha
    have h : ∀ᶠ y in 𝓝 x, |y j - y i| < a :=
      hh.continuousAt.eventually_lt continuous_const.continuousAt h₀
    filter_upwards [h] with y hy
    rw [signedGate, gate_eq_zero ha hij hσ hy.le, mul_zero, mul_zero]
  · have h : ∀ᶠ y in 𝓝 x, 0 < Φ y :=
      continuous_const.continuousAt.eventually_lt hΦ.continuousAt hx
    filter_upwards [h] with y hy
    simp [signedGate, seedSign, hy, hx]

theorem signedGate_contDiff {σ : Configuration N} {a : ℝ} (ha : 0 < a)
    {Φ : Cartesian N → ℝ} (hΦ : Continuous Φ)
    (hnodes : ∀ x, Φ x = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j) :
    ContDiff ℝ 1 (signedGate σ a Φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (((contDiff_const (c := seedSign (Φ x))).mul (gate_contDiff σ a)).contDiffAt (x := x)).congr_of_eventuallyEq
    (signedGate_locally ha hΦ hnodes x)

theorem signedGate_fderiv {σ : Configuration N} {a : ℝ} (ha : 0 < a)
    {Φ : Cartesian N → ℝ} (hΦ : Continuous Φ)
    (hnodes : ∀ x, Φ x = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j)
    (x : Cartesian N) :
    fderiv ℝ (signedGate σ a Φ) x = seedSign (Φ x) • fderiv ℝ (gate σ a) x := by
  have hf := ((gate_contDiff σ a).differentiable (by norm_num) x).hasFDerivAt
  exact ((hf.const_mul (seedSign (Φ x))).congr_of_eventuallyEq
    (signedGate_locally ha hΦ hnodes x)).fderiv


end MaYang.SameSpinGate

