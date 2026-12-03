import MaYang.YangBetheKernel
import MaYang.ContourShift1D
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Multivariable contour-shift infrastructure and physical-subspace cluster annihilation
for the Bethe-Yang heat kernel:
1. Chamber Fourier transform `chamberFT`, its holomorphy, strip bounds, and `Vphys` membership;
2. Gaussian factor `gaussFactor`, `yangHeatTerm`, `yangHeatVecOn`, `yangHeatVec`;
3. 1-coordinate Fubini contour shift `integral_shift_coord_holo` and `integral_shift_coord_simple_poles`;
4. 2N-step pole-free contour shift `yangHeatTerm_contour_eq`, contour independence
   `yangHeatVecOn_indep`, and combinatorial shift `yangHeatTerm_comb_shift`;
5. Right-cocycle `exists_yangB_of_perm`, term-by-term antisymmetrizer annihilation
   `yangPhiPoly_mul_antisym_eq_zero`, and complete physical-subspace vanishing
   `yangPhiPoly_Vphys_vanish_of_block_partition` for clusters of size `≥ 3` or `> minorityCount σ₀` dimers. -/

open Set MeasureTheory Filter Function Complex
open scoped BigOperators Topology

namespace MaYang.YangContourBase

open PhysicalSpin CanonicalBulkMinority YangMatrix YangBetheKernel ContourShift1D

/-! ### Part 1: Weyl chamber and chamber Fourier transform -/

/-- Open decreasing Weyl chamber `C_+ = {x : x₀ > x₁ > ... > x_{N-1}}`. -/
def chamber (N : ℕ) : Set (Fin N → ℝ) :=
  {x | ∀ i j : Fin N, i < j → x j < x i}

theorem measurableSet_chamber (N : ℕ) : MeasurableSet (chamber N) := by
  have heq : chamber N = ⋂ p ∈ upperPairs N, {x : Fin N → ℝ | x p.2 < x p.1} := by
    ext x
    simp only [chamber, upperPairs, mem_setOf_eq, mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h ⟨i, j⟩ hij; exact h i j hij
    · intro h i j hij; exact h (i, j) hij
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet _) fun p _ =>
    measurableSet_lt (measurable_pi_apply p.2) (measurable_pi_apply p.1)

theorem isOpen_chamber (N : ℕ) : IsOpen (chamber N) := by
  have heq : chamber N = ⋂ p ∈ upperPairs N, {x : Fin N → ℝ | x p.2 < x p.1} := by
    ext x
    simp only [chamber, upperPairs, mem_setOf_eq, mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h ⟨i, j⟩ hij; exact h i j hij
    · intro h i j hij; exact h (i, j) hij
  rw [heq]
  exact isOpen_biInter_finset fun p _ =>
    isOpen_lt (continuous_apply p.2) (continuous_apply p.1)

/-- Chamber Fourier transform `Ψ̂(z) = ∫_{C_+} exp(-i ∑_j z_j y_j) Ψ(y) dy`. -/
noncomputable def chamberFT {N : ℕ} (Ψ : (Fin N → ℝ) → StateVec N) (z : Fin N → ℂ) : StateVec N :=
  fun τ => ∫ y in chamber N, Complex.exp (-Complex.I * ∑ j : Fin N, z j * (y j : ℂ)) * Ψ y τ

theorem chamberFT_mem_Vphys {N : ℕ} {σ₀ : Configuration N} {Ψ : (Fin N → ℝ) → StateVec N}
    (hphys : ∀ y, Ψ y ∈ Vphys σ₀) (z : Fin N → ℂ) :
    chamberFT Ψ z ∈ Vphys σ₀ := by
  intro p q hpq hσ τ
  unfold chamberFT
  have hneg : ∀ y : Fin N → ℝ,
      Complex.exp (-Complex.I * ∑ j : Fin N, z j * (y j : ℂ)) * Ψ y (Equiv.swap p q * τ) =
        -(Complex.exp (-Complex.I * ∑ j : Fin N, z j * (y j : ℂ)) * Ψ y τ) := fun y => by
    rw [hphys y p q hpq hσ τ, mul_neg]
  simp_rw [hneg, integral_neg]

theorem chamberFT_bound {N : ℕ} {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) :
    ∃ (R M : ℝ), 0 ≤ R ∧ 0 ≤ M ∧
      (∀ y, (∀ j, |y j| ≤ R) → ∀ τ, ‖Ψ y τ‖ ≤ M) ∧
      (∀ y τ, Ψ y τ ≠ 0 → ∀ j, |y j| ≤ R) ∧
      ∀ z : Fin N → ℂ, stateNorm (chamberFT Ψ z) ≤
        ((Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M) *
          Real.exp (R * ∑ j : Fin N, |(z j).im|) := by
  -- Find a common box `[-R, R]^N` containing the compact support of all components `Ψ · τ`
  have hbox_each : ∀ τ : PermN N, ∃ Rτ ≥ (0 : ℝ), ∀ y : Fin N → ℝ, Ψ y τ ≠ 0 → ∀ j, |y j| ≤ Rτ := by
    intro τ
    obtain ⟨Rτ, hRτ⟩ := (hcomp τ).isCompact.isBounded.subset_closedBall (0 : Fin N → ℝ)
    refine ⟨max Rτ 0, le_max_right _ _, fun y hy j => ?_⟩
    have hmem : y ∈ Metric.closedBall (0 : Fin N → ℝ) Rτ := hRτ (subset_tsupport _ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hj : ‖y j‖ ≤ ‖y‖ := norm_le_pi_norm y j
    rw [Real.norm_eq_abs] at hj
    exact hj.trans (hmem.trans (le_max_left _ _))
  choose Rfn hRfn_nn hRfn_supp using hbox_each
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty Rfn
  have hR_nn : 0 ≤ R := (hRfn_nn 1).trans (Finset.le_sup' Rfn (Finset.mem_univ 1))
  have hR_supp : ∀ y τ, Ψ y τ ≠ 0 → ∀ j, |y j| ≤ R := fun y τ hy j =>
    (hRfn_supp τ y hy j).trans (Finset.le_sup' Rfn (Finset.mem_univ τ))
  let box : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N => Icc (-R) R
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hM_each : ∀ τ : PermN N, ∃ Mτ ≥ (0 : ℝ), ∀ y ∈ box, ‖Ψ y τ‖ ≤ Mτ := by
    intro τ
    obtain ⟨M0, hM0⟩ := hbox_comp.exists_bound_of_continuousOn (hcont τ).continuousOn
    exact ⟨max M0 0, le_max_right _ _, fun y hy => (hM0 y hy).trans (le_max_left _ _)⟩
  choose Mfn hMfn_nn hMfn_le using hM_each
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty Mfn
  have hM_nn : 0 ≤ M := (hMfn_nn 1).trans (Finset.le_sup' Mfn (Finset.mem_univ 1))
  have hM_le : ∀ y, (∀ j, |y j| ≤ R) → ∀ τ, ‖Ψ y τ‖ ≤ M := fun y hy τ => by
    have hmem : y ∈ box := fun j _ => abs_le.mp (hy j)
    exact (hMfn_le τ y hmem).trans (Finset.le_sup' Mfn (Finset.mem_univ τ))
  refine ⟨R, M, hR_nn, hM_nn, hM_le, hR_supp, fun z => ?_⟩
  have hvol_box : (volume box).toReal = (2 * R) ^ N := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
  have hcomp_bound : ∀ τ : PermN N, ‖chamberFT Ψ z τ‖ ≤
      (2 * R) ^ N * M * Real.exp (R * ∑ j : Fin N, |(z j).im|) := by
    intro τ
    unfold chamberFT
    -- Support of integrand lies inside `box`
    have hzero_out : ∀ y ∉ box,
        Complex.exp (-Complex.I * ∑ j : Fin N, z j * (y j : ℂ)) * Ψ y τ = 0 := by
      intro y hy
      by_cases hψ : Ψ y τ = 0
      · simp [hψ]
      · exfalso; exact hy fun j _ => abs_le.mp (hR_supp y τ hψ j)
    have hrestrict : (∫ y in chamber N, Complex.exp (-Complex.I * ∑ j : Fin N, z j * (y j : ℂ)) * Ψ y τ) =
        ∫ y in chamber N ∩ box, Complex.exp (-Complex.I * ∑ j : Fin N, z j * (y j : ℂ)) * Ψ y τ := by
      rw [← integral_indicator (measurableSet_chamber N),
        ← integral_indicator ((measurableSet_chamber N).inter (MeasurableSet.univ_pi fun _ => measurableSet_Icc))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ box
      · by_cases hc : y ∈ chamber N
        · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (show y ∈ chamber N ∩ box from ⟨hc, hy⟩)]
        · rw [Set.indicator_of_not_mem hc, Set.indicator_of_not_mem (show y ∉ chamber N ∩ box from fun h => hc h.1)]
      · rw [Set.indicator_of_not_mem (show y ∉ chamber N ∩ box from fun h => hy h.2)]
        by_cases hc : y ∈ chamber N
        · rw [Set.indicator_of_mem hc, hzero_out y hy]
        · rw [Set.indicator_of_not_mem hc]
    rw [hrestrict]
    have hpt : ∀ y ∈ chamber N ∩ box,
        ‖Complex.exp (-Complex.I * ∑ j : Fin N, z j * (y j : ℂ)) * Ψ y τ‖ ≤
          M * Real.exp (R * ∑ j : Fin N, |(z j).im|) := by
      intro y hy
      rw [norm_mul, Complex.norm_exp]
      have hre : (-Complex.I * ∑ j : Fin N, z j * (y j : ℂ)).re = ∑ j : Fin N, (z j).im * y j := by
        simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg,
          Complex.im_sum, mul_im, ofReal_im, mul_zero, ofReal_re, add_zero, zero_add]
      rw [hre]
      have hsum_le : ∑ j : Fin N, (z j).im * y j ≤ R * ∑ j : Fin N, |(z j).im| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hyj : |y j| ≤ R := abs_le.mpr (hy.2 j (Set.mem_univ j))
        calc (z j).im * y j ≤ |(z j).im * y j| := le_abs_self _
          _ = |(z j).im| * |y j| := abs_mul _ _
          _ ≤ |(z j).im| * R := mul_le_mul_of_nonneg_left hyj (abs_nonneg _)
          _ = R * |(z j).im| := mul_comm _ _
      have hM' : ‖Ψ y τ‖ ≤ M := hM_le y (fun j => abs_le.mpr (hy.2 j (Set.mem_univ j))) τ
      calc Real.exp (∑ j : Fin N, (z j).im * y j) * ‖Ψ y τ‖
          ≤ Real.exp (R * ∑ j : Fin N, |(z j).im|) * M :=
            mul_le_mul (Real.exp_le_exp.mpr hsum_le) hM' (norm_nonneg _) (Real.exp_pos _).le
        _ = M * Real.exp (R * ∑ j : Fin N, |(z j).im|) := mul_comm _ _
    have hmeas_lt : volume (chamber N ∩ box) < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_right) (by
        rw [MeasureTheory.volume_pi, Measure.pi_pi]
        exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc])
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) hmeas_lt hpt
    have hvol_le : (volume (chamber N ∩ box)).toReal ≤ (2 * R) ^ N := by
      rw [← hvol_box]
      exact ENNReal.toReal_mono (by
        rw [MeasureTheory.volume_pi, Measure.pi_pi]
        exact ne_of_lt (ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]))
        (measure_mono inter_subset_right)
    have hnn : 0 ≤ M * Real.exp (R * ∑ j : Fin N, |(z j).im|) := by positivity
    calc ‖∫ y in chamber N ∩ box, Complex.exp (-Complex.I * ∑ j : Fin N, z j * (y j : ℂ)) * Ψ y τ‖
        ≤ (volume (chamber N ∩ box)).toReal * (M * Real.exp (R * ∑ j : Fin N, |(z j).im|)) := by
          simpa [Measure.real, mul_comm] using hnorm
      _ ≤ (2 * R) ^ N * (M * Real.exp (R * ∑ j : Fin N, |(z j).im|)) :=
          mul_le_mul_of_nonneg_right hvol_le hnn
      _ = (2 * R) ^ N * M * Real.exp (R * ∑ j : Fin N, |(z j).im|) := by ring
  unfold stateNorm
  calc ∑ τ : PermN N, ‖chamberFT Ψ z τ‖
      ≤ ∑ _τ : PermN N, ((2 * R) ^ N * M * Real.exp (R * ∑ j : Fin N, |(z j).im|)) :=
        Finset.sum_le_sum fun τ _ => hcomp_bound τ
    _ = ((Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M) *
          Real.exp (R * ∑ j : Fin N, |(z j).im|) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

/-- Coordinatewise holomorphy of `chamberFT`: for every `k : Fin N`, `w ↦ chamberFT Ψ (update z k w) τ`
is entire on `ℂ`. -/
theorem chamberFT_differentiable_coord {N : ℕ} {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (z : Fin N → ℂ) (k : Fin N) (τ : PermN N) :
    Differentiable ℂ fun w : ℂ => chamberFT Ψ (Function.update z k w) τ := by
  obtain ⟨R, M, hR_nn, hM_nn, hM_le, hR_supp, _⟩ := chamberFT_bound hcont hcomp
  let box : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N => Icc (-R) R
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  intro w₀
  let F : ℂ → (Fin N → ℝ) → ℂ := fun w y =>
    Complex.exp (-Complex.I * ∑ j : Fin N, Function.update z k w j * (y j : ℂ)) * Ψ y τ
  let F' : ℂ → (Fin N → ℝ) → ℂ := fun w y =>
    (-Complex.I * (y k : ℂ)) *
      Complex.exp (-Complex.I * ∑ j : Fin N, Function.update z k w j * (y j : ℂ)) * Ψ y τ
  have hderiv_pt : ∀ (y : Fin N → ℝ) (w : ℂ), HasDerivAt (fun u => F u y) (F' w y) w := by
    intro y w
    have hsum : HasDerivAt (fun u : ℂ => ∑ j : Fin N, Function.update z k u j * (y j : ℂ))
        (y k : ℂ) w := by
      have hdecomp : (fun u : ℂ => ∑ j : Fin N, Function.update z k u j * (y j : ℂ)) =
          fun u => u * (y k : ℂ) + ∑ j ∈ Finset.univ.erase k, z j * (y j : ℂ) := by
        funext u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hdecomp]
      simpa using ((hasDerivAt_id w).mul_const (y k : ℂ)).add_const
        (∑ j ∈ Finset.univ.erase k, z j * (y j : ℂ))
    have hexp := (hsum.const_mul (-Complex.I)).cexp
    simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using hexp.mul_const (Ψ y τ)
  let B_const : ℝ := R * M * Real.exp (R * (‖w₀‖ + 1 + ∑ j : Fin N, |(z j).im|))
  let bound : (Fin N → ℝ) → ℝ := box.indicator fun _ => B_const
  have hbound_int : Integrable bound (volume.restrict (chamber N)) := by
    have hvol_fin : volume box < ⊤ := by
      rw [MeasureTheory.volume_pi, Measure.pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
    exact ((integrableOn_const.mpr (Or.inr hvol_fin)).integrable_indicator hbox_meas).restrict
  have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) (volume.restrict (chamber N)) := fun w => by
    refine (Continuous.mul ?_ (hcont τ)).aestronglyMeasurable
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finset_sum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (chamber N)) := by
    refine ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k))).mul ?_ |>.mul
      (hcont τ)).aestronglyMeasurable
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finset_sum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))
  have hF_int : Integrable (F w₀) (volume.restrict (chamber N)) := by
    let B0 : ℝ := M * Real.exp (R * (‖w₀‖ + 1 + ∑ j : Fin N, |(z j).im|))
    have hvol_fin : volume box < ⊤ := by
      rw [MeasureTheory.volume_pi, Measure.pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
    have hdom : Integrable (box.indicator fun _ => B0) (volume.restrict (chamber N)) :=
      ((integrableOn_const.mpr (Or.inr hvol_fin)).integrable_indicator hbox_meas).restrict
    refine hdom.mono' (hF_meas w₀) (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ box
    · rw [Set.indicator_of_mem hy]
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-Complex.I * ∑ j : Fin N, Function.update z k w₀ j * (y j : ℂ)).re =
          ∑ j : Fin N, (Function.update z k w₀ j).im * y j := by
        simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg,
          Complex.im_sum, mul_im, ofReal_im, mul_zero, ofReal_re, add_zero, zero_add]
      rw [hre]
      have hsum_le : ∑ j : Fin N, (Function.update z k w₀ j).im * y j ≤
          R * (‖w₀‖ + 1 + ∑ j : Fin N, |(z j).im|) := by
        have h1 : ∑ j : Fin N, |(Function.update z k w₀ j).im| ≤ ‖w₀‖ + 1 + ∑ j : Fin N, |(z j).im| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [Function.update_self]
          have hrest : ∑ j ∈ Finset.univ.erase k, |(Function.update z k w₀ j).im| ≤ ∑ j : Fin N, |(z j).im| := by
            calc ∑ j ∈ Finset.univ.erase k, |(Function.update z k w₀ j).im|
                = ∑ j ∈ Finset.univ.erase k, |(z j).im| :=
                  Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              _ ≤ ∑ j : Fin N, |(z j).im| :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
          have hw : |w₀.im| ≤ ‖w₀‖ := Complex.abs_im_le_norm w₀
          linarith
        calc ∑ j : Fin N, (Function.update z k w₀ j).im * y j
            ≤ ∑ j : Fin N, R * |(Function.update z k w₀ j).im| := Finset.sum_le_sum fun j _ => by
              have hyj : |y j| ≤ R := abs_le.mpr (hy j (Set.mem_univ j))
              calc (Function.update z k w₀ j).im * y j
                  ≤ |(Function.update z k w₀ j).im * y j| := le_abs_self _
                _ = |(Function.update z k w₀ j).im| * |y j| := abs_mul _ _
                _ ≤ |(Function.update z k w₀ j).im| * R := mul_le_mul_of_nonneg_left hyj (abs_nonneg _)
                _ = R * |(Function.update z k w₀ j).im| := mul_comm _ _
          _ = R * ∑ j : Fin N, |(Function.update z k w₀ j).im| := (Finset.mul_sum ..).symm
          _ ≤ R * (‖w₀‖ + 1 + ∑ j : Fin N, |(z j).im|) := mul_le_mul_of_nonneg_left h1 hR_nn
      have hM' : ‖Ψ y τ‖ ≤ M := hM_le y (fun j => abs_le.mpr (hy j (Set.mem_univ j))) τ
      calc Real.exp (∑ j : Fin N, (Function.update z k w₀ j).im * y j) * ‖Ψ y τ‖
          ≤ Real.exp (R * (‖w₀‖ + 1 + ∑ j : Fin N, |(z j).im|)) * M :=
            mul_le_mul (Real.exp_le_exp.mpr hsum_le) hM' (norm_nonneg _) (Real.exp_pos _).le
        _ = B0 := by dsimp [B0]; ring
    · rw [Set.indicator_of_not_mem hy]
      have hψ0 : Ψ y τ = 0 := by
        by_cases h0 : Ψ y τ = 0
        · exact h0
        · exfalso; exact hy fun j _ => abs_le.mp (hR_supp y τ h0 j)
      simp [F, hψ0]
  have hF'_bound : ∀ᵐ y ∂volume.restrict (chamber N), ∀ w ∈ Metric.ball w₀ 1, ‖F' w y‖ ≤ bound y := by
    refine Eventually.of_forall fun y w hw => ?_
    dsimp only [bound]
    by_cases hy : y ∈ box
    · rw [Set.indicator_of_mem hy]
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-Complex.I * ∑ j : Fin N, Function.update z k w j * (y j : ℂ)).re =
          ∑ j : Fin N, (Function.update z k w j).im * y j := by
        simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg,
          Complex.im_sum, mul_im, ofReal_im, mul_zero, ofReal_re, add_zero, zero_add]
      rw [hre]
      have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖w₀‖ := by linarith
          _ = ‖w₀‖ + 1 := by ring
      have hsum_le : ∑ j : Fin N, (Function.update z k w j).im * y j ≤
          R * (‖w₀‖ + 1 + ∑ j : Fin N, |(z j).im|) := by
        have h1 : ∑ j : Fin N, |(Function.update z k w j).im| ≤ ‖w₀‖ + 1 + ∑ j : Fin N, |(z j).im| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [Function.update_self]
          have hrest : ∑ j ∈ Finset.univ.erase k, |(Function.update z k w j).im| ≤ ∑ j : Fin N, |(z j).im| := by
            calc ∑ j ∈ Finset.univ.erase k, |(Function.update z k w j).im|
                = ∑ j ∈ Finset.univ.erase k, |(z j).im| :=
                  Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              _ ≤ ∑ j : Fin N, |(z j).im| :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
          have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
          linarith
        calc ∑ j : Fin N, (Function.update z k w j).im * y j
            ≤ ∑ j : Fin N, R * |(Function.update z k w j).im| := Finset.sum_le_sum fun j _ => by
              have hyj : |y j| ≤ R := abs_le.mpr (hy j (Set.mem_univ j))
              calc (Function.update z k w j).im * y j
                  ≤ |(Function.update z k w j).im * y j| := le_abs_self _
                _ = |(Function.update z k w j).im| * |y j| := abs_mul _ _
                _ ≤ |(Function.update z k w j).im| * R := mul_le_mul_of_nonneg_left hyj (abs_nonneg _)
                _ = R * |(Function.update z k w j).im| := mul_comm _ _
          _ = R * ∑ j : Fin N, |(Function.update z k w j).im| := (Finset.mul_sum ..).symm
          _ ≤ R * (‖w₀‖ + 1 + ∑ j : Fin N, |(z j).im|) := mul_le_mul_of_nonneg_left h1 hR_nn
      have hyk : |y k| ≤ R := abs_le.mpr (hy k (Set.mem_univ k))
      have hM' : ‖Ψ y τ‖ ≤ M := hM_le y (fun j => abs_le.mpr (hy j (Set.mem_univ j))) τ
      calc |y k| * Real.exp (∑ j : Fin N, (Function.update z k w j).im * y j) * ‖Ψ y τ‖
          ≤ R * Real.exp (R * (‖w₀‖ + 1 + ∑ j : Fin N, |(z j).im|)) * M := by
            have h1 := mul_le_mul hyk (Real.exp_le_exp.mpr hsum_le) (Real.exp_pos _).le hR_nn
            exact mul_le_mul h1 hM' (norm_nonneg _) (by positivity)
        _ = B_const := by dsimp [B_const]; ring
    · rw [Set.indicator_of_not_mem hy]
      have hψ0 : Ψ y τ = 0 := by
        by_cases h0 : Ψ y τ = 0
        · exact h0
        · exfalso; exact hy fun j _ => abs_le.mp (hR_supp y τ h0 j)
      simp [F', hψ0]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := 1) zero_lt_one
    (Eventually.of_forall hF_meas) hF_int hF'_meas hF'_bound hbound_int
    (Eventually.of_forall fun y w _ => hderiv_pt y w)).2.differentiableAt

/-! ### Part 2: Gaussian factor, heat kernel definitions, and elementary Gaussian decay -/

/-- Heat-flow Gaussian factor `exp(-(t/2) ∑_j z_j²)`. -/
noncomputable def gaussFactor {N : ℕ} (t : ℝ) (z : Fin N → ℂ) : ℂ :=
  Complex.exp (-((t / 2 : ℝ) : ℂ) * ∑ j : Fin N, (z j) ^ 2)

/-- Horizontal contour point `k_j + i c_j`. -/
noncomputable def contourPt {N : ℕ} (c : Fin N → ℝ) (k : Fin N → ℝ) : Fin N → ℂ :=
  fun j => (k j : ℂ) + (c j : ℂ) * Complex.I

theorem gaussFactor_norm {N : ℕ} (t : ℝ) (z : Fin N → ℂ) :
    ‖gaussFactor t z‖ = Real.exp (-(t / 2) * ∑ j : Fin N, ((z j).re ^ 2 - (z j).im ^ 2)) := by
  unfold gaussFactor
  rw [Complex.norm_exp]
  congr 1
  simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    sq, mul_re]

theorem exp_neg_sq_le_inv_one_add_sq {c : ℝ} (hc : 0 < c) :
    ∀ x : ℝ, Real.exp (-c * x ^ 2) ≤ (max 1 (c⁻¹)) * (1 + x ^ 2)⁻¹ := by
  intro x
  have h1 : 1 + c * x ^ 2 ≤ Real.exp (c * x ^ 2) := by
    have := Real.add_one_le_exp (c * x ^ 2); linarith
  have hpos : 0 < 1 + c * x ^ 2 := by positivity
  have hinv : Real.exp (-c * x ^ 2) ≤ (1 + c * x ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hmin : (min 1 c) * (1 + x ^ 2) ≤ 1 + c * x ^ 2 := by
    have hm1 : min 1 c ≤ 1 := min_le_left _ _
    have hmc : min 1 c ≤ c := min_le_right _ _
    nlinarith [sq_nonneg x]
  have hmin_pos : 0 < min 1 c := lt_min zero_lt_one hc
  have hinv2 : (1 + c * x ^ 2)⁻¹ ≤ (min 1 c)⁻¹ * (1 + x ^ 2)⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hmin_pos (by positivity)) hmin
  have hmax : (min 1 c)⁻¹ ≤ max 1 (c⁻¹) := by
    by_cases h : 1 ≤ c
    · rw [min_eq_left h, inv_one]; exact le_max_left _ _
    · push_neg at h; rw [min_eq_right h.le]; exact le_max_right _ _
  exact hinv.trans (hinv2.trans (mul_le_mul_of_nonneg_right hmax (inv_nonneg.mpr (by positivity))))

/-- Single permutation term of the Bethe-Yang heat flow on contour `c`. -/
noncomputable def yangHeatTerm {N : ℕ} (a t : ℝ) (c : Fin N → ℝ) (π : PermN N)
    (Ψ : (Fin N → ℝ) → StateVec N) (x : Fin N → ℝ) : StateVec N :=
  fun τ => ((2 * Real.pi : ℂ) ^ N)⁻¹ *
    ∫ k : Fin N → ℝ,
      planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
        (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)

/-- Full Bethe-Yang heat flow vector on contour `c`. -/
noncomputable def yangHeatVecOn {N : ℕ} (a t : ℝ) (c : Fin N → ℝ)
    (Ψ : (Fin N → ℝ) → StateVec N) (x : Fin N → ℝ) : StateVec N :=
  ∑ π : PermN N, yangHeatTerm a t c π Ψ x

/-- Canonical Bethe-Yang heat flow vector (defined on the standard contour `c_j = 2 a j`). -/
noncomputable def yangHeatVec {N : ℕ} (a t : ℝ) (Ψ : (Fin N → ℝ) → StateVec N)
    (x : Fin N → ℝ) : StateVec N :=
  yangHeatVecOn a t (fun j => 2 * a * (j.val : ℝ)) Ψ x

/-! ### Part 3: 1-coordinate Fubini contour shift for `Fin N → ℝ` -/

/-- 1-coordinate pole-free horizontal contour shift inside an `N`-dimensional integral
over `k : Fin N → ℝ`. -/
theorem integral_shift_coord_holo {N : ℕ} (j : Fin N) {c : Fin N → ℝ} {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂)
    {F : (Fin N → ℂ) → ℂ}
    {U : (Fin N → ℝ) → Set ℂ}
    (hU_open : ∀ k, IsOpen (U k))
    (hU_strip : ∀ k, {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂} ⊆ U k)
    (hF_diff : ∀ k, DifferentiableOn ℂ (fun w => F (Function.update (contourPt c k) j w)) (U k))
    (hF_int1 : Integrable (fun k : Fin N → ℝ => F (contourPt (Function.update c j y₁) k)) volume)
    (hF_int2 : Integrable (fun k : Fin N → ℝ => F (contourPt (Function.update c j y₂) k)) volume)
    {G : (Fin N → ℝ) → ℝ} (hG_nn : ∀ k, 0 ≤ G k)
    (hbound : ∀ k (u y : ℝ), y₁ ≤ y → y ≤ y₂ →
      ‖F (Function.update (contourPt c k) j ((u : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        G k * (1 + u ^ 2)⁻¹) :
    (∫ k : Fin N → ℝ, F (contourPt (Function.update c j y₁) k)) =
      ∫ k : Fin N → ℝ, F (contourPt (Function.update c j y₂) k) := by
  cases N with
  | zero => exact j.elim0
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    have hrew : ∀ y : ℝ, Integrable (fun k : Fin (m + 1) → ℝ => F (contourPt (Function.update c j y) k)) volume →
        (∫ k : Fin (m + 1) → ℝ, F (contourPt (Function.update c j y) k)) =
          ∫ k_rest : Fin m → ℝ, ∫ u : ℝ,
            F (Function.update (contourPt c (e.symm (0, k_rest))) j ((u : ℂ) + (y : ℂ) * Complex.I)) := by
      intro y hint
      have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm e
      rw [← hmp_symm.integral_comp' (g := fun k => F (contourPt (Function.update c j y) k))]
      have hcomp_int : Integrable (fun p : ℝ × (Fin m → ℝ) => F (contourPt (Function.update c j y) (e.symm p)))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hcomp_int]
      refine integral_congr_ae (Eventually.of_forall fun k_rest => ?_)
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      congr 1
      funext r
      by_cases hr : r = j
      · subst hr
        simp only [contourPt, Function.update_self, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same]
      · simp only [contourPt, Function.update_of_ne hr]
        obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_succAbove]
    rw [hrew y₁ hF_int1, hrew y₂ hF_int2]
    refine integral_congr_ae (Eventually.of_forall fun k_rest => ?_)
    let k0 : Fin (m + 1) → ℝ := e.symm (0, k_rest)
    exact horizontal_shift_holo hy (hU_open k0) (hU_strip k0) (hF_diff k0) (hG_nn k0) (hbound k0)

/-! ### Part 4: 2N-step pole-free contour shift for `yangHeatTerm` -/

/-- A height vector `c` is pole-free for `π` if `c j - c l < -a` for every inversion pair
`(j, l) ∈ invPairs π`. -/
def ContourPoleFreeFor {N : ℕ} (a : ℝ) (π : PermN N) (c : Fin N → ℝ) : Prop :=
  ∀ p ∈ invPairs π, c p.1 - c p.2 < -a

theorem yangHeatTerm_shift_one_coord {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (π : PermN N) {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (j : Fin N) (c : Fin N → ℝ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂)
    (hstrip : ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ → ContourPoleFreeFor a π (Function.update c j y)) :
    yangHeatTerm a t (Function.update c j y₁) π Ψ x =
      yangHeatTerm a t (Function.update c j y₂) π Ψ x := by
  funext τ
  unfold yangHeatTerm
  congr 1
  -- Find a uniform positive margin `δ > 0` for `|Im(z p.1 - z p.2) + a| ≥ δ` on `[y₁, y₂]`!
  have hmargin : ∃ δ > 0, ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ →
      ∀ p ∈ invPairs π, (Function.update c j y p.1 - Function.update c j y p.2) + a ≤ -δ := by
    have h1 : ∀ p ∈ invPairs π, ∃ δp > 0, ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ →
        (Function.update c j y p.1 - Function.update c j y p.2) + a ≤ -δp := by
      intro p hp
      have h1_lo := hstrip y₁ le_rfl hy p hp
      have h1_hi := hstrip y₂ hy le_rfl p hp
      let m := max (Function.update c j y₁ p.1 - Function.update c j y₁ p.2 + a)
                   (Function.update c j y₂ p.1 - Function.update c j y₂ p.2 + a)
      have hm_neg : m < 0 := max_lt (by linarith) (by linarith)
      refine ⟨-m, by linarith, fun y hy1 hy2 => ?_⟩
      -- `y ↦ update c j y p.1 - update c j y p.2` is affine in `y`, so bounded by its endpoints!
      by_cases h1j : p.1 = j
      · have h2j : p.2 ≠ j := fun h => by
          have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          rw [h1j, h] at hp_lt; exact lt_irrefl _ hp_lt
        have hle : Function.update c j y₂ p.1 - Function.update c j y₂ p.2 + a ≤ m := le_max_right _ _
        rw [h1j, Function.update_self, Function.update_of_ne h2j] at hle ⊢
        linarith
      · by_cases h2j : p.2 = j
        · have hle : Function.update c j y₁ p.1 - Function.update c j y₁ p.2 + a ≤ m := le_max_left _ _
          rw [h2j, Function.update_self, Function.update_of_ne h1j] at hle ⊢
          linarith
        · have hle : Function.update c j y₁ p.1 - Function.update c j y₁ p.2 + a ≤ m := le_max_left _ _
          rw [Function.update_of_ne h1j, Function.update_of_ne h2j] at hle ⊢
          linarith
    by_cases hemp : (invPairs π).Nonempty
    · choose δfn hδ_pos hδ_le using fun p : invPairs π => h1 p.1 p.2
      let δ := (invPairs π).attach.inf' (Finset.attach_nonempty_iff.mpr hemp) δfn
      refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun p _ => hδ_pos p, fun y hy1 hy2 p hp => ?_⟩
      have hle := Finset.inf'_le δfn (Finset.mem_attach (invPairs π) ⟨p, hp⟩)
      have h2 := hδ_le ⟨p, hp⟩ y hy1 hy2
      linarith
    · refine ⟨1, zero_lt_one, fun _ _ _ p hp => absurd ⟨p, hp⟩ hemp⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hmargin
  let F : (Fin N → ℂ) → ℂ := fun z =>
    planeWave x π z * gaussFactor t z * (yangA a π z (chamberFT Ψ z) τ)
  -- Strip open set `U = {w : y₁ - δ/2 < w.im ∧ w.im < y₂ + δ/2}`
  let U0 : Set ℂ := {w : ℂ | y₁ - δ / 2 < w.im ∧ w.im < y₂ + δ / 2}
  have hU0_open : IsOpen U0 :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hU0_strip : {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂} ⊆ U0 := fun w hw =>
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  -- On `U0`, every inversion pair has `|(update z j w p.1 - update z j w p.2).im + a| ≥ δ/2 > 0`!
  have hU0_sep : ∀ (k : Fin N → ℝ) (w : ℂ), w ∈ U0 → ∀ p ∈ invPairs π,
      δ / 2 ≤ |(Function.update (contourPt c k) j w p.1 - Function.update (contourPt c k) j w p.2).im + a| := by
    intro k w hw p hp
    have him_eq : (Function.update (contourPt c k) j w p.1 - Function.update (contourPt c k) j w p.2).im =
        Function.update c j w.im p.1 - Function.update c j w.im p.2 := by
      simp only [sub_im]
      congr 1
      · by_cases h : p.1 = j
        · rw [h, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]; simp [contourPt]
      · by_cases h : p.2 = j
        · rw [h, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]; simp [contourPt]
    rw [him_eq]
    -- Clamp `w.im` to `y_clamped ∈ [y₁, y₂]` within distance `< δ/2`!
    let yc : ℝ := max y₁ (min y₂ w.im)
    have hyc1 : y₁ ≤ yc := le_max_left _ _
    have hyc2 : yc ≤ y₂ := max_le hy (min_le_left _ _)
    have hdist : |w.im - yc| ≤ δ / 2 := by
      dsimp [yc]
      rw [abs_le]
      rcases le_total w.im y₂ with hle | hge
      · rw [min_eq_right hle]
        rcases le_total y₁ w.im with hle1 | hge1
        · rw [max_eq_right hle1]; constructor <;> linarith
        · rw [max_eq_left hge1]; constructor <;> linarith [hw.1]
      · rw [min_eq_left hge, max_eq_right hy]; constructor <;> linarith [hw.2]
    have hdiff_le : |(Function.update c j w.im p.1 - Function.update c j w.im p.2) -
        (Function.update c j yc p.1 - Function.update c j yc p.2)| ≤ δ / 2 := by
      by_cases h1 : p.1 = j
      · have h2 : p.2 ≠ j := fun h => by
          have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          rw [h1, h] at hp_lt; exact lt_irrefl _ hp_lt
        rw [h1, Function.update_self, Function.update_self, Function.update_of_ne h2,
          Function.update_of_ne h2]
        convert hdist using 2; ring
      · by_cases h2 : p.2 = j
        · rw [h2, Function.update_self, Function.update_self, Function.update_of_ne h1,
            Function.update_of_ne h1]
          have hdist' : |-(w.im - yc)| ≤ δ / 2 := by rwa [abs_neg]
          convert hdist' using 2; ring
        · simp only [Function.update_of_ne h1, Function.update_of_ne h2, sub_self, abs_zero]
          linarith
    have hc_neg := hδ_le yc hyc1 hyc2 p hp
    have hval_le : Function.update c j w.im p.1 - Function.update c j w.im p.2 + a ≤ -(δ / 2) := by
      rw [abs_le] at hdiff_le; linarith
    rw [abs_of_neg (by linarith)]
    linarith
  -- Holomorphy of `w ↦ F (update (contourPt c k) j w)` on `U0`
  have hF_diff : ∀ k : Fin N → ℝ, DifferentiableOn ℂ
      (fun w => F (Function.update (contourPt c k) j w)) U0 := by
    intro k
    have hupd_diff : Differentiable ℂ (fun w : ℂ => Function.update (contourPt c k) j w) := by
      rw [differentiable_pi]
      intro r
      by_cases hr : r = j
      · subst hr; simp [differentiable_id]
      · simp [Function.update_of_ne hr, differentiable_const]
    have hpw_diff : Differentiable ℂ (fun w : ℂ => planeWave x π (Function.update (contourPt c k) j w)) := by
      unfold planeWave
      refine Differentiable.cexp (Differentiable.const_mul ?_ _)
      refine Differentiable.sum fun r _ => Differentiable.mul_const ?_ _
      exact (differentiable_pi.mp hupd_diff) (π r)
    have hg_diff : Differentiable ℂ (fun w : ℂ => gaussFactor t (Function.update (contourPt c k) j w)) := by
      unfold gaussFactor
      refine Differentiable.cexp (Differentiable.const_mul ?_ _)
      refine Differentiable.sum fun r _ => ((differentiable_pi.mp hupd_diff) r).pow 2
    have hA_diff : DifferentiableOn ℂ (fun w : ℂ =>
        yangA a π (Function.update (contourPt c k) j w) (chamberFT Ψ (Function.update (contourPt c k) j w)) τ) U0 := by
      -- Expand `yangA = (permYangDen)⁻¹ • yangANum` and expand `yangANum` over the finite basis `PermN N`!
      have hexp : ∀ w : ℂ,
          yangA a π (Function.update (contourPt c k) j w)
            (chamberFT Ψ (Function.update (contourPt c k) j w)) τ =
          (permYangDen a π (Function.update (contourPt c k) j w))⁻¹ *
            ∑ σ : PermN N, chamberFT Ψ (Function.update (contourPt c k) j w) σ *
              yangANum a π (Function.update (contourPt c k) j w) (Pi.single σ 1) τ := by
        intro w
        rw [yangA_eq_inv_smul_num, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        let v := chamberFT Ψ (Function.update (contourPt c k) j w)
        have hv : v = ∑ σ : PermN N, v σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
          funext ρ; simp [Finset.sum_apply, Pi.single_apply]
        change yangANum a π (Function.update (contourPt c k) j w) v τ = _
        rw [hv, map_sum]
        simp [Finset.sum_apply, v]
      simp_rw [hexp]
      refine DifferentiableOn.mul ?_ ?_
      · refine DifferentiableOn.inv ?_ fun w hw => ?_
        · exact (Differentiable.differentiableOn (by
            unfold permYangDen
            induction (invPairs π) using Finset.induction_on with
            | empty => simp [differentiable_const]
            | insert p s hp ih =>
              simp_rw [Finset.prod_insert hp]
              refine Differentiable.mul ?_ ih
              exact (((differentiable_pi.mp hupd_diff) p.1).sub
                ((differentiable_pi.mp hupd_diff) p.2)).add (differentiable_const _)))
        · unfold permYangDen
          rw [Finset.prod_ne_zero_iff]
          intro p hp h0
          have him := congrArg Complex.im h0
          simp only [yangDen, add_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im,
            add_zero, zero_add, zero_im] at him
          have hsep := hU0_sep k w hw p hp
          rw [him, abs_zero] at hsep
          linarith
      · refine Differentiable.differentiableOn (Differentiable.sum fun σ _ => Differentiable.mul ?_ ?_)
        · exact chamberFT_differentiable_coord hcont hcomp (contourPt c k) j σ
        · exact (yangANum_differentiable a π (Pi.single σ 1) τ).comp hupd_diff
    exact ((hpw_diff.mul hg_diff).differentiableOn).mul hA_diff
  -- Uniform domination bound on `F` over the strip `y ∈ [y₁, y₂]`
  obtain ⟨R, M, hR_nn, hM_nn, hM_le, hR_supp, hFT_bound⟩ := chamberFT_bound hcont hcomp
  let B : ℝ := max (|y₁|) (max (|y₂|) (Finset.univ.sup' (by
      cases N with
      | zero => exact j.elim0
      | succ _ => exact Finset.univ_nonempty) fun r => |c r|))
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg y₁) (le_max_left _ _)
  let Kx : ℝ := ∑ r : Fin N, |x r|
  let C_op : ℝ := (1 + 2 * |a| / (δ / 2)) ^ (N * N)
  let C_FT : ℝ := (Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M * Real.exp (R * (N : ℝ) * B)
  let C_pw : ℝ := Real.exp (Kx * B)
  let C_g : ℝ := Real.exp ((t / 2) * (N : ℝ) * B ^ 2)
  let C_tot : ℝ := C_pw * C_g * C_op * C_FT * (max 1 ((t / 2)⁻¹)) ^ N
  have hC_tot_nn : 0 ≤ C_tot := by dsimp [C_tot, C_pw, C_g, C_op, C_FT]; positivity
  have hF_dom : ∀ (k : Fin N → ℝ) (u y : ℝ), y₁ ≤ y → y ≤ y₂ →
      ‖F (Function.update (contourPt c k) j ((u : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        (C_tot * ∏ r ∈ Finset.univ.erase j, (1 + k r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
    intro k u y hy1 hy2
    let z := Function.update (contourPt c k) j ((u : ℂ) + (y : ℂ) * Complex.I)
    have hzim : ∀ r : Fin N, |(z r).im| ≤ B := fun r => by
      by_cases hr : r = j
      · subst hr
        have : (z r).im = y := by simp [z]
        rw [this]
        have hy_abs : |y| ≤ max |y₁| |y₂| := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le y₁, le_max_left |y₁| |y₂|]
          · linarith [le_abs_self y₂, le_max_right |y₁| |y₂|]
        exact hy_abs.trans (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
      · have : (z r).im = c r := by simp [z, Function.update_of_ne hr, contourPt]
        rw [this]
        have hle : |c r| ≤ Finset.univ.sup' _ fun s => |c s| :=
          Finset.le_sup' (fun s => |c s|) (Finset.mem_univ r)
        exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hpw_le : ‖planeWave x π z‖ ≤ C_pw := by
      unfold planeWave
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (Complex.I * ∑ r : Fin N, z (π r) * (x r : ℂ)).re =
          -∑ r : Fin N, (z (π r)).im * x r := by
        simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, Complex.im_sum, mul_im,
          ofReal_im, mul_zero, ofReal_re, add_zero, zero_add]
      rw [hre]
      calc -∑ r : Fin N, (z (π r)).im * x r
          ≤ ∑ r : Fin N, |x r| * B := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun r _ => ?_
            calc -((z (π r)).im * x r) ≤ |(z (π r)).im * x r| := neg_le_abs _
              _ = |(z (π r)).im| * |x r| := abs_mul _ _
              _ ≤ B * |x r| := mul_le_mul_of_nonneg_right (hzim (π r)) (abs_nonneg _)
              _ = |x r| * B := mul_comm _ _
        _ = Kx * B := (Finset.sum_mul ..).symm
    have hg_le : ‖gaussFactor t z‖ ≤ C_g * (max 1 ((t / 2)⁻¹)) ^ N *
        ((∏ r ∈ Finset.univ.erase j, (1 + k r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹) := by
      rw [gaussFactor_norm]
      have hre_split : -(t / 2) * ∑ r : Fin N, ((z r).re ^ 2 - (z r).im ^ 2) ≤
          (t / 2) * (N : ℝ) * B ^ 2 + ∑ r : Fin N, (-(t / 2) * (z r).re ^ 2) := by
        have hsum_im : ∑ r : Fin N, (z r).im ^ 2 ≤ (N : ℝ) * B ^ 2 := by
          calc ∑ r : Fin N, (z r).im ^ 2
              ≤ ∑ _r : Fin N, B ^ 2 := Finset.sum_le_sum fun r _ => by
                rw [← sq_abs (z r).im]; exact pow_le_pow_left₀ (abs_nonneg _) (hzim r) 2
            _ = (N : ℝ) * B ^ 2 := by simp
        rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
        have : (t / 2) * ∑ r : Fin N, (z r).im ^ 2 ≤ (t / 2) * ((N : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_im (by positivity)
        linarith
      calc Real.exp (-(t / 2) * ∑ r : Fin N, ((z r).re ^ 2 - (z r).im ^ 2))
          ≤ Real.exp ((t / 2) * (N : ℝ) * B ^ 2 + ∑ r : Fin N, (-(t / 2) * (z r).re ^ 2)) :=
            Real.exp_le_exp.mpr hre_split
        _ = C_g * ∏ r : Fin N, Real.exp (-(t / 2) * (z r).re ^ 2) := by
            rw [Real.exp_add, Real.exp_sum]
        _ ≤ C_g * ∏ r : Fin N, (max 1 ((t / 2)⁻¹) * (1 + (z r).re ^ 2)⁻¹) := by
            gcongr with r _
            exact exp_neg_sq_le_inv_one_add_sq (half_pos ht) (z r).re
        _ = C_g * (max 1 ((t / 2)⁻¹)) ^ N * ∏ r : Fin N, (1 + (z r).re ^ 2)⁻¹ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
        _ = C_g * (max 1 ((t / 2)⁻¹)) ^ N *
              ((∏ r ∈ Finset.univ.erase j, (1 + k r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹) := by
            congr 1
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
            congr 1
            · refine Finset.prod_congr rfl fun r hr => ?_
              have : (z r).re = k r := by simp [z, Function.update_of_ne (Finset.ne_of_mem_erase hr), contourPt]
              rw [this]
            · have : (z j).re = u := by simp [z]
              rw [this]
    have hA_le : ‖yangA a π z (chamberFT Ψ z) τ‖ ≤ C_op * C_FT := by
      have hsep : ∀ p ∈ invPairs π, δ / 2 ≤ |(z p.1 - z p.2).im + a| :=
        hU0_sep k ((u : ℂ) + (y : ℂ) * Complex.I) (hU0_strip (by simp [hy1, hy2]))
      have h1 := (norm_apply_le_stateNorm _ τ).trans
        (stateNorm_yangA_le_of_sep a π (half_pos hδ_pos) hsep (chamberFT Ψ z))
      have hFT_le : stateNorm (chamberFT Ψ z) ≤ C_FT := by
        refine (hFT_bound z).trans ?_
        dsimp [C_FT]
        have hsum_im : ∑ r : Fin N, |(z r).im| ≤ (N : ℝ) * B := by
          calc ∑ r : Fin N, |(z r).im| ≤ ∑ _r : Fin N, B := Finset.sum_le_sum fun r _ => hzim r
            _ = (N : ℝ) * B := by simp
        rw [mul_assoc R (N : ℝ) B]
        gcongr
      exact h1.trans (mul_le_mul_of_nonneg_left hFT_le (by positivity))
    dsimp only [F]
    rw [norm_mul, norm_mul]
    calc ‖planeWave x π z‖ * ‖gaussFactor t z‖ * ‖yangA a π z (chamberFT Ψ z) τ‖
        ≤ C_pw * (C_g * (max 1 ((t / 2)⁻¹)) ^ N *
            ((∏ r ∈ Finset.univ.erase j, (1 + k r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹)) * (C_op * C_FT) := by
          have h1 := mul_le_mul hpw_le hg_le (norm_nonneg _) (by dsimp [C_pw]; positivity)
          exact mul_le_mul h1 hA_le (norm_nonneg _) (by dsimp [C_pw, C_g]; positivity)
      _ = (C_tot * ∏ r ∈ Finset.univ.erase j, (1 + k r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
          dsimp [C_tot]; ring
  -- Integrability on lines `y₁` and `y₂`
  have hint_prod_inv : Integrable (fun k : Fin N → ℝ => C_tot * ∏ r : Fin N, (1 + k r ^ 2)⁻¹) volume := by
    refine Integrable.const_mul ?_ _
    exact Integrable.fintype_prod (f := fun _ : Fin N => fun u : ℝ => (1 + u ^ 2)⁻¹)
      fun _ => ContourShift1D.integrable_inv_one_add_sq
  have hint_y : ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ →
      Integrable (fun k : Fin N → ℝ => F (contourPt (Function.update c j y) k)) volume := by
    intro y hy1 hy2
    have hcont_k : Continuous fun k : Fin N → ℝ => F (contourPt (Function.update c j y) k) := by
      have hpt_cont : Continuous (contourPt (Function.update c j y)) :=
        continuous_pi fun r => (Complex.continuous_ofReal.comp (continuous_apply r)).add continuous_const
      -- `yangA = (permYangDen)⁻¹ • yangANum`, and `permYangDen ≠ 0` everywhere on this contour!
      have hpw_c : Continuous fun k => planeWave x π (contourPt (Function.update c j y) k) := by
        unfold planeWave
        exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun r _ => ((continuous_apply (π r)).comp hpt_cont).mul continuous_const))
      have hg_c : Continuous fun k => gaussFactor t (contourPt (Function.update c j y) k) := by
        unfold gaussFactor
        exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun r _ => ((continuous_apply r).comp hpt_cont).pow 2))
      have hA_c : Continuous fun k =>
          yangA a π (contourPt (Function.update c j y) k) (chamberFT Ψ (contourPt (Function.update c j y) k)) τ := by
        have hexp : ∀ k,
            yangA a π (contourPt (Function.update c j y) k)
              (chamberFT Ψ (contourPt (Function.update c j y) k)) τ =
            (permYangDen a π (contourPt (Function.update c j y) k))⁻¹ *
              ∑ σ : PermN N, chamberFT Ψ (contourPt (Function.update c j y) k) σ *
                yangANum a π (contourPt (Function.update c j y) k) (Pi.single σ 1) τ := by
          intro k
          rw [yangA_eq_inv_smul_num, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
          congr 1
          let v := chamberFT Ψ (contourPt (Function.update c j y) k)
          have hv : v = ∑ σ : PermN N, v σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
            funext ρ; simp [Finset.sum_apply, Pi.single_apply]
          change yangANum a π (contourPt (Function.update c j y) k) v τ = _
          rw [hv, map_sum]
          simp [Finset.sum_apply, v]
        simp_rw [hexp]
        refine Continuous.mul ?_ (continuous_finset_sum _ fun σ _ => Continuous.mul ?_ ?_)
        · refine Continuous.inv₀ ?_ fun k => ?_
          · unfold permYangDen
            exact continuous_finset_prod _ fun p _ =>
              (((continuous_apply p.1).comp hpt_cont).sub ((continuous_apply p.2).comp hpt_cont)).add continuous_const
          · unfold permYangDen
            rw [Finset.prod_ne_zero_iff]
            intro p hp h0
            have him := congrArg Complex.im h0
            simp only [yangDen, contourPt, add_im, sub_im, ofReal_im, mul_im, ofReal_re, I_im,
              mul_one, I_re, mul_zero, add_zero, zero_add, zero_im] at him
            linarith [hδ_le y hy1 hy2 p hp]
        · -- `k ↦ chamberFT Ψ (contourPt _ k) σ` is continuous by dominated convergence!
          refine continuous_of_dominated (bound := (Set.univ.pi fun _ : Fin N => Icc (-R) R).indicator
              fun _ => M * Real.exp (R * (N : ℝ) * B)) ?_ ?_ ?_ ?_
          · intro k
            refine (Continuous.mul ?_ (hcont σ)).aestronglyMeasurable
            exact Complex.continuous_exp.comp (continuous_const.mul
              (continuous_finset_sum _ fun r _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply r))))
          · intro k
            refine Eventually.of_forall fun y0 => ?_
            by_cases hy0 : y0 ∈ Set.univ.pi fun _ : Fin N => Icc (-R) R
            · rw [Set.indicator_of_mem hy0, norm_mul, Complex.norm_exp]
              have hre : (-Complex.I * ∑ r : Fin N, contourPt (Function.update c j y) k r * (y0 r : ℂ)).re =
                  ∑ r : Fin N, Function.update c j y r * y0 r := by
                simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
                  neg_neg, Complex.im_sum, mul_im, add_im, ofReal_im, mul_zero, ofReal_re,
                  mul_one, add_zero, zero_add, contourPt]
              rw [hre]
              have hsum : ∑ r : Fin N, Function.update c j y r * y0 r ≤ R * (N : ℝ) * B := by
                calc ∑ r : Fin N, Function.update c j y r * y0 r
                    ≤ ∑ _r : Fin N, R * B := Finset.sum_le_sum fun r _ => by
                      have hr1 : |y0 r| ≤ R := abs_le.mpr (hy0 r (Set.mem_univ r))
                      have hr2 : |Function.update c j y r| ≤ B := by
                        by_cases hrj : r = j
                        · subst hrj; simp only [Function.update_self]
                          have hy_abs : |y| ≤ max |y₁| |y₂| := by
                            rw [abs_le]; constructor <;>
                              linarith [neg_abs_le y₁, le_abs_self y₂, le_max_left |y₁| |y₂|, le_max_right |y₁| |y₂|]
                          exact hy_abs.trans (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
                        · simp only [Function.update_of_ne hrj]
                          exact (Finset.le_sup' (fun s => |c s|) (Finset.mem_univ r)).trans
                            ((le_max_right _ _).trans (le_max_right _ _))
                      calc Function.update c j y r * y0 r
                          ≤ |Function.update c j y r * y0 r| := le_abs_self _
                        _ = |Function.update c j y r| * |y0 r| := abs_mul _ _
                        _ ≤ B * R := mul_le_mul hr2 hr1 (abs_nonneg _) hB_nn
                        _ = R * B := mul_comm _ _
                  _ = (N : ℝ) * (R * B) := by simp
                  _ = R * (N : ℝ) * B := by ring
              have hM' : ‖Ψ y0 σ‖ ≤ M := hM_le y0 (fun r => abs_le.mpr (hy0 r (Set.mem_univ r))) σ
              calc Real.exp (∑ r : Fin N, Function.update c j y r * y0 r) * ‖Ψ y0 σ‖
                  ≤ Real.exp (R * (N : ℝ) * B) * M :=
                    mul_le_mul (Real.exp_le_exp.mpr hsum) hM' (norm_nonneg _) (Real.exp_pos _).le
                _ = M * Real.exp (R * (N : ℝ) * B) := mul_comm _ _
            · rw [Set.indicator_of_not_mem hy0]
              have hψ0 : Ψ y0 σ = 0 := by
                by_cases h0 : Ψ y0 σ = 0
                · exact h0
                · exfalso; exact hy0 fun r _ => abs_le.mp (hR_supp y0 σ h0 r)
              simp [hψ0]
          · have hvol_fin : volume (Set.univ.pi fun _ : Fin N => Icc (-R) R) < ⊤ := by
              rw [MeasureTheory.volume_pi, Measure.pi_pi]
              exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
            exact ((integrableOn_const.mpr (Or.inr hvol_fin)).integrable_indicator
              (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).restrict
          · refine Eventually.of_forall fun y0 => ?_
            refine Continuous.mul ?_ continuous_const
            exact Complex.continuous_exp.comp (continuous_const.mul
              (continuous_finset_sum _ fun r _ => ((continuous_apply r).comp hpt_cont).mul continuous_const))
        · exact (yangANum_differentiable a π (Pi.single σ 1) τ).continuous.comp hpt_cont
      exact (hpw_c.mul hg_c).mul hA_c
    refine hint_prod_inv.mono' hcont_k.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    have hupd : contourPt (Function.update c j y) k =
        Function.update (contourPt c k) j ((k j : ℂ) + (y : ℂ) * Complex.I) := by
      funext r; by_cases hr : r = j
      · subst hr; simp [contourPt]
      · simp [Function.update_of_ne hr, contourPt]
    rw [hupd]
    have hd := hF_dom k (k j) y hy1 hy2
    have hprod_eq : (∏ r ∈ Finset.univ.erase j, (1 + k r ^ 2)⁻¹) * (1 + k j ^ 2)⁻¹ =
        ∏ r : Fin N, (1 + k r ^ 2)⁻¹ := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun r => (1 + k r ^ 2)⁻¹) (Finset.mem_univ j)]
    calc ‖F (Function.update (contourPt c k) j ((k j : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ (C_tot * ∏ r ∈ Finset.univ.erase j, (1 + k r ^ 2)⁻¹) * (1 + k j ^ 2)⁻¹ := hd
      _ = C_tot * ((∏ r ∈ Finset.univ.erase j, (1 + k r ^ 2)⁻¹) * (1 + k j ^ 2)⁻¹) := mul_assoc _ _ _
      _ = C_tot * ∏ r : Fin N, (1 + k r ^ 2)⁻¹ := by rw [hprod_eq]
  exact integral_shift_coord_holo j hy (fun _ => hU0_open) (fun _ => hU0_strip) hF_diff
    (hint_y y₁ le_rfl hy) (hint_y y₂ hy le_rfl)
    (fun k => mul_nonneg hC_tot_nn (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (by positivity)))
    hF_dom

/-- 2N-step pole-free contour shift: `yangHeatTerm` is unchanged between ANY two height vectors
`c₁, c₂` that are both pole-free for `π` (`∀ p ∈ invPairs π, c p.1 - c p.2 < -a`)! -/
theorem yangHeatTerm_contour_eq {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (π : PermN N) {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) {c₁ c₂ : Fin N → ℝ}
    (hc₁ : ContourPoleFreeFor a π c₁) (hc₂ : ContourPoleFreeFor a π c₂) :
    yangHeatTerm a t c₁ π Ψ x = yangHeatTerm a t c₂ π Ψ x := by
  cases N with
  | zero =>
    have heq : c₁ = c₂ := funext fun j => j.elim0
    rw [heq]
  | succ N' =>
    -- Choose `C ≥ 0` large enough that `c₂ j - C ≤ c₁ j` for all `j : Fin (N' + 1)`
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (N' + 1) => max (c₂ j - c₁ j) 0)
    have hC_ge : ∀ j : Fin (N' + 1), c₂ j - C ≤ c₁ j := fun j => by
      have hle : max (c₂ j - c₁ j) 0 ≤ C := Finset.le_sup' (fun r => max (c₂ r - c₁ r) 0) (Finset.mem_univ j)
      linarith [le_max_left (c₂ j - c₁ j) 0]
    have hC_nn : 0 ≤ C := by
      have hle : max (c₂ 0 - c₁ 0) 0 ≤ C := Finset.le_sup' (fun r => max (c₂ r - c₁ r) 0) (Finset.mem_univ 0)
      exact (le_max_right _ _).trans hle
    -- Step 1: shift `j = 0, 1, ..., N'` in order DOWN from `c₁ j` to `c₂ j - C`
    let mid1 : ℕ → Fin (N' + 1) → ℝ := fun m r => if r.val < m then c₂ r - C else c₁ r
    have hstep1 : ∀ m : ℕ, m ≤ N' + 1 → yangHeatTerm a t c₁ π Ψ x = yangHeatTerm a t (mid1 m) π Ψ x := by
      intro m
      induction m with
      | zero =>
        intro _
        have : mid1 0 = c₁ := funext fun r => by simp [mid1]
        rw [this]
      | succ m ih =>
        intro hm
        rw [ih (by omega)]
        let j : Fin (N' + 1) := ⟨m, by omega⟩
        have hupd_hi : Function.update (mid1 m) j (c₁ j) = mid1 m := by
          funext r; by_cases hr : r = j
          · subst hr; simp [mid1, j]
          · simp [Function.update_of_ne hr]
        have hupd_lo : Function.update (mid1 m) j (c₂ j - C) = mid1 (m + 1) := by
          funext r; by_cases hr : r = j
          · subst hr; simp [mid1, j]
          · have hne : r.val ≠ m := fun h => hr (Fin.ext h)
            simp only [Function.update_of_ne hr, mid1]
            have : (r.val < m ↔ r.val < m + 1) := by omega
            simp only [this]
        rw [← hupd_hi, ← hupd_lo]
        symm
        refine yangHeatTerm_shift_one_coord ha ht π hcont hcomp x j (mid1 m) (hC_ge j) fun y hy1 hy2 p hp => ?_
        have hp_lt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h1 := hc₁ p hp
        have h2 := hc₂ p hp
        by_cases h1j : p.1 = j
        · have h2gt : ¬ p.2.val < m := by rw [h1j] at hp_lt; dsimp [j] at hp_lt; omega
          have h2ne : p.2 ≠ j := by intro h; rw [h1j, h] at hp_lt; exact lt_irrefl _ hp_lt
          rw [h1j, Function.update_self, Function.update_of_ne h2ne]
          dsimp only [mid1]; rw [if_neg h2gt]
          have h1' : c₁ j - c₁ p.2 < -a := by rwa [h1j] at h1
          linarith
        · by_cases h2j : p.2 = j
          · have h1lt : p.1.val < m := by rw [h2j] at hp_lt; dsimp [j] at hp_lt; omega
            rw [h2j, Function.update_self, Function.update_of_ne h1j]
            dsimp only [mid1]; rw [if_pos h1lt]
            have h2' : c₂ p.1 - c₂ j < -a := by rwa [h2j] at h2
            linarith
          · rw [Function.update_of_ne h1j, Function.update_of_ne h2j]
            dsimp only [mid1]
            split_ifs with ha1 ha2
            · linarith
            · linarith [hC_ge p.1]
            · exfalso; omega
            · exact h1
    -- Step 2: shift `j = N', ..., 0` in reverse order UP from `c₂ j - C` to `c₂ j`
    let mid2 : ℕ → Fin (N' + 1) → ℝ := fun m r => if r.val < m then c₂ r - C else c₂ r
    have hstep2 : ∀ m : ℕ, m ≤ N' + 1 → yangHeatTerm a t (mid2 m) π Ψ x = yangHeatTerm a t c₂ π Ψ x := by
      intro m
      induction m with
      | zero =>
        intro _
        have : mid2 0 = c₂ := funext fun r => by simp [mid2]
        rw [this]
      | succ m ih =>
        intro hm
        rw [← ih (by omega)]
        let j : Fin (N' + 1) := ⟨m, by omega⟩
        have hupd_lo : Function.update (mid2 (m + 1)) j (c₂ j - C) = mid2 (m + 1) := by
          funext r; by_cases hr : r = j
          · subst hr; simp [mid2, j]
          · simp [Function.update_of_ne hr]
        have hupd_hi : Function.update (mid2 (m + 1)) j (c₂ j) = mid2 m := by
          funext r; by_cases hr : r = j
          · subst hr; simp [mid2, j]
          · have hne : r.val ≠ m := fun h => hr (Fin.ext h)
            simp only [Function.update_of_ne hr, mid2]
            have : (r.val < m + 1 ↔ r.val < m) := by omega
            simp only [this]
        rw [← hupd_lo, ← hupd_hi]
        refine yangHeatTerm_shift_one_coord ha ht π hcont hcomp x j (mid2 (m + 1)) (by linarith) fun y hy1 hy2 p hp => ?_
        have hp_lt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h2 := hc₂ p hp
        by_cases h1j : p.1 = j
        · have h2gt : ¬ p.2.val < m + 1 := by rw [h1j] at hp_lt; dsimp [j] at hp_lt; omega
          have h2ne : p.2 ≠ j := by intro h; rw [h1j, h] at hp_lt; exact lt_irrefl _ hp_lt
          rw [h1j, Function.update_self, Function.update_of_ne h2ne]
          dsimp only [mid2]; rw [if_neg h2gt]
          have h2' : c₂ j - c₂ p.2 < -a := by rwa [h1j] at h2
          linarith
        · by_cases h2j : p.2 = j
          · have h1lt : p.1.val < m + 1 := by rw [h2j] at hp_lt; dsimp [j] at hp_lt; omega
            rw [h2j, Function.update_self, Function.update_of_ne h1j]
            dsimp only [mid2]; rw [if_pos h1lt]
            have h2' : c₂ p.1 - c₂ j < -a := by rwa [h2j] at h2
            linarith
          · rw [Function.update_of_ne h1j, Function.update_of_ne h2j]
            dsimp only [mid2]
            split_ifs with ha1 ha2
            · linarith
            · linarith
            · exfalso; omega
            · exact h2
    have hmid_eq : mid1 (N' + 1) = mid2 (N' + 1) := by funext r; simp [mid1, mid2, r.isLt]
    rw [hstep1 (N' + 1) le_rfl, hmid_eq, hstep2 (N' + 1) le_rfl]

/-- Full `yangHeatVecOn` is independent of any strictly separated contour `c` (`c j - c l < -a`). -/
theorem yangHeatVecOn_indep {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) {c₁ c₂ : Fin N → ℝ}
    (hc₁ : ∀ j l : Fin N, j < l → c₁ j - c₁ l < -a)
    (hc₂ : ∀ j l : Fin N, j < l → c₂ j - c₂ l < -a) :
    yangHeatVecOn a t c₁ Ψ x = yangHeatVecOn a t c₂ Ψ x := by
  unfold yangHeatVecOn
  refine Finset.sum_congr rfl fun π _ => ?_
  exact yangHeatTerm_contour_eq ha ht π hcont hcomp x
    (fun p hp => hc₁ p.1 p.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
    (fun p hp => hc₂ p.1 p.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)

/-- Combinatorial contour shift for `yangHeatTerm` (used in `YangHeatFlow.lean` for `u(t) → Ψ`):
for any `M ≥ a`, `c_j(π) = M * (j - π⁻¹ j)` is pole-free for `π`! -/
theorem yangHeatTerm_comb_shift {N : ℕ} {a t M : ℝ} (ha : 0 < a) (ht : 0 < t) (hM : a ≤ M)
    (π : PermN N) {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) :
    yangHeatTerm a t (fun j => 2 * a * (j.val : ℝ)) π Ψ x =
      yangHeatTerm a t (fun j => M * ((j.val : ℝ) - ((π⁻¹ j).val : ℝ))) π Ψ x := by
  refine yangHeatTerm_contour_eq ha ht π hcont hcomp x ?_ ?_
  · intro p hp
    dsimp only
    have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hdiff : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hlt
    nlinarith
  · intro p hp
    dsimp only
    have h1 : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h2 : (π⁻¹ p.2).val < (π⁻¹ p.1).val := (Finset.mem_filter.mp hp).2
    have hd1 : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast h1
    have hd2 : ((π⁻¹ p.2).val : ℝ) + 1 ≤ ((π⁻¹ p.1).val : ℝ) := by exact_mod_cast h2
    nlinarith

/-! ### Part 5: Right-cocycle `yangB`, antisymmetrizer killing, and `Vphys` partition vanishing -/

/-- Inversion count of a permutation `w : PermN N`: `#{j < l | w l < w j}`. -/
def permInvCount {N : ℕ} (w : PermN N) : ℕ :=
  ((upperPairs N).filter fun p => w p.2 < w p.1).card

private lemma adjSwap_lt_of_lt_ne {N : ℕ} (r : ℕ) (hr : r + 1 < N) {a b : Fin N}
    (hab : a < b) (hne : ¬ (a = ⟨r, by omega⟩ ∧ b = ⟨r + 1, hr⟩)) :
    adjSwap r hr a < adjSwap r hr b := by
  let r0 : Fin N := ⟨r, by omega⟩
  let r1 : Fin N := ⟨r + 1, hr⟩
  have hval : ∀ u : Fin N, (adjSwap r hr u).val =
      if u.val = r then r + 1 else if u.val = r + 1 then r else u.val := by
    intro u
    by_cases h1 : u = r0
    · subst h1; simp [adjSwap, r0, r1]
    · by_cases h2 : u = r1
      · subst h2; simp [adjSwap, r0, r1, h1]
      · have hv1 : u.val ≠ r := fun hv => h1 (Fin.ext hv)
        have hv2 : u.val ≠ r + 1 := fun hv => h2 (Fin.ext hv)
        simp [adjSwap, r0, r1, hv1, hv2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hab' : a.val < b.val := hab
  have hne' : ¬ (a.val = r ∧ b.val = r + 1) := fun ⟨h1, h2⟩ => hne ⟨Fin.ext h1, Fin.ext h2⟩
  rw [Fin.lt_def, hval a, hval b]
  by_cases ha0 : a.val = r <;> by_cases ha1 : a.val = r + 1 <;>
    by_cases hb0 : b.val = r <;> by_cases hb1 : b.val = r + 1 <;>
    simp [ha0, ha1, hb0, hb1] <;> omega

/-- Right-cocycle for `yangPhi` along any permutation `w : PermN N`, constructed by induction
on `permInvCount w` and holomorphic wherever all `w`-inverted pairs have `yangDen a (z j - z l) ≠ 0`. -/
theorem exists_yangB_of_perm {N : ℕ} (a : ℝ) (w : PermN N) :
    ∃ B : (Fin N → ℂ) → Module.End ℂ (StateVec N),
      (∀ (σ₀ : Configuration N) z v, v ∈ Vphys σ₀ → B z v ∈ Vphys σ₀) ∧
      (∀ z₀ : Fin N → ℂ, (∀ p ∈ upperPairs N, w p.2 < w p.1 → yangDen a (z₀ p.1 - z₀ p.2) ≠ 0) →
        ∀ v τ, ContinuousAt (fun z => B z v τ) z₀) ∧
      (∀ x z, PoleFree a z → yangPhi a x z = yangPhi a x (fun j => z (w⁻¹ j)) * B z) := by
  induction hn : permInvCount w generalizing w with
  | zero =>
    have hw1 : w = 1 := by
      -- No inversions implies `w` is strictly increasing on `Fin N`, hence `w = 1`!
      have hmono : StrictMono w := by
        intro j l hjl
        rcases lt_or_ge (w j) (w l) with hlt | hge
        · exact hlt
        · exfalso
          have hne : w l ≠ w j := fun h => ne_of_lt hjl (Equiv.injective w h.symm)
          have hlt' : w l < w j := lt_of_le_of_ne hge hne
          have hmem : (j, l) ∈ (upperPairs N).filter fun p => w p.2 < w p.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩, hlt'⟩
          have hpos : 0 < permInvCount w := Finset.card_pos.mpr ⟨(j, l), hmem⟩
          omega
      refine Equiv.ext fun j => ?_
      have hge : ∀ k : Fin N, k ≤ w k := by
        intro k
        induction hk : k.val generalizing k with
        | zero => exact Fin.le_def.mpr (by omega)
        | succ d ih =>
          have hlt : (⟨d, by omega⟩ : Fin N) < k := Fin.mk_lt_mk.mpr (by omega)
          have h1 : (⟨d, by omega⟩ : Fin N) ≤ w ⟨d, by omega⟩ := ih ⟨d, by omega⟩ rfl
          have h2 : w ⟨d, by omega⟩ < w k := hmono hlt
          exact Fin.le_def.mpr (by have : d ≤ (w ⟨d, by omega⟩).val := h1; have : (w ⟨d, by omega⟩).val < (w k).val := h2; omega)
      have hle : ∀ k : Fin N, w k ≤ k := by
        intro k
        rcases le_or_gt (w k) k with hok | hgt
        · exact hok
        · exfalso
          have hsub : Finset.image w (Finset.univ.filter fun j : Fin N => k ≤ j) ⊆
              Finset.univ.filter fun j : Fin N => w k ≤ j := by
            intro y hy
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono.monotone (Finset.mem_filter.mp hj).2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ (Equiv.injective w)] at hcard
          have hc1 : ∀ m : Fin N, (Finset.univ.filter fun j : Fin N => m ≤ j).card = N - m.val := by
            intro m
            have hbij : (Finset.univ.filter fun j : Fin N => m ≤ j).card = (Finset.Ico m.val N).card :=
              Finset.card_bij (fun j _ => j.val)
                (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
                (fun _ _ _ _ h => Fin.ext h)
                (fun t ht => ⟨⟨t, (Finset.mem_Ico.mp ht).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ht).1⟩, rfl⟩)
            rw [hbij, Nat.card_Ico]
          rw [hc1 k, hc1 (w k)] at hcard
          have : k.val < (w k).val := hgt
          have : (w k).val < N := (w k).isLt
          omega
      exact le_antisymm (hle j) (hge j)
    subst hw1
    refine ⟨fun _ => 1, fun _ _ _ hv => hv, fun _ _ _ _ => continuousAt_const, fun x z _ => ?_⟩
    simp
  | succ d ih =>
    -- Find an adjacent inversion `r` with `r + 1 < N` and `w (r + 1) < w r`!
    have hadj : ∃ r : ℕ, ∃ hr : r + 1 < N, w ⟨r + 1, hr⟩ < w ⟨r, by omega⟩ := by
      by_cases hex : ∃ r : ℕ, ∃ hr : r + 1 < N, w ⟨r + 1, hr⟩ < w ⟨r, by omega⟩
      · exact hex
      · exfalso
        have hno : ∀ (r : ℕ) (hr : r + 1 < N), w ⟨r, by omega⟩ ≤ w ⟨r + 1, hr⟩ := by
          intro r hr
          exact not_lt.mp fun hlt => hex ⟨r, hr, hlt⟩
        have hmono : ∀ a b : Fin N, a ≤ b → w a ≤ w b := by
          intro a b hab
          induction hd' : b.val - a.val generalizing a b with
          | zero =>
            have : a = b := Fin.ext (by have : a.val ≤ b.val := hab; omega)
            rw [this]
          | succ e ihe =>
            have ha1 : a.val + 1 < N := by have := b.isLt; omega
            have hstep : w ⟨a.val, by omega⟩ ≤ w ⟨a.val + 1, ha1⟩ := hno a.val ha1
            have hrest := ihe ⟨a.val + 1, ha1⟩ b (Fin.le_def.mpr (by dsimp; omega)) (by dsimp; omega)
            exact hstep.trans hrest
        have hne : ((upperPairs N).filter fun p => w p.2 < w p.1).Nonempty :=
          Finset.card_pos.mp (by rw [← permInvCount, hn]; exact Nat.succ_pos d)
        obtain ⟨p, hp⟩ := hne
        have h1 : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h2 : w p.2 < w p.1 := (Finset.mem_filter.mp hp).2
        exact absurd h2 (not_lt.mpr (hmono p.1 p.2 h1.le))
    obtain ⟨r, hr, hwr⟩ := hadj
    let s : PermN N := adjSwap r hr
    let w' : PermN N := w * s
    have hcnt : permInvCount w' = d := by
      -- Map `(j, l) ∈ inv(w')` bijectively to `(s j, s l) ∈ inv(w) \ {(r, r + 1)}`!
      let r0 : Fin N := ⟨r, by omega⟩
      let r1 : Fin N := ⟨r + 1, hr⟩
      have hmem_rr : (r0, r1) ∈ (upperPairs N).filter fun p => w p.2 < w p.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩, hwr⟩
      have hcard_er : (((upperPairs N).filter fun p => w p.2 < w p.1).erase (r0, r1)).card = d := by
        rw [Finset.card_erase_of_mem hmem_rr, ← permInvCount, hn]; omega
      rw [← hcard_er]
      refine Finset.card_bij (fun p _ => (s p.1, s p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp ⊢
        obtain ⟨h12, hinv⟩ := hp
        have hne_rr : p ≠ (r0, r1) := by
          intro heq; rw [heq] at hinv
          have hs0 : w' r0 = w r1 := by simp [w', s, adjSwap, r0, r1]
          have hs1 : w' r1 = w r0 := by simp [w', s, adjSwap, r0, r1]
          rw [hs0, hs1] at hinv
          exact lt_asymm hwr hinv
        have hlt_s : s p.1 < s p.2 :=
          adjSwap_lt_of_lt_ne r hr h12 fun ⟨h1, h2⟩ => hne_rr (Prod.ext h1 h2)
        refine ⟨?_, hlt_s, ?_⟩
        · intro heq
          have h1 : s p.1 = r0 := congrArg Prod.fst heq
          have h2 : s p.2 = r1 := congrArg Prod.snd heq
          have h1' : p.1 = r1 := by
            have := congrArg s h1
            have hsq : s (s p.1) = p.1 := by have := Equiv.congr_fun (adjSwap_sq r hr) p.1; simpa [s] using this
            rw [hsq] at this; rw [this]; simp [s, adjSwap, r0, r1]
          have h2' : p.2 = r0 := by
            have := congrArg s h2
            have hsq : s (s p.2) = p.2 := by have := Equiv.congr_fun (adjSwap_sq r hr) p.2; simpa [s] using this
            rw [hsq] at this; rw [this]; simp [s, adjSwap, r0, r1]
          rw [h1', h2'] at h12
          exact absurd h12 (not_lt.mpr (Fin.le_def.mpr (by dsimp [r0, r1]; omega)))
        · simpa [w', Equiv.Perm.mul_apply] using hinv
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (s.injective (congrArg Prod.fst heq)) (s.injective (congrArg Prod.snd heq))
      · intro q hq
        simp only [upperPairs, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨hne, h12, hinv⟩ := hq
        refine ⟨(s q.1, s q.2), ?_, ?_⟩
        · simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          have hsq : ∀ x, s (s x) = x := fun x => by
            have := Equiv.congr_fun (adjSwap_sq r hr) x; simpa [s] using this
          refine ⟨adjSwap_lt_of_lt_ne r hr h12 fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2),
            by simpa [w', Equiv.Perm.mul_apply, hsq] using hinv⟩
        · have hsq : ∀ x, s (s x) = x := fun x => by
            have := Equiv.congr_fun (adjSwap_sq r hr) x; simpa [s] using this
          exact Prod.ext (hsq q.1) (hsq q.2)
    obtain ⟨B', hB'_phys, hB'_cont, hB'_eq⟩ := ih w' hcnt
    let B : (Fin N → ℂ) → Module.End ℂ (StateVec N) := fun z =>
      B' (z ∘ s) * yangS a s (z ⟨r, by omega⟩ - z ⟨r + 1, hr⟩)
    refine ⟨B, ?_, ?_, ?_⟩
    · intro σ₀ z v hv
      rw [Module.End.mul_apply]
      exact hB'_phys σ₀ (z ∘ s) _ (yangS_mem_Vphys a s _ hv)
    · intro z₀ hz₀ v τ
      -- Expand `(B' (z ∘ s) * yangS a s (z r - z (r+1))) v τ` as a finite sum over `PermN N`!
      have hexp : ∀ z, B z v τ = ∑ σ : PermN N,
          yangS a s (z ⟨r, by omega⟩ - z ⟨r + 1, hr⟩) v σ * B' (z ∘ s) (Pi.single σ 1) τ := by
        intro z
        dsimp only [B]
        rw [Module.End.mul_apply]
        let u := yangS a s (z ⟨r, by omega⟩ - z ⟨r + 1, hr⟩) v
        have hu : u = ∑ σ : PermN N, u σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
          funext ρ; simp [Finset.sum_apply, Pi.single_apply]
        change B' (z ∘ s) u τ = _
        rw [hu, map_sum]
        simp [Finset.sum_apply, u]
      simp_rw [hexp]
      have hterm_c : ∀ σ : PermN N, ContinuousAt (fun z =>
          yangS a s (z ⟨r, by omega⟩ - z ⟨r + 1, hr⟩) v σ * B' (z ∘ s) (Pi.single σ 1) τ) z₀ := by
        intro σ
        refine ContinuousAt.mul ?_ ?_
        · have hden0 : yangDen a (z₀ ⟨r, by omega⟩ - z₀ ⟨r + 1, hr⟩) ≠ 0 :=
            hz₀ (⟨r, by omega⟩, ⟨r + 1, hr⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩) hwr
          unfold yangS
          simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
          refine ContinuousAt.mul ?_ ?_
          · exact ((continuous_apply (⟨r, by omega⟩ : Fin N)).sub
              (continuous_apply (⟨r + 1, hr⟩ : Fin N)) |>.add continuous_const).continuousAt.inv₀ hden0
          · exact (yangNum_continuous a s v σ).continuousAt.comp
              ((continuous_apply (⟨r, by omega⟩ : Fin N)).sub (continuous_apply (⟨r + 1, hr⟩ : Fin N))).continuousAt
        · have hcomp_cont : ContinuousAt (fun z : Fin N → ℂ => z ∘ s) z₀ :=
            (continuous_pi fun j => continuous_apply (s j)).continuousAt
          have hB'_c : ContinuousAt (fun w : Fin N → ℂ => B' w (Pi.single σ 1) τ) (z₀ ∘ s) := by
            refine hB'_cont (z₀ ∘ s) ?_ (Pi.single σ 1) τ
            intro p hp hinv
            have h12 : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            have hne_rr : p ≠ (⟨r, by omega⟩, ⟨r + 1, hr⟩) := by
              intro heq; rw [heq] at hinv
              have hs0 : w' ⟨r, by omega⟩ = w ⟨r + 1, hr⟩ := by simp [w', s, adjSwap]
              have hs1 : w' ⟨r + 1, hr⟩ = w ⟨r, by omega⟩ := by simp [w', s, adjSwap]
              rw [hs0, hs1] at hinv
              exact lt_asymm hwr hinv
            have hlt_s : s p.1 < s p.2 :=
              adjSwap_lt_of_lt_ne r hr h12 fun ⟨h1, h2⟩ => hne_rr (Prod.ext h1 h2)
            exact hz₀ (s p.1, s p.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_s⟩)
              (by simpa [w', Equiv.Perm.mul_apply] using hinv)
          exact ContinuousAt.comp (f := fun z : Fin N → ℂ => z ∘ s) hB'_c hcomp_cont
      induction (Finset.univ : Finset (PermN N)) using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert σ S hσ ihS =>
        simp_rw [Finset.sum_insert hσ]
        exact (hterm_c σ).add ihS
    · intro x z hz
      have hzs : PoleFree a (z ∘ s) := fun j l hjl => hz _ _ (fun h => hjl (s.injective h))
      have h1 := hB'_eq x (z ∘ s) hzs
      have hcomp_w : (fun j => (z ∘ s) (w'⁻¹ j)) = (fun j => z (w⁻¹ j)) := by
        funext j
        simp only [Function.comp_apply, w', mul_inv_rev, Equiv.Perm.mul_apply]
        have hinv_s : s⁻¹ = s := Equiv.swap_inv _ _
        have hsq : s (s (w⁻¹ j)) = w⁻¹ j := by
          have := Equiv.congr_fun (adjSwap_sq r hr) (w⁻¹ j); simpa [s] using this
        rw [hinv_s, hsq]
      rw [hcomp_w] at h1
      have h2 := yangPhi_swap_z a x hzs r hr
      have hss : (z ∘ s) ∘ s = z := by
        funext j; simp only [Function.comp_apply]
        have hsq : s (s j) = j := by
          have := Equiv.congr_fun (adjSwap_sq r hr) j; simpa [s] using this
        rw [hsq]
      have hsr1 : (z ∘ s) ⟨r + 1, hr⟩ = z ⟨r, by omega⟩ := by simp [s, adjSwap]
      have hsr0 : (z ∘ s) ⟨r, by omega⟩ = z ⟨r + 1, hr⟩ := by simp [s, adjSwap]
      rw [hss, hsr1, hsr0] at h2
      dsimp only [B]
      rw [← mul_assoc, ← h1, ← h2]

/-- Term-by-term antisymmetrizer annihilation: whenever `yangDen a (z r - z (r+1)) = 0`,
`yangPhiPoly a x z * (1 - rightAct (adjSwap r hr)) = 0`! -/
theorem yangPhiPoly_mul_antisym_eq_zero {N : ℕ} (a : ℝ) (x : Fin N → ℝ)
    (r : ℕ) (hr : r + 1 < N) {z : Fin N → ℂ}
    (hden : yangDen a (z ⟨r, by omega⟩ - z ⟨r + 1, hr⟩) = 0) :
    yangPhiPoly a x z * (1 - rightAct (adjSwap r hr)) = 0 := by
  let s : PermN N := adjSwap r hr
  let r0 : Fin N := ⟨r, by omega⟩
  let r1 : Fin N := ⟨r + 1, hr⟩
  have hrr_mem : (r0, r1) ∈ upperPairs N :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩
  -- Prove for EVERY `π : PermN N` that `yangAPoly a π z * (1 - rightAct s) = 0`!
  suffices hterm : ∀ π : PermN N, yangAPoly a π z * (1 - rightAct s) = 0 by
    unfold yangPhiPoly
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [Algebra.smul_mul_assoc, hterm π, smul_zero]
  intro π
  by_cases hinv : π⁻¹ r1 < π⁻¹ r0
  · -- `(r0, r1) ∈ invPairs π`: let `σ = s * π`, then `(r0, r1) ∉ invPairs σ`,
    -- and on `PoleFree w`, `yangAPoly a π w * (1 - rightAct s) = - fullYangDen a w • (yangA a σ (w ∘ s) * (1 - rightAct s))`
    -- which equals `- (yangDen a (w r0 - w r1)) • (rest_poly w) * (1 - rightAct s)`!
    let σ : PermN N := s * π
    have hσ_noninv : ¬ (σ⁻¹ r1 < σ⁻¹ r0) := by
      have h1 : σ⁻¹ r1 = π⁻¹ r0 := by simp [σ, mul_inv_rev, s, adjSwap, r0, r1]
      have h2 : σ⁻¹ r0 = π⁻¹ r1 := by simp [σ, mul_inv_rev, s, adjSwap, r0, r1]
      rw [h1, h2]; exact not_lt.mpr hinv.le
    -- Define the polynomial `Q w = (∏_{p ∈ (upperPairs N).erase (r0, r1) \ image(s) (invPairs σ)} yangDen a (w p.1 - w p.2)) • yangANum a σ (w ∘ s)`
    let imgInv : Finset (Fin N × Fin N) := (invPairs σ).image fun p => (s p.1, s p.2)
    have himg_sub : imgInv ⊆ (upperPairs N).erase (r0, r1) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      simp only [invPairs, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨h12, hp_inv⟩ := hp
      have hne_rr : p ≠ (r0, r1) := fun heq => by rw [heq] at hp_inv; exact hσ_noninv hp_inv
      have hlt_s : s p.1 < s p.2 :=
        adjSwap_lt_of_lt_ne r hr h12 fun ⟨h1, h2⟩ => hne_rr (Prod.ext h1 h2)
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_s⟩⟩
      intro heq
      have h1 : s p.1 = r0 := congrArg Prod.fst heq
      have h2 : s p.2 = r1 := congrArg Prod.snd heq
      have hsq : ∀ u, s (s u) = u := fun u => by
        have := Equiv.congr_fun (adjSwap_sq r hr) u; simpa [s] using this
      have h1' : p.1 = r1 := by rw [← hsq p.1, h1]; simp [s, adjSwap, r0, r1]
      have h2' : p.2 = r0 := by rw [← hsq p.2, h2]; simp [s, adjSwap, r0, r1]
      rw [h1', h2'] at h12
      exact absurd h12 (not_lt.mpr (Fin.le_def.mpr (by dsimp [r0, r1]; omega)))
    let Q : (Fin N → ℂ) → Module.End ℂ (StateVec N) := fun w =>
      (∏ p ∈ (upperPairs N).erase (r0, r1) \ imgInv, yangDen a (w p.1 - w p.2)) •
        yangANum a σ (w ∘ s)
    -- On `PoleFree a w`, `yangAPoly a π w * (1 - rightAct s) = -(yangDen a (w r0 - w r1)) • (Q w * (1 - rightAct s))`!
    have hpoly_eq_pf : ∀ w : Fin N → ℂ, PoleFree a w →
        yangAPoly a π w * (1 - rightAct s) =
          -(yangDen a (w r0 - w r1)) • (Q w * (1 - rightAct s)) := by
      intro w hw
      have hws : PoleFree a (w ∘ s) := fun j l hjl => hw _ _ (fun h => hjl (s.injective h))
      have hden_π : permYangDen a π w ≠ 0 := by
        unfold permYangDen; rw [Finset.prod_ne_zero_iff]
        intro p hp; exact hw p.1 p.2 (ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
      have hden_σ : permYangDen a σ (w ∘ s) ≠ 0 := by
        unfold permYangDen; rw [Finset.prod_ne_zero_iff]
        intro p hp; exact hws p.1 p.2 (ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
      have hπ_eq : π = s * σ := by
        dsimp [σ]; rw [← mul_assoc, adjSwap_sq, one_mul]
      have hcoc := yangA_adjSwap_mul a hws σ r hr
      have hss : (w ∘ s) ∘ s = w := by
        funext j; simp only [Function.comp_apply]
        have hsq : s (s j) = j := by
          have := Equiv.congr_fun (adjSwap_sq r hr) j; simpa [s] using this
        rw [hsq]
      have hsr1 : (w ∘ s) r1 = w r0 := by simp [s, adjSwap, r0, r1]
      have hsr0 : (w ∘ s) r0 = w r1 := by simp [s, adjSwap, r0, r1]
      rw [← hπ_eq, hss, hsr1, hsr0] at hcoc
      have hfull_fac : fullYangDen a w =
          yangDen a (w r0 - w r1) *
            (∏ p ∈ (upperPairs N).erase (r0, r1) \ imgInv, yangDen a (w p.1 - w p.2)) *
              permYangDen a σ (w ∘ s) := by
        unfold fullYangDen
        rw [← Finset.mul_prod_erase _ _ hrr_mem, mul_assoc]
        congr 1
        rw [← Finset.prod_sdiff himg_sub]
        congr 1
        symm
        dsimp only [permYangDen]
        refine Finset.prod_bij (fun p _ => (s p.1, s p.2))
          (fun p hp => Finset.mem_image_of_mem _ hp)
          (fun p₁ _ p₂ _ h => Prod.ext (s.injective (congrArg Prod.fst h)) (s.injective (congrArg Prod.snd h)))
          (fun q hq => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact ⟨p, hp, rfl⟩)
          (fun p _ => rfl)
      have hanti := yangS_mul_antisym a s (adjSwap_sq r hr) (hw r0 r1 (by
        intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega))
      refine LinearMap.ext fun v => funext fun τ => ?_
      have hstep : yangAPoly a π w * (1 - rightAct s) =
          fullYangDen a w • (yangA a σ (w ∘ s) * (-(1 - rightAct s))) := by
        rw [← fullYangDen_smul_yangA a π hden_π, hcoc, Algebra.smul_mul_assoc, mul_assoc, hanti]
      rw [hstep, yangA_eq_inv_smul_num]
      simp only [Q, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.neg_apply,
        map_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfull_fac]
      have hinv_cancel : (permYangDen a σ (w ∘ s)) * (permYangDen a σ (w ∘ s))⁻¹ = 1 :=
        mul_inv_cancel₀ hden_σ
      have hrew : (yangDen a (w r0 - w r1) *
            (∏ p ∈ (upperPairs N).erase (r0, r1) \ imgInv, yangDen a (w p.1 - w p.2)) *
            permYangDen a σ (w ∘ s)) *
            -((permYangDen a σ (w ∘ s))⁻¹ * ((yangANum a σ (w ∘ s)) ((1 - rightAct s) v) τ)) =
          -(yangDen a (w r0 - w r1)) *
            ((∏ p ∈ (upperPairs N).erase (r0, r1) \ imgInv, yangDen a (w p.1 - w p.2)) *
            ((yangANum a σ (w ∘ s)) ((1 - rightAct s) v) τ)) *
            (permYangDen a σ (w ∘ s) * (permYangDen a σ (w ∘ s))⁻¹) := by ring
      rw [hrew, hinv_cancel, mul_one]
    -- Extend by continuity to `z` along `z_t = z + t * (fun j => j.val)` (which is `PoleFree` for small `t > 0`)!
    refine LinearMap.ext fun v => funext fun τ => ?_
    let zt (t : ℝ) : Fin N → ℂ := fun j => z j + (t : ℂ) * (j.val : ℂ)
    have hpf_small : ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → PoleFree a (zt t) := by
      have hbad : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
          ∃ δp > 0, ∀ t : ℝ, 0 < t → t < δp → yangDen a (zt t p.1 - zt t p.2) ≠ 0 := by
        intro ⟨j, l⟩ hjl
        have hcdiff : (j.val : ℂ) - (l.val : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (fun h => hjl (Fin.ext (Nat.cast_injective h)))
        by_cases h0 : yangDen a (z j - z l) = 0
        · refine ⟨1, zero_lt_one, fun t ht _ => ?_⟩
          have hlin : yangDen a (zt t j - zt t l) =
              yangDen a (z j - z l) + (t : ℂ) * ((j.val : ℂ) - (l.val : ℂ)) := by
            simp only [yangDen, zt]; ring
          rw [hlin, h0, zero_add]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hcdiff
        · let δp := ‖yangDen a (z j - z l)‖ / (2 * ‖(j.val : ℂ) - (l.val : ℂ)‖)
          have hδp : 0 < δp := div_pos (norm_pos_iff.mpr h0) (mul_pos two_pos (norm_pos_iff.mpr hcdiff))
          refine ⟨δp, hδp, fun t ht hlt hz0 => ?_⟩
          have hlin : yangDen a (zt t j - zt t l) =
              yangDen a (z j - z l) + (t : ℂ) * ((j.val : ℂ) - (l.val : ℂ)) := by
            simp only [yangDen, zt]; ring
          rw [hlin] at hz0
          have h1 : ‖yangDen a (z j - z l)‖ = t * ‖(j.val : ℂ) - (l.val : ℂ)‖ := by
            have := congrArg norm (eq_neg_of_add_eq_zero_left hz0)
            simpa [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using this
          have h2 : t * ‖(j.val : ℂ) - (l.val : ℂ)‖ < δp * ‖(j.val : ℂ) - (l.val : ℂ)‖ :=
            mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hcdiff)
          have h3 : δp * ‖(j.val : ℂ) - (l.val : ℂ)‖ = ‖yangDen a (z j - z l)‖ / 2 := by
            dsimp [δp]; field_simp [ne_of_gt (norm_pos_iff.mpr hcdiff)]; ring
          linarith [norm_pos_iff.mpr h0]
      let S := Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2
      choose δfn hδp hδok using fun p : S => hbad p.1 (Finset.mem_filter.mp p.2).2
      by_cases hS : S.Nonempty
      · let δ := (Finset.univ : Finset S).inf' (by obtain ⟨p, hp⟩ := hS; exact ⟨⟨p, hp⟩, Finset.mem_univ _⟩) δfn
        refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun p _ => hδp p, fun t ht hlt j l hjl => ?_⟩
        exact hδok ⟨(j, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩⟩ t ht
          (lt_of_lt_of_le hlt (Finset.inf'_le δfn (Finset.mem_univ _)))
      · refine ⟨1, zero_lt_one, fun _ _ _ j l hjl =>
          absurd ⟨(j, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩⟩ hS⟩
    obtain ⟨δ, hδ, hpf⟩ := hpf_small
    have hcont_lhs : Continuous fun t : ℝ => (yangAPoly a π (zt t) * (1 - rightAct s)) v τ := by
      have h1 : Continuous fun w : Fin N → ℂ => yangAPoly a π w ((1 - rightAct s) v) τ :=
        (yangAPoly_differentiable a π ((1 - rightAct s) v) τ).continuous
      exact h1.comp (continuous_pi fun j => continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hcont_rhs : Continuous fun t : ℝ => (-(yangDen a (zt t r0 - zt t r1)) • (Q (zt t) * (1 - rightAct s))) v τ := by
      simp only [LinearMap.smul_apply, Module.End.mul_apply, Pi.smul_apply, smul_eq_mul]
      have hzt_cont : Continuous zt :=
        continuous_pi fun j => continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine Continuous.mul ?_ ?_
      · exact ((((continuous_apply r0).comp hzt_cont).sub ((continuous_apply r1).comp hzt_cont)).add continuous_const).neg
      · dsimp only [Q]
        simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
        refine Continuous.mul ?_ ?_
        · exact continuous_finset_prod _ fun p _ =>
            ((((continuous_apply p.1).comp hzt_cont).sub ((continuous_apply p.2).comp hzt_cont)).add continuous_const)
        · exact (yangANum_differentiable a σ ((1 - rightAct s) v) τ).continuous.comp
            ((continuous_pi fun j => continuous_apply (s j)).comp hzt_cont)
    have ht0 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hlim1 := (hcont_lhs.tendsto 0).comp ht0
    have hlim2 := (hcont_rhs.tendsto 0).comp ht0
    have heq_n : ∀ n : ℕ, (yangAPoly a π (zt (δ / ((n : ℝ) + 2))) * (1 - rightAct s)) v τ =
        (-(yangDen a (zt (δ / ((n : ℝ) + 2)) r0 - zt (δ / ((n : ℝ) + 2)) r1)) •
          (Q (zt (δ / ((n : ℝ) + 2))) * (1 - rightAct s))) v τ := fun n => by
      have hpos : 0 < δ / ((n : ℝ) + 2) := by positivity
      have hlt : δ / ((n : ℝ) + 2) < δ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; nlinarith
      exact congrFun (congrArg (fun T => T v) (hpoly_eq_pf _ (hpf _ hpos hlt))) τ
    have hzt0 : zt 0 = z := by funext j; simp [zt]
    have h0eq := tendsto_nhds_unique hlim1 (hlim2.congr fun n => (heq_n n).symm)
    rw [hzt0, hden, neg_zero, zero_smul] at h0eq
    exact h0eq
  · -- `(r0, r1) ∈ nonInvPairs π`: `yangAPoly a π z` ALREADY has the factor `yangDen a (z r0 - z r1) = 0`!
    have hmem : (r0, r1) ∈ nonInvPairs π := Finset.mem_filter.mpr ⟨hrr_mem, hinv⟩
    have hprod0 : (∏ p ∈ nonInvPairs π, yangDen a (z p.1 - z p.2)) = 0 :=
      Finset.prod_eq_zero hmem hden
    unfold yangAPoly
    rw [hprod0, zero_smul, zero_mul]

/-- Complete `Vphys` vanishing for any block partition with a block of size `≥ 3` or
more than `minorityCount σ₀` blocks of size `2`. -/
theorem yangPhiPoly_Vphys_vanish_of_block_partition {N : ℕ} {σ₀ : Configuration N}
    (a : ℝ) (x : Fin N → ℝ)
    (P : List (List (Fin N)))
    (_hP_nonempty : ∀ B ∈ P, B ≠ [])
    (hP_sorted : ∀ B ∈ P, B.Pairwise (· < ·))
    (hP_flat_nodup : P.flatten.Nodup)
    (hP_flat_len : P.flatten.length = N)
    {z : Fin N → ℂ}
    (hintra : ∀ B ∈ P, ∀ (i : ℕ) (hi : i + 1 < B.length),
      yangDen a (z B[i] - z B[i + 1]) = 0)
    (hinter : ∀ (q₁ q₂ : Fin P.length), q₁ ≠ q₂ →
      ∀ b₁ ∈ P[q₁], ∀ b₂ ∈ P[q₂], yangDen a (z b₁ - z b₂) ≠ 0)
    (hkill : (∃ B ∈ P, 3 ≤ B.length) ∨ minorityCount σ₀ < (P.filter fun B => B.length = 2).length)
    {v : StateVec N} (hv : v ∈ Vphys σ₀) :
    yangPhiPoly a x z v = 0 := by
  -- Build the bijection `e : Fin N ≃ Fin N` sending `r ↦ P.flatten[r]` and let `w = e.symm`!
  let f : Fin N → Fin N := fun r => P.flatten[r.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    have h := (List.nodup_iff_injective_getElem.mp hP_flat_nodup)
      (show (fun i : Fin P.flatten.length => P.flatten[i]) ⟨r₁.val, by omega⟩ =
            (fun i : Fin P.flatten.length => P.flatten[i]) ⟨r₂.val, by omega⟩ from heq)
    exact Fin.ext (congrArg (fun k : Fin P.flatten.length => k.val) h)
  let e : PermN N := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let w : PermN N := e.symm
  -- Helper: track the start offset of each block `P[q]` inside `P.flatten`
  let offset : ℕ → ℕ := fun q => ((P.take q).map List.length).sum
  have hoff_step : ∀ q : Fin P.length, offset (q.val + 1) = offset q.val + P[q].length := fun q => by
    simp only [offset, List.take_succ_eq_append_getElem q.isLt, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    rfl
  have hoff_end : offset P.length = N := by
    simp only [offset, List.take_length, ← List.length_flatten, hP_flat_len]
  have hoff_le_N : ∀ q : Fin P.length, offset q.val + P[q].length ≤ N := by
    intro q
    have hsub : P.take (q.val + 1) <+: P := List.take_prefix _ _
    obtain ⟨t, ht⟩ := hsub
    have hsum := congrArg (fun L => (L.map List.length).sum) ht
    simp only [List.map_append, List.sum_append] at hsum
    have h1 : offset (q.val + 1) ≤ (P.map List.length).sum := by dsimp only [offset]; omega
    have h2 : (P.map List.length).sum = N := by rw [← List.length_flatten, hP_flat_len]
    have h3 := hoff_step q
    omega
  have hflat_get : ∀ (q : Fin P.length) (s : ℕ) (hs : s < P[q].length),
      offset q.val + s < N ∧ f ⟨offset q.val + s, by have := hoff_le_N q; omega⟩ = P[q][s] := by
    intro q s hs
    have h1 : offset q.val + P[q].length ≤ N := hoff_le_N q
    refine ⟨by omega, ?_⟩
    -- Express `P = P.take q ++ (P[q] :: P.drop (q + 1))`
    have hsplit : P = P.take q.val ++ (P[q] :: P.drop (q.val + 1)) := by
      have h1' := (List.take_append_drop q.val P).symm
      rw [List.drop_eq_getElem_cons q.isLt] at h1'
      exact h1'
    have hflat_eq : P.flatten = (P.take q.val).flatten ++ (P[q] ++ (P.drop (q.val + 1)).flatten) := by
      conv_lhs => rw [hsplit]
      rw [List.flatten_append, List.flatten_cons]
    have hlen_take : (P.take q.val).flatten.length = offset q.val := by
      simp [offset, List.length_flatten]
    dsimp only [f]
    have hget : P.flatten[offset q.val + s]'(by omega) =
        ((P.take q.val).flatten ++ (P[q] ++ (P.drop (q.val + 1)).flatten))[offset q.val + s]'(by
          rw [← hflat_eq]; omega) := by
      congr 1
    rw [hget, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp [hlen_take]
  -- Every pair `(j, l) ∈ upperPairs N` with `w l < w j` lies in DIFFERENT blocks of `P`!
  have hw_inter : ∀ p ∈ upperPairs N, w p.2 < w p.1 →
      ∃ q₁ q₂ : Fin P.length, q₁ ≠ q₂ ∧ p.1 ∈ P[q₁] ∧ p.2 ∈ P[q₂] := by
    intro p hp hinv
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    -- Every element `u : Fin N` is `f (w u) = P.flatten[(w u).val]`, hence belongs to some block `P[q]`
    have hex_blk : ∀ u : Fin N, ∃ q : Fin P.length, ∃ s : ℕ, ∃ hs : s < P[q].length,
        (w u).val = offset q.val + s ∧ u = P[q][s] := by
      intro u
      have hu_mem : u ∈ P.flatten := by
        have : u = f (w u) := (e.apply_symm_apply u).symm
        rw [this]; exact List.getElem_mem _
      obtain ⟨B, hBP, huB⟩ := List.mem_flatten.mp hu_mem
      obtain ⟨q_nat, hq_lt, hBq⟩ := List.getElem_of_mem hBP
      obtain ⟨s, hs_lt, hus⟩ := List.getElem_of_mem (hBq ▸ huB)
      let q : Fin P.length := ⟨q_nat, hq_lt⟩
      have hf_eq := (hflat_get q s hs_lt).2
      have hfu : f ⟨offset q.val + s, (hflat_get q s hs_lt).1⟩ = u := hf_eq.trans hus
      have hwu : w u = ⟨offset q.val + s, (hflat_get q s hs_lt).1⟩ := by
        apply e.injective
        rw [e.apply_symm_apply]; exact hfu.symm
      exact ⟨q, s, hs_lt, congrArg Fin.val hwu, hus.symm⟩
    obtain ⟨q₁, s₁, hs₁, hw₁, hu₁⟩ := hex_blk p.1
    obtain ⟨q₂, s₂, hs₂, hw₂, hu₂⟩ := hex_blk p.2
    refine ⟨q₁, q₂, ?_, hu₁ ▸ List.getElem_mem hs₁, hu₂ ▸ List.getElem_mem hs₂⟩
    intro hqeq
    subst hqeq
    have hlt_s : s₂ < s₁ := by
      have : (w p.2).val < (w p.1).val := hinv
      omega
    have hpw : P[q₁].Pairwise (· < ·) := hP_sorted _ (List.getElem_mem q₁.isLt)
    have hord : P[q₁][s₂] < P[q₁][s₁] := (List.pairwise_iff_getElem.mp hpw) s₂ s₁ hs₂ hs₁ hlt_s
    rw [← hu₁, ← hu₂] at hord
    exact lt_asymm hp_lt hord
  -- Step A: Prove `yangPhiPoly a x (fun j => z (w⁻¹ j)) v' = 0` for EVERY `v' ∈ Vphys σ₀`!
  have hvan_contig : ∀ v' ∈ Vphys σ₀, yangPhiPoly a x (fun j => z (w⁻¹ j)) v' = 0 := by
    intro v' hv'
    let z' : Fin N → ℂ := fun j => z (w⁻¹ j)
    -- For every block `q` and adjacent index `r` inside `[offset q, offset q + P[q].length - 1)`:
    -- `yangPhiPoly a x z' * (1 - rightAct (adjSwap r _)) = 0`!
    have hadj_kill : ∀ (q : Fin P.length) (s : ℕ) (hs : s + 1 < P[q].length),
        let r := offset q.val + s
        ∀ (hr : r + 1 < N), yangPhiPoly a x z' * (1 - rightAct (adjSwap r hr)) = 0 := by
      intro q s hs r hr
      refine yangPhiPoly_mul_antisym_eq_zero a x r hr ?_
      have h1 : z' ⟨r, by omega⟩ = z (P[q][s]) := by
        dsimp only [z', w, e, Function.comp_apply]
        change z (f ⟨offset q.val + s, by omega⟩) = z (P[q][s])
        rw [(hflat_get q s (by omega)).2]
      have h2 : z' ⟨r + 1, hr⟩ = z (P[q][s + 1]) := by
        dsimp only [z', w, e, Function.comp_apply]
        change z (f ⟨offset q.val + (s + 1), by omega⟩) = z (P[q][s + 1])
        rw [(hflat_get q (s + 1) hs).2]
      rw [h1, h2]
      exact hintra P[q] (List.getElem_mem q.isLt) s hs
    -- Hence `yangPhiPoly a x z' * rightAct (adjSwap r hr) = yangPhiPoly a x z'`!
    have hadj_fix : ∀ (q : Fin P.length) (s : ℕ) (hs : s + 1 < P[q].length),
        let r := offset q.val + s
        ∀ (hr : r + 1 < N), yangPhiPoly a x z' * rightAct (adjSwap r hr) = yangPhiPoly a x z' := by
      intro q s hs r hr
      have h0 := hadj_kill q s hs hr
      rw [mul_sub, mul_one] at h0
      exact (sub_eq_zero.mp h0).symm
    -- Now split on the two cases of `hkill`!
    rcases hkill with ⟨B, hBP, hB3⟩ | hdim
    · -- Case 1: some block `P[q]` has length `≥ 3`!
      obtain ⟨q_nat, hq_lt, hBq⟩ := List.getElem_of_mem hBP
      let q : Fin P.length := ⟨q_nat, hq_lt⟩
      have hlen3 : 3 ≤ P[q].length := hBq ▸ hB3
      let r := offset q.val
      have hr2 : r + 2 < N := by
        have h1 := (hflat_get q 2 (by omega)).1; dsimp [r]; omega
      let s0 : PermN N := adjSwap r (by omega)
      let s1 : PermN N := adjSwap (r + 1) hr2
      -- Define the 3-element symmetrizer `P3 = (1/6) • (1 + R_{s0} + R_{s1} + R_{s0*s1} + R_{s1*s0} + R_{s0*s1*s0})`
      let grp3 : Finset (PermN N) := {1, s0, s1, s0 * s1, s1 * s0, s0 * s1 * s0}
      let P3 : Module.End ℂ (StateVec N) :=
        ((6 : ℂ)⁻¹) • (1 + rightAct s0 + rightAct s1 + rightAct (s0 * s1) +
          rightAct (s1 * s0) + rightAct (s0 * s1 * s0))
      have hfix0 : yangPhiPoly a x z' * rightAct s0 = yangPhiPoly a x z' :=
        hadj_fix q 0 (by omega) (by omega)
      have hfix1 : yangPhiPoly a x z' * rightAct s1 = yangPhiPoly a x z' :=
        hadj_fix q 1 (by omega) hr2
      have hP3_eq : yangPhiPoly a x z' * P3 = yangPhiPoly a x z' := by
        dsimp only [P3]
        rw [Algebra.mul_smul_comm]
        simp only [mul_add, mul_one, rightAct_mul, ← mul_assoc, hfix0, hfix1]
        have h6 : yangPhiPoly a x z' + yangPhiPoly a x z' + yangPhiPoly a x z' +
            yangPhiPoly a x z' + yangPhiPoly a x z' + yangPhiPoly a x z' =
            (6 : ℂ) • yangPhiPoly a x z' := by
          refine LinearMap.ext fun u => funext fun τ => ?_
          simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [h6, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      -- `P3 v' ∈ Vphys σ₀` and is fixed by `rightAct (swap i j)` for all `i, j ∈ {r, r+1, r+2}`!
      have hP3_phys : P3 v' ∈ Vphys σ₀ := by
        dsimp only [P3]
        refine (Vphys σ₀).smul_mem _ ?_
        repeat first | apply (Vphys σ₀).add_mem | exact rightAct_mem_Vphys _ hv' | exact hv'
      have hP3_s0 : rightAct s0 (P3 v') = P3 v' := by
        have hsq0 : s0 * s0 = 1 := adjSwap_sq r (by omega)
        have hm : rightAct s0 * P3 = P3 := by
          dsimp only [P3]
          rw [Algebra.mul_smul_comm]
          refine congrArg (((6 : ℂ)⁻¹) • ·) ?_
          simp only [mul_add, mul_one, ← rightAct_mul, ← mul_assoc, hsq0, one_mul, mul_one, rightAct_one]
          abel
        exact congrArg (fun T : Module.End ℂ (StateVec N) => T v') hm
      have hP3_s1 : rightAct s1 (P3 v') = P3 v' := by
        have hsq1 : s1 * s1 = 1 := adjSwap_sq (r + 1) hr2
        have hbr : s1 * s0 * s1 = s0 * s1 * s0 := (adjSwap_braid r hr2).symm
        have hsq0' : s0 * s1 * s0 * s0 = s0 * s1 := by
          rw [mul_assoc, adjSwap_sq r (by omega), mul_one]
        have hm : rightAct s1 * P3 = P3 := by
          dsimp only [P3]
          rw [Algebra.mul_smul_comm]
          refine congrArg (((6 : ℂ)⁻¹) • ·) ?_
          simp only [mul_add, mul_one, ← rightAct_mul, ← mul_assoc, hsq1, one_mul, mul_one,
            hbr, hsq0', rightAct_one]
          abel
        exact congrArg (fun T : Module.End ℂ (StateVec N) => T v') hm
      let i0 : Fin N := ⟨r, by omega⟩
      let i1 : Fin N := ⟨r + 1, by omega⟩
      let i2 : Fin N := ⟨r + 2, hr2⟩
      let B3 : Finset (Fin N) := {i0, i1, i2}
      have hcard3 : 3 ≤ B3.card := by
        have h01 : i0 ≠ i1 := by intro h; simp [Fin.ext_iff, i0, i1] at h
        have h02 : i0 ≠ i2 := by intro h; simp [Fin.ext_iff, i0, i2] at h
        have h12 : i1 ≠ i2 := by intro h; simp [Fin.ext_iff, i1, i2] at h
        have : B3.card = 3 := by simp [B3, h01, h02, h12]
        omega
      have hP3_sym : ∀ i ∈ B3, ∀ j ∈ B3, rightAct (Equiv.swap i j) (P3 v') = P3 v' := by
        have h02_swap : Equiv.swap i0 i2 = s0 * s1 * s0 := by
          refine Equiv.ext fun k => ?_
          simp only [s0, s1, adjSwap, Equiv.Perm.mul_apply]
          have h01 : i0 ≠ i1 := by intro h; simp [Fin.ext_iff, i0, i1] at h
          have h02 : i0 ≠ i2 := by intro h; simp [Fin.ext_iff, i0, i2] at h
          have h12 : i1 ≠ i2 := by intro h; simp [Fin.ext_iff, i1, i2] at h
          by_cases hk0 : k = i0
          · subst hk0; simp [i0, i1, i2, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
          · by_cases hk1 : k = i1
            · subst hk1; simp [i0, i1, i2, Equiv.swap_apply_left, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
            · by_cases hk2 : k = i2
              · subst hk2; simp [i0, i1, i2, Equiv.swap_apply_left, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
              · simp [i0, i1, i2, Equiv.swap_apply_of_ne_of_ne, hk0, hk1, hk2]
        have hP3_02 : rightAct (Equiv.swap i0 i2) (P3 v') = P3 v' := by
          rw [h02_swap, rightAct_mul, rightAct_mul, Module.End.mul_apply, Module.End.mul_apply,
            hP3_s0, hP3_s1, hP3_s0]
        intro i hi j hj
        simp only [B3, Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
        · rw [Equiv.swap_self]; exact congrArg (fun T : Module.End ℂ (StateVec N) => T (P3 v')) rightAct_one
        · exact hP3_s0
        · exact hP3_02
        · rw [Equiv.swap_comm]; exact hP3_s0
        · rw [Equiv.swap_self]; exact congrArg (fun T : Module.End ℂ (StateVec N) => T (P3 v')) rightAct_one
        · exact hP3_s1
        · rw [Equiv.swap_comm]; exact hP3_02
        · rw [Equiv.swap_comm]; exact hP3_s1
        · rw [Equiv.swap_self]; exact congrArg (fun T : Module.End ℂ (StateVec N) => T (P3 v')) rightAct_one
      have hP3_zero : P3 v' = 0 := Vphys_zero_of_sym_card_ge_three hP3_phys hcard3 hP3_sym
      calc yangPhiPoly a x z' v' = (yangPhiPoly a x z' * P3) v' := by rw [hP3_eq]
        _ = yangPhiPoly a x z' (P3 v') := rfl
        _ = 0 := by rw [hP3_zero, map_zero]
    · -- Case 2: more than `minorityCount σ₀` blocks of size 2!
      let dimIdxs : List (Fin P.length) := (List.finRange P.length).filter fun q => P[q].length = 2
      have hdim_len : dimIdxs.length = (P.filter fun B => B.length = 2).length := by
        have h1 : (List.finRange P.length).map (fun q => P[q]) = P :=
          List.ext_getElem (by simp) (fun i hi1 hi2 => by simp)
        conv_rhs => rw [← h1, List.filter_map, List.length_map]
        rfl
      let p : ℕ := dimIdxs.length
      have hp_gt : minorityCount σ₀ < p := by omega
      have hdim_nodup : dimIdxs.Nodup := (List.nodup_finRange _).filter _
      -- For each `k : Fin p`, let `q_k = dimIdxs[k]`, with adjacent pair `(a k, b k) = (offset q_k, offset q_k + 1)`
      let qk : Fin p → Fin P.length := fun k => dimIdxs[k.val]
      have hqk_len : ∀ k : Fin p, P[qk k].length = 2 := fun k => by
        have hmem : qk k ∈ dimIdxs := List.getElem_mem k.isLt
        simpa [dimIdxs] using (List.mem_filter.mp hmem).2
      have hqk_lt : ∀ k : Fin p, offset (qk k).val + 1 < N := fun k => by
        have h := (hflat_get (qk k) 1 (by rw [hqk_len k]; omega)).1; exact h
      let ak : Fin p → Fin N := fun k => ⟨offset (qk k).val, by have := hqk_lt k; omega⟩
      let bk : Fin p → Fin N := fun k => ⟨offset (qk k).val + 1, hqk_lt k⟩
      let sk : Fin p → PermN N := fun k => adjSwap (offset (qk k).val) (hqk_lt k)
      have hab : ∀ k : Fin p, ak k ≠ bk k := fun k h => by
        have := congrArg Fin.val h; dsimp [ak, bk] at this; omega
      have hdisj : ∀ k l : Fin p, k ≠ l →
          ak k ≠ ak l ∧ ak k ≠ bk l ∧ bk k ≠ ak l ∧ bk k ≠ bk l := by
        intro k l hkl
        have hqne : qk k ≠ qk l := fun heq => by
          have h := (List.nodup_iff_injective_getElem.mp hdim_nodup)
            (show (fun i : Fin dimIdxs.length => dimIdxs[i]) k =
                  (fun i : Fin dimIdxs.length => dimIdxs[i]) l from heq)
          exact hkl h
        -- Intervals `[offset q, offset q + P[q].length)` are disjoint for `q₁ ≠ q₂`!
        have hinter_disj : ∀ (q₁ q₂ : Fin P.length), q₁ < q₂ → offset q₁.val + P[q₁].length ≤ offset q₂.val := by
          intro q₁ q₂ hlt
          rw [← hoff_step q₁]
          have htake_eq : P.take (q₁.val + 1) = (P.take q₂.val).take (q₁.val + 1) := by
            rw [List.take_take, min_eq_left (by omega : q₁.val + 1 ≤ q₂.val)]
          have hsub : P.take (q₁.val + 1) <+: P.take q₂.val := by
            rw [htake_eq]; exact List.take_prefix _ _
          obtain ⟨t, ht⟩ := hsub
          have := congrArg (fun L => (L.map List.length).sum) ht
          simp only [List.map_append, List.sum_append] at this
          dsimp [offset]; omega
        rcases lt_or_gt_of_ne hqne with hlt | hgt
        · have hsep := hinter_disj (qk k) (qk l) hlt
          rw [hqk_len k] at hsep
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp [ak, bk] at this; omega)
        · have hsep := hinter_disj (qk l) (qk k) hgt
          rw [hqk_len l] at hsep
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp [ak, bk] at this; omega)
      -- Commutativity of distinct `sk k`, `sk l`!
      have hcomm_s : ∀ k l : Fin p, sk k * sk l = sk l * sk k := by
        intro k l
        by_cases hkl : k = l
        · subst hkl; rfl
        · obtain ⟨h1, h2, h3, h4⟩ := hdisj k l hkl
          refine Equiv.ext fun u => ?_
          simp only [sk, adjSwap, Equiv.Perm.mul_apply]
          by_cases hu1 : u = ak k
          · subst hu1; simp [ak, bk, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]
          · by_cases hu2 : u = bk k
            · subst hu2; simp [ak, bk, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]
            · by_cases hu3 : u = ak l
              · subst hu3; simp [ak, bk, Equiv.swap_apply_of_ne_of_ne, h1.symm, h2.symm, h3.symm, h4.symm]
              · by_cases hu4 : u = bk l
                · subst hu4; simp [ak, bk, Equiv.swap_apply_of_ne_of_ne, h1.symm, h2.symm, h3.symm, h4.symm]
                · simp [ak, bk, Equiv.swap_apply_of_ne_of_ne, hu1, hu2, hu3, hu4]
      -- Product of pairwise-commuting projectors `Pk k = (1/2) • (1 + rightAct (sk k))`!
      let Pk : Fin p → Module.End ℂ (StateVec N) := fun k => ((2 : ℂ)⁻¹) • (1 + rightAct (sk k))
      have hPk_comm : ∀ k l : Fin p, Pk k * Pk l = Pk l * Pk k := by
        intro k l
        dsimp only [Pk]
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        refine congrArg ((((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ·)) ?_
        simp only [mul_add, add_mul, one_mul, mul_one, ← rightAct_mul, hcomm_s k l]
        abel
      let Pprod : ℕ → Module.End ℂ (StateVec N) :=
        Nat.rec 1 (fun m acc => if hm : m < p then acc * Pk ⟨m, hm⟩ else acc)
      have hPprod_zero : Pprod 0 = 1 := rfl
      have hPprod_succ : ∀ m, Pprod (m + 1) = if hm : m < p then Pprod m * Pk ⟨m, hm⟩ else Pprod m := fun _ => rfl
      have hPprod_fix : ∀ m ≤ p, yangPhiPoly a x z' * Pprod m = yangPhiPoly a x z' := by
        intro m
        induction m with
        | zero => intro _; simp [hPprod_zero]
        | succ m ih =>
          intro hm
          have hlt : m < p := by omega
          rw [hPprod_succ, dif_pos hlt, ← mul_assoc, ih (by omega)]
          dsimp only [Pk]
          rw [Algebra.mul_smul_comm, mul_add, mul_one]
          have hf := hadj_fix (qk ⟨m, hlt⟩) 0 (by rw [hqk_len ⟨m, hlt⟩]; omega) (hqk_lt ⟨m, hlt⟩)
          simp only [add_zero] at hf
          have h2 : yangPhiPoly a x z' + yangPhiPoly a x z' = (2 : ℂ) • yangPhiPoly a x z' := by
            rw [two_smul]
          change ((2 : ℂ)⁻¹) • (yangPhiPoly a x z' + yangPhiPoly a x z' * rightAct (sk ⟨m, hlt⟩)) = _
          rw [hf, h2, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      have hPprod_phys : ∀ m, Pprod m v' ∈ Vphys σ₀ := by
        intro m
        induction m with
        | zero => exact hv'
        | succ m ih =>
          rw [hPprod_succ]
          split_ifs with hm
          · have hcomm_m : ∀ (n : ℕ) (k : Fin p), Pprod n * Pk k = Pk k * Pprod n := by
              intro n k
              induction n with
              | zero => simp [hPprod_zero]
              | succ n ihn =>
                rw [hPprod_succ]
                split_ifs with hn
                · rw [mul_assoc, hPk_comm _ k, ← mul_assoc, ihn, mul_assoc]
                · exact ihn
            rw [hcomm_m m ⟨m, hm⟩, Module.End.mul_apply]
            exact (Vphys σ₀).smul_mem _ ((Vphys σ₀).add_mem ih (rightAct_mem_Vphys _ ih))
          · exact ih
      have hPprod_sym : ∀ k : Fin p, rightAct (Equiv.swap (ak k) (bk k)) (Pprod p v') = Pprod p v' := by
        intro k
        have hstep_comm : ∀ m, rightAct (sk k) * Pprod m = Pprod m * rightAct (sk k) := by
          intro m
          induction m with
          | zero => simp [hPprod_zero]
          | succ m ihm =>
            rw [hPprod_succ]
            split_ifs with hm
            · have hc : rightAct (sk k) * Pk ⟨m, hm⟩ = Pk ⟨m, hm⟩ * rightAct (sk k) := by
                dsimp only [Pk]
                rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_one,
                  one_mul, ← rightAct_mul, ← rightAct_mul, hcomm_s]
              rw [← mul_assoc, ihm, mul_assoc, hc, ← mul_assoc]
            · exact ihm
        have hsk_Pk : rightAct (sk k) * Pk k = Pk k := by
          dsimp only [Pk]
          rw [Algebra.mul_smul_comm, mul_add, mul_one, ← rightAct_mul, adjSwap_sq, rightAct_one, add_comm]
        have hfix_m : ∀ m, k.val < m → m ≤ p → rightAct (sk k) * Pprod m = Pprod m := by
          intro m
          induction m with
          | zero => intro hlt _; omega
          | succ m ihm =>
            intro hkm hmp
            have hm : m < p := by omega
            rw [hPprod_succ, dif_pos hm]
            by_cases heq : k.val = m
            · have hk_eq : k = ⟨m, hm⟩ := Fin.ext heq
              rw [← mul_assoc, hstep_comm m, mul_assoc, ← hk_eq, hsk_Pk]
            · rw [← mul_assoc, ihm (by omega) (by omega)]
        exact congrArg (fun T : Module.End ℂ (StateVec N) => T v') (hfix_m p k.isLt le_rfl)
      have hzero : Pprod p v' = 0 :=
        Vphys_zero_of_disjoint_dimers (hPprod_phys p) hp_gt ak bk hab hdisj hPprod_sym
      calc yangPhiPoly a x z' v' = (yangPhiPoly a x z' * Pprod p) v' := by rw [hPprod_fix p le_rfl]
        _ = yangPhiPoly a x z' (Pprod p v') := rfl
        _ = 0 := by rw [hzero, map_zero]
  -- Step B: Transport `yangPhiPoly a x z v` to `yangPhiPoly a x (fun j => z (w⁻¹ j)) (B z v) = 0` by continuity!
  obtain ⟨B, hB_phys, hB_cont, hB_eq⟩ := exists_yangB_of_perm a w
  have hz_B_ok : ∀ p ∈ upperPairs N, w p.2 < w p.1 → yangDen a (z p.1 - z p.2) ≠ 0 := by
    intro p hp hinv
    obtain ⟨q₁, q₂, hqne, h1, h2⟩ := hw_inter p hp hinv
    exact hinter q₁ q₂ hqne p.1 h1 p.2 h2
  -- Ratio `fullYangDen a z / fullYangDen a (fun j => z (w⁻¹ j))` only involves inter-block pairs (nonzero at `z`!)
  let invW : Finset (Fin N × Fin N) := (upperPairs N).filter fun p => w p.2 < w p.1
  let ratio (y : Fin N → ℂ) : ℂ :=
    (∏ p ∈ invW, yangDen a (y p.1 - y p.2)) / (∏ p ∈ invW, yangDen a (y p.2 - y p.1))
  have hratio_den0 : (∏ p ∈ invW, yangDen a (z p.2 - z p.1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    obtain ⟨q₁, q₂, hqne, h1, h2⟩ := hw_inter p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    exact hinter q₂ q₁ hqne.symm p.2 h2 p.1 h1
  have hfull_ratio : ∀ y : Fin N → ℂ, PoleFree a y →
      fullYangDen a y = ratio y * fullYangDen a (fun j => y (w⁻¹ j)) := by
    intro y hy
    -- Split `upperPairs N` into `w p.1 < w p.2` (preserved) and `w p.2 < w p.1` (flipped to `(w p.2, w p.1)`)!
    have hsplit_y : fullYangDen a y =
        (∏ p ∈ (upperPairs N).filter fun p => w p.1 < w p.2, yangDen a (y p.1 - y p.2)) *
          (∏ p ∈ invW, yangDen a (y p.1 - y p.2)) := by
      unfold fullYangDen invW
      have heq : (upperPairs N).filter (fun p => ¬ w p.1 < w p.2) =
          (upperPairs N).filter (fun p => w p.2 < w p.1) := by
        ext p; simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h12, hnot⟩
          exact ⟨h12, lt_of_le_of_ne (not_lt.mp hnot) (fun h => ne_of_lt h12 (w.injective h.symm))⟩
        · rintro ⟨h12, hlt⟩; exact ⟨h12, not_lt.mpr hlt.le⟩
      rw [← heq]
      exact (Finset.prod_filter_mul_prod_filter_not (upperPairs N) (fun p => w p.1 < w p.2) _).symm
    have hsplit_yw : fullYangDen a (fun j => y (w⁻¹ j)) =
        (∏ p ∈ (upperPairs N).filter fun p => w p.1 < w p.2, yangDen a (y p.1 - y p.2)) *
          (∏ p ∈ invW, yangDen a (y p.2 - y p.1)) := by
      unfold fullYangDen
      rw [← Finset.prod_filter_mul_prod_filter_not (upperPairs N) (fun q => w⁻¹ q.1 < w⁻¹ q.2)]
      congr 1
      · refine Finset.prod_bij (fun q _ => (w⁻¹ q.1, w⁻¹ q.2)) ?_ ?_ ?_ ?_
        · intro q hq
          simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨hq.2, by simpa using hq.1⟩
        · intro q₁ _ q₂ _ h
          exact Prod.ext (w⁻¹.injective (congrArg Prod.fst h)) (w⁻¹.injective (congrArg Prod.snd h))
        · intro p hp
          simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨(w p.1, w p.2), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, by simpa using hp.1⟩,
            by simp⟩
        · intro q _; rfl
      · refine Finset.prod_bij (fun q _ => (w⁻¹ q.2, w⁻¹ q.1)) ?_ ?_ ?_ ?_
        · intro q hq
          simp only [invW, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          have hlt : w⁻¹ q.2 < w⁻¹ q.1 :=
            lt_of_le_of_ne (not_lt.mp hq.2) (fun h => ne_of_lt hq.1 (w⁻¹.injective h.symm))
          exact ⟨hlt, by simpa using hq.1⟩
        · intro q₁ _ q₂ _ h
          exact Prod.ext (w⁻¹.injective (congrArg Prod.snd h)) (w⁻¹.injective (congrArg Prod.fst h))
        · intro p hp
          simp only [invW, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨(w p.2, w p.1), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, by simpa using not_lt.mpr hp.1.le⟩,
            by simp⟩
        · intro q _; rfl
    have hden_ne : (∏ p ∈ invW, yangDen a (y p.2 - y p.1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact hy p.2 p.1 (ne_of_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
    rw [hsplit_y, hsplit_yw]
    dsimp only [ratio]
    field_simp [hden_ne]
    ring
  -- Perturb `z` along `zt t j = z j + t * j.val` (PoleFree for small `t > 0`) and send `t → 0`!
  funext τ
  let zt (t : ℝ) : Fin N → ℂ := fun j => z j + (t : ℂ) * (j.val : ℂ)
  have hpf_small : ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → PoleFree a (zt t) := by
    have hbad : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
        ∃ δp > 0, ∀ t : ℝ, 0 < t → t < δp → yangDen a (zt t p.1 - zt t p.2) ≠ 0 := by
      intro ⟨j, l⟩ hjl
      have hcdiff : (j.val : ℂ) - (l.val : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hjl (Fin.ext (Nat.cast_injective h)))
      by_cases h0 : yangDen a (z j - z l) = 0
      · refine ⟨1, zero_lt_one, fun t ht _ => ?_⟩
        have hlin : yangDen a (zt t j - zt t l) =
            yangDen a (z j - z l) + (t : ℂ) * ((j.val : ℂ) - (l.val : ℂ)) := by
          simp only [yangDen, zt]; ring
        rw [hlin, h0, zero_add]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hcdiff
      · let δp := ‖yangDen a (z j - z l)‖ / (2 * ‖(j.val : ℂ) - (l.val : ℂ)‖)
        have hδp : 0 < δp := div_pos (norm_pos_iff.mpr h0) (mul_pos two_pos (norm_pos_iff.mpr hcdiff))
        refine ⟨δp, hδp, fun t ht hlt hz0 => ?_⟩
        have hlin : yangDen a (zt t j - zt t l) =
            yangDen a (z j - z l) + (t : ℂ) * ((j.val : ℂ) - (l.val : ℂ)) := by
          simp only [yangDen, zt]; ring
        rw [hlin] at hz0
        have h1 : ‖yangDen a (z j - z l)‖ = t * ‖(j.val : ℂ) - (l.val : ℂ)‖ := by
          have := congrArg norm (eq_neg_of_add_eq_zero_left hz0)
          simpa [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using this
        have h2 : t * ‖(j.val : ℂ) - (l.val : ℂ)‖ < δp * ‖(j.val : ℂ) - (l.val : ℂ)‖ :=
          mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hcdiff)
        have h3 : δp * ‖(j.val : ℂ) - (l.val : ℂ)‖ = ‖yangDen a (z j - z l)‖ / 2 := by
          dsimp [δp]; field_simp [ne_of_gt (norm_pos_iff.mpr hcdiff)]; ring
        linarith [norm_pos_iff.mpr h0]
    let S := Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2
    choose δfn hδp hδok using fun p : S => hbad p.1 (Finset.mem_filter.mp p.2).2
    by_cases hS : S.Nonempty
    · let δ := (Finset.univ : Finset S).inf' (by obtain ⟨p, hp⟩ := hS; exact ⟨⟨p, hp⟩, Finset.mem_univ _⟩) δfn
      refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun p _ => hδp p, fun t ht hlt j l hjl => ?_⟩
      exact hδok ⟨(j, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩⟩ t ht
        (lt_of_lt_of_le hlt (Finset.inf'_le δfn (Finset.mem_univ _)))
    · refine ⟨1, zero_lt_one, fun _ _ _ j l hjl =>
        absurd ⟨(j, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩⟩ hS⟩
  obtain ⟨δ, hδ, hpf⟩ := hpf_small
  have hzt_eq : ∀ t : ℝ, 0 < t → t < δ →
      yangPhiPoly a x (zt t) v τ = ratio (zt t) * yangPhiPoly a x (fun j => zt t (w⁻¹ j)) (B (zt t) v) τ := by
    intro t ht hlt
    have hpt := hpf t ht hlt
    have hptw : PoleFree a (fun j => zt t (w⁻¹ j)) := fun j l hjl => hpt _ _ (fun h => hjl (w⁻¹.injective h))
    have hd1 : fullYangDen a (zt t) ≠ 0 := by
      unfold fullYangDen; rw [Finset.prod_ne_zero_iff]
      intro p hp; exact hpt p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
    have hd2 : fullYangDen a (fun j => zt t (w⁻¹ j)) ≠ 0 := by
      unfold fullYangDen; rw [Finset.prod_ne_zero_iff]
      intro p hp; exact hptw p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
    have h1 := fullYangDen_smul_yangPhi a x hd1
    have h2 := fullYangDen_smul_yangPhi a x hd2
    have h3 : yangPhiPoly a x (zt t) = ratio (zt t) • (yangPhiPoly a x (fun j => zt t (w⁻¹ j)) * B (zt t)) := by
      calc yangPhiPoly a x (zt t)
          = fullYangDen a (zt t) • yangPhi a x (zt t) := h1.symm
        _ = (ratio (zt t) * fullYangDen a (fun j => zt t (w⁻¹ j))) •
              (yangPhi a x (fun j => zt t (w⁻¹ j)) * B (zt t)) := by
            rw [hB_eq x (zt t) hpt, hfull_ratio (zt t) hpt]
        _ = ratio (zt t) • ((fullYangDen a (fun j => zt t (w⁻¹ j)) • yangPhi a x (fun j => zt t (w⁻¹ j))) * B (zt t)) := by
            rw [mul_smul, Algebra.smul_mul_assoc]
        _ = ratio (zt t) • (yangPhiPoly a x (fun j => zt t (w⁻¹ j)) * B (zt t)) := by rw [h2]
    exact congrFun (congrArg (fun T => T v) h3) τ
  have hzt_cont : Continuous zt :=
    continuous_pi fun j => continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hzt0 : zt 0 = z := by funext j; simp [zt]
  have hcont_lhs : ContinuousAt (fun t : ℝ => yangPhiPoly a x (zt t) v τ) 0 :=
    ((yangPhiPoly_differentiable a x v τ).continuous.comp hzt_cont).continuousAt
  have hcont_rhs : ContinuousAt (fun t : ℝ => ratio (zt t) * yangPhiPoly a x (fun j => zt t (w⁻¹ j)) (B (zt t) v) τ) 0 := by
    have hr_cont : ContinuousAt (fun t : ℝ => ratio (zt t)) 0 := by
      have hr0 : ContinuousAt ratio z := by
        refine ContinuousAt.div ?_ ?_ hratio_den0
        · exact (continuous_finset_prod _ fun p _ =>
            ((continuous_apply p.1).sub (continuous_apply p.2)).add continuous_const).continuousAt
        · exact (continuous_finset_prod _ fun p _ =>
            ((continuous_apply p.2).sub (continuous_apply p.1)).add continuous_const).continuousAt
      have hr0' : ContinuousAt ratio (zt 0) := by rwa [hzt0]
      exact hr0'.comp hzt_cont.continuousAt
    have hphiB_cont : ContinuousAt (fun t : ℝ => yangPhiPoly a x (fun j => zt t (w⁻¹ j)) (B (zt t) v) τ) 0 := by
      have hexp : ∀ t, yangPhiPoly a x (fun j => zt t (w⁻¹ j)) (B (zt t) v) τ =
          ∑ σ : PermN N, B (zt t) v σ * yangPhiPoly a x (fun j => zt t (w⁻¹ j)) (Pi.single σ 1) τ := by
        intro t
        let u := B (zt t) v
        have hu : u = ∑ σ : PermN N, u σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
          funext ρ; simp [Finset.sum_apply, Pi.single_apply]
        change yangPhiPoly a x (fun j => zt t (w⁻¹ j)) u τ = _
        rw [hu, map_sum]
        simp [Finset.sum_apply, u]
      simp_rw [hexp]
      have hterm_c : ∀ σ : PermN N, ContinuousAt (fun t : ℝ =>
          B (zt t) v σ * yangPhiPoly a x (fun j => zt t (w⁻¹ j)) (Pi.single σ 1) τ) 0 := by
        intro σ
        refine ContinuousAt.mul ?_ ?_
        · have hBc : ContinuousAt (fun y => B y v σ) (zt 0) := by
            rw [hzt0]; exact hB_cont z hz_B_ok v σ
          exact hBc.comp hzt_cont.continuousAt
        · exact ((yangPhiPoly_differentiable a x (Pi.single σ 1) τ).continuous.comp
            ((continuous_pi fun j => continuous_apply (w⁻¹ j)).comp hzt_cont)).continuousAt
      induction (Finset.univ : Finset (PermN N)) using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert σ S hσ ihS =>
        simp_rw [Finset.sum_insert hσ]
        exact (hterm_c σ).add ihS
    exact hr_cont.mul hphiB_cont
  have ht0 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hlim1 := hcont_lhs.tendsto.comp ht0
  have hlim2 := hcont_rhs.tendsto.comp ht0
  have heq_n : ∀ n : ℕ, yangPhiPoly a x (zt (δ / ((n : ℝ) + 2))) v τ =
      ratio (zt (δ / ((n : ℝ) + 2))) *
        yangPhiPoly a x (fun j => zt (δ / ((n : ℝ) + 2)) (w⁻¹ j)) (B (zt (δ / ((n : ℝ) + 2))) v) τ := fun n =>
    hzt_eq _ (by positivity) (by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; nlinarith)
  have h0eq := tendsto_nhds_unique hlim1 (hlim2.congr fun n => (heq_n n).symm)
  rw [hzt0] at h0eq
  rw [h0eq, hvan_contig (B z v) (hB_phys σ₀ z v hv)]
  simp

end MaYang.YangContourBase
