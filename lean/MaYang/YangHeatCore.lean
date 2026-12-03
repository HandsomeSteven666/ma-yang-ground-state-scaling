import MaYang.YangContourBase
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! Core analytic properties of the Bethe-Yang heat flow `yangHeatVec`:
1. Weyl chamber partition `permChamber`, `vecOfScalar`, `unfoldCont`, `integral_eq_sum_chamber`;
2. Time and spatial derivatives (`yangHeatDt`, `yangHeatDx`, `yangHeatDxx`), exact heat PDE,
   wall continuity (`yangHeatVec_wall_continuity`), and wall jump (`yangHeatVec_wall_jump`);
3. Polynomial-weighted 2N-step contour shift and Gaussian spatial decay via `c_r = x_{π⁻¹ r}/t + 2a r`;
4. Self-contained Plancherel `L²` inequality on `ℝ^N` via Gaussian damping;
5. Initial-data convergence `‖yangHeatVec a t (vecOfScalar Ψ) - vecOfScalar Ψ‖_{L²(C_+)} → 0` as `t ↓ 0`. -/

open Set MeasureTheory Filter Function Complex
open scoped BigOperators Topology

namespace MaYang.YangHeatCore

open PhysicalSpin CanonicalBulkMinority YangMatrix YangBetheKernel ContourShift1D YangContourBase

/-! ### Part 1: Weyl chambers, `vecOfScalar`, `unfoldCont`, and chamber integration -/

/-- Lift a scalar wavefunction `Ψ : (Fin N → ℝ) → ℂ` to a chamber vector `StateVec N`. -/
def vecOfScalar {N : ℕ} (Ψ : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) : StateVec N :=
  fun τ => Ψ (fun p => x (τ⁻¹ p))

theorem vecOfScalar_continuous {N : ℕ} {Ψ : (Fin N → ℝ) → ℂ} (hΨ : Continuous Ψ) (τ : PermN N) :
    Continuous fun x => vecOfScalar Ψ x τ :=
  hΨ.comp (continuous_pi fun p => continuous_apply (τ⁻¹ p))

theorem vecOfScalar_hasCompactSupport {N : ℕ} {Ψ : (Fin N → ℝ) → ℂ}
    (hΨ : HasCompactSupport Ψ) (τ : PermN N) :
    HasCompactSupport fun x => vecOfScalar Ψ x τ := by
  let e : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) :=
    { toFun := fun x p => x (τ⁻¹ p)
      invFun := fun y j => y (τ j)
      left_inv := fun x => funext fun j => by simp
      right_inv := fun y => funext fun p => by simp
      continuous_toFun := continuous_pi fun p => continuous_apply (τ⁻¹ p)
      continuous_invFun := continuous_pi fun j => continuous_apply (τ j) }
  exact hΨ.comp_homeomorph e

theorem vecOfScalar_mem_Vphys {N : ℕ} {σ₀ : Configuration N} {Ψ : (Fin N → ℝ) → ℂ}
    (hanti : CanonicalBoxLowerLift.blockAntisym σ₀ Ψ) (x : Fin N → ℝ) :
    vecOfScalar Ψ x ∈ Vphys σ₀ := by
  intro p q hpq hσ τ
  unfold vecOfScalar
  have heq : (fun r => x ((Equiv.swap p q * τ)⁻¹ r)) =
      FermionicSector.permCoordinates (Equiv.swap p q) (fun r => x (τ⁻¹ r)) := by
    funext r
    rw [FermionicSector.permCoordinates_apply]
    simp [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv]
  rw [heq]
  exact hanti p q hpq hσ (fun r => x (τ⁻¹ r))

/-- Permuted Weyl chamber `permChamber τ = {y | y ∘ τ ∈ chamber N}`. -/
def permChamber {N : ℕ} (τ : PermN N) : Set (Fin N → ℝ) :=
  {y | (fun j => y (τ j)) ∈ chamber N}

theorem isOpen_permChamber {N : ℕ} (τ : PermN N) : IsOpen (permChamber τ) :=
  (isOpen_chamber N).preimage (continuous_pi fun j => continuous_apply (τ j))

theorem measurableSet_permChamber {N : ℕ} (τ : PermN N) : MeasurableSet (permChamber τ) :=
  (isOpen_permChamber τ).measurableSet

/-- Set of points with pairwise distinct coordinates. -/
def distinctSet (N : ℕ) : Set (Fin N → ℝ) :=
  {y | ∀ p q : Fin N, p ≠ q → y p ≠ y q}

theorem permChamber_disjoint {N : ℕ} {τ₁ τ₂ : PermN N} (hne : τ₁ ≠ τ₂) :
    Disjoint (permChamber τ₁) (permChamber τ₂) := by
  rw [Set.disjoint_left]
  intro y h1 h2
  apply hne
  have hanti1 : StrictAnti (y ∘ τ₁) := fun i j hij => h1 i j hij
  have hanti2 : StrictAnti (y ∘ τ₂) := fun i j hij => h2 i j hij
  have heq : y ∘ τ₁ = y ∘ τ₂ := Tuple.unique_antitone hanti1.antitone hanti2.antitone
  have hinj : Function.Injective y := by
    have h1i : Function.Injective (y ∘ τ₁) := hanti1.injective
    intro a b hab
    have := h1i (show (y ∘ τ₁) (τ₁⁻¹ a) = (y ∘ τ₁) (τ₁⁻¹ b) by simpa using hab)
    simpa using congrArg τ₁ this
  exact Equiv.ext fun j => hinj (congrFun heq j)

theorem iUnion_permChamber (N : ℕ) : (⋃ τ : PermN N, permChamber τ) = distinctSet N := by
  ext y
  simp only [mem_iUnion, permChamber, distinctSet, mem_setOf_eq]
  constructor
  · rintro ⟨τ, hτ⟩ p q hpq heq
    have hne : τ⁻¹ p ≠ τ⁻¹ q := fun h => hpq (τ⁻¹.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hτ (τ⁻¹ p) (τ⁻¹ q) hlt; simp [heq] at this
    · have := hτ (τ⁻¹ q) (τ⁻¹ p) hgt; simp [heq] at this
  · intro hdist
    let τ : PermN N := Tuple.sort (fun i => -y i)
    refine ⟨τ, fun i j hij => ?_⟩
    have hmono := Tuple.monotone_sort (fun i => -y i) hij.le
    have hle : y (τ j) ≤ y (τ i) := by
      change -y (τ i) ≤ -y (τ j) at hmono; linarith
    have hne : y (τ j) ≠ y (τ i) := hdist (τ j) (τ i) (fun h => hij.ne' (τ.injective h))
    exact lt_of_le_of_ne hle hne

theorem volume_compl_distinctSet (N : ℕ) : volume (distinctSet N)ᶜ = 0 := by
  have hsub : (distinctSet N)ᶜ ⊆ ⋃ p : Fin N × Fin N, if p.1 ≠ p.2 then {y : Fin N → ℝ | y p.1 = y p.2} else ∅ := by
    intro y hy
    simp only [mem_compl_iff, distinctSet, mem_setOf_eq, not_forall, not_not] at hy
    obtain ⟨p, q, hpq, heq⟩ := hy
    exact mem_iUnion.mpr ⟨(p, q), by simp [hpq, heq]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p => ?_)
  split_ifs with hp
  · let S : Submodule ℝ (Fin N → ℝ) :=
      { carrier := {y | y p.1 = y p.2}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq, Pi.add_apply] at ha hb ⊢; rw [ha, hb]
        zero_mem' := rfl
        smul_mem' := fun c {a} ha => by
          simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha] }
    have hne : S ≠ ⊤ := by
      intro htop
      let v : Fin N → ℝ := Pi.single p.1 (1 : ℝ)
      have hmem : v ∈ S := by rw [htop]; trivial
      change v p.1 = v p.2 at hmem
      simp [v, Pi.single_eq_same, Pi.single_eq_of_ne hp.symm] at hmem
    exact Measure.addHaar_submodule volume S hne
  · simp

/-- Coordinate-permutation measurable equivalence `x ↦ (fun p => x (τ⁻¹ p))`. -/
noncomputable def coordPermEquiv {N : ℕ} (τ : PermN N) : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
  FermionicSector.permCoordinates τ

theorem coordPermEquiv_apply {N : ℕ} (τ : PermN N) (x : Fin N → ℝ) (p : Fin N) :
    coordPermEquiv τ x p = x (τ⁻¹ p) :=
  FermionicSector.permCoordinates_apply τ x p

theorem coordPermEquiv_symm_apply {N : ℕ} (τ : PermN N) (y : Fin N → ℝ) (j : Fin N) :
    (coordPermEquiv τ).symm y j = y (τ j) := by
  have h := coordPermEquiv_apply τ ((coordPermEquiv τ).symm y) (τ j)
  rw [MeasurableEquiv.apply_symm_apply, Equiv.Perm.inv_apply_self] at h
  exact h.symm

theorem volume_preserving_coordPerm {N : ℕ} (τ : PermN N) :
    MeasurePreserving (coordPermEquiv τ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ

/-- Unfolding a Lebesgue integral on `ℝ^N` into a sum over Weyl chambers. -/
theorem integral_eq_sum_chamber {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin N → ℝ) → E} (hF : Integrable F volume) :
    (∫ y : Fin N → ℝ, F y) = ∑ τ : PermN N, ∫ x in chamber N, F (fun p => x (τ⁻¹ p)) := by
  have h1 : (∫ y : Fin N → ℝ, F y) = ∫ y in distinctSet N, F y := by
    symm
    exact setIntegral_eq_integral_of_ae_compl_eq_zero
      (by
        filter_upwards [compl_mem_ae_iff.mpr (volume_compl_distinctSet N)] with y hy h
        simp only [compl_compl] at hy
        exact absurd hy h)
  have hU : distinctSet N = ⋃ τ ∈ (Finset.univ : Finset (PermN N)), permChamber τ := by
    rw [← iUnion_permChamber N]; simp
  rw [h1, hU, integral_finset_biUnion Finset.univ (fun τ _ => measurableSet_permChamber τ)
    (fun _ _ _ _ hne => permChamber_disjoint hne) (fun _ _ => hF.integrableOn)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hpre : coordPermEquiv τ ⁻¹' permChamber τ = chamber N := by
    ext x
    simp [permChamber, coordPermEquiv_apply]
  have hmp := volume_preserving_coordPerm τ
  have hres : MeasurePreserving (coordPermEquiv τ) (volume.restrict (chamber N))
      (volume.restrict (permChamber τ)) := by
    rw [← hpre]
    exact hmp.restrict_preimage (measurableSet_permChamber τ)
  rw [← hres.integral_comp' (g := F)]
  refine setIntegral_congr_fun (measurableSet_chamber N) fun x _ => ?_
  congr 1; funext p; exact coordPermEquiv_apply τ x p

/-- Canonical unfolding of a `StateVec N`-valued function to a scalar function on `ℝ^N`
using `Tuple.sort (-y)`. On `permChamber τ` this equals `u (y ∘ τ) τ`, and on simple walls
it matches both sides whenever `u` satisfies wall continuity. -/
noncomputable def unfoldCont {N : ℕ} (u : (Fin N → ℝ) → StateVec N) (y : Fin N → ℝ) : ℂ :=
  let τ : PermN N := Tuple.sort (fun i => -y i)
  u (fun j => y (τ j)) τ

theorem sort_neg_eq_of_mem_permChamber {N : ℕ} {τ : PermN N} {y : Fin N → ℝ}
    (hy : y ∈ permChamber τ) : Tuple.sort (fun i => -y i) = τ := by
  have hanti1 : StrictAnti (y ∘ τ) := fun i j hij => hy i j hij
  have hmono_s : Monotone ((fun i => -y i) ∘ Tuple.sort (fun i => -y i)) :=
    Tuple.monotone_sort (fun i => -y i)
  have hanti2 : Antitone (y ∘ Tuple.sort (fun i => -y i)) := fun i j hij => by
    have := hmono_s hij
    change -y ((Tuple.sort fun i => -y i) i) ≤ -y ((Tuple.sort fun i => -y i) j) at this
    change y ((Tuple.sort fun i => -y i) j) ≤ y ((Tuple.sort fun i => -y i) i)
    linarith
  have heq : y ∘ Tuple.sort (fun i => -y i) = y ∘ τ :=
    Tuple.unique_antitone hanti2 hanti1.antitone
  have hinj : Function.Injective y := by
    intro a b hab
    have := hanti1.injective (show (y ∘ τ) (τ⁻¹ a) = (y ∘ τ) (τ⁻¹ b) by simpa using hab)
    simpa using congrArg τ this
  exact Equiv.ext fun j => hinj (congrFun heq j)

theorem unfoldCont_eq_on_permChamber {N : ℕ} (u : (Fin N → ℝ) → StateVec N)
    {τ : PermN N} {y : Fin N → ℝ} (hy : y ∈ permChamber τ) :
    unfoldCont u y = u (fun j => y (τ j)) τ := by
  unfold unfoldCont
  rw [sort_neg_eq_of_mem_permChamber hy]

theorem unfoldCont_vecOfScalar {N : ℕ} (Ψ : (Fin N → ℝ) → ℂ) (y : Fin N → ℝ) :
    unfoldCont (vecOfScalar Ψ) y = Ψ y := by
  unfold unfoldCont vecOfScalar
  dsimp only
  congr 1; funext p; simp

theorem unfoldCont_eq_of_chamber {N : ℕ} (u : (Fin N → ℝ) → StateVec N)
    (τ : PermN N) {x : Fin N → ℝ} (hx : x ∈ chamber N) :
    unfoldCont u (fun p => x (τ⁻¹ p)) = u x τ := by
  have hmem : (fun p => x (τ⁻¹ p)) ∈ permChamber τ := by
    change (fun j => x (τ⁻¹ (τ j))) ∈ chamber N
    simpa only [Equiv.Perm.inv_apply_self] using hx
  rw [unfoldCont_eq_on_permChamber u hmem]
  simp only [Equiv.Perm.inv_apply_self]

/-! ### Part 2: Polynomial-weighted heat kernel terms, derivatives, PDE, and wall identities -/

/-- Canonical strictly separated contour `c₀ j = 2 a j`. -/
def canonContour (N : ℕ) (a : ℝ) : Fin N → ℝ :=
  fun j => 2 * a * (j.val : ℝ)

/-- Polynomial-weighted Bethe-Yang heat term on contour `c`. -/
noncomputable def yangHeatTermPoly {N : ℕ} (a t : ℝ) (c : Fin N → ℝ) (π : PermN N)
    (P : (Fin N → ℂ) → ℂ) (Ψ : (Fin N → ℝ) → StateVec N) (x : Fin N → ℝ) : StateVec N :=
  fun τ => ((2 * Real.pi : ℂ) ^ N)⁻¹ *
    ∫ k : Fin N → ℝ,
      P (contourPt c k) * planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
        (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)

/-- Time derivative of `yangHeatVec`: weight `-(1/2) ∑ z_r^2`. -/
noncomputable def yangHeatDt {N : ℕ} (a t : ℝ) (Ψ : (Fin N → ℝ) → StateVec N)
    (x : Fin N → ℝ) : StateVec N :=
  ∑ π : PermN N, yangHeatTermPoly a t (canonContour N a) π
    (fun z => -((1 / 2 : ℝ) : ℂ) * ∑ r : Fin N, (z r) ^ 2) Ψ x

/-- First spatial derivative `∂_j` of `yangHeatVec`: weight `i * z_{π j}`. -/
noncomputable def yangHeatDx {N : ℕ} (a t : ℝ) (Ψ : (Fin N → ℝ) → StateVec N)
    (x : Fin N → ℝ) (j : Fin N) : StateVec N :=
  ∑ π : PermN N, yangHeatTermPoly a t (canonContour N a) π
    (fun z => Complex.I * z (π j)) Ψ x

/-- Second spatial derivative `∂_j^2` of `yangHeatVec`: weight `-(z_{π j})^2`. -/
noncomputable def yangHeatDxx {N : ℕ} (a t : ℝ) (Ψ : (Fin N → ℝ) → StateVec N)
    (x : Fin N → ℝ) (j : Fin N) : StateVec N :=
  ∑ π : PermN N, yangHeatTermPoly a t (canonContour N a) π
    (fun z => -(z (π j)) ^ 2) Ψ x

/-- Helper: `(1 + u^2) * exp(-c * u^2) ≤ C * (1 + u^2)⁻¹` for `c > 0`. -/
lemma poly_exp_neg_sq_le {c : ℝ} (hc : 0 < c) :
    ∃ K ≥ 0, ∀ u : ℝ, (1 + u ^ 2) * Real.exp (-c * u ^ 2) ≤ K * (1 + u ^ 2)⁻¹ := by
  have h2 : 0 < c / 2 := half_pos hc
  have h1 := exp_neg_sq_le_inv_one_add_sq h2
  refine ⟨(max 1 ((c / 2)⁻¹)) ^ 2, sq_nonneg _, fun u => ?_⟩
  have hsq : Real.exp (-c * u ^ 2) = Real.exp (-(c / 2) * u ^ 2) * Real.exp (-(c / 2) * u ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [hsq]
  have ha := h1 u
  have hnn : 0 ≤ max 1 ((c / 2)⁻¹) := le_trans zero_le_one (le_max_left _ _)
  have hb : (1 + u ^ 2) * Real.exp (-(c / 2) * u ^ 2) ≤ max 1 ((c / 2)⁻¹) := by
    calc (1 + u ^ 2) * Real.exp (-(c / 2) * u ^ 2)
        ≤ (1 + u ^ 2) * (max 1 ((c / 2)⁻¹) * (1 + u ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left ha hpos.le
      _ = max 1 ((c / 2)⁻¹) * ((1 + u ^ 2) * (1 + u ^ 2)⁻¹) := by ring
      _ = max 1 ((c / 2)⁻¹) := by rw [mul_inv_cancel₀ hpos.ne', mul_one]
  calc (1 + u ^ 2) * (Real.exp (-(c / 2) * u ^ 2) * Real.exp (-(c / 2) * u ^ 2))
      = ((1 + u ^ 2) * Real.exp (-(c / 2) * u ^ 2)) * Real.exp (-(c / 2) * u ^ 2) := by ring
    _ ≤ max 1 ((c / 2)⁻¹) * (max 1 ((c / 2)⁻¹) * (1 + u ^ 2)⁻¹) :=
        mul_le_mul hb ha (Real.exp_pos _).le hnn
    _ = (max 1 ((c / 2)⁻¹)) ^ 2 * (1 + u ^ 2)⁻¹ := by ring

/-- Helper: `(1 + ∑ r, ‖z r‖^2) * exp(-c * ∑ r, (k r)^2)` dominated by `C * ∏ r, (1 + (k r)^2)⁻¹`. -/
lemma quad_gauss_dom {N : ℕ} {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ K ≥ 0, ∀ (k y : Fin N → ℝ), (∀ r, |y r| ≤ B) →
      (1 + ∑ r : Fin N, ‖(k r : ℂ) + (y r : ℂ) * Complex.I‖ ^ 2) *
        Real.exp (-c * ∑ r : Fin N, (k r) ^ 2) ≤
      K * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹ := by
  obtain ⟨K1, hK1_nn, hK1⟩ := poly_exp_neg_sq_le hc
  let K0 : ℝ := max 1 (c⁻¹)
  have hK0_nn : 0 ≤ K0 := le_trans zero_le_one (le_max_left _ _)
  let M : ℝ := (1 + 2 * B ^ 2) * (N : ℝ) + 1
  have hM_nn : 0 ≤ M := by positivity
  let K : ℝ := M * max K0 K1 ^ N
  refine ⟨K, by positivity, fun k y hy => ?_⟩
  have hnorm_le : ∀ r : Fin N, ‖(k r : ℂ) + (y r : ℂ) * Complex.I‖ ^ 2 ≤ (k r) ^ 2 + B ^ 2 := by
    intro r
    have hre : ((k r : ℂ) + (y r : ℂ) * Complex.I).re = k r := by simp
    have him : ((k r : ℂ) + (y r : ℂ) * Complex.I).im = y r := by simp
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hyr : (y r) ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp (hy r)]
    nlinarith
  have hsum_le : 1 + ∑ r : Fin N, ‖(k r : ℂ) + (y r : ℂ) * Complex.I‖ ^ 2 ≤
      (1 + (N : ℝ) * B ^ 2) + ∑ r : Fin N, (1 + (k r) ^ 2) := by
    calc 1 + ∑ r : Fin N, ‖(k r : ℂ) + (y r : ℂ) * Complex.I‖ ^ 2
        ≤ 1 + ∑ r : Fin N, ((k r) ^ 2 + B ^ 2) :=
          add_le_add_left (Finset.sum_le_sum fun r _ => hnorm_le r) 1
      _ = (1 + (N : ℝ) * B ^ 2) + ∑ r : Fin N, (k r) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (1 + (N : ℝ) * B ^ 2) + ∑ r : Fin N, (1 + (k r) ^ 2) :=
          add_le_add_left (Finset.sum_le_sum fun r _ => by linarith) _
  have hexp_prod : Real.exp (-c * ∑ r : Fin N, (k r) ^ 2) =
      ∏ r : Fin N, Real.exp (-c * (k r) ^ 2) := by
    rw [Finset.mul_sum, Real.exp_sum]
  have hterm0 : Real.exp (-c * ∑ r : Fin N, (k r) ^ 2) ≤
      max K0 K1 ^ N * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹ := by
    rw [hexp_prod]
    calc ∏ r : Fin N, Real.exp (-c * (k r) ^ 2)
        ≤ ∏ r : Fin N, (max K0 K1 * (1 + (k r) ^ 2)⁻¹) :=
          Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun r _ =>
            (exp_neg_sq_le_inv_one_add_sq hc (k r)).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity)))
      _ = max K0 K1 ^ N * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hterm_r : ∀ r : Fin N, (1 + (k r) ^ 2) * Real.exp (-c * ∑ s : Fin N, (k s) ^ 2) ≤
      max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹ := by
    intro r
    rw [hexp_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), ← mul_assoc]
    have h1 := (hK1 (k r)).trans
      (mul_le_mul_of_nonneg_right (le_max_right K0 K1) (inv_nonneg.mpr (by positivity)))
    have h2 : ∏ s ∈ Finset.univ.erase r, Real.exp (-c * (k s) ^ 2) ≤
        ∏ s ∈ Finset.univ.erase r, (max K0 K1 * (1 + (k s) ^ 2)⁻¹) :=
      Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun s _ =>
        (exp_neg_sq_le_inv_one_add_sq hc (k s)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity)))
    have hmul := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (mul_nonneg (le_trans hK0_nn (le_max_left _ _)) (inv_nonneg.mpr (by positivity)))
    refine hmul.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
    have hpe := Finset.mul_prod_erase Finset.univ (fun s => (1 + (k s) ^ 2)⁻¹) (Finset.mem_univ r)
    have hpow : max K0 K1 * max K0 K1 ^ (N - 1) = max K0 K1 ^ N := by
      cases N with
      | zero => exact r.elim0
      | succ m => simp [pow_succ, mul_comm]
    calc (max K0 K1 * (1 + (k r) ^ 2)⁻¹) * (max K0 K1 ^ (N - 1) * ∏ s ∈ Finset.univ.erase r, (1 + (k s) ^ 2)⁻¹)
        = (max K0 K1 * max K0 K1 ^ (N - 1)) * ((1 + (k r) ^ 2)⁻¹ * ∏ s ∈ Finset.univ.erase r, (1 + (k s) ^ 2)⁻¹) := by ring
      _ = max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹ := by rw [hpow, hpe]
  calc (1 + ∑ r : Fin N, ‖(k r : ℂ) + (y r : ℂ) * Complex.I‖ ^ 2) * Real.exp (-c * ∑ r : Fin N, (k r) ^ 2)
      ≤ ((1 + (N : ℝ) * B ^ 2) + ∑ r : Fin N, (1 + (k r) ^ 2)) * Real.exp (-c * ∑ r : Fin N, (k r) ^ 2) :=
        mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
    _ = (1 + (N : ℝ) * B ^ 2) * Real.exp (-c * ∑ r : Fin N, (k r) ^ 2) +
          ∑ r : Fin N, (1 + (k r) ^ 2) * Real.exp (-c * ∑ s : Fin N, (k s) ^ 2) := by
        rw [add_mul, Finset.sum_mul]
    _ ≤ (1 + (N : ℝ) * B ^ 2) * (max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹) +
          ∑ _r : Fin N, (max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm0 (by positivity))
          (Finset.sum_le_sum fun r _ => hterm_r r)
    _ = (1 + (N : ℝ) * B ^ 2 + (N : ℝ)) * (max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ M * (max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg (le_trans hK0_nn (le_max_left _ _)) _)
          (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (by positivity)))
        dsimp [M]; nlinarith [Nat.cast_nonneg (α := ℝ) N, sq_nonneg B]
    _ = K * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹ := by dsimp [K]; ring

/-- Helper: product of `N` 1D integrable functions is integrable on `Fin N → ℝ`. -/
lemma integrable_fin_prod {N : ℕ} (f : Fin N → ℝ → ℝ) (hf : ∀ j : Fin N, Integrable (f j) volume) :
    Integrable (fun k : Fin N → ℝ => ∏ j : Fin N, f j (k j)) volume := by
  induction N with
  | zero =>
    haveI : Unique (Fin 0 → ℝ) := inferInstance
    exact Integrable.of_finite
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j))
        (volume.prod volume) :=
      (hf 0).mul_prod (ih (fun j => f j.succ) (fun j => hf j.succ))
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod
    refine hcomp.congr (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
    rfl

/-- Elementary Cauchy-Schwarz on finite sums: `(∑_{i ∈ s} f i)² ≤ s.card * ∑_{i ∈ s} (f i)²`. -/
lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hterm : ∀ i j, (f i - f j) ^ 2 = (f i) ^ 2 + (f j) ^ 2 - 2 * (f i * f j) := fun i j => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

/-- Helper: `∏ r : Fin N, (1 + (k r)^2)⁻¹` is integrable on `Fin N → ℝ`. -/
lemma integrable_prod_inv_one_add_sq (N : ℕ) :
    Integrable (fun k : Fin N → ℝ => ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹) volume :=
  integrable_fin_prod (fun (_ : Fin N) (u : ℝ) => (1 + u ^ 2)⁻¹)
    (fun _ => ContourShift1D.integrable_inv_one_add_sq)

/-- Helper: `planeWave` norm bound. -/
lemma planeWave_norm_eq {N : ℕ} (x : Fin N → ℝ) (π : PermN N) (z : Fin N → ℂ) :
    ‖planeWave x π z‖ = Real.exp (-∑ j : Fin N, (z (π j)).im * x j) := by
  unfold planeWave
  rw [Complex.norm_exp]
  congr 1
  simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, Complex.im_sum, mul_im,
    ofReal_im, mul_zero, ofReal_re, add_zero, zero_add]

/-- Helper: `chamberFT Ψ (contourPt c k) σ` is continuous in `k`. -/
lemma continuous_chamberFT_contourPt {N : ℕ} {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) (c : Fin N → ℝ) (σ : PermN N) :
    Continuous fun k : Fin N → ℝ => chamberFT Ψ (contourPt c k) σ := by
  obtain ⟨R, M, hR_nn, hM_nn, hM_le, hR_supp, _⟩ := chamberFT_bound hcont hcomp
  let box : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N => Icc (-R) R
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hvol_fin : volume box < ⊤ := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
  have hpt_cont : Continuous fun k : Fin N → ℝ => contourPt c k :=
    continuous_pi fun r => (Complex.continuous_ofReal.comp (continuous_apply r)).add continuous_const
  let B0 : ℝ := M * Real.exp (R * ∑ r : Fin N, |c r|)
  refine MeasureTheory.continuous_of_dominated (bound := box.indicator fun _ => B0) ?_ ?_ ?_ ?_
  · intro k
    refine (Continuous.mul ?_ (hcont σ)).aestronglyMeasurable
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finset_sum _ fun r _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply r))))
  · intro k
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ box
    · rw [Set.indicator_of_mem hy, norm_mul, Complex.norm_exp]
      have hre : (-Complex.I * ∑ r : Fin N, contourPt c k r * (y r : ℂ)).re =
          ∑ r : Fin N, c r * y r := by
        simp [contourPt, Complex.im_sum, mul_im, ofReal_im, ofReal_re]
      rw [hre]
      have hsum : ∑ r : Fin N, c r * y r ≤ R * ∑ r : Fin N, |c r| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        have hyr : |y r| ≤ R := abs_le.mpr (hy r (Set.mem_univ r))
        calc c r * y r ≤ |c r * y r| := le_abs_self _
          _ = |c r| * |y r| := abs_mul _ _
          _ ≤ |c r| * R := mul_le_mul_of_nonneg_left hyr (abs_nonneg _)
          _ = R * |c r| := mul_comm _ _
      have hM' : ‖Ψ y σ‖ ≤ M := hM_le y (fun r => abs_le.mpr (hy r (Set.mem_univ r))) σ
      calc Real.exp (∑ r : Fin N, c r * y r) * ‖Ψ y σ‖
          ≤ Real.exp (R * ∑ r : Fin N, |c r|) * M :=
            mul_le_mul (Real.exp_le_exp.mpr hsum) hM' (norm_nonneg _) (Real.exp_pos _).le
        _ = B0 := by dsimp [B0]; ring
    · rw [Set.indicator_of_not_mem hy]
      have hψ0 : Ψ y σ = 0 := by
        by_cases h0 : Ψ y σ = 0
        · exact h0
        · exfalso; exact hy fun r _ => abs_le.mp (hR_supp y σ h0 r)
      simp [hψ0]
  · exact ((integrableOn_const.mpr (Or.inr hvol_fin)).integrable_indicator hbox_meas).restrict
  · refine Eventually.of_forall fun y => ?_
    refine Continuous.mul ?_ continuous_const
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finset_sum _ fun r _ => ((continuous_apply r).comp hpt_cont).mul continuous_const))

lemma permYangDen_differentiable {N : ℕ} (a : ℝ) (π : PermN N) :
    Differentiable ℂ (permYangDen a π) := by
  unfold permYangDen
  have hgen : ∀ s : Finset (Fin N × Fin N),
      Differentiable ℂ (fun z : Fin N → ℂ => ∏ p ∈ s, yangDen a (z p.1 - z p.2)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using differentiable_const (1 : ℂ)
    | cons p s hps ih =>
      have hrew : (fun z : Fin N → ℂ => ∏ q ∈ Finset.cons p s hps, yangDen a (z q.1 - z q.2)) =
          fun z => yangDen a (z p.1 - z p.2) * ∏ q ∈ s, yangDen a (z q.1 - z q.2) := by
        funext z; exact Finset.prod_cons hps
      rw [hrew]
      exact ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) p.1).differentiable).sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) p.2).differentiable)).add
        (differentiable_const _)).mul ih
  exact hgen (invPairs π)

/-- Helper: `k ↦ yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ` is continuous when
`c` is pole-free for `π`. -/
lemma continuous_yangA_chamberFT {N : ℕ} {a : ℝ} (π : PermN N)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    {c : Fin N → ℝ} (hc : ContourPoleFreeFor a π c) (τ : PermN N) :
    Continuous fun k : Fin N → ℝ => yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ := by
  have hpt_cont : Continuous fun k : Fin N → ℝ => contourPt c k :=
    continuous_pi fun r => (Complex.continuous_ofReal.comp (continuous_apply r)).add continuous_const
  have hden_ne : ∀ k : Fin N → ℝ, permYangDen a π (contourPt c k) ≠ 0 := by
    intro k
    unfold permYangDen
    rw [Finset.prod_ne_zero_iff]
    intro p hp h0
    have him := congrArg Complex.im h0
    simp only [yangDen, add_im, sub_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_im,
      ofReal_re, add_zero, zero_add, zero_im, contourPt] at him
    have := hc p hp
    linarith
  have heq : (fun k : Fin N → ℝ => yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ) =
      fun k => (permYangDen a π (contourPt c k))⁻¹ *
        ∑ σ : PermN N, chamberFT Ψ (contourPt c k) σ *
          yangANum a π (contourPt c k) (Pi.single σ (1 : ℂ)) τ := by
    funext k
    have h1 := congrArg (fun T : Module.End ℂ (StateVec N) => T (chamberFT Ψ (contourPt c k)) τ)
      (yangA_eq_inv_smul_num a π (contourPt c k))
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]; congr 1
    have hdecomp : chamberFT Ψ (contourPt c k) =
        ∑ σ : PermN N, chamberFT Ψ (contourPt c k) σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
      funext σ'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp, map_sum]
    simp [Finset.sum_apply, map_smul, smul_eq_mul]
  rw [heq]
  refine Continuous.mul (Continuous.inv₀ ?_ hden_ne) (continuous_finset_sum _ fun σ _ => Continuous.mul ?_ ?_)
  · exact (permYangDen_differentiable a π).continuous.comp hpt_cont
  · exact continuous_chamberFT_contourPt hcont hcomp c σ
  · exact (yangANum_differentiable a π (Pi.single σ (1 : ℂ)) τ).continuous.comp hpt_cont

/-- Uniform bound on `stateNorm (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)))`
when `c` has margin `δ > 0` from all inversion poles. -/
lemma stateNorm_yangA_chamberFT_le {N : ℕ} {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (π : PermN N) {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) :
    ∃ (R M : ℝ), 0 ≤ R ∧ 0 ≤ M ∧
      ∀ (c : Fin N → ℝ), (∀ p ∈ invPairs π, δ ≤ |(c p.1 - c p.2) + a|) →
      ∀ (k : Fin N → ℝ),
        stateNorm (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k))) ≤
          ((1 + 2 * a / δ) ^ (N * N) * ((Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M)) *
            Real.exp (R * ∑ r : Fin N, |c r|) := by
  obtain ⟨R, M, hR_nn, hM_nn, _, _, hFT⟩ := chamberFT_bound hcont hcomp
  refine ⟨R, M, hR_nn, hM_nn, fun c hc k => ?_⟩
  have hsep : ∀ p ∈ invPairs π, δ ≤ |(contourPt c k p.1 - contourPt c k p.2).im + a| := by
    intro p hp
    have him : (contourPt c k p.1 - contourPt c k p.2).im = c p.1 - c p.2 := by simp [contourPt]
    rw [him]; exact hc p hp
  have hA := stateNorm_yangA_le_of_sep a π hδ hsep (chamberFT Ψ (contourPt c k))
  rw [abs_of_pos ha] at hA
  have hFT' := hFT (contourPt c k)
  have him_sum : ∑ r : Fin N, |(contourPt c k r).im| = ∑ r : Fin N, |c r| := by
    refine Finset.sum_congr rfl fun r _ => by simp [contourPt]
  rw [him_sum] at hFT'
  calc stateNorm (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)))
      ≤ (1 + 2 * a / δ) ^ (N * N) * stateNorm (chamberFT Ψ (contourPt c k)) := hA
    _ ≤ (1 + 2 * a / δ) ^ (N * N) *
          (((Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M) * Real.exp (R * ∑ r : Fin N, |c r|)) :=
        mul_le_mul_of_nonneg_left hFT' (pow_nonneg (by positivity) _)
    _ = ((1 + 2 * a / δ) ^ (N * N) * ((Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M)) *
          Real.exp (R * ∑ r : Fin N, |c r|) := by ring

/-- Helper: `canonContour N a` has margin `a` for every inversion pair of every `π`. -/
lemma canonContour_sep {N : ℕ} {a : ℝ} (ha : 0 < a) (π : PermN N) :
    ∀ p ∈ invPairs π, a ≤ |(canonContour N a p.1 - canonContour N a p.2) + a| := by
  intro p hp
  have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hdiff : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hlt
  have hneg : canonContour N a p.1 - canonContour N a p.2 + a ≤ -a := by
    unfold canonContour; nlinarith
  rw [abs_of_neg (by linarith)]; linarith

lemma canonContour_poleFree {N : ℕ} {a : ℝ} (ha : 0 < a) (π : PermN N) :
    ContourPoleFreeFor a π (canonContour N a) := by
  intro p hp
  have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hdiff : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hlt
  unfold canonContour; nlinarith

/-- Helper: `‖yangHeatTermPoly‖` integrand is integrable on any pole-free contour `c` for any
continuous `P` with quadratic growth `‖P z‖ ≤ C * (1 + ∑ ‖z r‖^2)`. -/
lemma integrable_yangHeatTermPoly {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {c : Fin N → ℝ} (π : PermN N) (hc : ContourPoleFreeFor a π c)
    {P : (Fin N → ℂ) → ℂ} (hP_cont : Continuous P)
    {CP : ℝ} (hP_le : ∀ z, ‖P z‖ ≤ CP * (1 + ∑ r : Fin N, ‖z r‖ ^ 2))
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (τ : PermN N) :
    Integrable (fun k : Fin N → ℝ =>
      P (contourPt c k) * planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
        (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)) volume := by
  -- Margin δ > 0 on the finite set `invPairs π`
  have hδ_ex : ∃ δ > 0, ∀ p ∈ invPairs π, δ ≤ |(c p.1 - c p.2) + a| := by
    by_cases hemp : (invPairs π).Nonempty
    · let δ := (invPairs π).inf' hemp (fun p => -(c p.1 - c p.2 + a))
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hemp).mpr fun p hp => by linarith [hc p hp]
      refine ⟨δ, hδ_pos, fun p hp => ?_⟩
      have hle : δ ≤ -(c p.1 - c p.2 + a) := Finset.inf'_le _ hp
      rw [abs_of_neg (by linarith)]; linarith
    · exact ⟨1, zero_lt_one, fun p hp => absurd ⟨p, hp⟩ hemp⟩
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hδ_ex
  obtain ⟨R, M, hR_nn, hM_nn, hA_le⟩ := stateNorm_yangA_chamberFT_le ha hδ_pos π hcont hcomp
  cases N with
  | zero =>
    haveI : Unique (Fin 0 → ℝ) := inferInstance
    exact Integrable.of_finite
  | succ m =>
    let B' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (m + 1) => |c r|)
    have hB'_nn : 0 ≤ B' := (abs_nonneg (c 0)).trans (Finset.le_sup' (fun r => |c r|) (Finset.mem_univ 0))
    obtain ⟨Kq, hKq_nn, hKq⟩ := quad_gauss_dom (N := m + 1) (half_pos ht) hB'_nn
    have hpt_cont : Continuous fun k : Fin (m + 1) → ℝ => contourPt c k :=
      continuous_pi fun r => (Complex.continuous_ofReal.comp (continuous_apply r)).add continuous_const
    have hcont_all : Continuous fun k : Fin (m + 1) → ℝ =>
        P (contourPt c k) * planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
          (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ) := by
      refine (((hP_cont.comp hpt_cont).mul ?_).mul ?_).mul (continuous_yangA_chamberFT π hcont hcomp hc τ)
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun j _ => ((continuous_apply (π j)).comp hpt_cont).mul continuous_const))
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun j _ => ((continuous_apply j).comp hpt_cont).pow 2))
    let C_pw : ℝ := Real.exp (-∑ j : Fin (m + 1), c (π j) * x j)
    let C_g : ℝ := Real.exp ((t / 2) * ∑ r : Fin (m + 1), (c r) ^ 2)
    let C_A : ℝ := ((1 + 2 * a / δ) ^ ((m + 1) * (m + 1)) *
      ((Fintype.card (PermN (m + 1)) : ℝ) * (2 * R) ^ (m + 1) * M)) * Real.exp (R * ∑ r : Fin (m + 1), |c r|)
    refine ((integrable_prod_inv_one_add_sq (m + 1)).const_mul (max CP 0 * C_pw * C_g * C_A * Kq)).mono'
      hcont_all.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    have h1 : ‖P (contourPt c k)‖ ≤ max CP 0 * (1 + ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2) :=
      (hP_le (contourPt c k)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 : ‖planeWave x π (contourPt c k)‖ = C_pw := by
      rw [planeWave_norm_eq]; simp [C_pw, contourPt]
    have h3 : ‖gaussFactor t (contourPt c k)‖ = C_g * Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) := by
      rw [gaussFactor_norm]
      have hre_im : ∀ r : Fin (m + 1), (contourPt c k r).re ^ 2 - (contourPt c k r).im ^ 2 = (k r) ^ 2 - (c r) ^ 2 := by
        intro r; simp [contourPt]
      simp_rw [hre_im, Finset.sum_sub_distrib]
      have hsub : -(t / 2) * ((∑ r : Fin (m + 1), (k r) ^ 2) - ∑ r : Fin (m + 1), (c r) ^ 2) =
          (t / 2) * ∑ r : Fin (m + 1), (c r) ^ 2 + (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) := by ring
      rw [hsub, Real.exp_add]
    have h4 : ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ ≤ C_A :=
      (Finset.single_le_sum (f := fun σ => ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) σ‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans (hA_le c hδ_sep k)
    have h5 := hKq k c (fun r => Finset.le_sup' (fun s => |c s|) (Finset.mem_univ r))
    have hpt_norm : ‖P (contourPt c k) * planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
          (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)‖ =
        ‖P (contourPt c k)‖ * ‖planeWave x π (contourPt c k)‖ * ‖gaussFactor t (contourPt c k)‖ *
          ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ := by
      simp only [norm_mul]
    rw [hpt_norm]
    have hnn1 : 0 ≤ C_pw := (Real.exp_pos _).le
    have hnn_g : 0 ≤ C_g := (Real.exp_pos _).le
    have hnn_A : 0 ≤ C_A := le_trans (norm_nonneg _) h4
    have hnn2 : 0 ≤ C_g * Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) :=
      mul_nonneg hnn_g (Real.exp_pos _).le
    have hnnP : 0 ≤ max CP 0 * (1 + ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2) :=
      mul_nonneg (le_max_right _ _) (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hnn_pref : 0 ≤ max CP 0 * C_pw * C_g * C_A :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) hnn1) hnn_g) hnn_A
    calc ‖P (contourPt c k)‖ * ‖planeWave x π (contourPt c k)‖ * ‖gaussFactor t (contourPt c k)‖ *
            ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖
        ≤ (max CP 0 * (1 + ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2)) * C_pw *
            (C_g * Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2)) * C_A := by
          rw [h2, h3]
          have ha1 := mul_le_mul_of_nonneg_right h1 hnn1
          have ha2 := mul_le_mul_of_nonneg_right ha1 hnn2
          exact mul_le_mul ha2 h4 (norm_nonneg _) (mul_nonneg (mul_nonneg hnnP hnn1) hnn2)
      _ = (max CP 0 * C_pw * C_g * C_A) *
            ((1 + ∑ r : Fin (m + 1), ‖(k r : ℂ) + (c r : ℂ) * Complex.I‖ ^ 2) *
              Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2)) := by
          simp only [contourPt]; ring
      _ ≤ (max CP 0 * C_pw * C_g * C_A) * (Kq * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h5 hnn_pref
      _ = (max CP 0 * C_pw * C_g * C_A * Kq) * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹ := by ring

/-- Time derivative of `yangHeatVec` for `t > 0`. -/
theorem hasDerivAt_yangHeatVec_t {N : ℕ} {a t₀ : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (τ : PermN N) :
    HasDerivAt (fun t => yangHeatVec a t Ψ x τ) (yangHeatDt a t₀ Ψ x τ) t₀ := by
  unfold yangHeatVec yangHeatVecOn yangHeatDt
  simp only [Finset.sum_apply]
  refine HasDerivAt.sum fun π _ => ?_
  unfold yangHeatTerm yangHeatTermPoly
  refine HasDerivAt.const_mul _ ?_
  cases N with
  | zero =>
    haveI : Unique (Fin 0 → ℝ) := inferInstance
    simp only [MeasureTheory.integral_of_isEmpty, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero, Complex.exp_zero, mul_one, one_mul, planeWave, gaussFactor]
    have hconst : (fun _ : ℝ => ∫ k : Fin 0 → ℝ, yangA a π (contourPt (canonContour 0 a) k)
        (chamberFT Ψ (contourPt (canonContour 0 a) k)) τ) = fun _ => _ := rfl
    simpa [hasDerivAt_const] using hasDerivAt_const t₀ (∫ k : Fin 0 → ℝ,
      yangA a π (contourPt (canonContour 0 a) k) (chamberFT Ψ (contourPt (canonContour 0 a) k)) τ)
  | succ m =>
    let c := canonContour (m + 1) a
    let ε : ℝ := t₀ / 2
    have hε : 0 < ε := half_pos ht₀
    let F : ℝ → (Fin (m + 1) → ℝ) → ℂ := fun t k =>
      planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
        (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)
    let F' : ℝ → (Fin (m + 1) → ℝ) → ℂ := fun t k =>
      (-((1 / 2 : ℝ) : ℂ) * ∑ r : Fin (m + 1), (contourPt c k r) ^ 2) *
        planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
        (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)
    have hderiv_pt : ∀ (k : Fin (m + 1) → ℝ) (t : ℝ), HasDerivAt (fun s => F s k) (F' t k) t := by
      intro k t
      have hg : HasDerivAt (fun s : ℝ => gaussFactor s (contourPt c k))
          ((-((1 / 2 : ℝ) : ℂ) * ∑ r : Fin (m + 1), (contourPt c k r) ^ 2) * gaussFactor t (contourPt c k)) t := by
        unfold gaussFactor
        have hlin : HasDerivAt (fun s : ℝ => -((s / 2 : ℝ) : ℂ) * ∑ r : Fin (m + 1), (contourPt c k r) ^ 2)
            (-((1 / 2 : ℝ) : ℂ) * ∑ r : Fin (m + 1), (contourPt c k r) ^ 2) t := by
          have hd : HasDerivAt (fun s : ℝ => ((s / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) t := by
            have := ((hasDerivAt_id t).div_const (2 : ℝ)).ofReal_comp
            simpa using this
          simpa using (hd.neg).mul_const (∑ r : Fin (m + 1), (contourPt c k r) ^ 2)
        simpa [mul_comm] using hlin.cexp
      have := (hg.const_mul (planeWave x π (contourPt c k))).mul_const
        (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)
      convert this using 1
      dsimp only [F']; ring
    -- Dominate `F' t k` uniformly on `t ∈ Metric.ball t₀ ε` (where `t₀ / 2 ≤ t ≤ 3 t₀ / 2`)
    obtain ⟨R, M, _, _, hA_le⟩ := stateNorm_yangA_chamberFT_le ha ha π hcont hcomp
    let B' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (m + 1) => |c r|)
    have hB'_nn : 0 ≤ B' := (abs_nonneg (c 0)).trans (Finset.le_sup' (fun r => |c r|) (Finset.mem_univ 0))
    obtain ⟨Kq, hKq_nn, hKq⟩ := quad_gauss_dom (N := m + 1) (c := t₀ / 4) (by positivity) hB'_nn
    let C_pw : ℝ := Real.exp (-∑ j : Fin (m + 1), c (π j) * x j)
    let C_g : ℝ := Real.exp ((3 * t₀ / 4) * ∑ r : Fin (m + 1), (c r) ^ 2)
    let C_A : ℝ := ((1 + 2 * a / a) ^ ((m + 1) * (m + 1)) *
      ((Fintype.card (PermN (m + 1)) : ℝ) * (2 * R) ^ (m + 1) * M)) * Real.exp (R * ∑ r : Fin (m + 1), |c r|)
    let bound : (Fin (m + 1) → ℝ) → ℝ := fun k => ((1 / 2) * C_pw * C_g * C_A * Kq) * ∏ r, (1 + (k r) ^ 2)⁻¹
    have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t => by
      have hpt_cont : Continuous fun k : Fin (m + 1) → ℝ => contourPt c k :=
        continuous_pi fun r => (Complex.continuous_ofReal.comp (continuous_apply r)).add continuous_const
      refine ((Continuous.mul ?_ ?_).mul (continuous_yangA_chamberFT π hcont hcomp (canonContour_poleFree ha π) τ)).aestronglyMeasurable
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun j _ => ((continuous_apply (π j)).comp hpt_cont).mul continuous_const))
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun j _ => ((continuous_apply j).comp hpt_cont).pow 2))
    have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
      have hpt_cont : Continuous fun k : Fin (m + 1) → ℝ => contourPt c k :=
        continuous_pi fun r => (Complex.continuous_ofReal.comp (continuous_apply r)).add continuous_const
      refine (((Continuous.mul (continuous_const.mul (continuous_finset_sum _ fun r _ =>
        ((continuous_apply r).comp hpt_cont).pow 2)) ?_).mul ?_).mul
        (continuous_yangA_chamberFT π hcont hcomp (canonContour_poleFree ha π) τ)).aestronglyMeasurable
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun j _ => ((continuous_apply (π j)).comp hpt_cont).mul continuous_const))
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun j _ => ((continuous_apply j).comp hpt_cont).pow 2))
    have hF_int : Integrable (F t₀) volume := by
      have := integrable_yangHeatTermPoly ha ht₀ π (canonContour_poleFree ha π) (P := fun _ => 1)
        continuous_const (CP := 1) (fun z => by simp; positivity) hcont hcomp x τ
      simpa [F] using this
    have hbound_int : Integrable bound volume :=
      (integrable_prod_inv_one_add_sq (m + 1)).const_mul _
    have hF'_dom : ∀ᵐ k ∂volume, ∀ t ∈ Metric.ball t₀ ε, ‖F' t k‖ ≤ bound k := by
      refine Eventually.of_forall fun k t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have ht_lo : t₀ / 2 ≤ t := by dsimp [ε] at ht; linarith
      have ht_hi : t ≤ 3 * t₀ / 2 := by dsimp [ε] at ht; linarith
      dsimp only [F', bound]
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hP : ‖∑ r : Fin (m + 1), (contourPt c k r) ^ 2‖ ≤
          1 + ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2 := by
        calc ‖∑ r : Fin (m + 1), (contourPt c k r) ^ 2‖
            ≤ ∑ r : Fin (m + 1), ‖(contourPt c k r) ^ 2‖ := norm_sum_le _ _
          _ = ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2 := by simp [norm_pow]
          _ ≤ 1 + ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2 := by linarith
      have h2 : ‖planeWave x π (contourPt c k)‖ = C_pw := by
        rw [planeWave_norm_eq]; simp [C_pw, contourPt]
      have h3 : ‖gaussFactor t (contourPt c k)‖ ≤ C_g * Real.exp (-(t₀ / 4) * ∑ r : Fin (m + 1), (k r) ^ 2) := by
        rw [gaussFactor_norm]
        have hre_im : ∀ r : Fin (m + 1), (contourPt c k r).re ^ 2 - (contourPt c k r).im ^ 2 = (k r) ^ 2 - (c r) ^ 2 := by
          intro r; simp [contourPt]
        simp_rw [hre_im, Finset.sum_sub_distrib]
        have hsub : -(t / 2) * ((∑ r : Fin (m + 1), (k r) ^ 2) - ∑ r : Fin (m + 1), (c r) ^ 2) =
            (t / 2) * ∑ r : Fin (m + 1), (c r) ^ 2 + (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) := by ring
        rw [hsub, Real.exp_add]
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        · exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h4 : ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ ≤ C_A :=
        (Finset.single_le_sum (f := fun σ => ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) σ‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans (hA_le c (canonContour_sep ha π) k)
      have h5 := hKq k c (fun r => Finset.le_sup' (fun s => |c s|) (Finset.mem_univ r))
      have hC_pw_nn : 0 ≤ C_pw := (Real.exp_pos _).le
      have hC_g_nn : 0 ≤ C_g := (Real.exp_pos _).le
      have hC_A_nn : 0 ≤ C_A := le_trans (norm_nonneg _) h4
      have hnn_P : 0 ≤ (1 / 2 : ℝ) * (1 + ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2) :=
        mul_nonneg (by norm_num) (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hnn_g3 : 0 ≤ C_g * Real.exp (-(t₀ / 4) * ∑ r : Fin (m + 1), (k r) ^ 2) :=
        mul_nonneg hC_g_nn (Real.exp_pos _).le
      have hnn_pref : 0 ≤ (1 / 2 : ℝ) * C_pw * C_g * C_A :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_pw_nn) hC_g_nn) hC_A_nn
      calc (1 / 2) * ‖∑ r : Fin (m + 1), (contourPt c k r) ^ 2‖ * ‖planeWave x π (contourPt c k)‖ *
              ‖gaussFactor t (contourPt c k)‖ * ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖
          ≤ (1 / 2) * (1 + ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2) * C_pw *
              (C_g * Real.exp (-(t₀ / 4) * ∑ r : Fin (m + 1), (k r) ^ 2)) * C_A := by
            rw [h2]
            have ha1 := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 2)
            have ha2 := mul_le_mul_of_nonneg_right ha1 hC_pw_nn
            have ha3 := mul_le_mul ha2 h3 (norm_nonneg _) (mul_nonneg hnn_P hC_pw_nn)
            exact mul_le_mul ha3 h4 (norm_nonneg _) (mul_nonneg (mul_nonneg hnn_P hC_pw_nn) hnn_g3)
        _ = ((1 / 2) * C_pw * C_g * C_A) *
              ((1 + ∑ r : Fin (m + 1), ‖(k r : ℂ) + (c r : ℂ) * Complex.I‖ ^ 2) *
                Real.exp (-(t₀ / 4) * ∑ r : Fin (m + 1), (k r) ^ 2)) := by
            simp only [contourPt]; ring
        _ ≤ ((1 / 2) * C_pw * C_g * C_A) * (Kq * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h5 hnn_pref
        _ = ((1 / 2) * C_pw * C_g * C_A * Kq) * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹ := by ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
      (Eventually.of_forall hF_meas) hF_int hF'_meas hF'_dom hbound_int
      (Eventually.of_forall fun k t _ => hderiv_pt k t)).2

/-- Generic coordinate derivative `∂_j` of `yangHeatTermPoly` on `canonContour`. -/
theorem hasDerivAt_yangHeatTermPoly_coord {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (π : PermN N) {P : (Fin N → ℂ) → ℂ} (hP_cont : Continuous P)
    {CP : ℝ} (hP_le : ∀ z, ‖P z‖ ≤ CP * (1 + ∑ r : Fin N, ‖z r‖))
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (j : Fin N) (τ : PermN N) :
    HasDerivAt (fun s : ℝ => yangHeatTermPoly a t (canonContour N a) π P Ψ (Function.update x j s) τ)
      (yangHeatTermPoly a t (canonContour N a) π (fun z => (Complex.I * z (π j)) * P z) Ψ x τ) (x j) := by
  unfold yangHeatTermPoly
  refine HasDerivAt.const_mul _ ?_
  cases N with
  | zero => exact j.elim0
  | succ m =>
    let c := canonContour (m + 1) a
    let F : ℝ → (Fin (m + 1) → ℝ) → ℂ := fun s k =>
      P (contourPt c k) * planeWave (Function.update x j s) π (contourPt c k) *
        gaussFactor t (contourPt c k) * (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)
    let F' : ℝ → (Fin (m + 1) → ℝ) → ℂ := fun s k =>
      ((Complex.I * contourPt c k (π j)) * P (contourPt c k)) *
        planeWave (Function.update x j s) π (contourPt c k) *
        gaussFactor t (contourPt c k) * (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)
    have hderiv_pt : ∀ (k : Fin (m + 1) → ℝ) (s : ℝ), HasDerivAt (fun u => F u k) (F' s k) s := by
      intro k s
      have hpw : HasDerivAt (fun u : ℝ => planeWave (Function.update x j u) π (contourPt c k))
          ((Complex.I * contourPt c k (π j)) * planeWave (Function.update x j s) π (contourPt c k)) s := by
        unfold planeWave
        have hsum : HasDerivAt (fun u : ℝ => ∑ r : Fin (m + 1), contourPt c k (π r) * (Function.update x j u r : ℂ))
            (contourPt c k (π j)) s := by
          have hdecomp : (fun u : ℝ => ∑ r : Fin (m + 1), contourPt c k (π r) * (Function.update x j u r : ℂ)) =
              fun u : ℝ => contourPt c k (π j) * (u : ℂ) +
                ∑ r ∈ Finset.univ.erase j, contourPt c k (π r) * (x r : ℂ) := by
            funext u
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            simp only [Function.update_self]
            congr 1
            refine Finset.sum_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
          rw [hdecomp]
          simpa using (((hasDerivAt_id s).ofReal_comp).const_mul (contourPt c k (π j))).add_const
            (∑ r ∈ Finset.univ.erase j, contourPt c k (π r) * (x r : ℂ))
        simpa [mul_comm] using (hsum.const_mul Complex.I).cexp
      have := ((hpw.const_mul (P (contourPt c k))).mul_const (gaussFactor t (contourPt c k))).mul_const
        (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)
      convert this using 1
      dsimp only [F']; ring
    have hP_quad : ∀ z : Fin (m + 1) → ℂ, ‖P z‖ ≤ max CP 0 * (2 * ((m : ℝ) + 1) + 1) * (1 + ∑ r, ‖z r‖ ^ 2) := by
      intro z
      have hsum_le : 1 + ∑ r : Fin (m + 1), ‖z r‖ ≤ ((m : ℝ) + 2) * (1 + ∑ r : Fin (m + 1), ‖z r‖ ^ 2) := by
        have h1 : ∀ r : Fin (m + 1), ‖z r‖ ≤ 1 + ‖z r‖ ^ 2 := fun r => by nlinarith [norm_nonneg (z r)]
        have h2 : ∑ r : Fin (m + 1), ‖z r‖ ≤ ((m : ℝ) + 1) + ∑ r : Fin (m + 1), ‖z r‖ ^ 2 := by
          calc ∑ r : Fin (m + 1), ‖z r‖ ≤ ∑ r : Fin (m + 1), (1 + ‖z r‖ ^ 2) :=
                Finset.sum_le_sum fun r _ => h1 r
            _ = ((m : ℝ) + 1) + ∑ r : Fin (m + 1), ‖z r‖ ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
        have h3 : (0 : ℝ) ≤ ∑ r : Fin (m + 1), ‖z r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      calc ‖P z‖ ≤ CP * (1 + ∑ r, ‖z r‖) := hP_le z
        _ ≤ max CP 0 * (1 + ∑ r, ‖z r‖) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max CP 0 * (((m : ℝ) + 2) * (1 + ∑ r, ‖z r‖ ^ 2)) := mul_le_mul_of_nonneg_left hsum_le (le_max_right _ _)
        _ ≤ max CP 0 * (2 * ((m : ℝ) + 1) + 1) * (1 + ∑ r, ‖z r‖ ^ 2) := by
            have hnn : 0 ≤ 1 + ∑ r : Fin (m + 1), ‖z r‖ ^ 2 := by positivity
            have hcp : 0 ≤ max CP 0 := le_max_right _ _
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hcp) hnn
    have hP'_quad : ∀ z : Fin (m + 1) → ℂ, ‖(Complex.I * z (π j)) * P z‖ ≤
        max CP 0 * (((m : ℝ) + 2) + 1) * (1 + ∑ r, ‖z r‖ ^ 2) := by
      intro z
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      have h1 : ‖z (π j)‖ * (1 + ∑ r : Fin (m + 1), ‖z r‖) ≤ (((m : ℝ) + 2) + 1) * (1 + ∑ r : Fin (m + 1), ‖z r‖ ^ 2) := by
        have ha : ∀ r : Fin (m + 1), ‖z (π j)‖ * ‖z r‖ ≤ (1 / 2) * (‖z (π j)‖ ^ 2 + ‖z r‖ ^ 2) := fun r => by
          nlinarith [sq_nonneg (‖z (π j)‖ - ‖z r‖)]
        have hsq : ‖z (π j)‖ ^ 2 ≤ ∑ r : Fin (m + 1), ‖z r‖ ^ 2 :=
          Finset.single_le_sum (f := fun r : Fin (m + 1) => ‖z r‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (π j))
        have hlin : ‖z (π j)‖ ≤ 1 + ‖z (π j)‖ ^ 2 := by nlinarith [norm_nonneg (z (π j))]
        have hsum : ‖z (π j)‖ * ∑ r : Fin (m + 1), ‖z r‖ ≤ ((m : ℝ) + 2) * ∑ r : Fin (m + 1), ‖z r‖ ^ 2 := by
          rw [Finset.mul_sum]
          calc ∑ r : Fin (m + 1), ‖z (π j)‖ * ‖z r‖
              ≤ ∑ r : Fin (m + 1), ((1 / 2) * (‖z (π j)‖ ^ 2 + ‖z r‖ ^ 2)) :=
                Finset.sum_le_sum fun r _ => ha r
            _ = (1 / 2) * (((m : ℝ) + 1) * ‖z (π j)‖ ^ 2 + ∑ r : Fin (m + 1), ‖z r‖ ^ 2) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                simp [nsmul_eq_mul]
            _ ≤ (1 / 2) * (((m : ℝ) + 1) * (∑ r : Fin (m + 1), ‖z r‖ ^ 2) + ∑ r : Fin (m + 1), ‖z r‖ ^ 2) := by
                have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
                linarith
            _ ≤ ((m : ℝ) + 2) * ∑ r : Fin (m + 1), ‖z r‖ ^ 2 := by
                have hnn : 0 ≤ ∑ r : Fin (m + 1), ‖z r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                nlinarith
        have hnn : 0 ≤ ∑ r : Fin (m + 1), ‖z r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      calc ‖z (π j)‖ * ‖P z‖ ≤ ‖z (π j)‖ * (max CP 0 * (1 + ∑ r, ‖z r‖)) :=
            mul_le_mul_of_nonneg_left ((hP_le z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (norm_nonneg _)
        _ = max CP 0 * (‖z (π j)‖ * (1 + ∑ r, ‖z r‖)) := by ring
        _ ≤ max CP 0 * ((((m : ℝ) + 2) + 1) * (1 + ∑ r, ‖z r‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
        _ = max CP 0 * (((m : ℝ) + 2) + 1) * (1 + ∑ r, ‖z r‖ ^ 2) := by ring
    obtain ⟨R, M, _, _, hA_le⟩ := stateNorm_yangA_chamberFT_le ha ha π hcont hcomp
    let B' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (m + 1) => |c r|)
    have hB'_nn : 0 ≤ B' := (abs_nonneg (c 0)).trans (Finset.le_sup' (fun r => |c r|) (Finset.mem_univ 0))
    obtain ⟨Kq, hKq_nn, hKq⟩ := quad_gauss_dom (N := m + 1) (half_pos ht) hB'_nn
    let C_pw : ℝ := Real.exp (-∑ r : Fin (m + 1), c (π r) * x r + |c (π j)|)
    let C_g : ℝ := Real.exp ((t / 2) * ∑ r : Fin (m + 1), (c r) ^ 2)
    let C_A : ℝ := ((1 + 2 * a / a) ^ ((m + 1) * (m + 1)) *
      ((Fintype.card (PermN (m + 1)) : ℝ) * (2 * R) ^ (m + 1) * M)) * Real.exp (R * ∑ r : Fin (m + 1), |c r|)
    let C_tot : ℝ := max CP 0 * (((m : ℝ) + 2) + 1) * C_pw * C_g * C_A * Kq
    let bound : (Fin (m + 1) → ℝ) → ℝ := fun k => C_tot * ∏ r, (1 + (k r) ^ 2)⁻¹
    have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s =>
      (integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π) hP_cont hP_quad hcont hcomp
        (Function.update x j s) τ).aestronglyMeasurable
    have hF_int : Integrable (F (x j)) volume := by
      have := integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π) hP_cont hP_quad hcont hcomp x τ
      simpa [F] using this
    have hF'_meas : AEStronglyMeasurable (F' (x j)) volume := by
      have hP'_cont : Continuous fun z : Fin (m + 1) → ℂ => (Complex.I * z (π j)) * P z :=
        (continuous_const.mul (continuous_apply (π j))).mul hP_cont
      have := integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π) hP'_cont hP'_quad hcont hcomp x τ
      simpa [F'] using this.aestronglyMeasurable
    have hF'_dom : ∀ᵐ k ∂volume, ∀ s ∈ Metric.ball (x j) 1, ‖F' s k‖ ≤ bound k := by
      refine Eventually.of_forall fun k s hs => ?_
      rw [Metric.mem_ball, Real.dist_eq] at hs
      dsimp only [F', bound]
      have hpw_le : ‖planeWave (Function.update x j s) π (contourPt c k)‖ ≤ C_pw := by
        rw [planeWave_norm_eq]
        dsimp only [C_pw]
        refine Real.exp_le_exp.mpr ?_
        have hsum_eq : ∑ r : Fin (m + 1), (contourPt c k (π r)).im * Function.update x j s r =
            ∑ r : Fin (m + 1), c (π r) * x r + c (π j) * (s - x j) := by
          have him : ∀ r : Fin (m + 1), (contourPt c k (π r)).im = c (π r) := fun r => by simp [contourPt]
          simp_rw [him]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ (fun r => c (π r) * x r) (Finset.mem_univ j)]
          simp only [Function.update_self]
          have hrest : ∑ r ∈ Finset.univ.erase j, c (π r) * Function.update x j s r =
              ∑ r ∈ Finset.univ.erase j, c (π r) * x r :=
            Finset.sum_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
          rw [hrest]; ring
        rw [hsum_eq]
        have hstep : -(c (π j) * (s - x j)) ≤ |c (π j)| := by
          calc -(c (π j) * (s - x j)) ≤ |c (π j) * (s - x j)| := neg_le_abs _
            _ = |c (π j)| * |s - x j| := abs_mul _ _
            _ ≤ |c (π j)| * 1 := mul_le_mul_of_nonneg_left hs.le (abs_nonneg _)
            _ = |c (π j)| := mul_one _
        linarith
      have h3 : ‖gaussFactor t (contourPt c k)‖ = C_g * Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) := by
        rw [gaussFactor_norm]
        have hre_im : ∀ r : Fin (m + 1), (contourPt c k r).re ^ 2 - (contourPt c k r).im ^ 2 = (k r) ^ 2 - (c r) ^ 2 := by
          intro r; simp [contourPt]
        simp_rw [hre_im, Finset.sum_sub_distrib]
        have hsub : -(t / 2) * ((∑ r : Fin (m + 1), (k r) ^ 2) - ∑ r : Fin (m + 1), (c r) ^ 2) =
            (t / 2) * ∑ r : Fin (m + 1), (c r) ^ 2 + (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) := by ring
        rw [hsub, Real.exp_add]
      have h4 : ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ ≤ C_A :=
        (Finset.single_le_sum (f := fun σ => ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) σ‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans (hA_le c (canonContour_sep ha π) k)
      have h5 := hKq k c (fun r => Finset.le_sup' (fun s => |c s|) (Finset.mem_univ r))
      have hP' := hP'_quad (contourPt c k)
      have hC_pw_nn : 0 ≤ C_pw := (Real.exp_pos _).le
      have hC_g_nn : 0 ≤ C_g := (Real.exp_pos _).le
      have hC_A_nn : 0 ≤ C_A := le_trans (norm_nonneg _) h4
      have hm_nn : (0 : ℝ) ≤ ((m : ℝ) + 2) + 1 := by positivity
      have hP'_nn : 0 ≤ max CP 0 * (((m : ℝ) + 2) + 1) * (1 + ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2) :=
        mul_nonneg (mul_nonneg (le_max_right _ _) hm_nn)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hg_nn : 0 ≤ C_g * Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) :=
        mul_nonneg hC_g_nn (Real.exp_pos _).le
      have hpref_nn : 0 ≤ max CP 0 * (((m : ℝ) + 2) + 1) * C_pw * C_g * C_A :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) hm_nn) hC_pw_nn) hC_g_nn) hC_A_nn
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖Complex.I * contourPt c k (π j) * P (contourPt c k)‖ *
              ‖planeWave (Function.update x j s) π (contourPt c k)‖ *
              ‖gaussFactor t (contourPt c k)‖ *
              ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖
          ≤ (max CP 0 * (((m : ℝ) + 2) + 1) * (1 + ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2)) *
              C_pw * (C_g * Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2)) * C_A := by
            rw [h3]
            have ha1 := mul_le_mul hP' hpw_le (norm_nonneg _) hP'_nn
            have ha2 := mul_le_mul_of_nonneg_right ha1 hg_nn
            exact mul_le_mul ha2 h4 (norm_nonneg _) (mul_nonneg (mul_nonneg hP'_nn hC_pw_nn) hg_nn)
        _ = (max CP 0 * (((m : ℝ) + 2) + 1) * C_pw * C_g * C_A) *
              ((1 + ∑ r : Fin (m + 1), ‖(k r : ℂ) + (c r : ℂ) * Complex.I‖ ^ 2) *
                Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2)) := by
            simp only [contourPt]; ring
        _ ≤ (max CP 0 * (((m : ℝ) + 2) + 1) * C_pw * C_g * C_A) * (Kq * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h5 hpref_nn
        _ = C_tot * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹ := by dsimp [C_tot]; ring
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := 1) zero_lt_one
      (Eventually.of_forall hF_meas) hF_int hF'_meas hF'_dom
      ((integrable_prod_inv_one_add_sq (m + 1)).const_mul C_tot)
      (Eventually.of_forall fun k s _ => hderiv_pt k s)).2
    have hF'eq : (∫ k : Fin (m + 1) → ℝ, F' (x j) k) =
        ∫ k : Fin (m + 1) → ℝ,
          ((Complex.I * contourPt c k (π j)) * P (contourPt c k)) *
            planeWave x π (contourPt c k) *
            gaussFactor t (contourPt c k) * (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ) := by
      simp only [F', Function.update_eq_self]
    rw [hF'eq] at hres
    exact hres

theorem hasDerivAt_yangHeatVec_coord {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (j : Fin N) (τ : PermN N) :
    HasDerivAt (fun s : ℝ => yangHeatVec a t Ψ (Function.update x j s) τ)
      (yangHeatDx a t Ψ x j τ) (x j) := by
  unfold yangHeatVec yangHeatVecOn yangHeatDx
  simp only [Finset.sum_apply]
  refine HasDerivAt.sum fun π _ => ?_
  have h := hasDerivAt_yangHeatTermPoly_coord ha ht π (P := fun _ => 1) continuous_const
    (CP := 1) (fun z => by simp; exact Finset.sum_nonneg fun _ _ => norm_nonneg _) hcont hcomp x j τ
  simpa [yangHeatTerm, yangHeatTermPoly, canonContour] using h

theorem hasDerivAt_yangHeatDx_coord {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (j : Fin N) (τ : PermN N) :
    HasDerivAt (fun s : ℝ => yangHeatDx a t Ψ (Function.update x j s) j τ)
      (yangHeatDxx a t Ψ x j τ) (x j) := by
  unfold yangHeatDx yangHeatDxx
  simp only [Finset.sum_apply]
  refine HasDerivAt.sum fun π _ => ?_
  have h := hasDerivAt_yangHeatTermPoly_coord ha ht π (P := fun z => Complex.I * z (π j))
    (continuous_const.mul (continuous_apply (π j)))
    (CP := 1) (fun z => by
      rw [norm_mul, Complex.norm_I, one_mul, one_mul]
      exact le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ (π j))) (by linarith))
    hcont hcomp x j τ
  have heq : (fun z : Fin N → ℂ => (Complex.I * z (π j)) * (Complex.I * z (π j))) =
      fun z => -(z (π j)) ^ 2 := by
    funext z; linear_combination (z (π j)) ^ 2 * Complex.I_mul_I
  rwa [heq] at h

/-- Exact pointwise heat PDE: `∂_t u = (1/2) ∑_j ∂_j^2 u` on all of `ℝ^N`. -/
theorem yangHeatVec_pde {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) :
    yangHeatDt a t Ψ x = ((1 / 2 : ℝ) : ℂ) • ∑ j : Fin N, yangHeatDxx a t Ψ x j := by
  funext τ
  unfold yangHeatDt yangHeatDxx yangHeatTermPoly
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  congr 1
  have hint : ∀ j : Fin N, Integrable (fun k : Fin N → ℝ =>
      (-(contourPt (canonContour N a) k (π j)) ^ 2) * planeWave x π (contourPt (canonContour N a) k) *
        gaussFactor t (contourPt (canonContour N a) k) *
        (yangA a π (contourPt (canonContour N a) k) (chamberFT Ψ (contourPt (canonContour N a) k)) τ)) volume :=
    fun j => integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π)
      (P := fun z => -(z (π j)) ^ 2) ((continuous_apply (π j)).pow 2).neg
      (CP := 1) (fun z => by
        rw [norm_neg, norm_pow, one_mul]
        have hle : ‖z (π j)‖ ^ 2 ≤ ∑ r : Fin N, ‖z r‖ ^ 2 :=
          Finset.single_le_sum (f := fun r : Fin N => ‖z r‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (π j))
        linarith)
      hcont hcomp x τ
  rw [← integral_finset_sum _ (fun j _ => hint j), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  have hsum_perm : ∑ j : Fin N, (contourPt (canonContour N a) k (π j)) ^ 2 =
      ∑ r : Fin N, (contourPt (canonContour N a) k r) ^ 2 :=
    Fintype.sum_equiv π _ _ (fun _ => rfl)
  have hfact : ∑ j : Fin N, (-(contourPt (canonContour N a) k (π j)) ^ 2) *
      planeWave x π (contourPt (canonContour N a) k) * gaussFactor t (contourPt (canonContour N a) k) *
      yangA a π (contourPt (canonContour N a) k) (chamberFT Ψ (contourPt (canonContour N a) k)) τ =
      (∑ j : Fin N, -(contourPt (canonContour N a) k (π j)) ^ 2) *
      planeWave x π (contourPt (canonContour N a) k) * gaussFactor t (contourPt (canonContour N a) k) *
      yangA a π (contourPt (canonContour N a) k) (chamberFT Ψ (contourPt (canonContour N a) k)) τ := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  dsimp only
  rw [hfact, Finset.sum_neg_distrib, hsum_perm]
  ring

/-- Wall continuity of `yangHeatVec`: on `x_i = x_{i+1}`, `rightAct (adjSwap i hi) u = u`. -/
theorem yangHeatVec_wall_continuity {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    {x : Fin N → ℝ} (i : ℕ) (hi : i + 1 < N)
    (hwall : x ⟨i, by omega⟩ = x ⟨i + 1, hi⟩) :
    rightAct (adjSwap i hi) (yangHeatVec a t Ψ x) = yangHeatVec a t Ψ x := by
  funext τ
  have hsub : rightAct (adjSwap i hi) (yangHeatVec a t Ψ x) τ - yangHeatVec a t Ψ x τ = 0 := by
    simp only [rightAct_apply, yangHeatVec, yangHeatVecOn, yangHeatTerm, Finset.sum_apply]
    change (∑ π : PermN N, ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ k, planeWave x π (contourPt (canonContour N a) k) *
        gaussFactor t (contourPt (canonContour N a) k) *
        yangA a π (contourPt (canonContour N a) k) (chamberFT Ψ (contourPt (canonContour N a) k)) (τ * adjSwap i hi)) -
      (∑ π : PermN N, ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ k, planeWave x π (contourPt (canonContour N a) k) *
        gaussFactor t (contourPt (canonContour N a) k) *
        yangA a π (contourPt (canonContour N a) k) (chamberFT Ψ (contourPt (canonContour N a) k)) τ) = 0
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
    have hint : ∀ (σ : PermN N) (π : PermN N), Integrable (fun k : Fin N → ℝ =>
        planeWave x π (contourPt (canonContour N a) k) * gaussFactor t (contourPt (canonContour N a) k) *
          yangA a π (contourPt (canonContour N a) k) (chamberFT Ψ (contourPt (canonContour N a) k)) σ) volume :=
      fun σ π => by
        simpa using integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π) (P := fun _ => 1)
          continuous_const (CP := 1) (fun z => by simp; positivity) hcont hcomp x σ
    rw [← integral_finset_sum _ (fun π _ => hint (τ * adjSwap i hi) π),
      ← integral_finset_sum _ (fun π _ => hint τ π),
      ← integral_sub (integrable_finset_sum _ fun π _ => hint (τ * adjSwap i hi) π)
        (integrable_finset_sum _ fun π _ => hint τ π)]
    have hzero : ∀ k : Fin N → ℝ,
        (∑ π : PermN N, planeWave x π (contourPt (canonContour N a) k) *
          gaussFactor t (contourPt (canonContour N a) k) *
          yangA a π (contourPt (canonContour N a) k) (chamberFT Ψ (contourPt (canonContour N a) k)) (τ * adjSwap i hi)) -
        (∑ π : PermN N, planeWave x π (contourPt (canonContour N a) k) *
          gaussFactor t (contourPt (canonContour N a) k) *
          yangA a π (contourPt (canonContour N a) k) (chamberFT Ψ (contourPt (canonContour N a) k)) τ) = 0 := by
      intro k
      let z := contourPt (canonContour N a) k
      have hz : PoleFree a z := by
        intro r s hrs h0
        have him := congrArg Complex.im h0
        simp only [yangDen, add_im, sub_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_im,
          ofReal_re, add_zero, zero_add, zero_im, z, contourPt, canonContour] at him
        rcases lt_or_gt_of_ne hrs with hlt | hgt
        · have : (r.val : ℝ) + 1 ≤ (s.val : ℝ) := by exact_mod_cast hlt
          nlinarith
        · have : (s.val : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast hgt
          nlinarith
      have hwc := congrFun (LinearMap.congr_fun (yangPhi_wall_continuity a hz i hi hwall) (chamberFT Ψ z)) τ
      simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.zero_apply,
        Pi.sub_apply, Pi.zero_apply, rightAct_apply, yangPhi, LinearMap.coeFn_sum, Finset.sum_apply,
        LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hwc
      have hfact : ∀ σ : PermN N,
          ∑ π : PermN N, planeWave x π z * gaussFactor t z * yangA a π z (chamberFT Ψ z) σ =
          gaussFactor t z * ∑ π : PermN N, planeWave x π z * yangA a π z (chamberFT Ψ z) σ := fun σ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => by ring
      rw [hfact (τ * adjSwap i hi), hfact τ, ← mul_sub, hwc, mul_zero]
    simp [hzero]
  exact sub_eq_zero.mp hsub

/-- Wall jump of `yangHeatVec`: on `x_i = x_{i+1}`,
`(1 + rightAct s_i) (∂_i u - ∂_{i+1} u) = (-2a) • u`. -/
theorem yangHeatVec_wall_jump {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    {x : Fin N → ℝ} (i : ℕ) (hi : i + 1 < N)
    (hwall : x ⟨i, by omega⟩ = x ⟨i + 1, hi⟩) :
    (1 + rightAct (adjSwap i hi)) (yangHeatDx a t Ψ x ⟨i, by omega⟩ - yangHeatDx a t Ψ x ⟨i + 1, hi⟩) =
      (-2 * (a : ℂ)) • yangHeatVec a t Ψ x := by
  funext τ
  simp only [LinearMap.add_apply, Module.End.one_apply, rightAct_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, yangHeatDx, yangHeatVec, yangHeatVecOn, yangHeatTerm,
    yangHeatTermPoly, Finset.sum_apply]
  let c := canonContour N a
  change ((∑ π : PermN N, ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ k, (Complex.I * contourPt c k (π ⟨i, by omega⟩)) *
      planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
      yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ) -
    (∑ π : PermN N, ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ k, (Complex.I * contourPt c k (π ⟨i + 1, hi⟩)) *
      planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
      yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)) +
    ((∑ π : PermN N, ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ k, (Complex.I * contourPt c k (π ⟨i, by omega⟩)) *
      planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
      yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) (τ * adjSwap i hi)) -
    (∑ π : PermN N, ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ k, (Complex.I * contourPt c k (π ⟨i + 1, hi⟩)) *
      planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
      yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) (τ * adjSwap i hi))) =
    (-2 * (a : ℂ)) * ∑ π : PermN N, ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ k, planeWave x π (contourPt c k) *
      gaussFactor t (contourPt c k) * yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ
  have hint_dx : ∀ (j : Fin N) (σ : PermN N) (π : PermN N), Integrable (fun k : Fin N → ℝ =>
      (Complex.I * contourPt c k (π j)) * planeWave x π (contourPt c k) *
        gaussFactor t (contourPt c k) *
        yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) σ) volume := fun j σ π =>
    integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π)
      (P := fun z => Complex.I * z (π j)) (continuous_const.mul (continuous_apply (π j)))
      (CP := 1) (fun z => by
        rw [norm_mul, Complex.norm_I, one_mul, one_mul]
        have h1 : ‖z (π j)‖ ≤ 1 + ‖z (π j)‖ ^ 2 := by nlinarith [norm_nonneg (z (π j))]
        have h2 : ‖z (π j)‖ ^ 2 ≤ ∑ r : Fin N, ‖z r‖ ^ 2 :=
          Finset.single_le_sum (f := fun r : Fin N => ‖z r‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (π j))
        linarith)
      hcont hcomp x σ
  have hint_0 : ∀ (π : PermN N), Integrable (fun k : Fin N → ℝ =>
      planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
        yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ) volume := fun π => by
    simpa using integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π) (P := fun _ => 1)
      continuous_const (CP := 1) (fun z => by simp; positivity) hcont hcomp x τ
  simp_rw [← Finset.mul_sum]
  rw [← mul_sub, ← mul_sub, ← mul_add, mul_left_comm (-2 * (a : ℂ))]
  congr 1
  have hI1 : Integrable (fun k : Fin N → ℝ =>
      ∑ π : PermN N, (Complex.I * contourPt c k (π ⟨i, by omega⟩)) * planeWave x π (contourPt c k) *
        gaussFactor t (contourPt c k) * yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ) volume :=
    integrable_finset_sum _ fun π _ => hint_dx ⟨i, by omega⟩ τ π
  have hI2 : Integrable (fun k : Fin N → ℝ =>
      ∑ π : PermN N, (Complex.I * contourPt c k (π ⟨i + 1, hi⟩)) * planeWave x π (contourPt c k) *
        gaussFactor t (contourPt c k) * yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ) volume :=
    integrable_finset_sum _ fun π _ => hint_dx ⟨i + 1, hi⟩ τ π
  have hI3 : Integrable (fun k : Fin N → ℝ =>
      ∑ π : PermN N, (Complex.I * contourPt c k (π ⟨i, by omega⟩)) * planeWave x π (contourPt c k) *
        gaussFactor t (contourPt c k) * yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) (τ * adjSwap i hi)) volume :=
    integrable_finset_sum _ fun π _ => hint_dx ⟨i, by omega⟩ (τ * adjSwap i hi) π
  have hI4 : Integrable (fun k : Fin N → ℝ =>
      ∑ π : PermN N, (Complex.I * contourPt c k (π ⟨i + 1, hi⟩)) * planeWave x π (contourPt c k) *
        gaussFactor t (contourPt c k) * yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) (τ * adjSwap i hi)) volume :=
    integrable_finset_sum _ fun π _ => hint_dx ⟨i + 1, hi⟩ (τ * adjSwap i hi) π
  have hI12 : Integrable (fun k : Fin N → ℝ =>
      (∑ π : PermN N, (Complex.I * contourPt c k (π ⟨i, by omega⟩)) * planeWave x π (contourPt c k) *
        gaussFactor t (contourPt c k) * yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ) -
      (∑ π : PermN N, (Complex.I * contourPt c k (π ⟨i + 1, hi⟩)) * planeWave x π (contourPt c k) *
        gaussFactor t (contourPt c k) * yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)) volume :=
    hI1.sub hI2
  have hI34 : Integrable (fun k : Fin N → ℝ =>
      (∑ π : PermN N, (Complex.I * contourPt c k (π ⟨i, by omega⟩)) * planeWave x π (contourPt c k) *
        gaussFactor t (contourPt c k) * yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) (τ * adjSwap i hi)) -
      (∑ π : PermN N, (Complex.I * contourPt c k (π ⟨i + 1, hi⟩)) * planeWave x π (contourPt c k) *
        gaussFactor t (contourPt c k) * yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) (τ * adjSwap i hi))) volume :=
    hI3.sub hI4
  rw [← integral_finset_sum _ (fun π _ => hint_dx ⟨i, by omega⟩ τ π),
      ← integral_finset_sum _ (fun π _ => hint_dx ⟨i + 1, hi⟩ τ π),
      ← integral_finset_sum _ (fun π _ => hint_dx ⟨i, by omega⟩ (τ * adjSwap i hi) π),
      ← integral_finset_sum _ (fun π _ => hint_dx ⟨i + 1, hi⟩ (τ * adjSwap i hi) π),
      ← integral_finset_sum _ (fun π _ => hint_0 π),
      ← integral_sub hI1 hI2, ← integral_sub hI3 hI4,
      ← integral_add hI12 hI34,
      ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  let z := contourPt c k
  have hz : PoleFree a z := by
    intro r s hrs h0
    have him := congrArg Complex.im h0
    simp only [yangDen, add_im, sub_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_im,
      ofReal_re, add_zero, zero_add, zero_im, z, contourPt, c, canonContour] at him
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have : (r.val : ℝ) + 1 ≤ (s.val : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have : (s.val : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hwj := congrFun (LinearMap.congr_fun (yangPhi_wall_jump a hz i hi hwall) (chamberFT Ψ z)) τ
  simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, rightAct_apply,
    Pi.add_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, yangPhi, LinearMap.coeFn_sum,
    Finset.sum_apply] at hwj
  have hlhs : ∀ σ : PermN N,
      (∑ π : PermN N, Complex.I * z (π ⟨i, by omega⟩) * planeWave x π z * gaussFactor t z * yangA a π z (chamberFT Ψ z) σ) -
      (∑ π : PermN N, Complex.I * z (π ⟨i + 1, hi⟩) * planeWave x π z * gaussFactor t z * yangA a π z (chamberFT Ψ z) σ) =
      gaussFactor t z * ∑ π : PermN N, Complex.I * (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hi⟩)) *
        planeWave x π z * yangA a π z (chamberFT Ψ z) σ := fun σ => by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => by ring
  have hrhs : ∑ π : PermN N, planeWave x π z * gaussFactor t z * yangA a π z (chamberFT Ψ z) τ =
      gaussFactor t z * ∑ π : PermN N, planeWave x π z * yangA a π z (chamberFT Ψ z) τ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => by ring
  dsimp only
  change ((∑ π : PermN N, Complex.I * z (π ⟨i, by omega⟩) * planeWave x π z * gaussFactor t z *
        yangA a π z (chamberFT Ψ z) τ) -
      (∑ π : PermN N, Complex.I * z (π ⟨i + 1, hi⟩) * planeWave x π z * gaussFactor t z *
        yangA a π z (chamberFT Ψ z) τ)) +
    ((∑ π : PermN N, Complex.I * z (π ⟨i, by omega⟩) * planeWave x π z * gaussFactor t z *
        yangA a π z (chamberFT Ψ z) (τ * adjSwap i hi)) -
      (∑ π : PermN N, Complex.I * z (π ⟨i + 1, hi⟩) * planeWave x π z * gaussFactor t z *
        yangA a π z (chamberFT Ψ z) (τ * adjSwap i hi))) =
    (-2 * (a : ℂ)) * ∑ π : PermN N, planeWave x π z * gaussFactor t z * yangA a π z (chamberFT Ψ z) τ
  rw [hlhs τ, hlhs (τ * adjSwap i hi), ← mul_add, hwj, hrhs]; ring

/-! ### Part 3: Polynomial-weighted contour shift and Gaussian spatial decay -/

/-- 1-coordinate pole-free contour shift for `yangHeatTermPoly` (entire polynomial `P` of degree ≤ 2). -/
theorem yangHeatTermPoly_shift_one_coord {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (π : PermN N) {P : (Fin N → ℂ) → ℂ}
    (hP_cont : Continuous P)
    (hP_diff : ∀ (z : Fin N → ℂ) (j : Fin N), Differentiable ℂ fun w => P (Function.update z j w))
    {CP : ℝ} (hP_le : ∀ z, ‖P z‖ ≤ CP * (1 + ∑ r : Fin N, ‖z r‖ ^ 2))
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (j : Fin N) (c : Fin N → ℝ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂)
    (hstrip : ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ → ContourPoleFreeFor a π (Function.update c j y)) :
    yangHeatTermPoly a t (Function.update c j y₁) π P Ψ x =
      yangHeatTermPoly a t (Function.update c j y₂) π P Ψ x := by
  funext τ
  unfold yangHeatTermPoly
  congr 1
  cases N with
  | zero => exact j.elim0
  | succ m =>
    -- Uniform margin δ > 0 on `[y₁, y₂]`
    have hmargin : ∃ δ > 0, ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ →
        ∀ p ∈ invPairs π, (Function.update c j y p.1 - Function.update c j y p.2) + a ≤ -δ := by
      have h1 : ∀ p ∈ invPairs π, ∃ δp > 0, ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ →
          (Function.update c j y p.1 - Function.update c j y p.2) + a ≤ -δp := by
        intro p hp
        have h1_lo := hstrip y₁ le_rfl hy p hp
        have h1_hi := hstrip y₂ hy le_rfl p hp
        let mv := max (Function.update c j y₁ p.1 - Function.update c j y₁ p.2 + a)
                      (Function.update c j y₂ p.1 - Function.update c j y₂ p.2 + a)
        have hmv : mv < 0 := max_lt (by linarith) (by linarith)
        refine ⟨-mv, by linarith, fun y hy1 hy2 => ?_⟩
        by_cases h1j : p.1 = j
        · have h2j : p.2 ≠ j := fun h => by
            have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            rw [h1j, h] at hp_lt; exact lt_irrefl _ hp_lt
          have hle : Function.update c j y₂ p.1 - Function.update c j y₂ p.2 + a ≤ mv := le_max_right _ _
          rw [h1j, Function.update_self, Function.update_of_ne h2j] at hle ⊢; linarith
        · by_cases h2j : p.2 = j
          · have hle : Function.update c j y₁ p.1 - Function.update c j y₁ p.2 + a ≤ mv := le_max_left _ _
            rw [h2j, Function.update_self, Function.update_of_ne h1j] at hle ⊢; linarith
          · have hle : Function.update c j y₁ p.1 - Function.update c j y₁ p.2 + a ≤ mv := le_max_left _ _
            rw [Function.update_of_ne h1j, Function.update_of_ne h2j] at hle ⊢; linarith
      by_cases hemp : (invPairs π).Nonempty
      · choose δfn hδ_pos hδ_le using fun p : invPairs π => h1 p.1 p.2
        let δ := (invPairs π).attach.inf' (Finset.attach_nonempty_iff.mpr hemp) δfn
        refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun p _ => hδ_pos p, fun y hy1 hy2 p hp => ?_⟩
        have hle := Finset.inf'_le δfn (Finset.mem_attach (invPairs π) ⟨p, hp⟩)
        linarith [hδ_le ⟨p, hp⟩ y hy1 hy2]
      · exact ⟨1, zero_lt_one, fun _ _ _ p hp => absurd ⟨p, hp⟩ hemp⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hmargin
    let F : (Fin (m + 1) → ℂ) → ℂ := fun z =>
      P z * planeWave x π z * gaussFactor t z * (yangA a π z (chamberFT Ψ z) τ)
    let U0 : Set ℂ := {w : ℂ | y₁ - δ / 2 < w.im ∧ w.im < y₂ + δ / 2}
    have hU0_open : IsOpen U0 :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hU0_strip : {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂} ⊆ U0 := fun w hw =>
      ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hU0_sep : ∀ (k : Fin (m + 1) → ℝ) (w : ℂ), w ∈ U0 → ∀ p ∈ invPairs π,
        δ / 2 ≤ |(Function.update (contourPt c k) j w p.1 - Function.update (contourPt c k) j w p.2).im + a| := by
      intro k w hw p hp
      have him_eq : (Function.update (contourPt c k) j w p.1 - Function.update (contourPt c k) j w p.2).im =
          Function.update c j w.im p.1 - Function.update c j w.im p.2 := by
        simp only [sub_im]; congr 1
        · by_cases h : p.1 = j
          · rw [h, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h, Function.update_of_ne h]; simp [contourPt]
        · by_cases h : p.2 = j
          · rw [h, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h, Function.update_of_ne h]; simp [contourPt]
      rw [him_eq]
      let yc : ℝ := max y₁ (min y₂ w.im)
      have hyc1 : y₁ ≤ yc := le_max_left _ _
      have hyc2 : yc ≤ y₂ := max_le hy (min_le_left _ _)
      have hdist : |w.im - yc| ≤ δ / 2 := by
        dsimp [yc]; rw [abs_le]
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
          rw [h1, Function.update_self, Function.update_self, Function.update_of_ne h2, Function.update_of_ne h2]
          simpa using hdist
        · by_cases h2 : p.2 = j
          · rw [h2, Function.update_self, Function.update_self, Function.update_of_ne h1, Function.update_of_ne h1]
            have : c p.1 - w.im - (c p.1 - yc) = -(w.im - yc) := by ring
            rw [this, abs_neg]; exact hdist
          · rw [Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h2]
            simp; linarith
      have hbase := hδ_le yc hyc1 hyc2 p hp
      have hlt_neg : (Function.update c j w.im p.1 - Function.update c j w.im p.2) + a ≤ -(δ / 2) := by
        linarith [(abs_le.mp hdiff_le).2]
      rw [abs_of_neg (by linarith)]; linarith
    have hF_diff : ∀ k : Fin (m + 1) → ℝ, DifferentiableOn ℂ (fun w => F (Function.update (contourPt c k) j w)) U0 := by
      intro k w hw
      have hupd_diff : DifferentiableAt ℂ (fun u : ℂ => Function.update (contourPt c k) j u) w := by
        rw [differentiableAt_pi]
        intro r
        by_cases hr : r = j
        · subst hr; simp only [Function.update_self]; exact differentiableAt_id
        · simp only [Function.update_of_ne hr]; exact differentiableAt_const _
      have hP_d : DifferentiableAt ℂ (fun u => P (Function.update (contourPt c k) j u)) w :=
        (hP_diff (contourPt c k) j) w
      have hpw_d : DifferentiableAt ℂ (fun u => planeWave x π (Function.update (contourPt c k) j u)) w := by
        unfold planeWave
        refine (DifferentiableAt.const_mul ?_ Complex.I).cexp
        refine DifferentiableAt.sum fun r _ => ?_
        exact ((differentiableAt_pi.mp hupd_diff (π r)).mul (differentiableAt_const _))
      have hg_d : DifferentiableAt ℂ (fun u => gaussFactor t (Function.update (contourPt c k) j u)) w := by
        unfold gaussFactor
        refine (DifferentiableAt.const_mul ?_ _).cexp
        refine DifferentiableAt.sum fun r _ => (differentiableAt_pi.mp hupd_diff r).pow 2
      have hden_ne : permYangDen a π (Function.update (contourPt c k) j w) ≠ 0 := by
        unfold permYangDen
        rw [Finset.prod_ne_zero_iff]
        intro p hp h0
        have h1 := hU0_sep k w hw p hp
        have him : (yangDen a (Function.update (contourPt c k) j w p.1 -
            Function.update (contourPt c k) j w p.2)).im =
            (Function.update (contourPt c k) j w p.1 -
            Function.update (contourPt c k) j w p.2).im + a := by
          simp [yangDen]
        rw [h0, zero_im] at him
        rw [← him, abs_zero] at h1; linarith
      have hA_d : DifferentiableAt ℂ (fun u =>
          yangA a π (Function.update (contourPt c k) j u) (chamberFT Ψ (Function.update (contourPt c k) j u)) τ) w := by
        have heq : (fun u : ℂ => yangA a π (Function.update (contourPt c k) j u)
            (chamberFT Ψ (Function.update (contourPt c k) j u)) τ) =
            fun u => (permYangDen a π (Function.update (contourPt c k) j u))⁻¹ *
              ∑ σ : PermN (m + 1), chamberFT Ψ (Function.update (contourPt c k) j u) σ *
                yangANum a π (Function.update (contourPt c k) j u) (Pi.single σ (1 : ℂ)) τ := by
          funext u
          have h1 := congrArg (fun T : Module.End ℂ (StateVec (m + 1)) =>
              T (chamberFT Ψ (Function.update (contourPt c k) j u)) τ)
            (yangA_eq_inv_smul_num a π (Function.update (contourPt c k) j u))
          simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h1
          rw [h1]; congr 1
          have hdecomp : chamberFT Ψ (Function.update (contourPt c k) j u) =
              ∑ σ : PermN (m + 1), chamberFT Ψ (Function.update (contourPt c k) j u) σ •
                (Pi.single σ (1 : ℂ) : StateVec (m + 1)) := by
            funext σ'; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hdecomp, map_sum]
          simp [Finset.sum_apply, map_smul, smul_eq_mul]
        rw [heq]
        refine (((permYangDen_differentiable a π _).comp w hupd_diff).inv hden_ne).mul
          (DifferentiableAt.sum fun σ _ => ?_)
        exact (chamberFT_differentiable_coord hcont hcomp (contourPt c k) j σ w).mul
          ((yangANum_differentiable a π (Pi.single σ (1 : ℂ)) τ _).comp w hupd_diff)
      exact (((hP_d.mul hpw_d).mul hg_d).mul hA_d).differentiableWithinAt
    -- Uniform decay bound on the strip `y₁ ≤ y ≤ y₂`
    obtain ⟨R, M, hR_nn, hM_nn, _, _, hFT⟩ := chamberFT_bound hcont hcomp
    let B : ℝ := max (max |y₁| |y₂|) (Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (m + 1) => |c r|))
    have hB_nn : 0 ≤ B := le_trans (abs_nonneg y₁) (le_trans (le_max_left _ _) (le_max_left _ _))
    obtain ⟨Kq, hKq_nn, hKq⟩ := quad_gauss_dom (N := m + 1) (half_pos ht) hB_nn
    let C_pw : ℝ := Real.exp (B * ∑ r : Fin (m + 1), |x r|)
    let C_g : ℝ := Real.exp ((t / 2) * ((m + 1 : ℝ) * B ^ 2))
    let C_A : ℝ := ((1 + 2 * a / (δ / 2)) ^ ((m + 1) * (m + 1)) *
      ((Fintype.card (PermN (m + 1)) : ℝ) * (2 * R) ^ (m + 1) * M)) * Real.exp (R * ((m + 1 : ℝ) * B))
    let C_tot : ℝ := max CP 0 * C_pw * C_g * C_A * Kq
    have hF_dom : ∀ (k : Fin (m + 1) → ℝ) (u y : ℝ), y₁ ≤ y → y ≤ y₂ →
        ‖F (Function.update (contourPt c k) j ((u : ℂ) + (y : ℂ) * Complex.I))‖ ≤
          (C_tot * ∏ r ∈ Finset.univ.erase j, (1 + (k r) ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
      intro k u y hy1 hy2
      let k' : Fin (m + 1) → ℝ := Function.update k j u
      let c' : Fin (m + 1) → ℝ := Function.update c j y
      have hz_eq : Function.update (contourPt c k) j ((u : ℂ) + (y : ℂ) * Complex.I) = contourPt c' k' := by
        funext r; by_cases hr : r = j
        · subst hr; simp [c', k', contourPt]
        · simp [c', k', Function.update_of_ne hr, contourPt]
      rw [hz_eq]
      have hc'_le : ∀ r : Fin (m + 1), |c' r| ≤ B := fun r => by
        by_cases hr : r = j
        · subst hr; simp only [c', Function.update_self]
          have hy_abs : |y| ≤ max |y₁| |y₂| := by
            rw [abs_le]; constructor <;>
              linarith [neg_abs_le y₁, le_abs_self y₂, le_max_left |y₁| |y₂|, le_max_right |y₁| |y₂|]
          exact hy_abs.trans (le_max_left _ _)
        · simp only [c', Function.update_of_ne hr]
          exact (Finset.le_sup' (fun s => |c s|) (Finset.mem_univ r)).trans (le_max_right _ _)
      dsimp only [F]
      simp only [norm_mul]
      have h1 : ‖P (contourPt c' k')‖ ≤ max CP 0 * (1 + ∑ r, ‖contourPt c' k' r‖ ^ 2) :=
        (hP_le _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have h2 : ‖planeWave x π (contourPt c' k')‖ ≤ C_pw := by
        rw [planeWave_norm_eq]
        dsimp only [C_pw]
        refine Real.exp_le_exp.mpr ?_
        rw [Finset.mul_sum]
        calc -∑ r : Fin (m + 1), (contourPt c' k' (π r)).im * x r
            = ∑ r : Fin (m + 1), -(c' (π r) * x r) := by simp [contourPt, Finset.sum_neg_distrib]
          _ ≤ ∑ r : Fin (m + 1), B * |x r| := Finset.sum_le_sum fun r _ => by
              calc -(c' (π r) * x r) ≤ |c' (π r) * x r| := neg_le_abs _
                _ = |c' (π r)| * |x r| := abs_mul _ _
                _ ≤ B * |x r| := mul_le_mul_of_nonneg_right (hc'_le (π r)) (abs_nonneg _)
      have h3 : ‖gaussFactor t (contourPt c' k')‖ ≤ C_g * Real.exp (-(t / 2) * ∑ r, (k' r) ^ 2) := by
        rw [gaussFactor_norm]
        have hre_im : ∀ r : Fin (m + 1), (contourPt c' k' r).re ^ 2 - (contourPt c' k' r).im ^ 2 = (k' r) ^ 2 - (c' r) ^ 2 := by
          intro r; simp [contourPt]
        simp_rw [hre_im, Finset.sum_sub_distrib]
        have hsub : -(t / 2) * ((∑ r : Fin (m + 1), (k' r) ^ 2) - ∑ r : Fin (m + 1), (c' r) ^ 2) =
            (t / 2) * ∑ r : Fin (m + 1), (c' r) ^ 2 + (-(t / 2) * ∑ r : Fin (m + 1), (k' r) ^ 2) := by ring
        rw [hsub, Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ r : Fin (m + 1), (c' r) ^ 2 ≤ ∑ _r : Fin (m + 1), B ^ 2 :=
              Finset.sum_le_sum fun r _ => by nlinarith [abs_le.mp (hc'_le r)]
          _ = (m + 1 : ℝ) * B ^ 2 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have h4 : ‖yangA a π (contourPt c' k') (chamberFT Ψ (contourPt c' k')) τ‖ ≤ C_A := by
        have hsep : ∀ p ∈ invPairs π, δ / 2 ≤ |(contourPt c' k' p.1 - contourPt c' k' p.2).im + a| := by
          intro p hp
          have him : (contourPt c' k' p.1 - contourPt c' k' p.2).im = c' p.1 - c' p.2 := by simp [contourPt]
          have hle := hδ_le y hy1 hy2 p hp
          rw [him]
          calc δ / 2 ≤ δ := by linarith
            _ ≤ -((c' p.1 - c' p.2) + a) := by linarith
            _ = |(c' p.1 - c' p.2) + a| := (abs_of_neg (by linarith)).symm
        have hA0 := stateNorm_yangA_le_of_sep a π (half_pos hδ_pos) hsep (chamberFT Ψ (contourPt c' k'))
        rw [abs_of_pos ha] at hA0
        have hA := (Finset.single_le_sum
          (f := fun σ => ‖yangA a π (contourPt c' k') (chamberFT Ψ (contourPt c' k')) σ‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans hA0
        have hFT' := hFT (contourPt c' k')
        have hsum_im : ∑ r : Fin (m + 1), |(contourPt c' k' r).im| ≤ (m + 1 : ℝ) * B := by
          calc ∑ r : Fin (m + 1), |(contourPt c' k' r).im|
              = ∑ r : Fin (m + 1), |c' r| := Finset.sum_congr rfl fun r _ => by simp [contourPt]
            _ ≤ ∑ _r : Fin (m + 1), B := Finset.sum_le_sum fun r _ => hc'_le r
            _ = (m + 1 : ℝ) * B := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        calc ‖yangA a π (contourPt c' k') (chamberFT Ψ (contourPt c' k')) τ‖
            ≤ (1 + 2 * a / (δ / 2)) ^ ((m + 1) * (m + 1)) * stateNorm (chamberFT Ψ (contourPt c' k')) := hA
          _ ≤ (1 + 2 * a / (δ / 2)) ^ ((m + 1) * (m + 1)) *
                (((Fintype.card (PermN (m + 1)) : ℝ) * (2 * R) ^ (m + 1) * M) *
                  Real.exp (R * ((m + 1 : ℝ) * B))) :=
              mul_le_mul_of_nonneg_left (hFT'.trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_im hR_nn)) (by positivity)))
                (pow_nonneg (by positivity) _)
          _ = C_A := by dsimp [C_A]; ring
      have h5 := hKq k' c' hc'_le
      have hprod_eq : ∏ r : Fin (m + 1), (1 + (k' r) ^ 2)⁻¹ =
          (∏ r ∈ Finset.univ.erase j, (1 + (k r) ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [k', Function.update_self]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      calc ‖P (contourPt c' k')‖ * ‖planeWave x π (contourPt c' k')‖ *
              ‖gaussFactor t (contourPt c' k')‖ *
              ‖yangA a π (contourPt c' k') (chamberFT Ψ (contourPt c' k')) τ‖
          ≤ (max CP 0 * (1 + ∑ r, ‖contourPt c' k' r‖ ^ 2)) * C_pw *
              (C_g * Real.exp (-(t / 2) * ∑ r, (k' r) ^ 2)) * C_A := by
            have ha1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            have ha2 := mul_le_mul ha1 h3 (norm_nonneg _) (by positivity)
            exact mul_le_mul ha2 h4 (norm_nonneg _) (by positivity)
        _ = (max CP 0 * C_pw * C_g * C_A) *
              ((1 + ∑ r, ‖(k' r : ℂ) + (c' r : ℂ) * Complex.I‖ ^ 2) *
                Real.exp (-(t / 2) * ∑ r, (k' r) ^ 2)) := by
            simp only [contourPt]; ring
        _ ≤ (max CP 0 * C_pw * C_g * C_A) * (Kq * ∏ r, (1 + (k' r) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = (C_tot * ∏ r ∈ Finset.univ.erase j, (1 + (k r) ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
            rw [hprod_eq]; dsimp [C_tot]; ring
    exact integral_shift_coord_holo j hy (fun _ => hU0_open) (fun _ => hU0_strip) hF_diff
      (integrable_yangHeatTermPoly ha ht π (hstrip y₁ le_rfl hy) hP_cont hP_le hcont hcomp x τ)
      (integrable_yangHeatTermPoly ha ht π (hstrip y₂ hy le_rfl) hP_cont hP_le hcont hcomp x τ)
      (fun k => mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (by positivity)))
      hF_dom

/-- 2N-step pole-free contour shift for `yangHeatTermPoly`. -/
theorem yangHeatTermPoly_contour_eq {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (π : PermN N) {P : (Fin N → ℂ) → ℂ}
    (hP_cont : Continuous P)
    (hP_diff : ∀ (z : Fin N → ℂ) (j : Fin N), Differentiable ℂ fun w => P (Function.update z j w))
    {CP : ℝ} (hP_le : ∀ z, ‖P z‖ ≤ CP * (1 + ∑ r : Fin N, ‖z r‖ ^ 2))
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) {c₁ c₂ : Fin N → ℝ}
    (hc₁ : ContourPoleFreeFor a π c₁) (hc₂ : ContourPoleFreeFor a π c₂) :
    yangHeatTermPoly a t c₁ π P Ψ x = yangHeatTermPoly a t c₂ π P Ψ x := by
  cases N with
  | zero =>
    have heq : c₁ = c₂ := funext fun j => j.elim0
    rw [heq]
  | succ N' =>
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (N' + 1) => max (c₂ j - c₁ j) 0)
    have hC_ge : ∀ j : Fin (N' + 1), c₂ j - C ≤ c₁ j := fun j => by
      have hle : max (c₂ j - c₁ j) 0 ≤ C := Finset.le_sup' (fun r => max (c₂ r - c₁ r) 0) (Finset.mem_univ j)
      linarith [le_max_left (c₂ j - c₁ j) 0]
    have hC_nn : 0 ≤ C := by
      have hle : max (c₂ 0 - c₁ 0) 0 ≤ C := Finset.le_sup' (fun r => max (c₂ r - c₁ r) 0) (Finset.mem_univ 0)
      exact (le_max_right _ _).trans hle
    let mid1 : ℕ → Fin (N' + 1) → ℝ := fun m r => if r.val < m then c₂ r - C else c₁ r
    have hstep1 : ∀ m : ℕ, m ≤ N' + 1 → yangHeatTermPoly a t c₁ π P Ψ x = yangHeatTermPoly a t (mid1 m) π P Ψ x := by
      intro m
      induction m with
      | zero =>
        intro _
        have : mid1 0 = c₁ := funext fun r => by simp [mid1]
        rw [this]
      | succ m ih =>
        intro hm; rw [ih (by omega)]
        let j : Fin (N' + 1) := ⟨m, by omega⟩
        have hupd_hi : Function.update (mid1 m) j (c₁ j) = mid1 m := by
          funext r; by_cases hr : r = j
          · subst hr; simp [mid1, j]
          · simp [Function.update_of_ne hr]
        have hupd_lo : Function.update (mid1 m) j (c₂ j - C) = mid1 (m + 1) := by
          funext r; by_cases hr : r = j
          · subst hr; simp [mid1, j]
          · have hne : r.val ≠ m := fun h => hr (Fin.ext h)
            simp only [Function.update_of_ne hr, mid1, show r.val < m ↔ r.val < m + 1 by omega]
        rw [← hupd_hi, ← hupd_lo]; symm
        refine yangHeatTermPoly_shift_one_coord ha ht π hP_cont hP_diff hP_le hcont hcomp x j
          (mid1 m) (hC_ge j) fun y hy1 hy2 p hp => ?_
        have hp_lt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h1 := hc₁ p hp; have h2 := hc₂ p hp
        by_cases h1j : p.1 = j
        · have h2gt : ¬ p.2.val < m := by rw [h1j] at hp_lt; dsimp [j] at hp_lt; omega
          have h2ne : p.2 ≠ j := by intro h; rw [h1j, h] at hp_lt; exact lt_irrefl _ hp_lt
          rw [h1j, Function.update_self, Function.update_of_ne h2ne]; dsimp only [mid1]; rw [if_neg h2gt]
          have h1' : c₁ j - c₁ p.2 < -a := by rwa [h1j] at h1
          linarith
        · by_cases h2j : p.2 = j
          · have h1lt : p.1.val < m := by rw [h2j] at hp_lt; dsimp [j] at hp_lt; omega
            rw [h2j, Function.update_self, Function.update_of_ne h1j]; dsimp only [mid1]; rw [if_pos h1lt]
            have h2' : c₂ p.1 - c₂ j < -a := by rwa [h2j] at h2
            linarith
          · rw [Function.update_of_ne h1j, Function.update_of_ne h2j]; dsimp only [mid1]
            split_ifs with ha1 ha2
            · linarith
            · linarith [hC_ge p.1]
            · exfalso; omega
            · exact h1
    let mid2 : ℕ → Fin (N' + 1) → ℝ := fun m r => if r.val < m then c₂ r - C else c₂ r
    have hstep2 : ∀ m : ℕ, m ≤ N' + 1 → yangHeatTermPoly a t (mid2 m) π P Ψ x = yangHeatTermPoly a t c₂ π P Ψ x := by
      intro m
      induction m with
      | zero =>
        intro _
        have : mid2 0 = c₂ := funext fun r => by simp [mid2]
        rw [this]
      | succ m ih =>
        intro hm; rw [← ih (by omega)]
        let j : Fin (N' + 1) := ⟨m, by omega⟩
        have hupd_lo : Function.update (mid2 (m + 1)) j (c₂ j - C) = mid2 (m + 1) := by
          funext r; by_cases hr : r = j
          · subst hr; simp [mid2, j]
          · simp [Function.update_of_ne hr]
        have hupd_hi : Function.update (mid2 (m + 1)) j (c₂ j) = mid2 m := by
          funext r; by_cases hr : r = j
          · subst hr; simp [mid2, j]
          · have hne : r.val ≠ m := fun h => hr (Fin.ext h)
            simp only [Function.update_of_ne hr, mid2, show r.val < m + 1 ↔ r.val < m by omega]
        rw [← hupd_lo, ← hupd_hi]
        refine yangHeatTermPoly_shift_one_coord ha ht π hP_cont hP_diff hP_le hcont hcomp x j
          (mid2 (m + 1)) (by linarith) fun y hy1 hy2 p hp => ?_
        have hp_lt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h2 := hc₂ p hp
        by_cases h1j : p.1 = j
        · have h2gt : ¬ p.2.val < m + 1 := by rw [h1j] at hp_lt; dsimp [j] at hp_lt; omega
          have h2ne : p.2 ≠ j := by intro h; rw [h1j, h] at hp_lt; exact lt_irrefl _ hp_lt
          rw [h1j, Function.update_self, Function.update_of_ne h2ne]; dsimp only [mid2]; rw [if_neg h2gt]
          have h2' : c₂ j - c₂ p.2 < -a := by rwa [h1j] at h2
          linarith
        · by_cases h2j : p.2 = j
          · have h1lt : p.1.val < m + 1 := by rw [h2j] at hp_lt; dsimp [j] at hp_lt; omega
            rw [h2j, Function.update_self, Function.update_of_ne h1j]; dsimp only [mid2]; rw [if_pos h1lt]
            have h2' : c₂ p.1 - c₂ j < -a := by rwa [h2j] at h2
            linarith
          · rw [Function.update_of_ne h1j, Function.update_of_ne h2j]; dsimp only [mid2]
            split_ifs with ha1 ha2
            · linarith
            · linarith
            · exfalso; omega
            · exact h2
    have hmid_eq : mid1 (N' + 1) = mid2 (N' + 1) := by funext r; simp [mid1, mid2, r.isLt]
    rw [hstep1 (N' + 1) le_rfl, hmid_eq, hstep2 (N' + 1) le_rfl]

set_option maxHeartbeats 1600000 in
/-- **Uniform Gaussian spatial decay** on the closed Weyl chamber `{x | Antitone x}` for any
polynomial-weighted heat term `yangHeatTermPoly` uniformly on `t ∈ [t₀, t₁]` (`0 < t₀ ≤ t₁`).
Proof: shift contour to `c_r = x_{π⁻¹ r} / t + 2 a r`, which is ALWAYS pole-free on `Antitone x`! -/
theorem yangHeatTermPoly_gaussian_decay {N : ℕ} {a t₀ t₁ : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀) (ht01 : t₀ ≤ t₁)
    (π : PermN N) {P : (Fin N → ℂ) → ℂ}
    (hP_cont : Continuous P)
    (hP_diff : ∀ (z : Fin N → ℂ) (j : Fin N), Differentiable ℂ fun w => P (Function.update z j w))
    {CP : ℝ} (hP_le : ∀ z, ‖P z‖ ≤ CP * (1 + ∑ r : Fin N, ‖z r‖ ^ 2))
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) :
    ∃ K ≥ 0, ∀ (t : ℝ), t₀ ≤ t → t ≤ t₁ → ∀ (x : Fin N → ℝ), Antitone x →
      stateNorm (yangHeatTermPoly a t (canonContour N a) π P Ψ x) ≤
        K * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) := by
  have ht₁ : 0 < t₁ := lt_of_lt_of_le ht₀ ht01
  obtain ⟨R, M, hR_nn, hM_nn, hA_le⟩ := stateNorm_yangA_chamberFT_le ha ha π hcont hcomp
  obtain ⟨C_A0, hCA0_eq⟩ : ∃ v : ℝ, v = (1 + 2 * a / a) ^ (N * N) *
      ((Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M) := ⟨_, rfl⟩
  have hCA0_nn : 0 ≤ C_A0 := by rw [hCA0_eq]; positivity
  have hA_le' : ∀ (c : Fin N → ℝ), (∀ p ∈ invPairs π, a ≤ |(c p.1 - c p.2) + a|) →
      ∀ k : Fin N → ℝ, stateNorm (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k))) ≤
        C_A0 * Real.exp (R * ∑ r : Fin N, |c r|) := fun c hc k => by
    rw [hCA0_eq]; exact hA_le c hc k
  -- Constant controlling `k`-integral of `(1 + ∑ (k_r)^2) * exp(-(t₀/2) ∑ k_r^2)`
  obtain ⟨K1, hK1_nn, hK1⟩ := poly_exp_neg_sq_le (half_pos ht₀)
  let K0 : ℝ := max 1 ((t₀ / 2)⁻¹)
  have hK0_nn : 0 ≤ K0 := le_trans zero_le_one (le_max_left _ _)
  let M_k : ℝ := max K0 K1 ^ N * (∫ k : Fin N → ℝ, ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹)
  have hMk_nn : 0 ≤ M_k := mul_nonneg (pow_nonneg (le_trans hK0_nn (le_max_left _ _)) _)
    (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (by positivity))
  -- Constant controlling polynomial + linear in `|x|` vs `exp(-|x|^2 / (4 t₁))`
  let d : Fin N → ℝ := canonContour N a
  let D2 : ℝ := ∑ r : Fin N, (d r) ^ 2
  let D1 : ℝ := ∑ r : Fin N, |d r|
  -- Elementary bound: for any `s ≥ 0`, `s^2 ≤ (4 t₁) * exp(s^2 / (4 t₁))`? Better:
  -- For all `x`, `-(1/(2 t₁)) |x|^2 + (R / t₀) ∑ |x_j| + ln(1 + 2 |x|^2 / t₀^2) ≤ -(1/(4 t₁)) |x|^2 + C`
  -- Prove directly: for all `u ≥ 0`, `(1 + u^2) * exp(-(1/(8 t₁)) u^2) ≤ ...`
  -- Even simpler: `-(∑ x_j^2)/(2 t) + (R/t) ∑ |x_j| + ...`
  -- Split `-(∑ x_j^2)/(2 t) ≤ -(∑ x_j^2)/(2 t₁) = -(∑ x_j^2)/(4 t₁) - (∑ x_j^2)/(8 t₁) - (∑ x_j^2)/(8 t₁)`:
  -- 1. `(R/t) |x_j| - x_j^2/(8 t₁) ≤ 2 t₁ (R/t₀)^2` (complete the square!)
  -- 2. `(2/t₀^2) |x|^2 * exp(-|x|^2 / (8 t₁)) ≤ (2/t₀^2) * (8 t₁)` (since `u * e^{-u} ≤ 1`!)
  let C_sq : ℝ := Real.exp ((N : ℝ) * (2 * t₁ * (R / t₀) ^ 2) + (t₁ / 2) * D2 + R * D1)
  let C_poly : ℝ := (1 + 2 * D2) + (2 / t₀ ^ 2) * (8 * t₁) + (N : ℝ)
  let K : ℝ := (Fintype.card (PermN N) : ℝ) * ((2 * Real.pi) ^ N)⁻¹ * max CP 0 * C_A0 * M_k * C_sq * C_poly
  refine ⟨K, by positivity, fun t ht1 ht2 x hx_anti => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le ht₀ ht1
  -- Shifted contour `c_r := x (π⁻¹ r) / t + 2 a r`
  let c : Fin N → ℝ := fun r => x (π⁻¹ r) / t + d r
  have hc_sep : ∀ p ∈ invPairs π, a ≤ |(c p.1 - c p.2) + a| := by
    intro p hp
    have h1 : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h2 : (π⁻¹ p.2) < (π⁻¹ p.1) := (Finset.mem_filter.mp hp).2
    have hx_le : x (π⁻¹ p.1) ≤ x (π⁻¹ p.2) := hx_anti h2.le
    have hdiv_le : x (π⁻¹ p.1) / t ≤ x (π⁻¹ p.2) / t := div_le_div_of_nonneg_right hx_le ht.le
    have hdiff : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast h1
    have hd_le : d p.1 - d p.2 ≤ -2 * a := by dsimp [d, canonContour]; nlinarith
    have hneg : c p.1 - c p.2 + a ≤ -a := by dsimp [c]; linarith
    rw [abs_of_neg (by linarith)]; linarith
  have hc_pf : ContourPoleFreeFor a π c := fun p hp => by
    have h1 : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h2 : (π⁻¹ p.2) < (π⁻¹ p.1) := (Finset.mem_filter.mp hp).2
    have hx_le : x (π⁻¹ p.1) ≤ x (π⁻¹ p.2) := hx_anti h2.le
    have hdiv_le : x (π⁻¹ p.1) / t ≤ x (π⁻¹ p.2) / t := div_le_div_of_nonneg_right hx_le ht.le
    have hdiff : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast h1
    have hd_le : d p.1 - d p.2 ≤ -2 * a := by dsimp [d, canonContour]; nlinarith
    dsimp [c]; linarith
  rw [yangHeatTermPoly_contour_eq ha ht π hP_cont hP_diff hP_le hcont hcomp x (canonContour_poleFree ha π) hc_pf]
  -- Exact cancellation of cross term in `planeWave * gaussFactor`!
  have hpw_g : ∀ k : Fin N → ℝ,
      ‖planeWave x π (contourPt c k)‖ * ‖gaussFactor t (contourPt c k)‖ =
        Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2) *
          Real.exp (-(t / 2) * ∑ r : Fin N, (k r) ^ 2) := by
    intro k
    rw [planeWave_norm_eq, gaussFactor_norm, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsum1 : ∑ j : Fin N, (contourPt c k (π j)).im * x j = ∑ r : Fin N, c r * x (π⁻¹ r) := by
      have heq := Fintype.sum_equiv π (fun j => c (π j) * x j) (fun r => c r * x (π⁻¹ r))
        (fun j => by simp)
      simpa [contourPt] using heq
    have hsum2 : ∑ r : Fin N, ((contourPt c k r).re ^ 2 - (contourPt c k r).im ^ 2) =
        (∑ r : Fin N, (k r) ^ 2) - ∑ r : Fin N, (c r) ^ 2 := by
      simp [contourPt, Finset.sum_sub_distrib]
    have hsum_c : (t / 2) * ∑ r : Fin N, (c r) ^ 2 - ∑ r : Fin N, c r * x (π⁻¹ r) =
        -(∑ r : Fin N, (x (π⁻¹ r)) ^ 2) / (2 * t) + (t / 2) * D2 := by
      have hterm : ∀ r : Fin N, (t / 2) * (c r) ^ 2 - c r * x (π⁻¹ r) =
          -(x (π⁻¹ r)) ^ 2 / (2 * t) + (t / 2) * (d r) ^ 2 := fun r => by
        dsimp [c]; field_simp [ht.ne']; ring
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rfl
    have hsum_x : ∑ r : Fin N, (x (π⁻¹ r)) ^ 2 = ∑ j : Fin N, (x j) ^ 2 :=
      Fintype.sum_equiv π⁻¹ _ _ (fun _ => rfl)
    rw [hsum1, hsum2]
    rw [hsum_x] at hsum_c
    calc -∑ r : Fin N, c r * x (π⁻¹ r) + -(t / 2) * ((∑ r : Fin N, (k r) ^ 2) - ∑ r : Fin N, (c r) ^ 2)
        = ((t / 2) * ∑ r : Fin N, (c r) ^ 2 - ∑ r : Fin N, c r * x (π⁻¹ r)) + -(t / 2) * ∑ r : Fin N, (k r) ^ 2 := by ring
      _ = -(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2 + -(t / 2) * ∑ r : Fin N, (k r) ^ 2 := by rw [hsum_c]
  -- Bound `∑ |c r|` and `∑ (c r)^2` in terms of `x`
  have hsum_c_abs : R * ∑ r : Fin N, |c r| ≤ (R / t) * ∑ j : Fin N, |x j| + R * D1 := by
    have h1 : ∑ r : Fin N, |c r| ≤ (1 / t) * ∑ r : Fin N, |x (π⁻¹ r)| + D1 := by
      calc ∑ r : Fin N, |c r| ≤ ∑ r : Fin N, (|x (π⁻¹ r) / t| + |d r|) :=
            Finset.sum_le_sum fun r _ => abs_add_le _ _
        _ = ∑ r : Fin N, ((1 / t) * |x (π⁻¹ r)| + |d r|) := by
            refine Finset.sum_congr rfl fun r _ => by rw [abs_div, abs_of_pos ht]; ring
        _ = (1 / t) * ∑ r : Fin N, |x (π⁻¹ r)| + D1 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hperm : ∑ r : Fin N, |x (π⁻¹ r)| = ∑ j : Fin N, |x j| :=
      Fintype.sum_equiv π⁻¹ _ _ (fun _ => rfl)
    rw [hperm] at h1
    calc R * ∑ r : Fin N, |c r| ≤ R * ((1 / t) * ∑ j : Fin N, |x j| + D1) :=
          mul_le_mul_of_nonneg_left h1 hR_nn
      _ = (R / t) * ∑ j : Fin N, |x j| + R * D1 := by ring
  have hsum_c_sq : ∑ r : Fin N, (c r) ^ 2 ≤ (2 / t₀ ^ 2) * ∑ j : Fin N, (x j) ^ 2 + 2 * D2 := by
    have hperm : ∑ r : Fin N, (x (π⁻¹ r)) ^ 2 = ∑ j : Fin N, (x j) ^ 2 :=
      Fintype.sum_equiv π⁻¹ _ _ (fun _ => rfl)
    have hterm_eq : ∑ r : Fin N, 2 * (x (π⁻¹ r) / t) ^ 2 = (2 / t ^ 2) * ∑ r : Fin N, (x (π⁻¹ r)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    calc ∑ r : Fin N, (c r) ^ 2
        ≤ ∑ r : Fin N, (2 * (x (π⁻¹ r) / t) ^ 2 + 2 * (d r) ^ 2) :=
          Finset.sum_le_sum fun r _ => by dsimp [c]; nlinarith [sq_nonneg (x (π⁻¹ r) / t - d r)]
      _ = (2 / t ^ 2) * ∑ r : Fin N, (x (π⁻¹ r)) ^ 2 + 2 * D2 := by
          rw [Finset.sum_add_distrib, hterm_eq, ← Finset.mul_sum]
      _ ≤ (2 / t₀ ^ 2) * ∑ j : Fin N, (x j) ^ 2 + 2 * D2 := by
          rw [hperm]
          have hinv : 2 / t ^ 2 ≤ 2 / t₀ ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht₀) (sq_le_sq' (by linarith) ht1)
          exact add_le_add_right (mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
  -- Bound the exponential and polynomial factors in `x`
  have hx_exp : (1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) *
      Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2 + R * ∑ r : Fin N, |c r|) ≤
      (C_sq * C_poly) * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) := by
    set Sx : ℝ := ∑ j : Fin N, (x j) ^ 2
    have hSx_nn : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : -(Sx / (2 * t)) ≤ -(Sx / (2 * t₁)) := by
      have := div_le_div_of_nonneg_left hSx_nn (by positivity : 0 < 2 * t) (by linarith : 2 * t ≤ 2 * t₁)
      linarith
    have h2 : (R / t) * ∑ j : Fin N, |x j| - Sx / (8 * t₁) ≤ (N : ℝ) * (2 * t₁ * (R / t₀) ^ 2) := by
      have hRt : R / t ≤ R / t₀ := div_le_div_of_nonneg_left hR_nn ht₀ ht1
      calc (R / t) * ∑ j : Fin N, |x j| - Sx / (8 * t₁)
          ≤ (R / t₀) * ∑ j : Fin N, |x j| - Sx / (8 * t₁) :=
            sub_le_sub_right (mul_le_mul_of_nonneg_right hRt (Finset.sum_nonneg fun _ _ => abs_nonneg _)) _
        _ = ∑ j : Fin N, ((R / t₀) * |x j| - (x j) ^ 2 / (8 * t₁)) := by
            dsimp [Sx]; rw [Finset.mul_sum, Finset.sum_div, Finset.sum_sub_distrib]
        _ ≤ ∑ _j : Fin N, (2 * t₁ * (R / t₀) ^ 2) := Finset.sum_le_sum fun j _ => by
            have hdiv : (R / t₀) * |x j| - (x j) ^ 2 / (8 * t₁) ≤ 2 * t₁ * (R / t₀) ^ 2 := by
              rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
              have h8 : 0 < 8 * t₁ := by positivity
              rw [le_div_iff₀ h8]
              have hax : |x j| ^ 2 = (x j) ^ 2 := sq_abs _
              nlinarith [sq_nonneg (|x j| - 4 * t₁ * (R / t₀))]
            exact hdiv
        _ = (N : ℝ) * (2 * t₁ * (R / t₀) ^ 2) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hexp_split : Real.exp (-(Sx / (2 * t)) + (t / 2) * D2 + R * ∑ r : Fin N, |c r|) ≤
        C_sq * Real.exp (-(Sx / (8 * t₁))) * Real.exp (-(Sx / (4 * t₁))) := by
      dsimp only [C_sq]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have htD2 : (t / 2) * D2 ≤ (t₁ / 2) * D2 :=
        mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hdecomp : -(Sx / (2 * t₁)) = -(Sx / (8 * t₁)) - Sx / (8 * t₁) - Sx / (4 * t₁) := by ring
      linarith [h1, h2, hsum_c_abs, htD2, hdecomp]
    have hpoly_exp : (1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) * Real.exp (-(Sx / (8 * t₁))) ≤ C_poly := by
      have hu : (Sx / (8 * t₁)) * Real.exp (-(Sx / (8 * t₁))) ≤ 1 := by
        have h1' : Sx / (8 * t₁) ≤ Real.exp (Sx / (8 * t₁)) :=
          (lt_of_lt_of_le (by linarith) (Real.add_one_le_exp _)).le
        rw [Real.exp_neg]
        calc (Sx / (8 * t₁)) * (Real.exp (Sx / (8 * t₁)))⁻¹
            ≤ Real.exp (Sx / (8 * t₁)) * (Real.exp (Sx / (8 * t₁)))⁻¹ :=
              mul_le_mul_of_nonneg_right h1' (inv_nonneg.mpr (Real.exp_pos _).le)
          _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
      have hexp_le1 : Real.exp (-(Sx / (8 * t₁))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hSx_nn (by positivity)))
      have hSx_bound : Sx * Real.exp (-(Sx / (8 * t₁))) ≤ 8 * t₁ := by
        have h8 : 0 < 8 * t₁ := by positivity
        calc Sx * Real.exp (-(Sx / (8 * t₁)))
            = (8 * t₁) * ((Sx / (8 * t₁)) * Real.exp (-(Sx / (8 * t₁)))) := by field_simp [h8.ne']
          _ ≤ (8 * t₁) * 1 := mul_le_mul_of_nonneg_left hu h8.le
          _ = 8 * t₁ := mul_one _
      calc (1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) * Real.exp (-(Sx / (8 * t₁)))
          ≤ ((1 + 2 * D2 + (N : ℝ)) + (2 / t₀ ^ 2) * Sx) * Real.exp (-(Sx / (8 * t₁))) :=
            mul_le_mul_of_nonneg_right (by linarith [hsum_c_sq]) (Real.exp_pos _).le
        _ = (1 + 2 * D2 + (N : ℝ)) * Real.exp (-(Sx / (8 * t₁))) +
              (2 / t₀ ^ 2) * (Sx * Real.exp (-(Sx / (8 * t₁)))) := by ring
        _ ≤ (1 + 2 * D2 + (N : ℝ)) * 1 + (2 / t₀ ^ 2) * (8 * t₁) :=
            add_le_add (mul_le_mul_of_nonneg_left hexp_le1 (by positivity))
              (mul_le_mul_of_nonneg_left hSx_bound (by positivity))
        _ = C_poly := by dsimp [C_poly]; ring
    have hnd1 : -(∑ j : Fin N, (x j) ^ 2) / (2 * t) = -(Sx / (2 * t)) := by dsimp [Sx]; ring
    have hnd2 : -(∑ j : Fin N, (x j) ^ 2) / (4 * t₁) = -(Sx / (4 * t₁)) := by dsimp [Sx]; ring
    rw [hnd1, hnd2]
    have hpref_c : 0 ≤ 1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ) :=
      add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Nat.cast_nonneg N)
    calc (1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) *
            Real.exp (-(Sx / (2 * t)) + (t / 2) * D2 + R * ∑ r : Fin N, |c r|)
        ≤ (1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) *
            (C_sq * Real.exp (-(Sx / (8 * t₁))) * Real.exp (-(Sx / (4 * t₁)))) :=
          mul_le_mul_of_nonneg_left hexp_split hpref_c
      _ = C_sq * ((1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) * Real.exp (-(Sx / (8 * t₁)))) *
            Real.exp (-(Sx / (4 * t₁))) := by ring
      _ ≤ (C_sq * C_poly) * Real.exp (-(Sx / (4 * t₁))) := by
          have hCsq_nn : 0 ≤ C_sq := (Real.exp_pos _).le
          have h1 := mul_le_mul_of_nonneg_left hpoly_exp hCsq_nn
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- Now bound each component `τ` of `yangHeatTermPoly`
  have hcomp_bound : ∀ τ : PermN N,
      ‖yangHeatTermPoly a t c π P Ψ x τ‖ ≤
        ((2 * Real.pi) ^ N)⁻¹ * max CP 0 * C_A0 * M_k * C_sq * C_poly *
          Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) := by
    intro τ
    unfold yangHeatTermPoly
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    -- Bound the `k`-integral by `max CP 0 * C_A0 * (1 + ∑ c_r^2 + N) * exp(...) * M_k`
    let C_k : ℝ := max CP 0 * C_A0 * (1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) *
      Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2 + R * ∑ r : Fin N, |c r|) *
      max K0 K1 ^ N
    have hint_k : Integrable (fun k : Fin N → ℝ => C_k * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹) volume :=
      (integrable_prod_inv_one_add_sq N).const_mul C_k
    have hpt_k : ∀ k : Fin N → ℝ,
        ‖P (contourPt c k) * planeWave x π (contourPt c k) * gaussFactor t (contourPt c k) *
          (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)‖ ≤
        C_k * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹ := by
      intro k
      simp only [norm_mul]
      have h1 : ‖P (contourPt c k)‖ ≤ max CP 0 * (1 + ∑ r : Fin N, (c r) ^ 2 + ∑ r : Fin N, (k r) ^ 2) := by
        refine (hP_le (contourPt c k)).trans ?_
        refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
        have hsq : ∀ r : Fin N, ‖contourPt c k r‖ ^ 2 = (k r) ^ 2 + (c r) ^ 2 := fun r => by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [contourPt]; ring
        simp_rw [hsq, Finset.sum_add_distrib]; linarith
      have hA : ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ ≤
          C_A0 * Real.exp (R * ∑ r : Fin N, |c r|) :=
        (Finset.single_le_sum (f := fun σ => ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) σ‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans (hA_le' c hc_sep k)
      have hexp_k : Real.exp (-(t / 2) * ∑ r : Fin N, (k r) ^ 2) ≤ Real.exp (-(t₀ / 2) * ∑ r : Fin N, (k r) ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hpoly_k : (1 + ∑ r : Fin N, (c r) ^ 2 + ∑ r : Fin N, (k r) ^ 2) *
          Real.exp (-(t₀ / 2) * ∑ r : Fin N, (k r) ^ 2) ≤
          (1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) * (max K0 K1 ^ N * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹) := by
        have hexp_prod : Real.exp (-(t₀ / 2) * ∑ r : Fin N, (k r) ^ 2) =
            ∏ r : Fin N, Real.exp (-(t₀ / 2) * (k r) ^ 2) := by
          rw [Finset.mul_sum, Real.exp_sum]
        have ht0_dom : Real.exp (-(t₀ / 2) * ∑ r : Fin N, (k r) ^ 2) ≤
            max K0 K1 ^ N * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹ := by
          rw [hexp_prod]
          calc ∏ r : Fin N, Real.exp (-(t₀ / 2) * (k r) ^ 2)
              ≤ ∏ r : Fin N, (max K0 K1 * (1 + (k r) ^ 2)⁻¹) :=
                Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun r _ =>
                  (exp_neg_sq_le_inv_one_add_sq (half_pos ht₀) (k r)).trans
                    (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity)))
            _ = max K0 K1 ^ N * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have htr_dom : ∀ r : Fin N, (k r) ^ 2 * Real.exp (-(t₀ / 2) * ∑ s : Fin N, (k s) ^ 2) ≤
            max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹ := by
          intro r
          refine (mul_le_mul_of_nonneg_right (by linarith : (k r) ^ 2 ≤ 1 + (k r) ^ 2) (Real.exp_pos _).le).trans ?_
          rw [hexp_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), ← mul_assoc]
          have h1' := (hK1 (k r)).trans
            (mul_le_mul_of_nonneg_right (le_max_right K0 K1) (inv_nonneg.mpr (by positivity)))
          have h2' : ∏ s ∈ Finset.univ.erase r, Real.exp (-(t₀ / 2) * (k s) ^ 2) ≤
              ∏ s ∈ Finset.univ.erase r, (max K0 K1 * (1 + (k s) ^ 2)⁻¹) :=
            Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun s _ =>
              (exp_neg_sq_le_inv_one_add_sq (half_pos ht₀) (k s)).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity)))
          refine (mul_le_mul h1' h2' (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
            (mul_nonneg (le_trans hK0_nn (le_max_left _ _)) (inv_nonneg.mpr (by positivity)))).trans_eq ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r),
            Finset.card_univ, Fintype.card_fin]
          have hpe := Finset.mul_prod_erase Finset.univ (fun s => (1 + (k s) ^ 2)⁻¹) (Finset.mem_univ r)
          have hpow : max K0 K1 * max K0 K1 ^ (N - 1) = max K0 K1 ^ N := by
            cases N with
            | zero => exact r.elim0
            | succ m => simp [pow_succ, mul_comm]
          calc (max K0 K1 * (1 + (k r) ^ 2)⁻¹) * (max K0 K1 ^ (N - 1) * ∏ s ∈ Finset.univ.erase r, (1 + (k s) ^ 2)⁻¹)
              = (max K0 K1 * max K0 K1 ^ (N - 1)) * ((1 + (k r) ^ 2)⁻¹ * ∏ s ∈ Finset.univ.erase r, (1 + (k s) ^ 2)⁻¹) := by ring
            _ = max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹ := by rw [hpow, hpe]
        rw [add_mul, Finset.sum_mul]
        calc (1 + ∑ r : Fin N, (c r) ^ 2) * Real.exp (-(t₀ / 2) * ∑ r : Fin N, (k r) ^ 2) +
                ∑ r : Fin N, (k r) ^ 2 * Real.exp (-(t₀ / 2) * ∑ s : Fin N, (k s) ^ 2)
            ≤ (1 + ∑ r : Fin N, (c r) ^ 2) * (max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹) +
                ∑ _r : Fin N, (max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹) :=
              add_le_add (mul_le_mul_of_nonneg_left ht0_dom (by positivity))
                (Finset.sum_le_sum fun r _ => htr_dom r)
          _ = (1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) * (max K0 K1 ^ N * ∏ s : Fin N, (1 + (k s) ^ 2)⁻¹) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hnn_P1 : 0 ≤ max CP 0 * (1 + ∑ r : Fin N, (c r) ^ 2 + ∑ r : Fin N, (k r) ^ 2) :=
        mul_nonneg (le_max_right _ _) (add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hnn_pwg : 0 ≤ Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2) *
          Real.exp (-(t₀ / 2) * ∑ r : Fin N, (k r) ^ 2) :=
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hnn_pref_k : 0 ≤ max CP 0 * C_A0 *
          Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2 + R * ∑ r : Fin N, |c r|) :=
        mul_nonneg (mul_nonneg (le_max_right _ _) hCA0_nn) (Real.exp_pos _).le
      calc ‖P (contourPt c k)‖ * ‖planeWave x π (contourPt c k)‖ * ‖gaussFactor t (contourPt c k)‖ *
              ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖
          = ‖P (contourPt c k)‖ * (‖planeWave x π (contourPt c k)‖ * ‖gaussFactor t (contourPt c k)‖) *
              ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ := by ring
        _ ≤ (max CP 0 * (1 + ∑ r : Fin N, (c r) ^ 2 + ∑ r : Fin N, (k r) ^ 2)) *
              (Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2) *
                Real.exp (-(t₀ / 2) * ∑ r : Fin N, (k r) ^ 2)) *
              (C_A0 * Real.exp (R * ∑ r : Fin N, |c r|)) := by
            rw [hpw_g k]
            have hexp_x_nn : 0 ≤ Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2) := (Real.exp_pos _).le
            have hpw_le := mul_le_mul_of_nonneg_left hexp_k hexp_x_nn
            have ha1 := mul_le_mul h1 hpw_le (mul_nonneg hexp_x_nn (Real.exp_pos _).le) hnn_P1
            exact mul_le_mul ha1 hA (norm_nonneg _) (mul_nonneg hnn_P1 hnn_pwg)
        _ = (max CP 0 * C_A0 * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2 + R * ∑ r : Fin N, |c r|)) *
              ((1 + ∑ r : Fin N, (c r) ^ 2 + ∑ r : Fin N, (k r) ^ 2) * Real.exp (-(t₀ / 2) * ∑ r : Fin N, (k r) ^ 2)) := by
            rw [show Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2 + R * ∑ r : Fin N, |c r|) =
                Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2) * Real.exp (R * ∑ r : Fin N, |c r|)
              from Real.exp_add _ _]
            ring
        _ ≤ (max CP 0 * C_A0 * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2 + R * ∑ r : Fin N, |c r|)) *
              ((1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) * (max K0 K1 ^ N * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹)) :=
            mul_le_mul_of_nonneg_left hpoly_k hnn_pref_k
        _ = C_k * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹ := by dsimp only [C_k]; ring
    have hint_le : ‖∫ k : Fin N → ℝ, P (contourPt c k) * planeWave x π (contourPt c k) *
        gaussFactor t (contourPt c k) * (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)‖ ≤
        max CP 0 * C_A0 * M_k * (C_sq * C_poly) * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) := by
      have hmono : (∫ k : Fin N → ℝ, ‖P (contourPt c k) * planeWave x π (contourPt c k) *
              gaussFactor t (contourPt c k) * (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)‖) ≤
          ∫ k : Fin N → ℝ, C_k * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_k (Eventually.of_forall hpt_k)
      calc ‖∫ k : Fin N → ℝ, P (contourPt c k) * planeWave x π (contourPt c k) *
              gaussFactor t (contourPt c k) * (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)‖
          ≤ ∫ k : Fin N → ℝ, ‖P (contourPt c k) * planeWave x π (contourPt c k) *
              gaussFactor t (contourPt c k) * (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ k : Fin N → ℝ, C_k * ∏ r : Fin N, (1 + (k r) ^ 2)⁻¹ := hmono
        _ = max CP 0 * C_A0 * M_k *
              ((1 + ∑ r : Fin N, (c r) ^ 2 + (N : ℝ)) *
                Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (2 * t) + (t / 2) * D2 + R * ∑ r : Fin N, |c r|)) := by
            rw [integral_const_mul]; dsimp [C_k, M_k]; ring
        _ ≤ max CP 0 * C_A0 * M_k * ((C_sq * C_poly) * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁))) :=
            mul_le_mul_of_nonneg_left hx_exp (mul_nonneg (mul_nonneg (le_max_right _ _) hCA0_nn) hMk_nn)
        _ = max CP 0 * C_A0 * M_k * (C_sq * C_poly) * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) := by ring
    calc ((2 * Real.pi) ^ N)⁻¹ * ‖∫ k, P (contourPt c k) * planeWave x π (contourPt c k) *
            gaussFactor t (contourPt c k) * (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)‖
        ≤ ((2 * Real.pi) ^ N)⁻¹ * (max CP 0 * C_A0 * M_k * (C_sq * C_poly) *
            Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁))) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (pow_nonneg (by positivity) _))
      _ = ((2 * Real.pi) ^ N)⁻¹ * max CP 0 * C_A0 * M_k * C_sq * C_poly *
            Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) := by ring
  unfold stateNorm
  calc ∑ τ : PermN N, ‖yangHeatTermPoly a t c π P Ψ x τ‖
      ≤ ∑ _τ : PermN N, (((2 * Real.pi) ^ N)⁻¹ * max CP 0 * C_A0 * M_k * C_sq * C_poly *
          Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁))) :=
        Finset.sum_le_sum fun τ _ => hcomp_bound τ
    _ = K * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) := by
        simp [Finset.sum_const, Finset.card_univ, K]; ring

set_option maxHeartbeats 800000 in
/-- Uniform Gaussian spatial decay for `yangHeatVec`, `yangHeatDt`, `yangHeatDx`, `yangHeatDxx`
simultaneously on `t ∈ [t₀, t₁]` and `Antitone x`. -/
theorem yangHeatVec_all_gaussian_decay {N : ℕ} {a t₀ t₁ : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀) (ht01 : t₀ ≤ t₁)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) :
    ∃ K ≥ 0, ∀ (t : ℝ), t₀ ≤ t → t ≤ t₁ → ∀ (x : Fin N → ℝ), Antitone x →
      stateNorm (yangHeatVec a t Ψ x) ≤ K * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) ∧
      stateNorm (yangHeatDt a t Ψ x) ≤ K * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) ∧
      (∀ j : Fin N, stateNorm (yangHeatDx a t Ψ x j) ≤ K * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁))) ∧
      (∀ j : Fin N, stateNorm (yangHeatDxx a t Ψ x j) ≤ K * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁))) := by
  have h0 : ∀ π : PermN N, ∃ K ≥ 0, ∀ t, t₀ ≤ t → t ≤ t₁ → ∀ x, Antitone x →
      stateNorm (yangHeatTerm a t (canonContour N a) π Ψ x) ≤ K * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) :=
    fun π => by
      obtain ⟨K, hK, hle⟩ := yangHeatTermPoly_gaussian_decay ha ht₀ ht01 π (P := fun _ => 1)
        continuous_const (fun _ _ => differentiable_const _) (CP := 1)
        (fun z => by simp; positivity) hcont hcomp
      refine ⟨K, hK, fun t ht1 ht2 x hx => ?_⟩
      have heq : yangHeatTerm a t (canonContour N a) π Ψ x =
          yangHeatTermPoly a t (canonContour N a) π (fun _ => 1) Ψ x := by
        funext τ; simp [yangHeatTerm, yangHeatTermPoly]
      rw [heq]; exact hle t ht1 ht2 x hx
  have hdt : ∀ π : PermN N, ∃ K ≥ 0, ∀ t, t₀ ≤ t → t ≤ t₁ → ∀ x, Antitone x →
      stateNorm (yangHeatTermPoly a t (canonContour N a) π
        (fun z => -((1 / 2 : ℝ) : ℂ) * ∑ r : Fin N, (z r) ^ 2) Ψ x) ≤
        K * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / (4 * t₁)) :=
    fun π => yangHeatTermPoly_gaussian_decay ha ht₀ ht01 π
      (continuous_const.mul (continuous_finset_sum _ fun r _ => (continuous_apply r).pow 2))
      (fun z j => (Differentiable.sum fun r _ => by
        by_cases hr : r = j
        · subst hr; simp only [Function.update_self]; exact differentiable_pow 2
        · simp only [Function.update_of_ne hr]; exact differentiable_const _).const_mul _)
      (CP := 1 / 2) (fun z => by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc ‖∑ r : Fin N, (z r) ^ 2‖ ≤ ∑ r : Fin N, ‖(z r) ^ 2‖ := norm_sum_le _ _
          _ = ∑ r : Fin N, ‖z r‖ ^ 2 := by simp [norm_pow]
          _ ≤ 1 + ∑ r : Fin N, ‖z r‖ ^ 2 := by linarith)
      hcont hcomp
  have hdx : ∀ (j : Fin N) (π : PermN N), ∃ K ≥ 0, ∀ t, t₀ ≤ t → t ≤ t₁ → ∀ x, Antitone x →
      stateNorm (yangHeatTermPoly a t (canonContour N a) π
        (fun z => Complex.I * z (π j)) Ψ x) ≤
        K * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) :=
    fun j π => yangHeatTermPoly_gaussian_decay ha ht₀ ht01 π
      (continuous_const.mul (continuous_apply (π j)))
      (fun z l => by
        by_cases hl : π j = l
        · rw [hl]; simp only [Function.update_self]; exact differentiable_id.const_mul _
        · simp only [Function.update_of_ne hl]; exact differentiable_const _)
      (CP := 1) (fun z => by
        rw [norm_mul, Complex.norm_I, one_mul, one_mul]
        have h1 : ‖z (π j)‖ ≤ 1 + ‖z (π j)‖ ^ 2 := by nlinarith [norm_nonneg (z (π j))]
        have h2 : ‖z (π j)‖ ^ 2 ≤ ∑ r : Fin N, ‖z r‖ ^ 2 :=
          Finset.single_le_sum (f := fun r : Fin N => ‖z r‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (π j))
        linarith)
      hcont hcomp
  have hdxx : ∀ (j : Fin N) (π : PermN N), ∃ K ≥ 0, ∀ t, t₀ ≤ t → t ≤ t₁ → ∀ x, Antitone x →
      stateNorm (yangHeatTermPoly a t (canonContour N a) π
        (fun z => -(z (π j)) ^ 2) Ψ x) ≤
        K * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) :=
    fun j π => yangHeatTermPoly_gaussian_decay ha ht₀ ht01 π
      ((continuous_apply (π j)).pow 2).neg
      (fun z l => by
        by_cases hl : π j = l
        · rw [hl]; simp only [Function.update_self]; exact (differentiable_pow 2).neg
        · simp only [Function.update_of_ne hl]; exact differentiable_const _)
      (CP := 1) (fun z => by
        rw [norm_neg, norm_pow, one_mul]
        have h2 : ‖z (π j)‖ ^ 2 ≤ ∑ r : Fin N, ‖z r‖ ^ 2 :=
          Finset.single_le_sum (f := fun r : Fin N => ‖z r‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (π j))
        linarith)
      hcont hcomp
  choose K0 hK0_nn hK0 using h0
  choose Kdt hKdt_nn hKdt using hdt
  choose Kdx hKdx_nn hKdx using hdx
  choose Kdxx hKdxx_nn hKdxx using hdxx
  let K : ℝ := (∑ π : PermN N, K0 π) + (∑ π : PermN N, Kdt π) +
    (∑ j : Fin N, ∑ π : PermN N, Kdx j π) + (∑ j : Fin N, ∑ π : PermN N, Kdxx j π)
  have hK_nn : 0 ≤ K := by
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact Finset.sum_nonneg fun π _ => hK0_nn π
    · exact Finset.sum_nonneg fun π _ => hKdt_nn π
    · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun π _ => hKdx_nn j π
    · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun π _ => hKdxx_nn j π
  have hsn_sum : ∀ (f : PermN N → StateVec N),
      stateNorm (∑ π : PermN N, f π) ≤ ∑ π : PermN N, stateNorm (f π) := by
    intro f
    unfold stateNorm
    calc ∑ τ : PermN N, ‖(∑ π : PermN N, f π) τ‖
        ≤ ∑ τ : PermN N, ∑ π : PermN N, ‖f π τ‖ := Finset.sum_le_sum fun τ _ => by
          rw [Finset.sum_apply]; exact norm_sum_le _ _
      _ = ∑ π : PermN N, ∑ τ : PermN N, ‖f π τ‖ := Finset.sum_comm
  have hsum_vec : ∀ (t : ℝ) (x : Fin N → ℝ),
      yangHeatVec a t Ψ x = ∑ π : PermN N, yangHeatTerm a t (canonContour N a) π Ψ x := fun t x => by
    have hcon : (fun j : Fin N => 2 * a * (j.val : ℝ)) = canonContour N a := rfl
    unfold yangHeatVec yangHeatVecOn
    rw [hcon]
  have hS0_nn : 0 ≤ ∑ π : PermN N, K0 π := Finset.sum_nonneg fun π _ => hK0_nn π
  have hSdt_nn : 0 ≤ ∑ π : PermN N, Kdt π := Finset.sum_nonneg fun π _ => hKdt_nn π
  have hSdx_nn : 0 ≤ ∑ j : Fin N, ∑ π : PermN N, Kdx j π :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun π _ => hKdx_nn j π
  have hSdxx_nn : 0 ≤ ∑ j : Fin N, ∑ π : PermN N, Kdxx j π :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun π _ => hKdxx_nn j π
  refine ⟨K, hK_nn, fun t ht1 ht2 x hx => ⟨?_, ?_, fun j => ?_, fun j => ?_⟩⟩
  · calc stateNorm (yangHeatVec a t Ψ x)
        = stateNorm (∑ π : PermN N, yangHeatTerm a t (canonContour N a) π Ψ x) := by rw [hsum_vec t x]
      _ ≤ ∑ π : PermN N, stateNorm (yangHeatTerm a t (canonContour N a) π Ψ x) :=
          hsn_sum (fun π => yangHeatTerm a t (canonContour N a) π Ψ x)
      _ ≤ ∑ π : PermN N, K0 π * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) :=
          Finset.sum_le_sum fun π _ => hK0 π t ht1 ht2 x hx
      _ = (∑ π : PermN N, K0 π) * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) := (Finset.sum_mul ..).symm
      _ ≤ K * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) :=
          mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Real.exp_pos _).le
  · calc stateNorm (yangHeatDt a t Ψ x)
        ≤ ∑ π : PermN N, stateNorm (yangHeatTermPoly a t (canonContour N a) π
            (fun z => -((1 / 2 : ℝ) : ℂ) * ∑ r : Fin N, (z r) ^ 2) Ψ x) :=
          hsn_sum (fun π => yangHeatTermPoly a t (canonContour N a) π
            (fun z => -((1 / 2 : ℝ) : ℂ) * ∑ r : Fin N, (z r) ^ 2) Ψ x)
      _ ≤ ∑ π : PermN N, Kdt π * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) :=
          Finset.sum_le_sum fun π _ => hKdt π t ht1 ht2 x hx
      _ = (∑ π : PermN N, Kdt π) * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) := (Finset.sum_mul ..).symm
      _ ≤ K * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) :=
          mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Real.exp_pos _).le
  · calc stateNorm (yangHeatDx a t Ψ x j)
        ≤ ∑ π : PermN N, stateNorm (yangHeatTermPoly a t (canonContour N a) π
            (fun z => Complex.I * z (π j)) Ψ x) :=
          hsn_sum (fun π => yangHeatTermPoly a t (canonContour N a) π
            (fun z => Complex.I * z (π j)) Ψ x)
      _ ≤ ∑ π : PermN N, Kdx j π * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) :=
          Finset.sum_le_sum fun π _ => hKdx j π t ht1 ht2 x hx
      _ = (∑ π : PermN N, Kdx j π) * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) := (Finset.sum_mul ..).symm
      _ ≤ K * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) :=
          mul_le_mul_of_nonneg_right (by
            have h3 : ∑ π : PermN N, Kdx j π ≤ ∑ l : Fin N, ∑ π : PermN N, Kdx l π :=
              Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun π _ => hKdx_nn l π) (Finset.mem_univ j)
            dsimp [K]; linarith) (Real.exp_pos _).le
  · calc stateNorm (yangHeatDxx a t Ψ x j)
        ≤ ∑ π : PermN N, stateNorm (yangHeatTermPoly a t (canonContour N a) π
            (fun z => -(z (π j)) ^ 2) Ψ x) :=
          hsn_sum (fun π => yangHeatTermPoly a t (canonContour N a) π
            (fun z => -(z (π j)) ^ 2) Ψ x)
      _ ≤ ∑ π : PermN N, Kdxx j π * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) :=
          Finset.sum_le_sum fun π _ => hKdxx j π t ht1 ht2 x hx
      _ = (∑ π : PermN N, Kdxx j π) * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) := (Finset.sum_mul ..).symm
      _ ≤ K * Real.exp (-(∑ r : Fin N, (x r) ^ 2) / (4 * t₁)) :=
          mul_le_mul_of_nonneg_right (by
            have h4 : ∑ π : PermN N, Kdxx j π ≤ ∑ l : Fin N, ∑ π : PermN N, Kdxx l π :=
              Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun π _ => hKdxx_nn l π) (Finset.mem_univ j)
            dsimp [K]; linarith) (Real.exp_pos _).le

/-! ### Part 4: Self-contained Plancherel `L²` inequality on `ℝ^N` via Gaussian damping -/

/-- Exact Fourier transform of the `N`-dimensional real Gaussian:
`((2π)^N)⁻¹ ∫_k exp(-s ∑ k_j² + i ∑ k_j d_j) dk = ∏_j (4π s)^(-1/2) exp(-d_j² / (4 s))`. -/
theorem gaussian_fourier_eval {N : ℕ} {s : ℝ} (hs : 0 < s) (d : Fin N → ℝ) :
    ((2 * Real.pi : ℂ) ^ N)⁻¹ *
      (∫ k : Fin N → ℝ, Complex.exp (-((s : ℂ) * ∑ j : Fin N, (k j : ℂ) ^ 2) +
        Complex.I * ∑ j : Fin N, (k j : ℂ) * (d j : ℂ))) =
      ((∏ j : Fin N, (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-((d j) ^ 2) / (4 * s)) : ℝ) : ℂ) := by
  have hb : 0 < ((s : ℂ)).re := by simpa using hs
  have hrew : (fun k : Fin N → ℝ => Complex.exp (-((s : ℂ) * ∑ j : Fin N, (k j : ℂ) ^ 2) +
      Complex.I * ∑ j : Fin N, (k j : ℂ) * (d j : ℂ))) =
      fun k => Complex.exp (-(∑ j : Fin N, (s : ℂ) * (k j : ℂ) ^ 2) +
        ∑ j : Fin N, (Complex.I * (d j : ℂ)) * (k j : ℂ)) := by
    funext k; congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew, GaussianFourier.integral_cexp_neg_sum_mul_add (fun _ => hb) (fun j => Complex.I * (d j : ℂ))]
  have h2pi : ((2 * Real.pi : ℂ) ^ N)⁻¹ = ∏ _j : Fin N, ((2 * Real.pi : ℂ))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [h2pi, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hcpow : ((Real.pi : ℂ) / (s : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / s) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hs.le), Real.sqrt_eq_rpow]
  have hsq_i : (Complex.I * (d j : ℂ)) ^ 2 / (4 * (s : ℂ)) = ((-((d j) ^ 2) / (4 * s) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [hcpow, hsq_i, ← Complex.ofReal_exp]
  push_cast
  have hsqrt : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / s) = (Real.sqrt (4 * Real.pi * s))⁻¹ := by
    have h1 : 0 < 2 * Real.pi := by positivity
    have h2 : 0 < 4 * Real.pi * s := by positivity
    have h3 : (Real.sqrt (4 * Real.pi * s))⁻¹ = Real.sqrt ((4 * Real.pi * s)⁻¹) :=
      (Real.sqrt_inv _).symm
    rw [h3, ← Real.sqrt_sq (inv_nonneg.mpr h1.le), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp [Real.pi_pos.ne', hs.ne']; ring
  rw [← mul_assoc]
  norm_cast
  rw [hsqrt]

/-- Gaussian probability density integral `∫_u ∏_j (√(4π s))⁻¹ exp(-u_j²/(4s)) = 1`. -/
lemma integral_gaussian_prob {N : ℕ} {s : ℝ} (hs : 0 < s) :
    (∫ u : Fin N → ℝ, ∏ j : Fin N, (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-((u j) ^ 2) / (4 * s))) = 1 := by
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin N) (u : ℝ) =>
    (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(u ^ 2) / (4 * s)))]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [integral_const_mul]
  have hrew : (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * s))) = fun u => Real.exp (-(4 * s)⁻¹ * u ^ 2) := by
    funext u; congr 1; ring
  rw [hrew, integral_gaussian (4 * s)⁻¹]
  have h1 : Real.pi / (4 * s)⁻¹ = 4 * Real.pi * s := by field_simp [hs.ne']; ring
  rw [h1, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- **Plancherel `L²` inequality** on `ℝ^N` (both signs `σ = ±1`):
for `f ∈ L¹(ℝ^N) ∩ L²(ℝ^N)`,
`((2π)^N)⁻¹ ∫_k ‖∫_y exp(σ * i * k·y) f(y) dy‖² dk ≤ ∫_y ‖f(y)‖² dy`.
Proved in 25 lines via Gaussian damping `exp(-s |k|²)`, Fubini, AM-GM, and Fatou/MCT! -/
theorem placherel_le {N : ℕ} (σ : ℝ) (hσ : σ ^ 2 = 1) {f : (Fin N → ℝ) → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    let F : (Fin N → ℝ) → ℂ := fun k => ∫ y : Fin N → ℝ, Complex.exp ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (y j : ℂ)) * f y
    Integrable (fun k => ‖F k‖ ^ 2) volume ∧
      ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, ‖F k‖ ^ 2) ≤ ∫ y : Fin N → ℝ, ‖f y‖ ^ 2 := by
  intro F
  have hF_cont : Continuous F := by
    refine MeasureTheory.continuous_of_dominated (bound := fun y => ‖f y‖) ?_ ?_ hf1.norm ?_
    · intro k
      refine Continuous.aestronglyMeasurable ?_ |>.mul hf1.aestronglyMeasurable
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finset_sum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))
    · intro k
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (y j : ℂ)).re = 0 := by
        simp [Complex.im_sum, mul_im, ofReal_im, ofReal_re]
      rw [hre, Real.exp_zero, one_mul]
    · refine Eventually.of_forall fun y => Continuous.mul ?_ continuous_const
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finset_sum _ fun j _ => (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))
  have hF_bound : ∀ k : Fin N → ℝ, ‖F k‖ ≤ ∫ y : Fin N → ℝ, ‖f y‖ := fun k => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
    dsimp only
    rw [norm_mul, Complex.norm_exp]
    have hre : ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (y j : ℂ)).re = 0 := by
      simp [Complex.im_sum, mul_im, ofReal_im, ofReal_re]
    rw [hre, Real.exp_zero, one_mul]
  have hf_sq_int : Integrable (fun y => ‖f y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2
  -- For every `s > 0`, `((2π)^N)⁻¹ ∫_k exp(-s |k|²) ‖F k‖² dk ≤ ∫_y ‖f y‖² dy`!
  have hdamped : ∀ s : ℝ, 0 < s →
      ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2) ≤
        ∫ y : Fin N → ℝ, ‖f y‖ ^ 2 := by
    intro s hs
    let G : (Fin N → ℝ) → ℝ := fun u => ∏ j : Fin N, (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-((u j) ^ 2) / (4 * s))
    have hG_nn : ∀ u, 0 ≤ G u := fun u => Finset.prod_nonneg fun j _ => by positivity
    have hG_int : Integrable G volume :=
      integrable_fin_prod (fun (_ : Fin N) (u : ℝ) =>
        (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(u ^ 2) / (4 * s)))
        (fun _ => by
          have hrew : ∀ u : ℝ, Real.exp (-(u ^ 2) / (4 * s)) = Real.exp (-(4 * s)⁻¹ * u ^ 2) := fun u => by
            congr 1; ring
          simp_rw [hrew]; exact (integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))).const_mul _)
    have hG_mass : ∫ u : Fin N → ℝ, G u = 1 := integral_gaussian_prob hs
    have hk_exp_int : Integrable (fun k : Fin N → ℝ => Real.exp (-s * ∑ j : Fin N, (k j) ^ 2)) volume := by
      have hrew : (fun k : Fin N → ℝ => Real.exp (-s * ∑ j : Fin N, (k j) ^ 2)) =
          fun k => ∏ j : Fin N, Real.exp (-s * (k j) ^ 2) := by
        funext k; rw [Finset.mul_sum, Real.exp_sum]
      rw [hrew]
      exact integrable_fin_prod _ (fun _ => integrable_exp_neg_mul_sq hs)
    -- Rewrite `∫_k exp(-s |k|²) ‖F k‖²` as the real part of the triple integral via Fubini!
    have heq_c : ((((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2) : ℝ) : ℂ) =
        ∫ p : (Fin N → ℝ) × (Fin N → ℝ), (G (fun j => σ * (p.1 j - p.2 j)) : ℂ) * (f p.1 * star (f p.2)) := by
      have hLHS : (∫ k : Fin N → ℝ, (Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) : ℂ) * (F k * star (F k))) =
          ((∫ k : Fin N → ℝ, Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2 : ℝ) : ℂ) := by
        have hcast : ((∫ k : Fin N → ℝ, Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2 : ℝ) : ℂ) =
            ∫ k : Fin N → ℝ, ((Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2 : ℝ) : ℂ) :=
          (integral_ofReal (𝕜 := ℂ)).symm
        rw [hcast]
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        change (Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) : ℂ) * (F k * starRingEnd ℂ (F k)) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [Complex.ofReal_mul, ← hLHS]
      -- Write `F k * star (F k)` as an integral over `p : ℝ^N × ℝ^N`
      have hFk : ∀ k : Fin N → ℝ,
          (Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) : ℂ) * (F k * star (F k)) =
          ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
            Complex.exp (-((s : ℂ) * ∑ j : Fin N, (k j : ℂ) ^ 2) +
              Complex.I * ∑ j : Fin N, (k j : ℂ) * ((σ * (p.1 j - p.2 j) : ℝ) : ℂ)) *
              (f p.1 * star (f p.2)) := by
        intro k
        have h1 : star (F k) = ∫ z : Fin N → ℝ, Complex.exp (-(σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (z j : ℂ)) * star (f z) := by
          unfold F
          change starRingEnd ℂ _ = _
          rw [← integral_conj]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          change (starRingEnd ℂ) (Complex.exp ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (z j : ℂ)) * f z) = _
          rw [map_mul, ← Complex.exp_conj]
          congr 1; simp [map_mul, map_sum, Complex.conj_I]
        rw [h1]
        have hprod_mul : (∫ y : Fin N → ℝ, Complex.exp ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (y j : ℂ)) * f y) *
            (∫ z : Fin N → ℝ, Complex.exp (-(σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (z j : ℂ)) * star (f z)) =
            ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
              (Complex.exp ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (p.1 j : ℂ)) * f p.1) *
              (Complex.exp (-(σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (p.2 j : ℂ)) * star (f p.2)) := by
          symm
          rw [Measure.volume_eq_prod]
          exact integral_prod_mul
            (fun y : Fin N → ℝ => Complex.exp ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (y j : ℂ)) * f y)
            (fun z : Fin N → ℝ => Complex.exp (-(σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (z j : ℂ)) * star (f z))
        rw [hprod_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [Complex.ofReal_exp]
        have hcomb : ((-s * ∑ j : Fin N, (k j) ^ 2 : ℝ) : ℂ) +
            ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (p.1 j : ℂ) +
             -(σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (p.2 j : ℂ)) =
            -((s : ℂ) * ∑ j : Fin N, (k j : ℂ) ^ 2) +
              Complex.I * ∑ j : Fin N, (k j : ℂ) * ((σ * (p.1 j - p.2 j) : ℝ) : ℂ) := by
          push_cast
          have : ∑ j : Fin N, (k j : ℂ) * ((σ : ℂ) * ((p.1 j : ℂ) - (p.2 j : ℂ))) =
              (σ : ℂ) * (∑ j : Fin N, (k j : ℂ) * (p.1 j : ℂ) - ∑ j : Fin N, (k j : ℂ) * (p.2 j : ℂ)) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [this]; ring
        calc Complex.exp (((-s * ∑ j : Fin N, (k j) ^ 2 : ℝ) : ℂ)) *
                (Complex.exp ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (p.1 j : ℂ)) * f p.1 *
                (Complex.exp (-(σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (p.2 j : ℂ)) * star (f p.2)))
            = (Complex.exp (((-s * ∑ j : Fin N, (k j) ^ 2 : ℝ) : ℂ)) *
                (Complex.exp ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (p.1 j : ℂ)) *
                 Complex.exp (-(σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (p.2 j : ℂ)))) *
                (f p.1 * star (f p.2)) := by ring
          _ = Complex.exp (((-s * ∑ j : Fin N, (k j) ^ 2 : ℝ) : ℂ) +
                ((σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (p.1 j : ℂ) +
                 -(σ : ℂ) * Complex.I * ∑ j : Fin N, (k j : ℂ) * (p.2 j : ℂ))) *
                (f p.1 * star (f p.2)) := by rw [← Complex.exp_add, ← Complex.exp_add]
          _ = _ := by rw [hcomb]
      simp_rw [hFk]
      -- Swap `∫ k` and `∫ p` by Fubini!
      have hprod_int : Integrable (fun q : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
          Complex.exp (-((s : ℂ) * ∑ j : Fin N, (q.1 j : ℂ) ^ 2) +
            Complex.I * ∑ j : Fin N, (q.1 j : ℂ) * ((σ * (q.2.1 j - q.2.2 j) : ℝ) : ℂ)) *
            (f q.2.1 * star (f q.2.2))) (volume.prod (volume.prod volume)) := by
        have hdom : Integrable (fun q : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
            Real.exp (-s * ∑ j : Fin N, (q.1 j) ^ 2) * (‖f q.2.1‖ * ‖f q.2.2‖))
            (volume.prod (volume.prod volume)) :=
          hk_exp_int.mul_prod (hf1.norm.mul_prod hf1.norm)
        refine hdom.mono' ?_ (Eventually.of_forall fun q => ?_)
        · have hmeas1 : AEStronglyMeasurable (fun q : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) => f q.2.1)
              (volume.prod (volume.prod volume)) :=
            hf1.aestronglyMeasurable.comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
          have hmeas2 : AEStronglyMeasurable (fun q : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) => star (f q.2.2))
              (volume.prod (volume.prod volume)) :=
            (Complex.continuous_conj.comp_aestronglyMeasurable hf1.aestronglyMeasurable).comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
          refine (Continuous.aestronglyMeasurable ?_).mul (hmeas1.mul hmeas2)
          exact Complex.continuous_exp.comp ((continuous_const.mul (continuous_finset_sum _ fun j _ =>
            (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).pow 2)).neg.add
            (continuous_const.mul (continuous_finset_sum _ fun j _ =>
              (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).mul
                (Complex.continuous_ofReal.comp (continuous_const.mul
                  (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).sub
                    ((continuous_apply j).comp (continuous_snd.comp continuous_snd))))))))
        · rw [norm_mul, norm_mul, Complex.norm_exp, norm_star]
          have hre : (-((s : ℂ) * ∑ j : Fin N, (q.1 j : ℂ) ^ 2) +
              Complex.I * ∑ j : Fin N, (q.1 j : ℂ) * ((σ * (q.2.1 j - q.2.2 j) : ℝ) : ℂ)).re =
              -s * ∑ j : Fin N, (q.1 j) ^ 2 := by
            simp [Complex.re_sum, Complex.im_sum, mul_re, mul_im, ofReal_re, ofReal_im, sq]
          rw [hre]
      have hprod_int' : Integrable (fun q : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
          Complex.exp (-((s : ℂ) * ∑ j : Fin N, (q.1 j : ℂ) ^ 2) +
            Complex.I * ∑ j : Fin N, (q.1 j : ℂ) * ((σ * (q.2.1 j - q.2.2 j) : ℝ) : ℂ)) *
            (f q.2.1 * star (f q.2.2))) (volume.prod volume) := by
        simpa [Measure.volume_eq_prod] using hprod_int
      rw [MeasureTheory.integral_integral_swap hprod_int', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [integral_mul_const, ← mul_assoc]
      have hg := gaussian_fourier_eval hs (fun j => σ * (p.1 j - p.2 j))
      rw [show ((2 * Real.pi : ℂ) ^ N)⁻¹ = ((((2 * Real.pi) ^ N)⁻¹ : ℝ) : ℂ) by push_cast; rfl] at hg
      rw [hg]
    -- Take norms and apply AM-GM `‖f y‖ * ‖f z‖ ≤ (‖f y‖² + ‖f z‖²) / 2`!
    have hG_sym : ∀ p : (Fin N → ℝ) × (Fin N → ℝ), G (fun j => σ * (p.1 j - p.2 j)) = G (p.1 - p.2) := by
      intro p
      dsimp only [G]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsq : (σ * (p.1 j - p.2 j)) ^ 2 = (p.1 j - p.2 j) ^ 2 := by rw [mul_pow, hσ, one_mul]
      simp [Pi.sub_apply, hsq]
    have hlhs_nn : 0 ≤ ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hnorm_lhs : ‖((((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2) : ℝ) : ℂ)‖ =
        ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, Real.exp (-s * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlhs_nn]
    rw [← hnorm_lhs, heq_c]
    have hint_amgm1 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G (p.1 - p.2) * ‖f p.1‖ ^ 2) (volume.prod volume) := by
      let e : (Fin N → ℝ) × (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) × (Fin N → ℝ) :=
        { toFun := fun p => (p.1, p.1 - p.2)
          invFun := fun q => (q.1, q.1 - q.2)
          left_inv := fun ⟨a, b⟩ => by simp
          right_inv := fun ⟨a, b⟩ => by simp
          measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
          measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd) }
      have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
        refine ⟨e.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply e.measurable hs, Measure.prod_apply (e.measurable hs), Measure.prod_apply hs]
        refine lintegral_congr fun a => ?_
        have hpre : Prod.mk a ⁻¹' (e ⁻¹' s) = (fun b => a - b) ⁻¹' (Prod.mk a ⁻¹' s) := rfl
        rw [hpre]
        exact (Measure.measurePreserving_sub_left volume a).measure_preimage
          (measurable_prodMk_left hs).nullMeasurableSet
      have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr (hf_sq_int.mul_prod hG_int)
      exact hcomp.congr (Eventually.of_forall fun p => by simp [e, mul_comm])
    have hint_amgm2 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G (p.1 - p.2) * ‖f p.2‖ ^ 2) (volume.prod volume) := by
      have hswap := ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_amgm1
      refine hswap.congr (Eventually.of_forall fun p => ?_)
      have hGeven : G (p.2 - p.1) = G (p.1 - p.2) := by
        dsimp only [G]
        refine Finset.prod_congr rfl fun j _ => ?_
        have : (p.2 j - p.1 j) ^ 2 = (p.1 j - p.2 j) ^ 2 := by ring
        simp [Pi.sub_apply, this]
      simp [Function.comp_apply, hGeven]
    have hval1 : ∫ p : (Fin N → ℝ) × (Fin N → ℝ), G (p.1 - p.2) * ‖f p.1‖ ^ 2 = ∫ y : Fin N → ℝ, ‖f y‖ ^ 2 := by
      rw [Measure.volume_eq_prod, integral_prod _ hint_amgm1]
      have hinner : ∀ y : Fin N → ℝ, (∫ z : Fin N → ℝ, G (y - z) * ‖f y‖ ^ 2) = ‖f y‖ ^ 2 := fun y => by
        rw [integral_mul_const, integral_sub_left_eq_self G volume y, hG_mass, one_mul]
      simp_rw [hinner]
    have hval2 : ∫ p : (Fin N → ℝ) × (Fin N → ℝ), G (p.1 - p.2) * ‖f p.2‖ ^ 2 = ∫ y : Fin N → ℝ, ‖f y‖ ^ 2 := by
      rw [Measure.volume_eq_prod, integral_prod_symm _ hint_amgm2]
      have hinner : ∀ z : Fin N → ℝ, (∫ y : Fin N → ℝ, G (y - z) * ‖f z‖ ^ 2) = ‖f z‖ ^ 2 := fun z => by
        rw [integral_mul_const, integral_sub_right_eq_self G z, hG_mass, one_mul]
      simp_rw [hinner]
    have hint_amgm1' : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G (p.1 - p.2) * ‖f p.1‖ ^ 2) volume := by
      simpa [Measure.volume_eq_prod] using hint_amgm1
    have hint_amgm2' : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G (p.1 - p.2) * ‖f p.2‖ ^ 2) volume := by
      simpa [Measure.volume_eq_prod] using hint_amgm2
    calc ‖∫ p : (Fin N → ℝ) × (Fin N → ℝ), (G (fun j => σ * (p.1 j - p.2 j)) : ℂ) * (f p.1 * star (f p.2))‖
        ≤ ∫ p : (Fin N → ℝ) × (Fin N → ℝ), ‖(G (fun j => σ * (p.1 j - p.2 j)) : ℂ) * (f p.1 * star (f p.2))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ p : (Fin N → ℝ) × (Fin N → ℝ), ((1 / 2 : ℝ) * (G (p.1 - p.2) * ‖f p.1‖ ^ 2) +
            (1 / 2 : ℝ) * (G (p.1 - p.2) * ‖f p.2‖ ^ 2)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((hint_amgm1'.const_mul _).add (hint_amgm2'.const_mul _)) (Eventually.of_forall fun p => ?_)
          dsimp only
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hG_sym p, abs_of_nonneg (hG_nn _),
            norm_star]
          nlinarith [sq_nonneg (‖f p.1‖ - ‖f p.2‖), hG_nn (p.1 - p.2)]
      _ = (1 / 2 : ℝ) * (∫ p : (Fin N → ℝ) × (Fin N → ℝ), G (p.1 - p.2) * ‖f p.1‖ ^ 2) +
            (1 / 2 : ℝ) * (∫ p : (Fin N → ℝ) × (Fin N → ℝ), G (p.1 - p.2) * ‖f p.2‖ ^ 2) := by
          rw [integral_add (hint_amgm1'.const_mul _) (hint_amgm2'.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = ∫ y : Fin N → ℝ, ‖f y‖ ^ 2 := by rw [hval1, hval2]; ring
  -- Send `s = (m + 1)⁻¹ → 0` via Monotone Convergence (lintegral) to conclude both `Integrable` and the bound!
  let gseq : ℕ → (Fin N → ℝ) → ENNReal := fun m k =>
    ENNReal.ofReal (Real.exp (-((m + 1 : ℝ)⁻¹) * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2)
  have hgseq_meas : ∀ m, Measurable (gseq m) := fun m => by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun j _ =>
      (continuous_apply j).pow 2))).mul (hF_cont.norm.pow 2)
  have hgseq_mono : Monotone gseq := by
    intro m₁ m₂ hm k
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _))
    have hinv : ((m₂ + 1 : ℝ)⁻¹) ≤ ((m₁ + 1 : ℝ)⁻¹) :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hinv) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsup_eq : ∀ k : Fin N → ℝ, (⨆ m : ℕ, gseq m k) = ENNReal.ofReal (‖F k‖ ^ 2) := by
    intro k
    refine tendsto_nhds_unique (tendsto_atTop_iSup fun m₁ m₂ hm => hgseq_mono hm k) ?_
    have h1 : Tendsto (fun m : ℕ => ((m + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun m : ℕ => Real.exp (-((m + 1 : ℝ)⁻¹) * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2)
        atTop (𝓝 (‖F k‖ ^ 2)) := by
      have := (Real.continuous_exp.continuousAt.tendsto.comp ((h1.neg).mul_const (∑ j : Fin N, (k j) ^ 2))).mul_const (‖F k‖ ^ 2)
      simpa using this
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
  have hlint_le : (∫⁻ k : Fin N → ℝ, ENNReal.ofReal (‖F k‖ ^ 2)) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ N * ∫ y : Fin N → ℝ, ‖f y‖ ^ 2) := by
    simp_rw [← hsup_eq]
    rw [lintegral_iSup hgseq_meas hgseq_mono]
    refine iSup_le fun m => ?_
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
    have hfm_int : Integrable (fun k : Fin N → ℝ =>
        Real.exp (-((m + 1 : ℝ)⁻¹) * ∑ j : Fin N, (k j) ^ 2) * ‖F k‖ ^ 2) volume := by
      have hk_exp : Integrable (fun k : Fin N → ℝ =>
          Real.exp (-((m + 1 : ℝ)⁻¹) * ∑ j : Fin N, (k j) ^ 2)) volume := by
        have hrew : (fun k : Fin N → ℝ => Real.exp (-((m + 1 : ℝ)⁻¹) * ∑ j : Fin N, (k j) ^ 2)) =
            fun k => ∏ j : Fin N, Real.exp (-((m + 1 : ℝ)⁻¹) * (k j) ^ 2) := by
          funext k; rw [Finset.mul_sum, Real.exp_sum]
        rw [hrew]
        exact integrable_fin_prod _ (fun _ => integrable_exp_neg_mul_sq hm_pos)
      refine (hk_exp.const_mul ((∫ y, ‖f y‖) ^ 2)).mono'
        (((Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun j _ =>
          (continuous_apply j).pow 2))).mul (hF_cont.norm.pow 2)).aestronglyMeasurable)
        (Eventually.of_forall fun k => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF_bound k) 2) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hfm_int
      (Eventually.of_forall fun k => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd := hdamped ((m + 1 : ℝ)⁻¹) hm_pos
    have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ N := by positivity
    have := mul_le_mul_of_nonneg_left hd h2pi_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul] at this
  have hF_sq_int : Integrable (fun k => ‖F k‖ ^ 2) volume := by
    refine ⟨(hF_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq_nn : ∀ k : Fin N → ℝ, ‖‖F k‖ ^ 2‖ₑ = ENNReal.ofReal (‖F k‖ ^ 2) := fun k => by
      rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    simp_rw [heq_nn]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hF_sq_int, ?_⟩
  have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ N := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hF_sq_int (Eventually.of_forall fun _ => sq_nonneg _)] at hlint_le
  have hle_real := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h2pi_pos.le (integral_nonneg fun _ => sq_nonneg _))).mp hlint_le
  calc ((2 * Real.pi) ^ N)⁻¹ * ∫ k : Fin N → ℝ, ‖F k‖ ^ 2
      ≤ ((2 * Real.pi) ^ N)⁻¹ * ((2 * Real.pi) ^ N * ∫ y : Fin N → ℝ, ‖f y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle_real (inv_nonneg.mpr h2pi_pos.le)
    _ = ∫ y : Fin N → ℝ, ‖f y‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ h2pi_pos.ne', one_mul]

/-! ### Part 5: Initial data convergence `‖yangHeatVec a t Ψ - Ψ‖_{L²(C_+)} → 0` as `t ↓ 0` -/

/-- Exact Gaussian convolution identity for the `π = 1` term of `yangHeatVec`. -/
theorem yangHeatTerm_one_eq_gaussian_conv {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (τ : PermN N) :
    yangHeatTerm a t (canonContour N a) 1 Ψ x τ =
      ∫ y in chamber N,
        ((∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t)) : ℝ) : ℂ) *
          Ψ y τ := by
  have hzero_pf : ContourPoleFreeFor a (1 : PermN N) (fun _ => 0) := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).1
    have h2 := (Finset.mem_filter.mp hp).2
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp h1).2
    simp only [inv_one, Equiv.Perm.coe_one, id_eq] at h2
    exact absurd (lt_trans hlt h2) (lt_irrefl _)
  rw [yangHeatTerm_contour_eq ha ht 1 hcont hcomp x (canonContour_poleFree ha 1) hzero_pf]
  unfold yangHeatTerm
  simp only [yangA_one, Module.End.one_apply, chamberFT]
  -- Swap `∫ k` and `∫ y in chamber N` via Fubini
  have hprod_int : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      planeWave x 1 (contourPt (fun _ => 0) p.1) * gaussFactor t (contourPt (fun _ => 0) p.1) *
        (Complex.exp (-Complex.I * ∑ j : Fin N, contourPt (fun _ => 0) p.1 j * (p.2 j : ℂ)) * Ψ p.2 τ))
      (volume.prod (volume.restrict (chamber N))) := by
    have hk_int : Integrable (fun k : Fin N → ℝ => Real.exp (-(t / 2) * ∑ j : Fin N, (k j) ^ 2)) volume := by
      have hrew : (fun k : Fin N → ℝ => Real.exp (-(t / 2) * ∑ j : Fin N, (k j) ^ 2)) =
          fun k => ∏ j : Fin N, Real.exp (-(t / 2) * (k j) ^ 2) := by
        funext k; rw [Finset.mul_sum, Real.exp_sum]
      rw [hrew]; exact integrable_fin_prod _ (fun _ => integrable_exp_neg_mul_sq (half_pos ht))
    have hy_int : Integrable (fun y : Fin N → ℝ => ‖Ψ y τ‖) (volume.restrict (chamber N)) :=
      ((hcont τ).norm.integrable_of_hasCompactSupport ((hcomp τ).norm)).restrict
    refine (hk_int.mul_prod hy_int).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hpt : Continuous fun k : Fin N → ℝ => contourPt (fun _ => 0) k :=
        continuous_pi fun j => (Complex.continuous_ofReal.comp (continuous_apply j)).add continuous_const
      refine ((Continuous.mul ?_ ?_).mul (Continuous.mul ?_ ((hcont τ).comp continuous_snd))).aestronglyMeasurable
      · exact Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun j _ =>
          ((continuous_apply j).comp (hpt.comp continuous_fst)).mul continuous_const))
      · exact Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun j _ =>
          ((continuous_apply j).comp (hpt.comp continuous_fst)).pow 2))
      · exact Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun j _ =>
          ((continuous_apply j).comp (hpt.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd))))
    · simp only [norm_mul, planeWave_norm_eq, gaussFactor_norm, contourPt]
      have hre : (-Complex.I * ∑ j : Fin N, ((p.1 j : ℂ) + (0 : ℝ) * Complex.I) * (p.2 j : ℂ)).re = 0 := by
        simp [Complex.im_sum, mul_im, ofReal_im, ofReal_re]
      rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
      simp [Real.exp_zero]
  have hpull : ∀ k : Fin N → ℝ,
      planeWave x 1 (contourPt (fun _ => 0) k) * gaussFactor t (contourPt (fun _ => 0) k) *
        (∫ y in chamber N, Complex.exp (-Complex.I * ∑ j : Fin N, contourPt (fun _ => 0) k j * (y j : ℂ)) * Ψ y τ) =
      ∫ y in chamber N, planeWave x 1 (contourPt (fun _ => 0) k) * gaussFactor t (contourPt (fun _ => 0) k) *
        (Complex.exp (-Complex.I * ∑ j : Fin N, contourPt (fun _ => 0) k j * (y j : ℂ)) * Ψ y τ) :=
    fun _ => (integral_const_mul _ _).symm
  simp_rw [hpull]
  rw [MeasureTheory.integral_integral_swap hprod_int, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_chamber N) fun y _ => ?_
  have hinner : (∫ k : Fin N → ℝ,
      planeWave x 1 (contourPt (fun _ => 0) k) * gaussFactor t (contourPt (fun _ => 0) k) *
        (Complex.exp (-Complex.I * ∑ j : Fin N, contourPt (fun _ => 0) k j * (y j : ℂ)) * Ψ y τ)) =
      (∫ k : Fin N → ℝ, Complex.exp (-(((t / 2 : ℝ) : ℂ) * ∑ j : Fin N, (k j : ℂ) ^ 2) +
        Complex.I * ∑ j : Fin N, (k j : ℂ) * ((x j - y j : ℝ) : ℂ))) * Ψ y τ := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    unfold planeWave gaussFactor contourPt
    have heq : (Complex.exp (Complex.I * ∑ j : Fin N, ((k j : ℂ) + (0 : ℝ) * Complex.I) * (x j : ℂ)) *
        Complex.exp (-((t / 2 : ℝ) : ℂ) * ∑ j : Fin N, ((k j : ℂ) + (0 : ℝ) * Complex.I) ^ 2)) *
        (Complex.exp (-Complex.I * ∑ j : Fin N, ((k j : ℂ) + (0 : ℝ) * Complex.I) * (y j : ℂ)) * Ψ y τ) =
        (Complex.exp (Complex.I * ∑ j : Fin N, (k j : ℂ) * (x j : ℂ)) *
         Complex.exp (-((t / 2 : ℝ) : ℂ) * ∑ j : Fin N, (k j : ℂ) ^ 2) *
         Complex.exp (-Complex.I * ∑ j : Fin N, (k j : ℂ) * (y j : ℂ))) * Ψ y τ := by
      simp [mul_assoc]
    change (Complex.exp (Complex.I * ∑ j : Fin N, ((k j : ℂ) + (0 : ℝ) * Complex.I) * (x j : ℂ)) *
        Complex.exp (-((t / 2 : ℝ) : ℂ) * ∑ j : Fin N, ((k j : ℂ) + (0 : ℝ) * Complex.I) ^ 2)) *
        (Complex.exp (-Complex.I * ∑ j : Fin N, ((k j : ℂ) + (0 : ℝ) * Complex.I) * (y j : ℂ)) * Ψ y τ) = _
    rw [heq, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    have hdiff : ∑ j : Fin N, (k j : ℂ) * ((x j - y j : ℝ) : ℂ) =
        ∑ j : Fin N, (k j : ℂ) * (x j : ℂ) - ∑ j : Fin N, (k j : ℂ) * (y j : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hdiff]; ring
  rw [hinner, ← mul_assoc]
  have hg := gaussian_fourier_eval (half_pos ht) (fun j => x j - y j)
  have h4 : 4 * Real.pi * (t / 2) = 2 * Real.pi * t := by ring
  have h4d : ∀ j : Fin N, -((x j - y j) ^ 2) / (4 * (t / 2)) = -((x j - y j) ^ 2) / (2 * t) :=
    fun j => by ring
  simp_rw [h4, h4d] at hg
  rw [hg]

set_option maxHeartbeats 800000 in
/-- Convergence of the `π = 1` term to `Ψ` in `L²(chamber N)` as `t ↓ 0`. -/
theorem tendsto_yangHeatTerm_one_L2 {N : ℕ} {a : ℝ} (ha : 0 < a)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) (τ : PermN N) :
    Tendsto (fun t : ℝ => ∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, M, hR_nn, hM_nn, hM_le, hR_supp, _⟩ := chamberFT_bound hcont hcomp
  have hM_all : ∀ y : Fin N → ℝ, ‖Ψ y τ‖ ≤ M := fun y => by
    by_cases h0 : Ψ y τ = 0
    · rw [h0, norm_zero]; exact hM_nn
    · exact hM_le y (hR_supp y τ h0) τ
  -- Pointwise convergence on `chamber N`
  have hpt_lim : ∀ x ∈ chamber N,
      Tendsto (fun t : ℝ => yangHeatTerm a t (canonContour N a) 1 Ψ x τ) (𝓝[>] 0) (𝓝 (Ψ x τ)) := by
    intro x hx
    let γ : (Fin N → ℝ) → ℝ := fun u => ∏ j : Fin N, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((u j) ^ 2) / 2)
    have hγ_nn : ∀ u, 0 ≤ γ u := fun u => Finset.prod_nonneg fun _ _ => by positivity
    have hγ_int : Integrable γ volume :=
      integrable_fin_prod (fun (_ : Fin N) (u : ℝ) => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2))
        (fun _ => by
          have hrew : ∀ u : ℝ, Real.exp (-(u ^ 2) / 2) = Real.exp (-(1 / 2) * u ^ 2) := fun u => by
            congr 1; ring
          simp_rw [hrew]; exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _)
    have hγ_mass : ∫ u : Fin N → ℝ, γ u = 1 := by
      have := integral_gaussian_prob (N := N) (s := 1 / 2) (by norm_num)
      convert this using 2; ext u; refine Finset.prod_congr rfl fun j _ => by ring_nf
    -- Change of variables `y = x - √t * u` for `t > 0`
    have hrew_t : ∀ t : ℝ, 0 < t →
        yangHeatTerm a t (canonContour N a) 1 Ψ x τ =
        ∫ u : Fin N → ℝ, (γ u : ℂ) * (chamber N).indicator (fun y => Ψ y τ) (fun j => x j - Real.sqrt t * u j) := by
      intro t ht
      rw [yangHeatTerm_one_eq_gaussian_conv ha ht hcont hcomp x τ, ← integral_indicator (measurableSet_chamber N)]
      have hcov : ∀ (g : (Fin N → ℝ) → ℂ),
          (∫ y : Fin N → ℝ, g y) =
          (Real.sqrt t) ^ N • ∫ u : Fin N → ℝ, g (fun j => x j - Real.sqrt t * u j) := by
        intro g
        have h1 := integral_sub_left_eq_self g volume x
        rw [← h1]
        have hscale : (∫ u : Fin N → ℝ, g (fun j => x j - Real.sqrt t * u j)) =
            |((Real.sqrt t) ^ N)⁻¹| • ∫ u : Fin N → ℝ, g (fun j => x j - u j) := by
          have := Measure.integral_comp_smul volume (fun u : Fin N → ℝ => g (fun j => x j - u j)) (Real.sqrt t)
          simpa [Module.finrank_fin_fun, Pi.smul_apply, smul_eq_mul] using this
        have h2 : (∫ u : Fin N → ℝ, g (x - u)) = ∫ u : Fin N → ℝ, g (fun j => x j - u j) := rfl
        rw [h2, hscale, abs_of_pos (inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr ht) N)), smul_smul,
          mul_inv_cancel₀ (pow_ne_zero N (Real.sqrt_pos.mpr ht).ne'), one_smul]
      rw [hcov, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      by_cases hu : (fun j => x j - Real.sqrt t * u j) ∈ chamber N
      · simp only [Set.indicator_of_mem hu, Complex.real_smul, ← mul_assoc]
        congr 1
        norm_cast
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [γ]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h1 : (Real.sqrt t) ^ N * ((Real.sqrt (2 * Real.pi * t))⁻¹) ^ N =
            ((Real.sqrt (2 * Real.pi))⁻¹) ^ N := by
          rw [← mul_pow]
          congr 1
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv, mul_comm (Real.sqrt (2 * Real.pi))⁻¹,
            ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_mul]
        have h2 : ∀ j : Fin N, Real.exp (-((x j - (x j - Real.sqrt t * u j)) ^ 2) / (2 * t)) =
            Real.exp (-((u j) ^ 2) / 2) := fun j => by
          congr 1
          have hsq : (x j - (x j - Real.sqrt t * u j)) ^ 2 = t * (u j) ^ 2 := by
            have : x j - (x j - Real.sqrt t * u j) = Real.sqrt t * u j := by ring
            rw [this, mul_pow, Real.sq_sqrt ht.le]
          rw [hsq]; field_simp [ht.ne']; ring
        simp_rw [h2]; rw [← mul_assoc, h1]
      · simp [Set.indicator_of_not_mem hu]
    have hlim_rhs : Tendsto (fun t : ℝ =>
        ∫ u : Fin N → ℝ, (γ u : ℂ) * (chamber N).indicator (fun y => Ψ y τ) (fun j => x j - Real.sqrt t * u j))
        (𝓝[>] 0) (𝓝 (Ψ x τ)) := by
      have htarget : Ψ x τ = ∫ u : Fin N → ℝ, (γ u : ℂ) * Ψ x τ := by
        have hcast : (∫ u : Fin N → ℝ, (γ u : ℂ)) = ((∫ u : Fin N → ℝ, γ u : ℝ) : ℂ) :=
          integral_ofReal (𝕜 := ℂ)
        rw [integral_mul_const, hcast, hγ_mass]; simp
      rw [htarget]
      refine tendsto_integral_filter_of_dominated_convergence (fun u => M * γ u) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun t => ?_
        have hmeas_ind : Measurable fun u : Fin N → ℝ =>
            (chamber N).indicator (fun y => Ψ y τ) (fun j => x j - Real.sqrt t * u j) :=
          ((hcont τ).measurable.indicator (measurableSet_chamber N)).comp
            (measurable_pi_lambda _ fun j => measurable_const.sub (measurable_const.mul (measurable_pi_apply j)))
        have hγ_cont : Continuous γ :=
          continuous_finset_prod _ fun j _ =>
            continuous_const.mul (Real.continuous_exp.comp
              (((continuous_apply j).pow 2).neg.div_const 2))
        exact (Complex.continuous_ofReal.comp hγ_cont).aestronglyMeasurable.mul hmeas_ind.aestronglyMeasurable
      · refine Eventually.of_forall fun t => Eventually.of_forall fun u => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hγ_nn u), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hγ_nn u)
        by_cases hu : (fun j => x j - Real.sqrt t * u j) ∈ chamber N
        · rw [Set.indicator_of_mem hu]; exact hM_all _
        · rw [Set.indicator_of_not_mem hu, norm_zero]; exact hM_nn
      · exact hγ_int.const_mul M
      · refine Eventually.of_forall fun u => ?_
        have hconv : Tendsto (fun t : ℝ => fun j : Fin N => x j - Real.sqrt t * u j) (𝓝[>] 0) (𝓝 x) := by
          rw [tendsto_pi_nhds]
          intro j
          have hsq : Tendsto (fun t : ℝ => Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
            simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          simpa using tendsto_const_nhds.sub (hsq.mul_const (u j))
        have hev_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun j => x j - Real.sqrt t * u j) ∈ chamber N :=
          hconv.eventually ((isOpen_chamber N).mem_nhds hx)
        have hlim_ind : Tendsto (fun t : ℝ => (chamber N).indicator (fun y => Ψ y τ) (fun j => x j - Real.sqrt t * u j))
            (𝓝[>] 0) (𝓝 (Ψ x τ)) := by
          refine ((hcont τ).continuousAt.tendsto.comp hconv).congr' ?_
          filter_upwards [hev_mem] with t ht
          exact (Set.indicator_of_mem ht (fun y => Ψ y τ)).symm
        exact tendsto_const_nhds.mul hlim_ind
    refine hlim_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hrew_t t ht).symm
  -- Uniform `L²`-integrable domination on `t ∈ (0, 1]`
  let B_dom : (Fin N → ℝ) → ℝ := fun x =>
    2 * ((Real.sqrt 2) ^ N * M * Real.exp ((N : ℝ) * R ^ 2 / 4)) ^ 2 *
      Real.exp (-(∑ j : Fin N, (x j) ^ 2) / 4) + 2 * ‖Ψ x τ‖ ^ 2
  have hB_int : Integrable B_dom (volume.restrict (chamber N)) := by
    have h1 : Integrable (fun x : Fin N → ℝ => Real.exp (-(∑ j : Fin N, (x j) ^ 2) / 4)) volume := by
      have hrew : (fun x : Fin N → ℝ => Real.exp (-(∑ j : Fin N, (x j) ^ 2) / 4)) =
          fun x => ∏ j : Fin N, Real.exp (-(1 / 4) * (x j) ^ 2) := by
        funext x; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring
      rw [hrew]; exact integrable_fin_prod _ (fun _ => integrable_exp_neg_mul_sq (by norm_num))
    have h2 : Integrable (fun x : Fin N → ℝ => ‖Ψ x τ‖ ^ 2) volume :=
      ((hcont τ).norm.pow 2).integrable_of_hasCompactSupport
        ((hcomp τ).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
    exact ((h1.const_mul _).add (h2.const_mul _)).restrict
  have hdom_t : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Fin N → ℝ,
      ‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ‖ ≤
        ((Real.sqrt 2) ^ N * M * Real.exp ((N : ℝ) * R ^ 2 / 4)) *
          Real.exp (-(∑ j : Fin N, (x j) ^ 2) / 8) := by
    intro t ht ht1 x
    rw [yangHeatTerm_one_eq_gaussian_conv ha ht hcont hcomp x τ]
    have hpt : ∀ y ∈ chamber N,
        ‖((∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t)) : ℝ) : ℂ) * Ψ y τ‖ ≤
        ((Real.sqrt 2) ^ N * M * Real.exp ((N : ℝ) * R ^ 2 / 4) * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / 8)) *
          ∏ j : Fin N, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t)) := by
      intro y _
      by_cases hψ : Ψ y τ = 0
      · simp only [hψ, mul_zero, norm_zero]
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
      · have hyR : ∀ j : Fin N, |y j| ≤ R := hR_supp y τ hψ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
        have hsplit : ∀ j : Fin N,
            (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t)) ≤
            (Real.sqrt 2 * Real.exp (R ^ 2 / 4) * Real.exp (-((x j) ^ 2) / 8)) *
              ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t))) := by
          intro j
          have hsq : Real.sqrt 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ = (Real.sqrt (2 * Real.pi * t))⁻¹ := by
            have h4 : 4 * Real.pi * t = 2 * (2 * Real.pi * t) := by ring
            rw [h4, Real.sqrt_mul zero_le_two, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]
          have hexp : Real.exp (-((x j - y j) ^ 2) / (2 * t)) ≤
              Real.exp (R ^ 2 / 4) * Real.exp (-((x j) ^ 2) / 8) * Real.exp (-((x j - y j) ^ 2) / (4 * t)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h1 : (x j) ^ 2 / 2 - (y j) ^ 2 ≤ (x j - y j) ^ 2 := by nlinarith [sq_nonneg (x j - 2 * y j)]
            have h2 : (y j) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp (hyR j)]
            have h3 : ((x j) ^ 2 / 2 - R ^ 2) / 4 ≤ ((x j - y j) ^ 2) / (4 * t) := by
              have hnn : 0 ≤ (x j - y j) ^ 2 := sq_nonneg _
              have h4t : ((x j - y j) ^ 2) / 4 ≤ ((x j - y j) ^ 2) / (4 * t) :=
                div_le_div_of_nonneg_left hnn (by positivity) (by linarith)
              linarith
            have h4 : -((x j - y j) ^ 2) / (2 * t) = -((x j - y j) ^ 2) / (4 * t) - ((x j - y j) ^ 2) / (4 * t) := by
              ring
            linarith
          calc (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t))
              = (Real.sqrt 2 * (Real.sqrt (4 * Real.pi * t))⁻¹) * Real.exp (-((x j - y j) ^ 2) / (2 * t)) := by
                rw [hsq]
            _ ≤ (Real.sqrt 2 * (Real.sqrt (4 * Real.pi * t))⁻¹) *
                  (Real.exp (R ^ 2 / 4) * Real.exp (-((x j) ^ 2) / 8) * Real.exp (-((x j - y j) ^ 2) / (4 * t))) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = (Real.sqrt 2 * Real.exp (R ^ 2 / 4) * Real.exp (-((x j) ^ 2) / 8)) *
                  ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t))) := by ring
        have hprod := Finset.prod_le_prod (s := Finset.univ)
          (fun j _ => by positivity : ∀ j ∈ Finset.univ, 0 ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t)))
          (fun j _ => hsplit j)
        have hrhs_eq : (∏ j : Fin N, (Real.sqrt 2 * Real.exp (R ^ 2 / 4) * Real.exp (-((x j) ^ 2) / 8)) *
              ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t)))) =
            (Real.sqrt 2 ^ N * Real.exp ((N : ℝ) * (R ^ 2 / 4)) * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / 8)) *
              ∏ j : Fin N, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_nat_mul, ← Real.exp_sum]
          congr 2; congr 1
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
        rw [hrhs_eq] at hprod
        have hM' : ‖Ψ y τ‖ ≤ M := hM_all y
        calc (∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t))) * ‖Ψ y τ‖
            ≤ ((Real.sqrt 2 ^ N * Real.exp ((N : ℝ) * (R ^ 2 / 4)) * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / 8)) *
                ∏ j : Fin N, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t))) * M :=
              mul_le_mul hprod hM' (norm_nonneg _) (by positivity)
          _ = ((Real.sqrt 2) ^ N * M * Real.exp ((N : ℝ) * R ^ 2 / 4) * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / 8)) *
                ∏ j : Fin N, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t)) := by
              have : (N : ℝ) * (R ^ 2 / 4) = (N : ℝ) * R ^ 2 / 4 := by ring
              rw [this]; ring
    have hg_int : Integrable (fun y : Fin N → ℝ =>
        ∏ j : Fin N, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t))) volume := by
      have h1 : Integrable (fun u : Fin N → ℝ =>
          ∏ j : Fin N, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((u j) ^ 2) / (4 * t))) volume :=
        integrable_fin_prod (fun (_ : Fin N) (u : ℝ) =>
            (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(u ^ 2) / (4 * t)))
          (fun _ => by
            have hrew : ∀ u : ℝ, Real.exp (-(u ^ 2) / (4 * t)) = Real.exp (-(4 * t)⁻¹ * u ^ 2) := fun u => by
              congr 1; ring
            simp_rw [hrew]; exact (integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))).const_mul _)
      exact h1.comp_sub_left x
    have hg_mass : (∫ y in chamber N,
        ∏ j : Fin N, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t))) ≤ 1 := by
      have hle := setIntegral_le_integral (s := chamber N) hg_int (Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => by positivity)
      refine hle.trans_eq ?_
      have hsub := integral_sub_left_eq_self
        (fun u : Fin N → ℝ => ∏ j : Fin N, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((u j) ^ 2) / (4 * t))) volume x
      simpa only [Pi.sub_apply] using hsub.trans (integral_gaussian_prob ht)
    have hker_cont : Continuous fun y : Fin N → ℝ =>
        ((∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t)) : ℝ) : ℂ) * Ψ y τ :=
      (Complex.continuous_ofReal.comp (continuous_finset_prod _ fun j _ =>
        continuous_const.mul (Real.continuous_exp.comp
          (((continuous_const.sub (continuous_apply j)).pow 2).neg.div_const _)))).mul (hcont τ)
    let C_pref : ℝ := (Real.sqrt 2) ^ N * M * Real.exp ((N : ℝ) * R ^ 2 / 4) * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / 8)
    have hC_pref_nn : 0 ≤ C_pref :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hM_nn) (Real.exp_pos _).le) (Real.exp_pos _).le
    have hker_int_res : Integrable (fun y : Fin N → ℝ =>
        ‖((∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t)) : ℝ) : ℂ) * Ψ y τ‖)
        (volume.restrict (chamber N)) := by
      refine (hg_int.const_mul C_pref).restrict.mono' hker_cont.norm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_chamber N)] with y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt y hy
    calc ‖∫ y in chamber N,
            ((∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t)) : ℝ) : ℂ) * Ψ y τ‖
        ≤ ∫ y in chamber N, ‖((∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t)) : ℝ) : ℂ) * Ψ y τ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in chamber N,
            C_pref * ∏ j : Fin N, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t)) :=
          setIntegral_mono_on_ae hker_int_res (hg_int.const_mul C_pref).restrict (measurableSet_chamber N)
            (Eventually.of_forall hpt)
      _ = C_pref *
            (∫ y in chamber N, ∏ j : Fin N, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (4 * t))) :=
          integral_const_mul C_pref _
      _ ≤ C_pref * 1 := mul_le_mul_of_nonneg_left hg_mass hC_pref_nn
      _ = ((Real.sqrt 2) ^ N * M * Real.exp ((N : ℝ) * R ^ 2 / 4)) * Real.exp (-(∑ j : Fin N, (x j) ^ 2) / 8) := by
          dsimp [C_pref]; ring
  have hzero_int : 𝓝 (0 : ℝ) = 𝓝 (∫ _x in chamber N, (0 : ℝ)) := by simp
  rw [hzero_int]
  refine tendsto_integral_filter_of_dominated_convergence B_dom ?_ ?_ hB_int ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    -- Continuity of `x ↦ yangHeatTerm a t c 1 Ψ x τ`
    have hcont_t : Continuous fun x : Fin N → ℝ => yangHeatTerm a t (canonContour N a) 1 Ψ x τ := by
      have hrew : (fun x : Fin N → ℝ => yangHeatTerm a t (canonContour N a) 1 Ψ x τ) =
          fun x => ∫ y in chamber N,
            ((∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t)) : ℝ) : ℂ) * Ψ y τ :=
        funext fun x => yangHeatTerm_one_eq_gaussian_conv ha ht.1 hcont hcomp x τ
      rw [hrew]
      refine MeasureTheory.continuous_of_dominated
        (bound := fun y => ((Real.sqrt (2 * Real.pi * t))⁻¹) ^ N * ‖Ψ y τ‖) ?_ ?_ ?_ ?_
      · intro x
        exact ((Complex.continuous_ofReal.comp (continuous_finset_prod _ fun j _ =>
          continuous_const.mul (Real.continuous_exp.comp
            (((continuous_const.sub (continuous_apply j)).pow 2).neg.div_const _)))).mul (hcont τ)).aestronglyMeasurable
      · intro x; refine Eventually.of_forall fun y => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t))
            ≤ ∏ _j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ :=
              Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
                have hle1 : Real.exp (-((x j - y j) ^ 2) / (2 * t)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by
                    rw [neg_div]
                    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by linarith [ht.1])))
                simpa using mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * t))⁻¹)
          _ = ((Real.sqrt (2 * Real.pi * t))⁻¹) ^ N := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · exact (((hcont τ).norm.integrable_of_hasCompactSupport ((hcomp τ).norm)).const_mul _).restrict
      · refine Eventually.of_forall fun y => Continuous.mul ?_ continuous_const
        exact Complex.continuous_ofReal.comp (continuous_finset_prod _ fun j _ =>
          continuous_const.mul (Real.continuous_exp.comp
            ((((continuous_apply j).sub continuous_const).pow 2).neg.div_const _)))
    exact ((hcont_t.sub (hcont τ)).norm.pow 2).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ‖ ^ 2 ≤
        2 * ‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ‖ ^ 2 + 2 * ‖Ψ x τ‖ ^ 2 := by
      have htri : ‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ‖ ≤
          ‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ‖ + ‖Ψ x τ‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ),
        sq_nonneg (‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ‖ - ‖Ψ x τ‖)]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hdom_t t ht.1 ht.2.le x) 2
    rw [mul_pow, ← Real.exp_nat_mul] at h2
    have h3 : (2 : ℝ) * (-(∑ j : Fin N, (x j) ^ 2) / 8) = -(∑ j : Fin N, (x j) ^ 2) / 4 := by ring
    rw [Nat.cast_ofNat, h3] at h2
    dsimp only [B_dom]
    linarith
  · filter_upwards [ae_restrict_mem (measurableSet_chamber N)] with x hx
    have hsub : Tendsto (fun t : ℝ => yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hpt_lim x hx).sub (tendsto_const_nhds (x := Ψ x τ))
    simpa using (hsub.norm.pow 2)

/-- Combinatorial Abel-summation lemma: for any permutation `π : PermN N` and any `m < N`,
`∑_{r ≤ m} (r - π r) ≤ 0`. Moreover, if `π ≠ 1`, there exists `m₀ < N - 1` with `∑_{r ≤ m₀} (r - π r) ≤ -1`. -/
lemma perm_prefix_sum_nonpos {N : ℕ} (π : PermN N) (m : ℕ) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ m), ((r.val : ℝ) - ((π r).val : ℝ))) ≤ 0 := by
  -- Suffices to show `∑_{r ≤ m} r.val ≤ ∑_{r ≤ m} (π r).val` in `ℕ`!
  suffices hnat : ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ m), r.val ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ m), (π r).val by
    rw [Finset.sum_sub_distrib]
    have hcast : (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ m), (r.val : ℝ)) ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ m), ((π r).val : ℝ) := by
      exact_mod_cast hnat
    linarith
  -- Let `S = {r : Fin N | r.val ≤ m}`, `T = S.image π`. `|S| = |T|`, and `S` consists of the `|S|` smallest naturals!
  let S : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => r.val ≤ m)
  let T : Finset (Fin N) := S.image π
  have hcard : S.card = T.card := (Finset.card_image_of_injective S π.injective).symm
  have hsumT : ∑ r ∈ S, (π r).val = ∑ u ∈ T, u.val := (Finset.sum_image (fun _ _ _ _ h => π.injective h)).symm
  rw [hsumT]
  -- Split `S = (S ∩ T) ∪ (S \ T)` and `T = (S ∩ T) ∪ (T \ S)`. Every `r ∈ S \ T` has `r.val ≤ m`,
  -- while every `u ∈ T \ S` has `m < u.val`!
  have hS_split : ∑ r ∈ S, r.val = ∑ r ∈ S ∩ T, r.val + ∑ r ∈ S \ T, r.val :=
    (Finset.sum_inter_add_sum_diff S T _).symm
  have hT_split : ∑ u ∈ T, u.val = ∑ u ∈ T ∩ S, u.val + ∑ u ∈ T \ S, u.val :=
    (Finset.sum_inter_add_sum_diff T S _).symm
  have hcard_diff : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hle1 : ∑ r ∈ S \ T, r.val ≤ (S \ T).card * m := by
    calc ∑ r ∈ S \ T, r.val ≤ ∑ _r ∈ S \ T, m :=
          Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2
      _ = (S \ T).card * m := by simp
  have hge2 : (T \ S).card * m ≤ ∑ u ∈ T \ S, u.val := by
    calc (T \ S).card * m = ∑ _u ∈ T \ S, m := by simp
      _ ≤ ∑ u ∈ T \ S, u.val := Finset.sum_le_sum fun u hu => by
          have hnot : u ∉ S := (Finset.mem_sdiff.mp hu).2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          omega
  rw [hS_split, hT_split, Finset.inter_comm T S]
  rw [hcard_diff] at hle1
  omega

lemma perm_prefix_sum_strict_of_ne_one {N : ℕ} {π : PermN N} (hπ : π ≠ 1) :
    ∃ m₀ : ℕ, m₀ + 1 < N ∧
      (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ m₀), ((r.val : ℝ) - ((π r).val : ℝ))) ≤ -1 := by
  -- Find the smallest `m₀` where `π ⟨m₀, _⟩ ≠ ⟨m₀, _⟩`. Then `π` fixes `0..m₀-1`, so `π m₀ > m₀`!
  have hex : ∃ k : Fin N, π k ≠ k := by
    by_contra hall; push_neg at hall
    exact hπ (Equiv.ext hall)
  let m₀ := Nat.find (show ∃ m : ℕ, ∃ hm : m < N, π ⟨m, hm⟩ ≠ ⟨m, hm⟩ from by
    obtain ⟨k, hk⟩ := hex; exact ⟨k.val, k.isLt, hk⟩)
  obtain ⟨hm₀N, hne⟩ := Nat.find_spec (show ∃ m : ℕ, ∃ hm : m < N, π ⟨m, hm⟩ ≠ ⟨m, hm⟩ from by
    obtain ⟨k, hk⟩ := hex; exact ⟨k.val, k.isLt, hk⟩)
  have hfix : ∀ r : Fin N, r.val < m₀ → π r = r := by
    intro r hr
    by_contra h
    exact Nat.find_min (show ∃ m : ℕ, ∃ hm : m < N, π ⟨m, hm⟩ ≠ ⟨m, hm⟩ from by
      obtain ⟨k, hk⟩ := hex; exact ⟨k.val, k.isLt, hk⟩) hr ⟨r.isLt, h⟩
  have hgt : m₀ < (π ⟨m₀, hm₀N⟩).val := by
    by_contra hle; push_neg at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h1 := hfix (π ⟨m₀, hm₀N⟩) hlt
      have h2 := π.injective h1
      exact hne h2
    · exact hne (Fin.ext heq)
  have hm₀1 : m₀ + 1 < N := by have := (π ⟨m₀, hm₀N⟩).isLt; omega
  refine ⟨m₀, hm₀1, ?_⟩
  have hsplit : Finset.univ.filter (fun r : Fin N => r.val ≤ m₀) =
      insert (⟨m₀, hm₀N⟩ : Fin N) (Finset.univ.filter (fun r : Fin N => r.val < m₀)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hrest : ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < m₀), ((r.val : ℝ) - ((π r).val : ℝ)) = 0 :=
    Finset.sum_eq_zero fun r hr => by rw [hfix r (Finset.mem_filter.mp hr).2, sub_self]
  rw [hrest, add_zero]
  have hgt_r : (m₀ : ℝ) + 1 ≤ ((π ⟨m₀, hm₀N⟩).val : ℝ) := by exact_mod_cast hgt
  linarith

/-- Abel summation identity for any `a, y : Fin N → ℝ` with `∑ r, a r = 0`:
`∑ r, a r * y r = ∑ m : Fin (N - 1), (∑ r ≤ m, a r) * (y m - y (m + 1))`. -/
lemma abel_sum_zero {N : ℕ} (a y : Fin N → ℝ) (hsum : ∑ r : Fin N, a r = 0) :
    ∑ r : Fin N, a r * y r =
      ∑ m : Fin (N - 1),
        (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ m.val), a r) *
          (y ⟨m.val, by omega⟩ - y ⟨m.val + 1, by omega⟩) := by
  cases N with
  | zero => simp
  | succ k =>
    -- Expand RHS by swapping the double sum!
    change ∑ r : Fin (k + 1), a r * y r =
      ∑ m : Fin k, (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => r.val ≤ m.val), a r) *
        (y ⟨m.val, by omega⟩ - y ⟨m.val + 1, by omega⟩)
    have hrew : ∀ m : Fin k,
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => r.val ≤ m.val), a r) *
          (y ⟨m.val, by omega⟩ - y ⟨m.val + 1, by omega⟩) =
        ∑ r : Fin (k + 1), if r.val ≤ m.val then a r * (y ⟨m.val, by omega⟩ - y ⟨m.val + 1, by omega⟩) else 0 := by
      intro m
      rw [Finset.sum_mul, Finset.sum_filter]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin (k + 1),
        (∑ m : Fin k, if r.val ≤ m.val then a r * (y ⟨m.val, by omega⟩ - y ⟨m.val + 1, by omega⟩) else 0) =
        a r * (y r - y ⟨k, by omega⟩) := by
      intro r
      rw [← Finset.sum_filter]
      have htel : ∀ d : ℕ, ∀ (hd : d ≤ k - r.val),
          (∑ m ∈ Finset.univ.filter (fun m : Fin k => r.val ≤ m.val ∧ m.val < r.val + d),
            (y ⟨m.val, by omega⟩ - y ⟨m.val + 1, by omega⟩)) =
          y r - y ⟨r.val + d, by have := r.isLt; omega⟩ := by
        intro d
        induction d with
        | zero =>
          intro _
          have hemp : Finset.univ.filter (fun m : Fin k => r.val ≤ m.val ∧ m.val < r.val + 0) = ∅ := by
            ext m; simp
          rw [hemp, Finset.sum_empty]
          have : (⟨r.val + 0, by have := r.isLt; omega⟩ : Fin (k + 1)) = r := Fin.ext (by simp)
          rw [this, sub_self]
        | succ d ih =>
          intro hd
          have hset : Finset.univ.filter (fun m : Fin k => r.val ≤ m.val ∧ m.val < r.val + (d + 1)) =
              insert (⟨r.val + d, by have := r.isLt; omega⟩ : Fin k)
                (Finset.univ.filter (fun m : Fin k => r.val ≤ m.val ∧ m.val < r.val + d)) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          rw [hset, Finset.sum_insert (by simp), ih (by omega)]
          ring
      have hfilt : Finset.univ.filter (fun m : Fin k => r.val ≤ m.val) =
          Finset.univ.filter (fun m : Fin k => r.val ≤ m.val ∧ m.val < r.val + (k - r.val)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, ← Finset.mul_sum, htel (k - r.val) le_rfl]
      have hlast : (⟨r.val + (k - r.val), by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hlast]
    simp_rw [hinner]
    have hsplit : ∑ r : Fin (k + 1), a r * (y r - y ⟨k, by omega⟩) =
        (∑ r : Fin (k + 1), a r * y r) - (∑ r : Fin (k + 1), a r) * y ⟨k, by omega⟩ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsplit, hsum, zero_mul, sub_zero]

/-- On `chamber N`, `∑ r, (r - π r) * y r ≤ 0`, and if `π ≠ 1` and `∀ m, δ ≤ y m - y (m+1)`,
then `∑ r, (r - π r) * y r ≤ -δ`. -/
lemma sum_sub_perm_chamber_le {N : ℕ} (π : PermN N) {y : Fin N → ℝ} (hy : y ∈ chamber N) :
    ∑ r : Fin N, ((r.val : ℝ) - ((π r).val : ℝ)) * y r ≤ 0 := by
  have hsum0 : ∑ r : Fin N, ((r.val : ℝ) - ((π r).val : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hperm : ∑ r : Fin N, ((π r).val : ℝ) = ∑ r : Fin N, (r.val : ℝ) :=
      Fintype.sum_equiv π _ _ (fun _ => rfl)
    rw [hperm, sub_self]
  rw [abel_sum_zero _ y hsum0]
  refine Finset.sum_nonpos fun m _ => ?_
  have h1 := perm_prefix_sum_nonpos π m.val
  have h2 : 0 ≤ y ⟨m.val, by omega⟩ - y ⟨m.val + 1, by omega⟩ :=
    sub_nonneg.mpr (hy ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ (by simp [Fin.lt_def])).le
  exact mul_nonpos_of_nonpos_of_nonneg h1 h2

lemma sum_sub_perm_chamber_strict {N : ℕ} {π : PermN N} (hπ : π ≠ 1) {y : Fin N → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hy : ∀ i j : Fin N, i < j → δ ≤ y i - y j) :
    ∑ r : Fin N, ((r.val : ℝ) - ((π r).val : ℝ)) * y r ≤ -δ := by
  have hsum0 : ∑ r : Fin N, ((r.val : ℝ) - ((π r).val : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hperm : ∑ r : Fin N, ((π r).val : ℝ) = ∑ r : Fin N, (r.val : ℝ) :=
      Fintype.sum_equiv π _ _ (fun _ => rfl)
    rw [hperm, sub_self]
  rw [abel_sum_zero _ y hsum0]
  obtain ⟨m₀, hm₀, hstrict⟩ := perm_prefix_sum_strict_of_ne_one hπ
  let mf : Fin (N - 1) := ⟨m₀, by omega⟩
  have hsingle : (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ mf.val), ((r.val : ℝ) - ((π r).val : ℝ))) *
      (y ⟨mf.val, by omega⟩ - y ⟨mf.val + 1, by omega⟩) ≤ -δ := by
    have hgap : δ ≤ y ⟨mf.val, by omega⟩ - y ⟨mf.val + 1, by omega⟩ :=
      hy ⟨mf.val, by omega⟩ ⟨mf.val + 1, by omega⟩ (by simp [Fin.lt_def])
    nlinarith
  have hall : ∀ m : Fin (N - 1),
      (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ m.val), ((r.val : ℝ) - ((π r).val : ℝ))) *
        (y ⟨m.val, by omega⟩ - y ⟨m.val + 1, by omega⟩) ≤ 0 := fun m => by
    have hgap : 0 ≤ y ⟨m.val, by omega⟩ - y ⟨m.val + 1, by omega⟩ :=
      hδ.trans (hy ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ (by simp [Fin.lt_def]))
    exact mul_nonpos_of_nonpos_of_nonneg (perm_prefix_sum_nonpos π m.val) hgap
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mf)]
  have hrest : ∑ m ∈ Finset.univ.erase mf,
      (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ m.val), ((r.val : ℝ) - ((π r).val : ℝ))) *
        (y ⟨m.val, by omega⟩ - y ⟨m.val + 1, by omega⟩) ≤ 0 := Finset.sum_nonpos fun m _ => hall m
  linarith

set_option maxHeartbeats 800000 in
/-- Unified Plancherel `L²(chamber N)` bound for `yangHeatTerm` on combinatorial contour
`c_r = M * (r - π⁻¹ r)` (`M ≥ 2 a`):
`∫_{C_+} ‖T_t^π Ψ(x, τ)‖² dx ≤ C_A(N)² * exp(t * M² * N³) * ∑_σ ∫_{C_+} exp(2 c·y) ‖Ψ(y, σ)‖² dy`! -/
theorem yangHeatTerm_comb_L2_le {N : ℕ} {a t M : ℝ} (ha : 0 < a) (ht : 0 < t) (hM : 2 * a ≤ M)
    (π : PermN N) {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) (τ : PermN N) :
    let c : Fin N → ℝ := fun r => M * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ))
    Integrable (fun x : Fin N → ℝ => ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2)
      (volume.restrict (chamber N)) ∧
    (∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2) ≤
      ((3 : ℝ) ^ (N * N)) ^ 2 * (Fintype.card (PermN N) : ℝ) *
        Real.exp (t * M ^ 2 * (N : ℝ) ^ 3) *
        ∑ σ : PermN N, ∫ y in chamber N, Real.exp (2 * ∑ r : Fin N, c r * y r) * ‖Ψ y σ‖ ^ 2 := by
  intro c
  have hc_sep : ∀ p ∈ invPairs π, a ≤ |(c p.1 - c p.2) + a| := by
    intro p hp
    have h1 : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h2 : (π⁻¹ p.2).val < (π⁻¹ p.1).val := (Finset.mem_filter.mp hp).2
    have hd1 : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast h1
    have hd2 : ((π⁻¹ p.2).val : ℝ) + 1 ≤ ((π⁻¹ p.1).val : ℝ) := by exact_mod_cast h2
    have hneg : c p.1 - c p.2 + a ≤ -a := by dsimp [c]; nlinarith
    rw [abs_of_neg (by linarith)]; linarith
  have hc_pf : ContourPoleFreeFor a π c := fun p hp => by
    have h1 : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h2 : (π⁻¹ p.2).val < (π⁻¹ p.1).val := (Finset.mem_filter.mp hp).2
    have hd1 : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast h1
    have hd2 : ((π⁻¹ p.2).val : ℝ) + 1 ≤ ((π⁻¹ p.1).val : ℝ) := by exact_mod_cast h2
    dsimp [c]; nlinarith
  -- Step 1: Rewrite `yangHeatTerm` on contour `c` and factor out `exp(-∑ c_r x_{π⁻¹ r}) ≤ 1` on `chamber N`!
  let g_k : (Fin N → ℝ) → ℂ := fun k =>
    gaussFactor t (contourPt c k) * (yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ)
  let F_inv : (Fin N → ℝ) → ℂ := fun x =>
    ∫ k : Fin N → ℝ, Complex.exp (Complex.I * ∑ r : Fin N, (k r : ℂ) * (x r : ℂ)) * g_k k
  have hterm_eq : ∀ x : Fin N → ℝ,
      yangHeatTerm a t (canonContour N a) π Ψ x τ =
      ((2 * Real.pi : ℂ) ^ N)⁻¹ * (Real.exp (-∑ r : Fin N, c r * x (π⁻¹ r)) : ℂ) *
        F_inv (fun r => x (π⁻¹ r)) := by
    intro x
    have hshift := congrFun (yangHeatTerm_comb_shift ha ht (by linarith : a ≤ M) π hcont hcomp x) τ
    rw [show (fun j : Fin N => 2 * a * (j.val : ℝ)) = canonContour N a from rfl] at hshift
    rw [hshift]
    unfold yangHeatTerm F_inv
    rw [mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only [g_k]
    rw [← mul_assoc, ← mul_assoc]
    congr 1; congr 1
    unfold planeWave
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hperm : ∑ j : Fin N, contourPt c k (π j) * (x j : ℂ) =
        ∑ r : Fin N, contourPt c k r * (x (π⁻¹ r) : ℂ) :=
      Fintype.sum_equiv π _ _ (fun j => by simp)
    rw [hperm]
    have hsplit : Complex.I * ∑ r : Fin N, contourPt c k r * (x (π⁻¹ r) : ℂ) =
        ((-∑ r : Fin N, c r * x (π⁻¹ r) : ℝ) : ℂ) +
        Complex.I * ∑ r : Fin N, (k r : ℂ) * (x (π⁻¹ r) : ℂ) := by
      simp only [contourPt, add_mul, Finset.sum_add_distrib, mul_add]
      have h1 : Complex.I * ∑ r : Fin N, (c r : ℂ) * Complex.I * (x (π⁻¹ r) : ℂ) =
          ((-∑ r : Fin N, c r * x (π⁻¹ r) : ℝ) : ℂ) := by
        rw [Finset.mul_sum]; push_cast; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => by linear_combination (c r : ℂ) * (x (π⁻¹ r) : ℂ) * Complex.I_mul_I
      rw [h1]; ring
    exact hsplit
  -- On `chamber N`, `-∑ c_r x_{π⁻¹ r} = M * ∑ j, (j - π j) * x j ≤ 0`!
  have hexp_le1 : ∀ x ∈ chamber N, Real.exp (-∑ r : Fin N, c r * x (π⁻¹ r)) ≤ 1 := by
    intro x hx
    refine Real.exp_le_one_iff.mpr ?_
    have hperm : -∑ r : Fin N, c r * x (π⁻¹ r) = M * ∑ j : Fin N, ((j.val : ℝ) - ((π j).val : ℝ)) * x j := by
      have h1 : ∑ r : Fin N, c r * x (π⁻¹ r) = ∑ j : Fin N, c (π j) * x j :=
        Fintype.sum_equiv π⁻¹ _ _ (fun r => by simp)
      rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp [c]; simp; ring
    rw [hperm]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sum_sub_perm_chamber_le π hx)
  -- Step 2: `g_k ∈ L¹ ∩ L²` and bound `((2π)^N)⁻¹ ∫_k ‖g_k k‖² dk` via Plancherel on `chamberFT`!
  have hsum_c_sq : ∑ r : Fin N, (c r) ^ 2 ≤ M ^ 2 * (N : ℝ) ^ 3 := by
    have h1 : ∀ r : Fin N, (c r) ^ 2 ≤ M ^ 2 * (N : ℝ) ^ 2 := fun r => by
      dsimp only [c]
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
      have hbd : |(r.val : ℝ) - ((π⁻¹ r).val : ℝ)| ≤ (N : ℝ) := by
        rw [abs_le]
        have hr1 : (r.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast r.isLt.le
        have hr2 : ((π⁻¹ r).val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (π⁻¹ r).isLt.le
        have h01 : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
        have h02 : (0 : ℝ) ≤ ((π⁻¹ r).val : ℝ) := Nat.cast_nonneg _
        constructor <;> linarith
      have := pow_le_pow_left₀ (abs_nonneg _) hbd 2
      rwa [sq_abs] at this
    calc ∑ r : Fin N, (c r) ^ 2 ≤ ∑ _r : Fin N, (M ^ 2 * (N : ℝ) ^ 2) := Finset.sum_le_sum fun r _ => h1 r
      _ = M ^ 2 * (N : ℝ) ^ 3 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hgk_cont : Continuous g_k := by
    have hpt : Continuous fun k : Fin N → ℝ => contourPt c k :=
      continuous_pi fun r => (Complex.continuous_ofReal.comp (continuous_apply r)).add continuous_const
    exact (Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun r _ =>
      ((continuous_apply r).comp hpt).pow 2))).mul (continuous_yangA_chamberFT π hcont hcomp hc_pf τ)
  have hgk_int : Integrable g_k volume := by
    have h := integrable_yangHeatTermPoly ha ht π hc_pf (P := fun _ => 1) continuous_const
      (CP := 1) (fun z => by simp; positivity) hcont hcomp (fun _ => 0) τ
    refine h.congr (Eventually.of_forall fun k => ?_)
    simp [g_k, planeWave]
  have hgk_bound_pt : ∀ k : Fin N → ℝ,
      ‖g_k k‖ ^ 2 ≤ ((3 : ℝ) ^ (N * N)) ^ 2 * (Fintype.card (PermN N) : ℝ) *
        Real.exp (t * M ^ 2 * (N : ℝ) ^ 3) *
        ∑ σ : PermN N, ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2 := by
    intro k
    dsimp only [g_k]
    rw [norm_mul, mul_pow]
    have hg_sq : ‖gaussFactor t (contourPt c k)‖ ^ 2 ≤ Real.exp (t * M ^ 2 * (N : ℝ) ^ 3) := by
      rw [gaussFactor_norm, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hre_im : ∀ r : Fin N, (contourPt c k r).re ^ 2 - (contourPt c k r).im ^ 2 = (k r) ^ 2 - (c r) ^ 2 := by
        intro r; simp [contourPt]
      simp_rw [hre_im, Finset.sum_sub_distrib]
      have hksq : 0 ≤ (t / 2) * ∑ r : Fin N, (k r) ^ 2 := mul_nonneg (half_pos ht).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Nat.cast_ofNat]
      nlinarith
    have hsep : ∀ p ∈ invPairs π, a ≤ |(contourPt c k p.1 - contourPt c k p.2).im + a| := by
      intro p hp
      have him : (contourPt c k p.1 - contourPt c k p.2).im = c p.1 - c p.2 := by simp [contourPt]
      rw [him]; exact hc_sep p hp
    have hA1 : ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ ≤
        (3 : ℝ) ^ (N * N) * stateNorm (chamberFT Ψ (contourPt c k)) := by
      have h0 := stateNorm_yangA_le_of_sep a π ha hsep (chamberFT Ψ (contourPt c k))
      rw [abs_of_pos ha] at h0
      have h := (Finset.single_le_sum
        (f := fun σ => ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) σ‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans h0
      have h3 : 1 + 2 * a / a = 3 := by field_simp [ha.ne']; ring
      rwa [h3] at h
    have hCS : (stateNorm (chamberFT Ψ (contourPt c k))) ^ 2 ≤
        (Fintype.card (PermN N) : ℝ) * ∑ σ : PermN N, ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2 := by
      unfold stateNorm
      have := sq_sum_le_card_mul_sum_sq_real Finset.univ (fun σ : PermN N => ‖chamberFT Ψ (contourPt c k) σ‖)
      simpa [Finset.card_univ] using this
    have hA_sq : ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ ^ 2 ≤
        ((3 : ℝ) ^ (N * N)) ^ 2 * (Fintype.card (PermN N) : ℝ) *
          ∑ σ : PermN N, ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2 := by
      calc ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ ^ 2
          ≤ ((3 : ℝ) ^ (N * N) * stateNorm (chamberFT Ψ (contourPt c k))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hA1 2
        _ = ((3 : ℝ) ^ (N * N)) ^ 2 * (stateNorm (chamberFT Ψ (contourPt c k))) ^ 2 := mul_pow _ _ _
        _ ≤ ((3 : ℝ) ^ (N * N)) ^ 2 * ((Fintype.card (PermN N) : ℝ) * ∑ σ, ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
        _ = _ := by ring
    calc ‖gaussFactor t (contourPt c k)‖ ^ 2 * ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ ^ 2
        ≤ Real.exp (t * M ^ 2 * (N : ℝ) ^ 3) *
            (((3 : ℝ) ^ (N * N)) ^ 2 * (Fintype.card (PermN N) : ℝ) *
              ∑ σ : PermN N, ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2) :=
          mul_le_mul hg_sq hA_sq (sq_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  -- Apply Plancherel to `f_σ y := 1_{C_+}(y) * exp(c·y) * Ψ(y, σ)` for each `σ`!
  have hFT_planch : ∀ σ : PermN N,
      Integrable (fun k : Fin N → ℝ => ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2) volume ∧
      ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2) ≤
        ∫ y in chamber N, Real.exp (2 * ∑ r : Fin N, c r * y r) * ‖Ψ y σ‖ ^ 2 := by
    intro σ
    let fσ : (Fin N → ℝ) → ℂ := (chamber N).indicator fun y => (Real.exp (∑ r : Fin N, c r * y r) : ℂ) * Ψ y σ
    have hfσ_cont : Continuous fun y : Fin N → ℝ => (Real.exp (∑ r : Fin N, c r * y r) : ℂ) * Ψ y σ :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_finset_sum _ fun r _ => continuous_const.mul (continuous_apply r)))).mul (hcont σ)
    have hfσ_comp : HasCompactSupport fun y : Fin N → ℝ => (Real.exp (∑ r : Fin N, c r * y r) : ℂ) * Ψ y σ :=
      (hcomp σ).mul_left
    have hfσ_int1 : Integrable fσ volume :=
      (hfσ_cont.integrable_of_hasCompactSupport hfσ_comp).indicator (measurableSet_chamber N)
    have hfσ_mem2 : MemLp fσ 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm hfσ_int1.aestronglyMeasurable).mpr ?_
      have hsq_cont : Continuous fun y : Fin N → ℝ => ‖(Real.exp (∑ r : Fin N, c r * y r) : ℂ) * Ψ y σ‖ ^ 2 :=
        hfσ_cont.norm.pow 2
      have hsq_comp : HasCompactSupport fun y : Fin N → ℝ => ‖(Real.exp (∑ r : Fin N, c r * y r) : ℂ) * Ψ y σ‖ ^ 2 :=
        hfσ_comp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
      refine ((hsq_cont.integrable_of_hasCompactSupport hsq_comp).indicator (measurableSet_chamber N)).congr
        (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ chamber N
      · simp [fσ, Set.indicator_of_mem hy]
      · simp [fσ, Set.indicator_of_not_mem hy]
    have hP := placherel_le (N := N) (-1) (by norm_num) hfσ_int1 hfσ_mem2
    have hFT_eq : ∀ k : Fin N → ℝ,
        chamberFT Ψ (contourPt c k) σ =
        ∫ y : Fin N → ℝ, Complex.exp (((-1 : ℝ) : ℂ) * Complex.I * ∑ r : Fin N, (k r : ℂ) * (y r : ℂ)) * fσ y := by
      intro k
      unfold chamberFT
      rw [← integral_indicator (measurableSet_chamber N)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ chamber N
      · simp only [fσ, Set.indicator_of_mem hy, ← mul_assoc]
        congr 1
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        simp only [contourPt, add_mul, Finset.sum_add_distrib, mul_add]
        have h1 : -Complex.I * ∑ r : Fin N, (c r : ℂ) * Complex.I * (y r : ℂ) =
            ((∑ r : Fin N, c r * y r : ℝ) : ℂ) := by
          rw [Finset.mul_sum]; push_cast
          refine Finset.sum_congr rfl fun r _ => by linear_combination -(c r : ℂ) * (y r : ℂ) * Complex.I_mul_I
        rw [h1]; push_cast; ring
      · simp [fσ, Set.indicator_of_not_mem hy]
    simp_rw [← hFT_eq] at hP
    refine ⟨hP.1, hP.2.trans_eq ?_⟩
    rw [← integral_indicator (measurableSet_chamber N)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ chamber N
    · simp only [fσ, Set.indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    · simp [fσ, Set.indicator_of_not_mem hy]
  have hgk_sq_int : Integrable (fun k : Fin N → ℝ => ‖g_k k‖ ^ 2) volume := by
    have hsum_int : Integrable (fun k : Fin N → ℝ =>
        ((3 : ℝ) ^ (N * N)) ^ 2 * (Fintype.card (PermN N) : ℝ) *
          Real.exp (t * M ^ 2 * (N : ℝ) ^ 3) *
          ∑ σ : PermN N, ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2) volume :=
      (integrable_finset_sum _ fun σ _ => (hFT_planch σ).1).const_mul _
    refine hsum_int.mono' (hgk_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hgk_bound_pt k
  have hgk_mem2 : MemLp g_k 2 volume :=
    (memLp_two_iff_integrable_sq_norm hgk_cont.aestronglyMeasurable).mpr hgk_sq_int
  -- Step 3: Apply Plancherel to `g_k` (with `σ = +1`) to bound `∫_x ‖F_inv x‖²`!
  have hP_inv := placherel_le (N := N) 1 (by norm_num) hgk_int hgk_mem2
  have hF_eq : ∀ x : Fin N → ℝ,
      F_inv x = ∫ k : Fin N → ℝ, Complex.exp (((1 : ℝ) : ℂ) * Complex.I * ∑ r : Fin N, (x r : ℂ) * (k r : ℂ)) * g_k k := by
    intro x; unfold F_inv
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    congr 1; congr 1
    rw [Complex.ofReal_one, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  simp_rw [← hF_eq] at hP_inv
  -- Permuting `x ↦ (fun r => x (π⁻¹ r))` is measure-preserving!
  have hF_perm_int : Integrable (fun x : Fin N → ℝ => ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ‖F_inv (fun r => x (π⁻¹ r))‖ ^ 2) volume := by
    have hcomp_int := ((volume_preserving_coordPerm π).integrable_comp_emb (coordPermEquiv π).measurableEmbedding).mpr hP_inv.1
    refine (hcomp_int.congr (Eventually.of_forall fun x => ?_)).const_mul _
    simp only [Function.comp_apply]
    have hx : coordPermEquiv π x = fun r => x (π⁻¹ r) := funext fun r => coordPermEquiv_apply π x r
    rw [hx]
  have hF_perm_val : (∫ x : Fin N → ℝ, ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ‖F_inv (fun r => x (π⁻¹ r))‖ ^ 2) =
      ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ∫ x : Fin N → ℝ, ‖F_inv x‖ ^ 2 := by
    rw [integral_const_mul]
    congr 1
    have hmp := (volume_preserving_coordPerm π).integral_comp' (g := fun y => ‖F_inv y‖ ^ 2)
    rw [← hmp]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [Function.comp_apply]
    have hx : coordPermEquiv π x = fun r => x (π⁻¹ r) := funext fun r => coordPermEquiv_apply π x r
    rw [hx]
  -- Pointwise domination on `chamber N`
  have hpt_chamber : ∀ x ∈ chamber N,
      ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2 ≤
        ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ‖F_inv (fun r => x (π⁻¹ r))‖ ^ 2 := by
    intro x hx
    rw [hterm_eq x, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos (Real.exp_pos _), mul_pow, mul_pow]
    have he2 : (Real.exp (-∑ r : Fin N, c r * x (π⁻¹ r))) ^ 2 ≤ 1 := by
      have h1 := hexp_le1 x hx
      have h0 := (Real.exp_pos (-∑ r : Fin N, c r * x (π⁻¹ r))).le
      nlinarith
    have hnn : 0 ≤ ((2 * Real.pi) ^ N)⁻¹ ^ 2 := sq_nonneg _
    have h12 : ((2 * Real.pi) ^ N)⁻¹ ^ 2 * (Real.exp (-∑ r : Fin N, c r * x (π⁻¹ r))) ^ 2 ≤
        ((2 * Real.pi) ^ N)⁻¹ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left he2 hnn
    exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
  have hterm_cont : Continuous fun x : Fin N → ℝ => yangHeatTerm a t (canonContour N a) π Ψ x τ := by
    simp_rw [hterm_eq]
    refine (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_finset_sum _ fun r _ => continuous_const.mul (continuous_apply (π⁻¹ r))).neg))).mul ?_
    have hF_c : Continuous F_inv := by
      refine MeasureTheory.continuous_of_dominated (bound := fun k => ‖g_k k‖) ?_ ?_ hgk_int.norm ?_
      · intro x
        refine (Continuous.aestronglyMeasurable ?_).mul hgk_cont.aestronglyMeasurable
        exact Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun r _ =>
          (Complex.continuous_ofReal.comp (continuous_apply r)).mul continuous_const))
      · intro x; refine Eventually.of_forall fun k => ?_
        rw [norm_mul, Complex.norm_exp]
        have hre : (Complex.I * ∑ r : Fin N, (k r : ℂ) * (x r : ℂ)).re = 0 := by
          simp [Complex.im_sum, mul_im, ofReal_im, ofReal_re]
        rw [hre, Real.exp_zero, one_mul]
      · refine Eventually.of_forall fun k => Continuous.mul ?_ continuous_const
        exact Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun r _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply r))))
    exact hF_c.comp (continuous_pi fun r => continuous_apply (π⁻¹ r))
  have hint_res : Integrable (fun x : Fin N → ℝ => ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2)
      (volume.restrict (chamber N)) := by
    refine hF_perm_int.restrict.mono' (hterm_cont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_chamber N)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_chamber x hx
  refine ⟨hint_res, ?_⟩
  have hstep1 : (∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2) ≤
      ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, ‖g_k k‖ ^ 2) := by
    calc (∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2)
        ≤ ∫ x in chamber N, ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ‖F_inv (fun r => x (π⁻¹ r))‖ ^ 2 :=
          setIntegral_mono_on_ae hint_res hF_perm_int.restrict (measurableSet_chamber N)
            (Eventually.of_forall hpt_chamber)
      _ ≤ ∫ x : Fin N → ℝ, ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ‖F_inv (fun r => x (π⁻¹ r))‖ ^ 2 :=
          setIntegral_le_integral hF_perm_int (Eventually.of_forall fun _ => by positivity)
      _ = ((2 * Real.pi) ^ N)⁻¹ * (((2 * Real.pi) ^ N)⁻¹ * ∫ x : Fin N → ℝ, ‖F_inv x‖ ^ 2) := by
          rw [hF_perm_val]; ring
      _ ≤ ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, ‖g_k k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hP_inv.2 (by positivity)
  have hstep2 : ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, ‖g_k k‖ ^ 2) ≤
      ((3 : ℝ) ^ (N * N)) ^ 2 * (Fintype.card (PermN N) : ℝ) *
        Real.exp (t * M ^ 2 * (N : ℝ) ^ 3) *
        ∑ σ : PermN N, ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2) := by
    have hle := integral_mono hgk_sq_int
      ((integrable_finset_sum _ fun σ _ => (hFT_planch σ).1).const_mul _) hgk_bound_pt
    rw [integral_const_mul, integral_finset_sum _ (fun σ _ => (hFT_planch σ).1)] at hle
    calc ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, ‖g_k k‖ ^ 2)
        ≤ ((2 * Real.pi) ^ N)⁻¹ * (((3 : ℝ) ^ (N * N)) ^ 2 * (Fintype.card (PermN N) : ℝ) *
            Real.exp (t * M ^ 2 * (N : ℝ) ^ 3) * ∑ σ, ∫ k, ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((3 : ℝ) ^ (N * N)) ^ 2 * (Fintype.card (PermN N) : ℝ) *
            Real.exp (t * M ^ 2 * (N : ℝ) ^ 3) *
            ∑ σ : PermN N, ((2 * Real.pi) ^ N)⁻¹ * (∫ k : Fin N → ℝ, ‖chamberFT Ψ (contourPt c k) σ‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
  exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun σ _ => (hFT_planch σ).2) (by positivity)))

/-- For every `π ≠ 1`, `∫_{C_+} ‖yangHeatTerm a t c₀ π Ψ x τ‖² dx → 0` as `t ↓ 0`. -/
theorem tendsto_yangHeatTerm_ne_one_L2 {N : ℕ} {a : ℝ} (ha : 0 < a)
    {π : PermN N} (hπ : π ≠ 1)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) (τ : PermN N) :
    Tendsto (fun t : ℝ => ∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hN_pos : 0 < N := by
    cases N with
    | zero => exact absurd (Subsingleton.elim π 1) hπ
    | succ m => exact Nat.succ_pos m
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hπinv : π⁻¹ ≠ 1 := fun h => hπ (inv_eq_one.mp h)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C₀ : ℝ := ((3 : ℝ) ^ (N * N)) ^ 2 * (Fintype.card (PermN N) : ℝ)
  have hC₀_pos : 0 < C₀ := by positivity
  -- Smooth/continuous interior cutoff `χ_δ(y)` vanishing whenever `∃ i < j, y i - y j ≤ δ`
  have hup_ne : (upperPairs N).Nonempty := by
    obtain ⟨m₀, hm₀, _⟩ := perm_prefix_sum_strict_of_ne_one hπ
    exact ⟨(⟨m₀, by omega⟩, ⟨m₀ + 1, hm₀⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def]⟩⟩
  let minGap : (Fin N → ℝ) → ℝ := fun y => (upperPairs N).inf' hup_ne (fun p => y p.1 - y p.2)
  have hminGap_cont : Continuous minGap := by
    dsimp only [minGap]
    have hgen : ∀ (s : Finset (Fin N × Fin N)) (hs : s.Nonempty),
        Continuous (fun y : Fin N → ℝ => s.inf' hs (fun q => y q.1 - y q.2)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro hs; exact absurd rfl hs.ne_empty
      | cons p s hps ih =>
        intro hs'
        by_cases hs : s.Nonempty
        · have heq : (fun y : Fin N → ℝ => (Finset.cons p s hps).inf' hs' (fun q => y q.1 - y q.2)) =
              fun y => min (y p.1 - y p.2) (s.inf' hs (fun q => y q.1 - y q.2)) := by
            funext y
            apply le_antisymm
            · refine le_min (Finset.inf'_le _ (Finset.mem_cons_self p s)) ?_
              refine Finset.le_inf' hs _ fun q hq => Finset.inf'_le _ (Finset.mem_cons_of_mem hq)
            · refine Finset.le_inf' hs' _ fun q hq => ?_
              rcases Finset.mem_cons.mp hq with rfl | hqs
              · exact min_le_left _ _
              · exact (min_le_right _ _).trans (Finset.inf'_le _ hqs)
          rw [heq]
          exact ((continuous_apply p.1).sub (continuous_apply p.2)).min (ih hs)
        · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hemp
          simpa using (continuous_apply p.1).sub (continuous_apply p.2)
    exact hgen (upperPairs N) hup_ne
  have hminGap_le : ∀ y (i j : Fin N), i < j → minGap y ≤ y i - y j := fun y i j hij =>
    Finset.inf'_le (s := upperPairs N) (f := fun p : Fin N × Fin N => y p.1 - y p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  have hminGap_pos : ∀ y ∈ chamber N, 0 < minGap y := fun y hy =>
    (Finset.lt_inf'_iff hup_ne).mpr fun p hp => sub_pos.mpr (hy p.1 p.2 (Finset.mem_filter.mp hp).2)
  let χ : ℝ → (Fin N → ℝ) → ℝ := fun δ y => min 1 (max 0 ((minGap y - δ) / δ))
  have hχ_cont : ∀ δ : ℝ, Continuous (χ δ) := fun δ =>
    continuous_const.min (continuous_const.max ((hminGap_cont.sub continuous_const).div_const δ))
  have hχ_bounds : ∀ δ y, 0 ≤ χ δ y ∧ χ δ y ≤ 1 := fun δ y =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hχ_zero : ∀ {δ : ℝ}, 0 < δ → ∀ y, minGap y ≤ δ → χ δ y = 0 := fun {δ} hδ y hy => by
    dsimp only [χ]
    have hle : (minGap y - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [max_eq_left hle, min_eq_right zero_le_one]
  -- Choose `δ > 0` small enough that `2 * C₀ * exp(4 a² N³) * ∑_σ ∫_{C_+} (1 - χ_δ(y))² ‖Ψ y σ‖² dy < ε / 2`!
  have htail_lim : Tendsto (fun δ : ℝ =>
      ∑ σ : PermN N, ∫ y in chamber N, (1 - χ δ y) ^ 2 * ‖Ψ y σ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hzero : 𝓝 (0 : ℝ) = 𝓝 (∑ _σ : PermN N, (0 : ℝ)) := by simp
    rw [hzero]
    refine tendsto_finset_sum _ fun σ _ => ?_
    have h0 : 𝓝 (0 : ℝ) = 𝓝 (∫ _y in chamber N, (0 : ℝ)) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖Ψ y σ‖ ^ 2) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun δ => ?_
      exact (((continuous_const.sub (hχ_cont δ)).pow 2).mul ((hcont σ).norm.pow 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun δ => Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h1 : (1 - χ δ y) ^ 2 ≤ 1 := by
        have hb := hχ_bounds δ y; nlinarith
      simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖Ψ y σ‖)
    · exact (((hcont σ).norm.pow 2).integrable_of_hasCompactSupport
        ((hcomp σ).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))).restrict
    · filter_upwards [ae_restrict_mem (measurableSet_chamber N)] with y hy
      have hpos := hminGap_pos y hy
      have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 - χ δ y) ^ 2 * ‖Ψ y σ‖ ^ 2 = 0 := by
        filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with δ hδ
        have hge : 1 ≤ (minGap y - δ) / δ := by
          rw [one_le_div hδ.1]; linarith [hδ.2]
        have hχ1 : χ δ y = 1 := by
          dsimp only [χ]; rw [max_eq_right (by linarith), min_eq_left hge]
        simp [hχ1]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  let C_tail : ℝ := 2 * C₀ * Real.exp (4 * a ^ 2 * (N : ℝ) ^ 3)
  have hC_tail_pos : 0 < C_tail := by positivity
  have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      C_tail * (∑ σ : PermN N, ∫ y in chamber N, (1 - χ δ y) ^ 2 * ‖Ψ y σ‖ ^ 2) < ε / 2 := by
    have hlim := htail_lim.const_mul C_tail
    rw [mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨δ, hδ_small, hδ_pos⟩ := (hev_δ.and self_mem_nhdsWithin).exists
  -- Split `Ψ = Φ + Rem` where `Φ y σ = χ δ y * Ψ y σ` and `Rem y σ = (1 - χ δ y) * Ψ y σ`!
  let Φ : (Fin N → ℝ) → StateVec N := fun y σ => (χ δ y : ℂ) * Ψ y σ
  let Rem : (Fin N → ℝ) → StateVec N := fun y σ => ((1 - χ δ y : ℝ) : ℂ) * Ψ y σ
  have hΦ_cont : ∀ σ, Continuous fun y => Φ y σ := fun σ => (Complex.continuous_ofReal.comp (hχ_cont δ)).mul (hcont σ)
  have hΦ_comp : ∀ σ, HasCompactSupport fun y => Φ y σ := fun σ => (hcomp σ).mul_left
  have hRem_cont : ∀ σ, Continuous fun y => Rem y σ := fun σ =>
    (Complex.continuous_ofReal.comp (continuous_const.sub (hχ_cont δ))).mul (hcont σ)
  have hRem_comp : ∀ σ, HasCompactSupport fun y => Rem y σ := fun σ => (hcomp σ).mul_left
  have hlin : ∀ t > 0, ∀ x : Fin N → ℝ,
      yangHeatTerm a t (canonContour N a) π Ψ x τ =
      yangHeatTerm a t (canonContour N a) π Φ x τ + yangHeatTerm a t (canonContour N a) π Rem x τ := by
    intro t ht x
    unfold yangHeatTerm
    rw [← mul_add]
    congr 1
    have hint1 : Integrable (fun k : Fin N → ℝ =>
        planeWave x π (contourPt (canonContour N a) k) * gaussFactor t (contourPt (canonContour N a) k) *
          yangA a π (contourPt (canonContour N a) k) (chamberFT Φ (contourPt (canonContour N a) k)) τ) volume := by
      simpa using integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π) (P := fun _ => 1)
        continuous_const (CP := 1) (fun z => by simp; positivity) hΦ_cont hΦ_comp x τ
    have hint2 : Integrable (fun k : Fin N → ℝ =>
        planeWave x π (contourPt (canonContour N a) k) * gaussFactor t (contourPt (canonContour N a) k) *
          yangA a π (contourPt (canonContour N a) k) (chamberFT Rem (contourPt (canonContour N a) k)) τ) volume := by
      simpa using integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π) (P := fun _ => 1)
        continuous_const (CP := 1) (fun z => by simp; positivity) hRem_cont hRem_comp x τ
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have hFT_add : chamberFT Ψ (contourPt (canonContour N a) k) =
        chamberFT Φ (contourPt (canonContour N a) k) + chamberFT Rem (contourPt (canonContour N a) k) := by
      funext σ
      unfold chamberFT
      have hiΦ : Integrable (fun y : Fin N → ℝ =>
          Complex.exp (-Complex.I * ∑ j : Fin N, contourPt (canonContour N a) k j * (y j : ℂ)) * Φ y σ)
          (volume.restrict (chamber N)) :=
        ((Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun j _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))).mul (hΦ_cont σ)
          |>.integrable_of_hasCompactSupport (hΦ_comp σ).mul_left).restrict
      have hiRem : Integrable (fun y : Fin N → ℝ =>
          Complex.exp (-Complex.I * ∑ j : Fin N, contourPt (canonContour N a) k j * (y j : ℂ)) * Rem y σ)
          (volume.restrict (chamber N)) :=
        ((Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun j _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))).mul (hRem_cont σ)
          |>.integrable_of_hasCompactSupport (hRem_comp σ).mul_left).restrict
      rw [Pi.add_apply, ← integral_add hiΦ hiRem]
      refine setIntegral_congr_fun (measurableSet_chamber N) fun y _ => ?_
      dsimp only [Φ, Rem]; push_cast; ring
    dsimp only
    rw [hFT_add, map_add, Pi.add_apply, mul_add]
  -- Choose `t₀ > 0` small enough that for `0 < t < t₀`, the `Φ` term has `2 * ∫_{C_+} ‖T_t^π Φ‖² < ε / 2`!
  let massΦ : ℝ := ∑ σ : PermN N, ∫ y in chamber N, ‖Φ y σ‖ ^ 2
  have hmassΦ_nn : 0 ≤ massΦ := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hexp_lim : Tendsto (fun t : ℝ => (2 * C₀ * massΦ) * Real.exp (-(δ ^ 2) / ((N : ℝ) ^ 3 * t))) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ => (δ ^ 2) / ((N : ℝ) ^ 3 * t)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun t : ℝ => ((N : ℝ) ^ 3 * t)⁻¹) (𝓝[>] 0) atTop := by
        have hm : Tendsto (fun t : ℝ => (N : ℝ) ^ 3 * t) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have h0 : Tendsto (fun t : ℝ => (N : ℝ) ^ 3 * t) (𝓝 0) (𝓝 ((N : ℝ) ^ 3 * 0)) :=
              tendsto_const_nhds.mul tendsto_id
            rw [mul_zero] at h0
            exact h0.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos (pow_pos hN_pos_r 3) ht
        exact tendsto_inv_nhdsGT_zero.comp hm
      have h2 := h1.const_mul_atTop (sq_pos_of_pos hδ_pos)
      exact h2.congr fun t => by ring
    have he := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)).const_mul (2 * C₀ * massΦ)
    simpa [neg_div] using he
  have hev_t1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (2 * C₀ * massΦ) * Real.exp (-(δ ^ 2) / ((N : ℝ) ^ 3 * t)) < ε / 2 :=
    hexp_lim.eventually (gt_mem_nhds (half_pos hε))
  have ht_cut_pos : 0 < min 1 (δ / (2 * a * (N : ℝ) ^ 3)) := lt_min zero_lt_one (by positivity)
  filter_upwards [hev_t1, Ioo_mem_nhdsGT ht_cut_pos] with t ht_exp ht_small
  have ht_pos : 0 < t := ht_small.1
  have ht_le1 : t ≤ 1 := ht_small.2.le.trans (min_le_left _ _)
  have ht_le_cut : t ≤ δ / (2 * a * (N : ℝ) ^ 3) := ht_small.2.le.trans (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  -- Bound `Rem` term using `M = 2 * a`
  have hRem_L2 := yangHeatTerm_comb_L2_le ha ht_pos le_rfl π hRem_cont hRem_comp τ
  have hRem_val : (∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Rem x τ‖ ^ 2) ≤
      C₀ * Real.exp (4 * a ^ 2 * (N : ℝ) ^ 3) *
        ∑ σ : PermN N, ∫ y in chamber N, (1 - χ δ y) ^ 2 * ‖Ψ y σ‖ ^ 2 := by
    refine hRem_L2.2.trans ?_
    have hexp_le : Real.exp (t * (2 * a) ^ 2 * (N : ℝ) ^ 3) ≤ Real.exp (4 * a ^ 2 * (N : ℝ) ^ 3) :=
      Real.exp_le_exp.mpr (by
        have h4 : 0 ≤ 4 * a ^ 2 * (N : ℝ) ^ 3 := by positivity
        nlinarith)
    have hsum_le : ∑ σ : PermN N, ∫ y in chamber N,
          Real.exp (2 * ∑ r : Fin N, 2 * a * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r) * ‖Rem y σ‖ ^ 2 ≤
        ∑ σ : PermN N, ∫ y in chamber N, (1 - χ δ y) ^ 2 * ‖Ψ y σ‖ ^ 2 := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hint_rhs : Integrable (fun y : Fin N → ℝ => (1 - χ δ y) ^ 2 * ‖Ψ y σ‖ ^ 2)
          (volume.restrict (chamber N)) :=
        ((((continuous_const.sub (hχ_cont δ)).pow 2).mul ((hcont σ).norm.pow 2)).integrable_of_hasCompactSupport
          (((hcomp σ).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left)).restrict
      refine setIntegral_mono_on_ae ?_ hint_rhs (measurableSet_chamber N) (Eventually.of_forall fun y hy => ?_)
      · refine hint_rhs.mono' ?_ ?_
        · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun r _ =>
            continuous_const.mul (continuous_apply r)))).mul ((hRem_cont σ).norm.pow 2)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (measurableSet_chamber N)] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
          have hle0 : ∑ r : Fin N, 2 * a * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r ≤ 0 := by
            have hfact : ∑ r : Fin N, 2 * a * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r =
                (2 * a) * ∑ r : Fin N, ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [hfact]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sum_sub_perm_chamber_le π⁻¹ hy)
          have he1 : Real.exp (2 * ∑ r : Fin N, 2 * a * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith)
          have hnorm_rem : ‖Rem y σ‖ ^ 2 = (1 - χ δ y) ^ 2 * ‖Ψ y σ‖ ^ 2 := by
            dsimp only [Rem]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [hnorm_rem]; simpa using mul_le_mul_of_nonneg_right he1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · have hle0 : ∑ r : Fin N, 2 * a * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r ≤ 0 := by
          have hfact : ∑ r : Fin N, 2 * a * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r =
              (2 * a) * ∑ r : Fin N, ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hfact]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sum_sub_perm_chamber_le π⁻¹ hy)
        have he1 : Real.exp (2 * ∑ r : Fin N, 2 * a * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have hnorm_rem : ‖Rem y σ‖ ^ 2 = (1 - χ δ y) ^ 2 * ‖Ψ y σ‖ ^ 2 := by
          dsimp only [Rem]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hnorm_rem]; simpa using mul_le_mul_of_nonneg_right he1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hmul1 : C₀ * Real.exp (t * (2 * a) ^ 2 * (N : ℝ) ^ 3) ≤ C₀ * Real.exp (4 * a ^ 2 * (N : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hexp_le hC₀_pos.le
    exact mul_le_mul hmul1 hsum_le (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity) (by positivity)
  -- Bound `Φ` term using `M := δ / ((N : ℝ)^3 * t) ≥ 2 * a`!
  let M_opt : ℝ := δ / ((N : ℝ) ^ 3 * t)
  have hM_ge : 2 * a ≤ M_opt := by
    dsimp only [M_opt]
    rw [le_div_iff₀ (mul_pos (pow_pos hN_pos_r 3) ht_pos)]
    have := (le_div_iff₀ (by positivity : 0 < 2 * a * (N : ℝ) ^ 3)).mp ht_le_cut
    linarith
  have hΦ_L2 := yangHeatTerm_comb_L2_le ha ht_pos hM_ge π hΦ_cont hΦ_comp τ
  have hΦ_val : (∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Φ x τ‖ ^ 2) ≤
      C₀ * massΦ * Real.exp (-(δ ^ 2) / ((N : ℝ) ^ 3 * t)) := by
    refine hΦ_L2.2.trans ?_
    have hsum_le : ∑ σ : PermN N, ∫ y in chamber N,
          Real.exp (2 * ∑ r : Fin N, M_opt * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r) * ‖Φ y σ‖ ^ 2 ≤
        Real.exp (-2 * M_opt * δ) * massΦ := by
      dsimp only [massΦ]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← integral_const_mul]
      have hint_rhs : Integrable (fun y : Fin N → ℝ => Real.exp (-2 * M_opt * δ) * ‖Φ y σ‖ ^ 2)
          (volume.restrict (chamber N)) :=
        ((((hΦ_cont σ).norm.pow 2).integrable_of_hasCompactSupport
          ((hΦ_comp σ).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))).const_mul _).restrict
      have hpt : ∀ y ∈ chamber N,
          Real.exp (2 * ∑ r : Fin N, M_opt * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r) * ‖Φ y σ‖ ^ 2 ≤
          Real.exp (-2 * M_opt * δ) * ‖Φ y σ‖ ^ 2 := by
        intro y hy
        by_cases hgap : minGap y ≤ δ
        · have h0 : Φ y σ = 0 := by simp [Φ, hχ_zero hδ_pos y hgap]
          simp [h0]
        · push_neg at hgap
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
          have hfact : ∑ r : Fin N, M_opt * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r =
              M_opt * ∑ r : Fin N, ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hfact]
          have hst := sum_sub_perm_chamber_strict hπinv hδ_pos.le
            (fun i j hij => hgap.le.trans (hminGap_le y i j hij))
          nlinarith [show (0 : ℝ) < M_opt from by linarith]
      refine setIntegral_mono_on_ae ?_ hint_rhs (measurableSet_chamber N) (Eventually.of_forall hpt)
      refine hint_rhs.mono' ?_ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun r _ =>
          continuous_const.mul (continuous_apply r)))).mul ((hΦ_cont σ).norm.pow 2)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_chamber N)] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact hpt y hy
    calc C₀ * Real.exp (t * M_opt ^ 2 * (N : ℝ) ^ 3) *
            ∑ σ : PermN N, ∫ y in chamber N,
              Real.exp (2 * ∑ r : Fin N, M_opt * ((r.val : ℝ) - ((π⁻¹ r).val : ℝ)) * y r) * ‖Φ y σ‖ ^ 2
        ≤ C₀ * Real.exp (t * M_opt ^ 2 * (N : ℝ) ^ 3) * (Real.exp (-2 * M_opt * δ) * massΦ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C₀ * massΦ * Real.exp (t * M_opt ^ 2 * (N : ℝ) ^ 3 + (-2 * M_opt * δ)) := by
          rw [Real.exp_add]; ring
      _ = C₀ * massΦ * Real.exp (-(δ ^ 2) / ((N : ℝ) ^ 3 * t)) := by
          congr 2; dsimp only [M_opt]
          have hne : (N : ℝ) ^ 3 * t ≠ 0 := (mul_pos (pow_pos hN_pos_r 3) ht_pos).ne'
          field_simp [hne]; ring
  -- Combine `‖T_t^π Ψ‖² ≤ 2 ‖T_t^π Φ‖² + 2 ‖T_t^π Rem‖²`!
  have hcomb : (∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2) ≤
      2 * (∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Φ x τ‖ ^ 2) +
      2 * (∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Rem x τ‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hΦ_L2.1.const_mul 2) (hRem_L2.1.const_mul 2)]
    have hΨ_L2 := yangHeatTerm_comb_L2_le ha ht_pos le_rfl π hcont hcomp τ
    refine setIntegral_mono_on_ae hΨ_L2.1 ((hΦ_L2.1.const_mul 2).add (hRem_L2.1.const_mul 2))
      (measurableSet_chamber N) (Eventually.of_forall fun x _ => ?_)
    rw [hlin t ht_pos x]
    have htri := norm_add_le (yangHeatTerm a t (canonContour N a) π Φ x τ)
      (yangHeatTerm a t (canonContour N a) π Rem x τ)
    nlinarith [norm_nonneg (yangHeatTerm a t (canonContour N a) π Φ x τ + yangHeatTerm a t (canonContour N a) π Rem x τ),
      sq_nonneg (‖yangHeatTerm a t (canonContour N a) π Φ x τ‖ - ‖yangHeatTerm a t (canonContour N a) π Rem x τ‖)]
  have h1 : 2 * (∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Φ x τ‖ ^ 2) < ε / 2 :=
    (mul_le_mul_of_nonneg_left hΦ_val zero_le_two).trans_lt (by simpa [mul_assoc] using ht_exp)
  have h2 : 2 * (∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Rem x τ‖ ^ 2) < ε / 2 :=
    (mul_le_mul_of_nonneg_left hRem_val zero_le_two).trans_lt (by dsimp [C_tail] at hδ_small; linarith)
  linarith

set_option maxHeartbeats 800000 in
/-- Full `L²(chamber N)` initial-data convergence of `yangHeatVec` as `t ↓ 0`. -/
theorem tendsto_yangHeatVec_L2_chamber {N : ℕ} {a : ℝ} (ha : 0 < a)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) (τ : PermN N) :
    Tendsto (fun t : ℝ => ∫ x in chamber N, ‖yangHeatVec a t Ψ x τ - Ψ x τ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let g_dom : ℝ → ℝ := fun t =>
    (Fintype.card (PermN N) : ℝ) *
      ((∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ‖ ^ 2) +
       ∑ π ∈ Finset.univ.erase (1 : PermN N),
         ∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2)
  have hg_lim : Tendsto g_dom (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_yangHeatTerm_one_L2 ha hcont hcomp τ
    have h2 : Tendsto (fun t : ℝ => ∑ π ∈ Finset.univ.erase (1 : PermN N),
        ∫ x in chamber N, ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : 𝓝 (0 : ℝ) = 𝓝 (∑ _π ∈ Finset.univ.erase (1 : PermN N), (0 : ℝ)) := by simp
      rw [h0]
      exact tendsto_finset_sum _ fun π hπ =>
        tendsto_yangHeatTerm_ne_one_L2 ha (Finset.ne_of_mem_erase hπ) hcont hcomp τ
    simpa [g_dom] using (h1.add h2).const_mul (Fintype.card (PermN N) : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ hg_lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hint_1 : Integrable (fun x : Fin N → ℝ => ‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ‖ ^ 2)
      (volume.restrict (chamber N)) := by
    have h1 := (yangHeatTerm_comb_L2_le ha ht_pos le_rfl (1 : PermN N) hcont hcomp τ).1
    have h2 : Integrable (fun x : Fin N → ℝ => ‖Ψ x τ‖ ^ 2) (volume.restrict (chamber N)) :=
      (((hcont τ).norm.pow 2).integrable_of_hasCompactSupport
        ((hcomp τ).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))).restrict
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hcont_t : Continuous fun x : Fin N → ℝ => yangHeatTerm a t (canonContour N a) 1 Ψ x τ := by
        have hrew : (fun x : Fin N → ℝ => yangHeatTerm a t (canonContour N a) 1 Ψ x τ) =
            fun x => ∫ y in chamber N,
              ((∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t)) : ℝ) : ℂ) * Ψ y τ :=
          funext fun x => yangHeatTerm_one_eq_gaussian_conv ha ht_pos hcont hcomp x τ
        rw [hrew]
        refine MeasureTheory.continuous_of_dominated
          (bound := fun y => ((Real.sqrt (2 * Real.pi * t))⁻¹) ^ N * ‖Ψ y τ‖) ?_ ?_ ?_ ?_
        · intro x
          exact ((Complex.continuous_ofReal.comp (continuous_finset_prod _ fun j _ =>
            continuous_const.mul (Real.continuous_exp.comp
              (((continuous_const.sub (continuous_apply j)).pow 2).neg.div_const _)))).mul (hcont τ)).aestronglyMeasurable
        · intro x; refine Eventually.of_forall fun y => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ∏ j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((x j - y j) ^ 2) / (2 * t))
              ≤ ∏ _j : Fin N, (Real.sqrt (2 * Real.pi * t))⁻¹ :=
                Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
                  have hle1 : Real.exp (-((x j - y j) ^ 2) / (2 * t)) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (by
                      have hdiv : 0 ≤ (x j - y j) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) (by positivity)
                      rw [neg_div]; linarith)
                  simpa using mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * t))⁻¹)
            _ = ((Real.sqrt (2 * Real.pi * t))⁻¹) ^ N := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        · exact (((hcont τ).norm.integrable_of_hasCompactSupport ((hcomp τ).norm)).const_mul _).restrict
        · refine Eventually.of_forall fun y => Continuous.mul ?_ continuous_const
          exact Complex.continuous_ofReal.comp (continuous_finset_prod _ fun j _ =>
            continuous_const.mul (Real.continuous_exp.comp
              ((((continuous_apply j).sub continuous_const).pow 2).neg.div_const _)))
      exact ((hcont_t.sub (hcont τ)).norm.pow 2).aestronglyMeasurable
    · change ‖‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ‖ ^ 2‖ ≤
        2 * ‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ‖ ^ 2 + 2 * ‖Ψ x τ‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri := norm_sub_le (yangHeatTerm a t (canonContour N a) 1 Ψ x τ) (Ψ x τ)
      nlinarith [norm_nonneg (yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ),
        sq_nonneg (‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ‖ - ‖Ψ x τ‖)]
  have hint_rest : ∀ π ∈ Finset.univ.erase (1 : PermN N),
      Integrable (fun x : Fin N → ℝ => ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2)
        (volume.restrict (chamber N)) :=
    fun π _ => (yangHeatTerm_comb_L2_le ha ht_pos le_rfl π hcont hcomp τ).1
  have hint_rhs : Integrable (fun x : Fin N → ℝ => (Fintype.card (PermN N) : ℝ) *
      (‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ‖ ^ 2 +
       ∑ π ∈ Finset.univ.erase (1 : PermN N), ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2))
      (volume.restrict (chamber N)) :=
    (hint_1.add (integrable_finset_sum _ hint_rest)).const_mul _
  have hpt : ∀ x : Fin N → ℝ,
      ‖yangHeatVec a t Ψ x τ - Ψ x τ‖ ^ 2 ≤
        (Fintype.card (PermN N) : ℝ) *
          (‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ‖ ^ 2 +
           ∑ π ∈ Finset.univ.erase (1 : PermN N), ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2) := by
    intro x
    let g : PermN N → ℂ := fun π =>
      if π = 1 then yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ
      else yangHeatTerm a t (canonContour N a) π Ψ x τ
    have hsum_eq : yangHeatVec a t Ψ x τ - Ψ x τ = ∑ π : PermN N, g π := by
      have hvec : yangHeatVec a t Ψ x τ = ∑ π : PermN N, yangHeatTerm a t (canonContour N a) π Ψ x τ := by
        unfold yangHeatVec yangHeatVecOn; rw [Finset.sum_apply]; rfl
      rw [hvec, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : PermN N)),
          ← Finset.add_sum_erase _ g (Finset.mem_univ (1 : PermN N))]
      have hrest_eq : ∑ π ∈ Finset.univ.erase (1 : PermN N), g π =
          ∑ π ∈ Finset.univ.erase (1 : PermN N), yangHeatTerm a t (canonContour N a) π Ψ x τ :=
        Finset.sum_congr rfl fun π hπ => by simp [g, Finset.ne_of_mem_erase hπ]
      rw [hrest_eq]; simp [g]
    rw [hsum_eq]
    have hCS := sq_sum_le_card_mul_sum_sq_real Finset.univ (fun π : PermN N => ‖g π‖)
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ g) 2
    refine (hnorm.trans hCS).trans_eq ?_
    rw [Finset.card_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : PermN N))]
    congr 1; congr 1
    · simp [g]
    · refine Finset.sum_congr rfl fun π hπ => by simp [g, Finset.ne_of_mem_erase hπ]
  have hvec_int : Integrable (fun x : Fin N → ℝ => ‖yangHeatVec a t Ψ x τ - Ψ x τ‖ ^ 2)
      (volume.restrict (chamber N)) := by
    refine hint_rhs.mono' ?_ (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
    have hcont_vec : Continuous fun x : Fin N → ℝ => yangHeatVec a t Ψ x τ := by
      unfold yangHeatVec yangHeatVecOn
      simp only [Finset.sum_apply]
      refine continuous_finset_sum _ fun π _ => ?_
      rw [continuous_iff_continuousAt]
      intro x₀
      unfold yangHeatTerm
      cases N with
      | zero => exact continuous_of_discreteTopology.continuousAt
      | succ m =>
        let c := canonContour (m + 1) a
        obtain ⟨R, M, _, _, hA_le⟩ := stateNorm_yangA_chamberFT_le ha ha π hcont hcomp
        let B0 : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (m + 1) => |c r|)
        have hB0_nn : 0 ≤ B0 := (abs_nonneg (c 0)).trans (Finset.le_sup' (fun r => |c r|) (Finset.mem_univ 0))
        obtain ⟨Kq, _, hKq⟩ := quad_gauss_dom (N := m + 1) (half_pos ht_pos) hB0_nn
        let C_pw : ℝ := Real.exp (∑ j : Fin (m + 1), |c (π j)| * (|x₀ j| + 1))
        let C_g : ℝ := Real.exp ((t / 2) * ∑ r : Fin (m + 1), (c r) ^ 2)
        let C_A : ℝ := ((1 + 2 * a / a) ^ ((m + 1) * (m + 1)) *
          ((Fintype.card (PermN (m + 1)) : ℝ) * (2 * R) ^ (m + 1) * M)) * Real.exp (R * ∑ r : Fin (m + 1), |c r|)
        refine continuousAt_const.mul ?_
        refine MeasureTheory.continuousAt_of_dominated
          (bound := fun k => (C_pw * C_g * C_A * Kq) * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹) ?_ ?_
          ((integrable_prod_inv_one_add_sq (m + 1)).const_mul _) ?_
        · refine Eventually.of_forall fun x => ?_
          simpa using (integrable_yangHeatTermPoly ha ht_pos π (canonContour_poleFree ha π) (P := fun _ => 1)
            continuous_const (CP := 1) (fun z => by simp; positivity) hcont hcomp x τ).aestronglyMeasurable
        · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
          refine Eventually.of_forall fun k => ?_
          simp only [norm_mul]
          have hpw : ‖planeWave x π (contourPt c k)‖ ≤ C_pw := by
            rw [planeWave_norm_eq]; dsimp only [C_pw]; refine Real.exp_le_exp.mpr ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun j _ => ?_
            have hxj : |x j| ≤ |x₀ j| + 1 := by
              have h1 : |x j - x₀ j| < 1 := by
                have := (norm_le_pi_norm (x - x₀) j).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
                simpa [Real.norm_eq_abs] using this
              linarith [(abs_sub_abs_le_abs_sub (x j) (x₀ j))]
            have him : (contourPt c k (π j)).im = c (π j) := by simp [contourPt]
            rw [him]
            calc -(c (π j) * x j) ≤ |c (π j) * x j| := neg_le_abs _
              _ = |c (π j)| * |x j| := abs_mul _ _
              _ ≤ |c (π j)| * (|x₀ j| + 1) := mul_le_mul_of_nonneg_left hxj (abs_nonneg _)
          have h3 : ‖gaussFactor t (contourPt c k)‖ = C_g * Real.exp (-(t / 2) * ∑ r, (k r) ^ 2) := by
            rw [gaussFactor_norm]
            have hre_im : ∀ r : Fin (m + 1), (contourPt c k r).re ^ 2 - (contourPt c k r).im ^ 2 = (k r) ^ 2 - (c r) ^ 2 := by
              intro r; simp [contourPt]
            simp_rw [hre_im, Finset.sum_sub_distrib]
            have hsub : -(t / 2) * ((∑ r : Fin (m + 1), (k r) ^ 2) - ∑ r : Fin (m + 1), (c r) ^ 2) =
                (t / 2) * ∑ r : Fin (m + 1), (c r) ^ 2 + (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) := by ring
            rw [hsub, Real.exp_add]
          have h4 : ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ ≤ C_A :=
            (Finset.single_le_sum (f := fun σ => ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) σ‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans (hA_le c (canonContour_sep ha π) k)
          have h5' : Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) ≤ Kq * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹ := by
            have h1 : 1 ≤ 1 + ∑ r : Fin (m + 1), ‖(k r : ℂ) + (c r : ℂ) * Complex.I‖ ^ 2 := by
              linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1))))
                (fun r _ => sq_nonneg ‖(k r : ℂ) + (c r : ℂ) * Complex.I‖)]
            have hmul : Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) ≤
                (1 + ∑ r : Fin (m + 1), ‖(k r : ℂ) + (c r : ℂ) * Complex.I‖ ^ 2) *
                  Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) := by
              simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            exact hmul.trans (hKq k c (fun r => Finset.le_sup' (fun s => |c s|) (Finset.mem_univ r)))
          calc ‖planeWave x π (contourPt c k)‖ * ‖gaussFactor t (contourPt c k)‖ *
                  ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖
              ≤ C_pw * (C_g * Real.exp (-(t / 2) * ∑ r, (k r) ^ 2)) * C_A := by
                rw [h3]
                exact mul_le_mul (mul_le_mul_of_nonneg_right hpw (by positivity)) h4 (norm_nonneg _) (by positivity)
            _ = (C_pw * C_g * C_A) * Real.exp (-(t / 2) * ∑ r, (k r) ^ 2) := by ring
            _ ≤ (C_pw * C_g * C_A) * (Kq * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left h5' (by positivity)
            _ = (C_pw * C_g * C_A * Kq) * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹ := by ring
        · refine Eventually.of_forall fun k => ?_
          exact (((Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun j _ =>
            continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))).mul continuous_const).mul
            continuous_const).continuousAt
    exact ((hcont_vec.sub (hcont τ)).norm.pow 2).aestronglyMeasurable
  calc (∫ x in chamber N, ‖yangHeatVec a t Ψ x τ - Ψ x τ‖ ^ 2)
      ≤ ∫ x in chamber N, (Fintype.card (PermN N) : ℝ) *
          (‖yangHeatTerm a t (canonContour N a) 1 Ψ x τ - Ψ x τ‖ ^ 2 +
           ∑ π ∈ Finset.univ.erase (1 : PermN N), ‖yangHeatTerm a t (canonContour N a) π Ψ x τ‖ ^ 2) :=
        setIntegral_mono_on_ae hvec_int hint_rhs (measurableSet_chamber N) (Eventually.of_forall fun x _ => hpt x)
    _ = g_dom t := by
        rw [integral_const_mul, integral_add hint_1 (integrable_finset_sum _ hint_rest),
          integral_finset_sum _ hint_rest]

end MaYang.YangHeatCore
