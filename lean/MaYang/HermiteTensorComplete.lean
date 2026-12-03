import MaYang.FourierUniqueness
import MaYang.CartesianWeakGraph
import Mathlib.Analysis.InnerProductSpace.l2Space
import MaYang.HermiteProduct
import MaYang.SpectatorProjection

/-! Completeness of the normalized Cartesian product oscillator modes
on the original complex L² space. -/
open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace MaYang.HermiteTensorComplete
open ManyBodyCoordinates HermiteL2 HermiteProduct SpectatorProjection FourierUniqueness

private noncomputable def headSplit (N : ℕ) : Cartesian (N+1) ≃ᵐ ℝ × Cartesian N :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => ℝ) 0

private theorem headSplit_volume (N : ℕ) : MeasurePreserving (headSplit N)
    (volume : Measure (Cartesian (N+1))) ((volume : Measure ℝ).prod volume) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (N+1) => ℝ) 0

private theorem product_mode_head {N : ℕ} (j : ℕ) (a : Fin N → ℕ)
    (x : Cartesian (N+1)) :
    productMode (Fin.cons j a) x =
      normalized j (headSplit N x).1 * productMode a (headSplit N x).2 := by
  unfold productMode
  rw [Fin.prod_univ_succ]
  rfl

theorem ae_zero_of_product_moments {N : ℕ} {f : Cartesian N → ℂ} (hf : MemLp f 2 volume)
    (h : ∀ a : Fin N → ℕ, (∫ x, productMode a x • f x) = 0) :
    f =ᵐ[volume] 0 := by
  induction N with
  | zero =>
    let x₀ : Cartesian 0 := fun _ => 0
    have H := h (fun _ => 0)
    have he : (fun x : Cartesian 0 => productMode (fun _ => 0) x • f x) = fun _ => f x₀ := by
      funext x
      have hx : x=x₀ := Subsingleton.elim _ _
      rw [hx]
      simp [productMode]
    rw [he, integral_const] at H
    have hv : (volume : Measure (Cartesian 0)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]
      simp
    have hv' : (volume : Measure (Cartesian 0)).real Set.univ = 1 := by
      simp [Measure.real, hv]
    rw [hv', one_smul] at H
    filter_upwards with x
    change f x = 0
    rwa [show x=x₀ from Subsingleton.elim _ _]
  | succ N ih =>
    let E := headSplit N
    let P : Measure (ℝ × Cartesian N) := (volume : Measure ℝ).prod volume
    let F := hf.aestronglyMeasurable.mk f
    let U := F ∘ E.symm
    have hF : F =ᵐ[volume] f := hf.aestronglyMeasurable.ae_eq_mk.symm
    have hU : MemLp U 2 P :=
      (MemLp.ae_eq hF.symm hf).comp_measurePreserving ((headSplit_volume N).symm E)
    have hUm : Measurable U :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp E.symm.measurable
    have hproj (j : ℕ) : project (ν := volume) (normalized j) U =ᵐ[volume] 0 := by
      apply ih (project_memLp (normalized_memLp j) hU)
      intro a
      rw [project_pairing (normalized_memLp j) (productMode_memLp a) hU]
      rw [← (headSplit_volume N).integral_comp E.measurableEmbedding
        (fun p => (normalized j p.1 * productMode a p.2) • U p)]
      change (∫ x, (normalized j (E x).1 * productMode a (E x).2) • U (E x)) = 0
      have he (x : Cartesian (N+1)) : U (E x) = F x := by simp [U]
      simp_rw [he]
      change (∫ x, (normalized j (headSplit N x).1 * productMode a (headSplit N x).2) • F x) = 0
      simp_rw [← product_mode_head]
      rw [integral_congr_ae (hF.mono (fun x hx => congrArg (productMode (Fin.cons j a) x • ·) hx))]
      exact h (Fin.cons j a)
    have hse := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
    have hz : ∀ᵐ w : Cartesian N ∂volume, ∀ᵐ r : ℝ ∂volume, U (r,w)=0 := by
      filter_upwards [ae_all_iff.mpr hproj, hse.prod_left_ae] with w hZ hLp
      apply ae_zero_of_normalized_hermite_moments
        ((memLp_two_iff_integrable_sq_norm (hUm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hLp)
      intro j
      exact hZ j
    have hset : MeasurableSet {p : ℝ × Cartesian N | U p = (0 : ℂ)} :=
      measurableSet_eq_fun hUm measurable_const
    have hz' : U =ᵐ[P] 0 :=
      (Measure.ae_prod_iff_ae_ae hset).mpr ((Measure.ae_ae_comm hset).mpr hz)
    have hFinal := (headSplit_volume N).quasiMeasurePreserving.ae_eq_comp hz'
    refine (hF.symm.trans ?_)
    filter_upwards [hFinal] with x hx
    change U (E x) = 0 at hx
    simpa [U] using hx


open CartesianWeakGraph

noncomputable def complexMode {N : ℕ} (a : Fin N → ℕ) : Ltwo N :=
  (Complex.ofRealCLM.comp_memLp' (productMode_memLp a)).toLp
    (fun x => (productMode a x : ℂ))

theorem complexMode_ae {N : ℕ} (a : Fin N → ℕ) :
    (⇑(complexMode a) : Cartesian N → ℂ) =ᵐ[volume] fun x => (productMode a x : ℂ) :=
  MemLp.coeFn_toLp _

theorem complexMode_inner {N : ℕ} (a : Fin N → ℕ) (u : Ltwo N) :
    @inner ℂ (Ltwo N) _ (complexMode a) u = ∫ x, productMode a x • u x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [complexMode_ae a] with x hx
  rw [hx, RCLike.inner_apply', Complex.conj_ofReal, Complex.real_smul]

theorem complexMode_orthonormal {N : ℕ} : Orthonormal ℂ (@complexMode N) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [complexMode_inner]
  have he : (∫ x, productMode a x • complexMode b x) =
      ∫ x, ((productMode a x * productMode b x : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [complexMode_ae b] with x hx
    rw [hx,Complex.real_smul,Complex.ofReal_mul]
  rw [he,integral_complex_ofReal,productMode_integral]
  split_ifs <;> norm_num

theorem complexMode_total {N : ℕ} :
    (Submodule.span ℂ (Set.range (@complexMode N)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro u hu
  change u = 0
  have h (a : Fin N → ℕ) : (∫ x, productMode a x • u x) = 0 := by
    rw [← complexMode_inner]
    exact (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨a,rfl⟩)
  apply Lp.ext
  exact (ae_zero_of_product_moments (Lp.memLp u) h).trans
    (Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian N))).symm

noncomputable def oscillatorBasis (N : ℕ) : HilbertBasis (Fin N → ℕ) ℂ (Ltwo N) :=
  HilbertBasis.mkOfOrthogonalEqBot complexMode_orthonormal complexMode_total

theorem oscillatorBasis_apply (N : ℕ) (a : Fin N → ℕ) :
    oscillatorBasis N a = complexMode a := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) a


theorem complexMode_parseval {N : ℕ} (u : Ltwo N) :
    ‖u‖^2 = ∑' a : Fin N → ℕ, ‖@inner ℂ (Ltwo N) _ (complexMode a) u‖^2 := by
  have H := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    ((oscillatorBasis N).repr u)
  simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, LinearIsometryEquiv.norm_map,
    HilbertBasis.repr_apply_apply, oscillatorBasis_apply] using H

end MaYang.HermiteTensorComplete
