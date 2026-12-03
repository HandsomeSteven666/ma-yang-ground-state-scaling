import MaYang.SpectatorProjection
import MaYang.PauliOccupation
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual constant-orbital projection on a position coordinate. -/
open Filter MeasureTheory
open scoped InnerProductSpace
namespace MaYang.ConstantModeProjection
open SpectatorProjection

section Product
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
noncomputable abbrev ProductL2 (ν : Measure S) :=
  Lp ℂ 2 (ν.prod (volume : Measure ℝ))

noncomputable def productMode (η : ℝ → ℝ) (u : S → ℂ) (p : S × ℝ) : ℂ :=
  η p.2 • u p.1

omit [SFinite ν] in
theorem productMode_memLp {η : ℝ → ℝ} {u : S → ℂ}
    (hη : MemLp η 2 volume) (hu : MemLp u 2 ν) :
    MemLp (productMode η u) 2 (ν.prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm
    (hη.aestronglyMeasurable.snd.smul hu.aestronglyMeasurable.fst)).2
  have hg := (hu.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).mul_prod (hη.integrable_sq)
  refine hg.congr (Eventually.of_forall fun p => ?_)
  simp [productMode,norm_smul,Real.norm_eq_abs,mul_pow,mul_comm]

omit [MeasurableSpace S] in
theorem sectionPairing_productMode {η : ℝ → ℝ} (u : S → ℂ) :
    sectionPairing η (productMode η u) = fun w => (∫ r, η r^2) • u w := by
  funext w
  unfold sectionPairing productMode
  simp_rw [smul_smul,← pow_two]
  rw [integral_smul_const]

omit [SFinite ν] in
theorem sectionPairing_congr_ae {η : ℝ → ℝ} {u v : S × ℝ → ℂ}
    (h : u =ᵐ[ν.prod volume] v) :
    sectionPairing η u =ᵐ[ν] sectionPairing η v := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with w hw
  exact integral_congr_ae (hw.mono fun _ hr => congrArg (_ • ·) hr)

noncomputable def projVector {η : ℝ → ℝ} (hη : MemLp η 2 volume) (u : ProductL2 ν) :
    ProductL2 ν :=
  (productMode_memLp hη (sectionPairing_memLp hη (Lp.memLp u))).toLp _

theorem projVector_ae {η : ℝ → ℝ} (hη : MemLp η 2 volume) (u : ProductL2 ν) :
    (⇑(projVector hη u)) =ᵐ[ν.prod volume] productMode η (sectionPairing η u) :=
  (productMode_memLp hη (sectionPairing_memLp hη (Lp.memLp u))).coeFn_toLp

theorem projVector_idempotent {η : ℝ → ℝ} (hη : MemLp η 2 volume) (h1 : (∫ r, η r^2)=1)
    (u : ProductL2 ν) :
    projVector hη (projVector hη u) = projVector hη u := by
  have h := sectionPairing_congr_ae (η:=η) (projVector_ae hη u)
  rw [sectionPairing_productMode, h1] at h
  apply Lp.ext
  filter_upwards [projVector_ae hη (projVector hη u),projVector_ae hη u,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp h] with p hp hq hr
  change sectionPairing η (projVector hη u) p.1 =
    (1:ℝ) • sectionPairing η u p.1 at hr
  rw [hp,hq,productMode,productMode,hr,one_smul]

private theorem norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ u,L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  apply integral_congr_ae
  filter_upwards with x
  simp [inner_self_eq_norm_sq_to_K,Complex.sq_norm,Complex.normSq_apply]

theorem projVector_norm_sq {η : ℝ → ℝ} (hη : MemLp η 2 volume) (u : ProductL2 ν) :
    ‖projVector hη u‖^2 = (∫ r, η r^2)*(∫ w, ‖sectionPairing η u w‖^2 ∂ν) := by
  rw [norm_sq_eq_integral]
  have h : (∫ p, ‖projVector hη u p‖^2 ∂ν.prod volume) =
      ∫ p : S × ℝ, ‖sectionPairing η u p.1‖^2 * η p.2^2 ∂ν.prod volume := by
    apply integral_congr_ae
    filter_upwards [projVector_ae hη u] with p hp
    rw [hp,productMode,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
  rw [h]
  exact (integral_prod_mul (fun w => ‖sectionPairing η u w‖^2) (fun r => η r^2)).trans (mul_comm _ _)

theorem projVector_inner {η : ℝ → ℝ} (hη : MemLp η 2 volume) (u v : ProductL2 ν) :
    ⟪projVector hη u,v⟫_ℂ = ∫ w, ⟪sectionPairing η u w,sectionPairing η v w⟫_ℂ ∂ν := by
  let F (p : S × ℝ) := ⟪sectionPairing η u p.1,η p.2 • v p⟫_ℂ
  have hE : (fun p => ⟪projVector hη u p,v p⟫_ℂ) =ᵐ[ν.prod volume] F := by
    filter_upwards [projVector_ae hη u] with p hp
    rw [hp]
    change ⟪η p.2 • sectionPairing η u p.1,v p⟫_ℂ =
      ⟪sectionPairing η u p.1,η p.2 • v p⟫_ℂ
    simp only [RCLike.inner_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring
  have hI : Integrable F (ν.prod volume) :=
    (L2.integrable_inner (𝕜:=ℂ) (projVector hη u) v).congr hE
  rw [L2.inner_def,integral_congr_ae hE,integral_prod _ hI]
  apply integral_congr_ae
  have hv := Lp.memLp v
  have hv2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  filter_upwards [hv2.prod_right_ae,hv.aestronglyMeasurable.prodMk_left] with w hw hw'
  have hmem : MemLp (fun r => v (w,r)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hw').2 hw
  exact integral_inner (𝕜:=ℂ) (WeakContact.kernel_pairing_integrable hη hmem) (sectionPairing η u w)

theorem projVector_selfAdjoint {η : ℝ → ℝ} (hη : MemLp η 2 volume) (u v : ProductL2 ν) :
    ⟪projVector hη u,v⟫_ℂ = ⟪u,projVector hη v⟫_ℂ := by
  rw [projVector_inner,← inner_conj_symm (𝕜:=ℂ) u (projVector hη v),projVector_inner,← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => (inner_conj_symm _ _).symm

private theorem sectionIntegrable_ae {η : ℝ → ℝ} (hη : MemLp η 2 volume) (u : ProductL2 ν) :
    ∀ᵐ w ∂ν, Integrable (fun r => η r • u (w,r)) := by
  have hu := Lp.memLp u
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  filter_upwards [hu2.prod_right_ae,hu.aestronglyMeasurable.prodMk_left] with w hw hw'
  exact WeakContact.kernel_pairing_integrable hη ((memLp_two_iff_integrable_sq_norm hw').2 hw)

theorem projVector_norm_le {η : ℝ → ℝ} (hη : MemLp η 2 volume) (h1 : (∫ r, η r^2)=1)
    (u : ProductL2 ν) : ‖projVector hη u‖ ≤ ‖u‖ := by
  let p := projVector hη u
  have heq : ⟪p,u⟫_ℂ = ((‖p‖:ℝ)^2:ℝ) := by
    have he := projVector_selfAdjoint hη p u
    rw [show projVector hη p = p from projVector_idempotent hη h1 u] at he
    rw [he,inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  have h := norm_inner_le_norm (𝕜:=ℂ) p u
  rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  by_cases h0 : ‖p‖=0
  · rw [h0]
    exact norm_nonneg _
  · apply le_of_mul_le_mul_left _ (by exact lt_of_le_of_ne (norm_nonneg p) (Ne.symm h0))
    simpa only [pow_two] using h

/-- The actual projection onto one normalized real orbital in the
second factor of the product-coordinate Hilbert space. -/
noncomputable def projCLM {η : ℝ → ℝ} (hη : MemLp η 2 volume) (h1 : (∫ r, η r^2)=1) :
    ProductL2 ν →L[ℝ] ProductL2 ν := by
  let L : ProductL2 ν →ₗ[ℝ] ProductL2 ν :=
    { toFun := projVector hη
      map_add' := fun u v => by
        have he : sectionPairing η (u+v : ProductL2 ν) =ᵐ[ν]
            fun w => sectionPairing η u w + sectionPairing η v w := by
          filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_add u v),
            sectionIntegrable_ae hη u,sectionIntegrable_ae hη v] with w hw hu hv
          unfold sectionPairing
          rw [← integral_add hu hv]
          apply integral_congr_ae
          filter_upwards [hw] with r hr
          rw [hr,Pi.add_apply,smul_add]
        apply Lp.ext
        filter_upwards [projVector_ae hη (u+v),projVector_ae hη u,projVector_ae hη v,
          Lp.coeFn_add (projVector hη u) (projVector hη v),
          Measure.quasiMeasurePreserving_fst.ae_eq_comp he] with p hp hu hv hadd hx
        simp only [Function.comp_apply] at hx
        rw [hp,hadd,Pi.add_apply,hu,hv,productMode,productMode,productMode,hx,smul_add]
      map_smul' := fun a u => by
        have he : sectionPairing η (a • u : ProductL2 ν) =ᵐ[ν]
            fun w => a • sectionPairing η u w := by
          filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_smul a u)] with w hw
          unfold sectionPairing
          rw [← integral_smul]
          apply integral_congr_ae
          filter_upwards [hw] with r hr
          rw [hr,Pi.smul_apply,smul_comm]
        apply Lp.ext
        filter_upwards [projVector_ae hη (a • u),projVector_ae hη u,
          Lp.coeFn_smul a (projVector hη u),Measure.quasiMeasurePreserving_fst.ae_eq_comp he]
          with p hp hu ha hx
        change projVector hη (a • u) p = (a • projVector hη u) p
        simp only [Function.comp_apply] at hx
        rw [hp,ha,Pi.smul_apply,hu,productMode,productMode,hx,smul_comm] }
  apply L.mkContinuous 1
  intro u
  change ‖projVector hη u‖ ≤ 1*‖u‖
  simpa only [one_mul] using projVector_norm_le hη h1 u

theorem projCLM_apply {η : ℝ → ℝ} (hη : MemLp η 2 volume) (h1 : (∫ r, η r^2)=1)
    (u : ProductL2 ν) : projCLM hη h1 u = projVector hη u := rfl

end Product
end MaYang.ConstantModeProjection
