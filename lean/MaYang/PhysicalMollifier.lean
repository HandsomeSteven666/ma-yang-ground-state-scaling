import MaYang.RadialGraph
import Mathlib.Analysis.Convolution

/-! A positive physical-coordinate approximate-identity kernel, and its
support and covariance properties before weak graph convergence. -/
open MeasureTheory Set Function
open scoped ContDiff Convolution Topology Pointwise
namespace MaYang.PhysicalMollifier
open ManyBodyCoordinates FermionicSector SlaterCutoff

variable {N : ℕ}

noncomputable def kernel (R : ℝ) (z : Cartesian N) : ℝ :=
  (∫ w : Cartesian N, spatial R w)⁻¹ * spatial R z

theorem spatial_at_zero (R : ℝ) : spatial (N := N) R 0 = 1 := by
  rw [spatial, smul_zero]
  apply base_one_of_weight_le_one
  simp [PacketNorm.trapWeight]

theorem kernel_normalizer_pos {R : ℝ} (hR : R ≠ 0) :
    0 < ∫ w : Cartesian N, spatial R w :=
  (spatial_smooth R).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (spatial_compact hR) (spatial_nonneg R)
    (show spatial (N := N) R 0 ≠ 0 by rw [spatial_at_zero]; norm_num)

theorem kernel_nonneg {R : ℝ} (hR : R ≠ 0) (z : Cartesian N) :
    0 ≤ kernel R z := mul_nonneg (inv_nonneg.mpr (kernel_normalizer_pos (N:=N) hR).le)
      (spatial_nonneg R z)

theorem kernel_integral {R : ℝ} (hR : R ≠ 0) :
    (∫ z : Cartesian N, kernel R z) = 1 := by
  simp only [kernel, integral_const_mul, inv_mul_cancel₀ (kernel_normalizer_pos hR).ne']

theorem kernel_smooth (R : ℝ) : ContDiff ℝ ∞ (kernel (N := N) R) := by
  have hW : ContDiff ℝ ∞ (PacketNorm.trapWeight (N := N)) := by
    unfold PacketNorm.trapWeight
    exact ContDiff.sum (fun k _ => (contDiff_apply ℝ ℝ k).pow 2)
  have hb : ContDiff ℝ ∞ (base (N := N)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub hW)
  exact contDiff_const.mul (hb.comp (contDiff_const.smul contDiff_id))

theorem kernel_compact {R : ℝ} (hR : R ≠ 0) : HasCompactSupport (kernel (N := N) R) := by
  apply (spatial_compact hR).mono'
  intro z hz
  apply subset_closure
  intro h
  exact hz (by simp [kernel,h])

theorem kernel_permute (R : ℝ) (π : Equiv.Perm (Fin N)) (z : Cartesian N) :
    kernel R (permCoordinates π z) = kernel R z := by
  simp only [kernel,spatial_permute]

theorem spatial_norm_le {R : ℝ} (hR : 0 < R) {z : Cartesian N} (h : spatial R z ≠ 0) :
    ‖z‖ ≤ 2 * R := by
  have hw : PacketNorm.trapWeight (R⁻¹ • z) < 2 := by
    by_contra! ht
    exact h (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht))
  have hy : ‖R⁻¹ • z‖ ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    by_contra! hi
    have hq : ((R⁻¹ • z) i)^2 ≤ PacketNorm.trapWeight (R⁻¹ • z) :=
      Finset.single_le_sum (f := fun k => ((R⁻¹ • z) k)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs] at hi
    nlinarith [sq_abs ((R⁻¹ • z) i)]
  have he : R • (R⁻¹ • z) = z := by simp [smul_smul,hR.ne']
  calc
    ‖z‖ = ‖R • (R⁻¹ • z)‖ := congrArg norm he.symm
    _ = R * ‖R⁻¹ • z‖ := by rw [norm_smul,Real.norm_of_nonneg hR.le]
    _ ≤ 2 * R := by linarith [mul_le_mul_of_nonneg_left hy hR.le]

theorem kernel_norm_le {R : ℝ} (hR : 0 < R) {z : Cartesian N} (h : kernel R z ≠ 0) :
    ‖z‖ ≤ 2 * R :=
  spatial_norm_le hR (fun hz => h (by simp [kernel,hz]))

noncomputable abbrev scalarBilinear : ℝ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.lsmul ℝ ℝ

noncomputable def smooth (R : ℝ) (u : Cartesian N → ℂ) : Cartesian N → ℂ :=
  convolution (kernel R) u scalarBilinear volume

theorem smooth_apply (R : ℝ) (u : Cartesian N → ℂ) (x : Cartesian N) :
    smooth R u x = ∫ z, kernel R z • u (x-z) := rfl

theorem smooth_contDiff {R : ℝ} (hR : R ≠ 0) {u : Cartesian N → ℂ}
    (hu : MemLp u 2 volume) : ContDiff ℝ ∞ (smooth R u) :=
  (kernel_compact hR).contDiff_convolution_left scalarBilinear
    (kernel_smooth R) (hu.locallyIntegrable (by norm_num))

theorem smooth_compact {R : ℝ} (hR : R ≠ 0) {u : Cartesian N → ℂ}
    (hu : HasCompactSupport u) : HasCompactSupport (smooth R u) := by
  have hc : IsCompact (tsupport (kernel (N := N) R) + tsupport u) :=
    IsCompact.add (kernel_compact hR) hu
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro z hz
  obtain ⟨a,ha,b,hb,he⟩ :=
    support_convolution_subset scalarBilinear hz
  exact ⟨a,subset_closure ha,b,subset_closure hb,he⟩

theorem smooth_zero_near_wall {R a : ℝ} (hR : 0 < R) (ha : 8*R ≤ a)
    {u : Cartesian N → ℂ} {i j : Fin N}
    (hu : ∀ x, |x j-x i| ≤ a → u x = 0) {x : Cartesian N}
    (hx : |x j-x i| ≤ a/2) : smooth R u x = 0 := by
  rw [smooth_apply]
  have H (z : Cartesian N) : kernel R z • u (x-z) = 0 := by
    by_cases hz : kernel R z = 0
    · rw [hz,zero_smul]
    · have hn := kernel_norm_le hR hz
      have hi : |z i| ≤ 2*R := (pi_norm_le_iff_of_nonneg (by positivity)).mp hn i
      have hj : |z j| ≤ 2*R := (pi_norm_le_iff_of_nonneg (by positivity)).mp hn j
      have hf : |(x-z) j-(x-z) i| ≤ a := by
        change |(x j-z j)-(x i-z i)| ≤ a
        rw [show (x j-z j)-(x i-z i) = (x j-x i)-(z j-z i) by ring]
        have hab (b c : ℝ) : |b-c| ≤ |b| + |c| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le b (-c)
        have h0 := hab (x j-x i) (z j-z i)
        have h1 := hab (z j) (z i)
        linarith
      rw [hu _ hf,smul_zero]
  simp only [H,integral_zero]

theorem smooth_congr (R : ℝ) {u v : Cartesian N → ℂ}
    (h : u =ᵐ[volume] v) : smooth R u = smooth R v := by
  exact convolution_congr scalarBilinear (Filter.EventuallyEq.rfl) h

theorem smooth_permute (R : ℝ) (π : Equiv.Perm (Fin N)) (u : Cartesian N → ℂ)
    (x : Cartesian N) :
    smooth R (u ∘ permCoordinates π) x = smooth R u (permCoordinates π x) := by
  rw [smooth_apply,smooth_apply]
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) π
  rw [← h.integral_comp' (fun z => kernel R z • u (permCoordinates π x - z))]
  apply integral_congr_ae
  filter_upwards with z
  have he : permCoordinates π (x - z) = permCoordinates π x - permCoordinates π z := by
    ext i
    simp only [permCoordinates_apply,Pi.sub_apply]
  change kernel R z • u (permCoordinates π (x-z)) =
    kernel R (permCoordinates π z) • u (permCoordinates π x - permCoordinates π z)
  simp only [he,kernel_permute]

/-- One common bounded support and one separation margin suffice to
choose a compactly supported representative, zero pointwise near
every wall. The compact set itself need not avoid the walls. -/
theorem hasSeparatedRepresentative {K : Set (Cartesian N)} (hK : IsCompact K)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) {a : ℝ}
    (hk : ∀ᵐ x ∂(volume : Measure (Cartesian N)), x ∉ K → u x = 0)
    (hw : ∀ i j : Fin N, i ≠ j → ∀ᵐ x ∂(volume : Measure (Cartesian N)),
      |x j - x i| ≤ a → u x = 0) :
    ∃ v : Cartesian N → ℂ, MemLp v 2 volume ∧ HasCompactSupport v ∧
      u =ᵐ[volume] v ∧
      ∀ i j : Fin N, i ≠ j → ∀ x, |x j - x i| ≤ a → v x = 0 := by
  classical
  let S : Set (Cartesian N) := {x ∈ K | ∀ i j : Fin N, i ≠ j → a < |x j - x i|}
  let v := S.indicator u
  have hww : ∀ᵐ x ∂(volume : Measure (Cartesian N)), ∀ i j : Fin N, i ≠ j →
      |x j - x i| ≤ a → u x = 0 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
    · exact (hw i j h).mono fun _ hx _ => hx
  have he : u =ᵐ[volume] v := by
    filter_upwards [hk,hww] with x hx hy
    by_cases h : x ∈ S
    · exact (indicator_of_mem h _).symm
    · rw [show v x = 0 from indicator_of_not_mem h u]
      by_cases hxK : x ∈ K
      · by_contra hux
        apply h
        refine ⟨hxK, fun i j hne => ?_⟩
        exact lt_of_not_ge fun hgap => hux (hy i j hne hgap)
      · exact hx hxK
  refine ⟨v, MemLp.ae_eq he hu, ?_, he, ?_⟩
  · apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra! hn
    have hS : x ∉ S := fun hh => hn hh.1
    exact hx (indicator_of_not_mem hS u)
  · intro i j hij x hx
    exact indicator_of_not_mem (fun hh => (not_lt_of_ge hx) (hh.2 i j hij)) u

/-- The convolution of the original L² equivalence class (not merely
one convenient representative) is smooth and compact and preserves
half the wall margin. -/
theorem smooth_separated {K : Set (Cartesian N)} (hK : IsCompact K)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) {a R : ℝ}
    (hR : 0 < R) (ha : 8*R ≤ a)
    (hk : ∀ᵐ x ∂(volume : Measure (Cartesian N)), x ∉ K → u x = 0)
    (hw : ∀ i j : Fin N, i ≠ j → ∀ᵐ x ∂(volume : Measure (Cartesian N)),
      |x j - x i| ≤ a → u x = 0) :
    ContDiff ℝ ∞ (smooth R u) ∧ HasCompactSupport (smooth R u) ∧
      ∀ i j : Fin N, i ≠ j → ∀ x, |x j - x i| ≤ a/2 → smooth R u x = 0 := by
  obtain ⟨v,hv,hvc,he,hwall⟩ := hasSeparatedRepresentative hK hu hk hw
  rw [smooth_congr R he]
  exact ⟨smooth_contDiff hR.ne' hv, smooth_compact hR.ne' hvc,
    fun i j hij _ hx => smooth_zero_near_wall hR ha (hwall i j hij) hx⟩

theorem smooth_apply_swap (R : ℝ) (u : Cartesian N → ℂ) (x : Cartesian N) :
    smooth R u x = ∫ z, kernel R (x-z) • u z := by
  change (kernel R ⋆[scalarBilinear,volume] u) x = _
  rw [← convolution_flip]
  rfl

theorem smooth_integrable_at {R : ℝ} (hR : R ≠ 0) {u : Cartesian N → ℂ}
    (hu : MemLp u 2 volume) (x : Cartesian N) :
    Integrable (fun z => kernel R z • u (x-z)) volume :=
  (kernel_compact hR).convolutionExists_left scalarBilinear
    (kernel_smooth R).continuous (hu.locallyIntegrable (by norm_num)) x

/-- Real-linear convolution on genuine L² inputs (as pointwise functions). -/
theorem smooth_add {R : ℝ} (hR : R ≠ 0) {u v : Cartesian N → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    smooth R (u+v) = smooth R u + smooth R v := by
  funext x
  simp only [smooth_apply,Pi.add_apply,smul_add]
  exact integral_add (smooth_integrable_at hR hu x) (smooth_integrable_at hR hv x)

theorem smooth_smul (R c : ℝ) (u : Cartesian N → ℂ) :
    smooth R (c • u) = c • smooth R u := by
  funext x
  simp only [smooth_apply,Pi.smul_apply]
  simp_rw [smul_comm (kernel R _) c]
  exact integral_smul _ _

theorem smooth_fderiv_apply {R : ℝ} (hR : R ≠ 0)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) (x v : Cartesian N) :
    fderiv ℝ (smooth R u) x v = ∫ z, fderiv ℝ (kernel R) (x-z) v • u z := by
  have hK := kernel_compact (N:=N) hR
  have h1 : ContDiff ℝ 1 (kernel (N:=N) R) :=
    (kernel_smooth R).of_le (by norm_num)
  have hul := hu.locallyIntegrable (by norm_num : (1:ENNReal) ≤ 2)
  let L := scalarBilinear.flip
  have hD := (hK.hasFDerivAt_convolution_right L hul h1 x).fderiv
  have he : smooth R u = u ⋆[L,volume] kernel R :=
    (convolution_flip (L := scalarBilinear)).symm
  rw [he,hD]
  have hi := (hK.fderiv ℝ).convolutionExists_right (L.precompR (Cartesian N))
    hul (h1.continuous_fderiv le_rfl) x
  change (∫ z, L.precompR (Cartesian N) (u z) (fderiv ℝ (kernel R) (x-z))) v = _
  rw [ContinuousLinearMap.integral_apply hi v]
  rfl

theorem smooth_of_weak_partial {R : ℝ} (hR : R ≠ 0)
    {u g : Cartesian N → ℂ} (hu : MemLp u 2 volume)
    {v : Cartesian N} (hw : CartesianWeak.IsDirectionalWeak v u g) (x : Cartesian N) :
    fderiv ℝ (smooth R u) x v = smooth R g x := by
  let φ := fun z : Cartesian N => kernel R (x-z)
  have hK : ContDiff ℝ 1 (kernel (N:=N) R) :=
    (kernel_smooth R).of_le (by norm_num)
  have hc : ContDiff ℝ 1 φ := hK.comp (contDiff_const.sub contDiff_id)
  have hφ : HasCompactSupport φ := by
    have he : φ = kernel R ∘ ((Homeomorph.neg (Cartesian N)).trans
        (Homeomorph.addLeft x)) := by
      funext z
      simp [φ,sub_eq_add_neg]
    rw [he]
    exact (kernel_compact hR).comp_homeomorph _
  have hf (z : Cartesian N) :
      fderiv ℝ φ z v = -(fderiv ℝ (kernel R) (x-z) v) := by
    have h := ((hK.differentiable le_rfl (x-z)).hasFDerivAt.comp z
      ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))).fderiv
    change fderiv ℝ φ z = _ at h
    rw [h]
    simp
  have H := hw φ hc hφ
  simp_rw [hf,neg_smul,integral_neg] at H
  rw [smooth_fderiv_apply hR hu,smooth_apply_swap]
  exact (eq_of_sub_eq_zero H).symm

noncomputable def coordinateKernel (R : ℝ) (i : Fin N) (z : Cartesian N) : ℝ :=
  z i * kernel R z

theorem coordinateKernel_compact {R : ℝ} (hR : R ≠ 0) (i : Fin N) :
    HasCompactSupport (coordinateKernel R i) := by
  apply (kernel_compact hR).mono'
  intro z hz
  apply subset_closure
  intro h
  exact hz (by simp [coordinateKernel,h])

theorem coordinateKernel_bound {R : ℝ} (hR : 0 < R) (i : Fin N) (z : Cartesian N) :
    |coordinateKernel R i z| ≤ (2*R)*kernel R z := by
  by_cases hz : kernel R z = 0
  · simp [coordinateKernel,hz]
  have hn := kernel_norm_le hR hz
  have hi : |z i| ≤ 2*R := (pi_norm_le_iff_of_nonneg (by positivity)).mp hn i
  rw [coordinateKernel,abs_mul,abs_of_nonneg (kernel_nonneg hR.ne' z)]
  exact mul_le_mul_of_nonneg_right hi (kernel_nonneg hR.ne' z)

/-- Coordinate multiplication through convolution, with just an
explicit kernel whose first moment is of order the support radius. -/
theorem smooth_coordinate_mul {R : ℝ} (hR : R ≠ 0)
    {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) (i : Fin N)
    (hi : MemLp (fun y => y i • u y) 2 volume) (x : Cartesian N) :
    x i • smooth R u x =
      smooth R (fun y => y i • u y) x +
        ∫ z, coordinateKernel R i z • u (x-z) := by
  have hcomp : Integrable (fun z => coordinateKernel R i z • u (x-z)) volume :=
    (coordinateKernel_compact hR i).convolutionExists_left scalarBilinear
      ((continuous_apply i).mul (kernel_smooth R).continuous)
      (hu.locallyIntegrable (by norm_num)) x
  rw [smooth_apply,smooth_apply,← integral_smul,← integral_add (smooth_integrable_at hR hi x) hcomp]
  apply integral_congr_ae
  filter_upwards with z
  have he : (x-z) i = x i-z i := rfl
  rw [he,coordinateKernel,smul_smul,smul_smul,← add_smul]
  congr 1
  ring

end MaYang.PhysicalMollifier
