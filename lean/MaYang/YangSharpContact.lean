import MaYang.YangHeatFlow
import MaYang.YangContourShift
import MaYang.SpinWeightDensity
import MaYang.RepulsiveFreeEndpoints
import MaYang.TrappedScalingLimit
import MaYang.CanonicalBulkMinority
import MaYang.RankShiftSmoothIntegrable
import MaYang.WallPermutation

/-! Sharp attractive contact bound and strong-attraction endpoint of the Ma–Yang Conjectures:
1. For every `n`, spin configuration `σ₀ : Configuration (n + 2)`, `a > 0`, and smooth
   compactly supported `blockAntisym σ₀` wavefunction `Ψ`:
     `-(a^2 / 4) * minorityCount σ₀ * mass Ψ ≤ kinetic (partialAt Ψ) - a * ∑_{p<q} ∫ |Ψ|_{x_p=x_q}²`.
2. Sharp finite-system attractive contact bound for all `n, M` (`2M ≤ n + 2`) and `a ≥ 0`:
     `-(a^2 / 4) * M ≤ originalEnergy n M (-a)`.
3. Sharp limiting lower bound for all `a ≥ 0` and `b ∈ [0, 1/2]`:
     `-(a^2 / 4) * (1/2 - b) ≤ maYangLimit b (-a)`.
4. Uniform bounded attractive remainder:
     `∃ C ≥ 0, ∀ a ≥ 1, ∀ b ∈ [0, 1/2], 0 ≤ maYangLimit b (-a) + (a^2/4)*(1/2 - b) ≤ C`.
5. Strong-attraction asymptotic slope:
     `Tendsto (fun a => maYangLimit b (-a) / a^2) atTop (𝓝 (-(1/2 - b) / 4))`. -/

open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff Topology

namespace MaYang.YangSharpContact

open ManyBodyCoordinates PhysicalSpin SpinWeights FermionicSector
  CartesianWeak SpectatorProjection CartesianContactSum
  SmoothTrappedTrial TrappedGraphLinear CartesianWeakGraph CartesianTraceLinear
  PhysicalLadderEnergy PhysicalSpinDecomposition SpinWeightDensity
  RankShiftSmoothIntegrable WallPermutation CanonicalBulkMinority
  CanonicalSmoothScalar CanonicalBoxLowerLift PolarizedRepulsiveScaling RepulsivePenalty TrappedScalingLimit
  RepulsiveFreeEndpoints YangMatrix YangBetheKernel YangContourBase
  YangContourShift YangHeatCore YangHeatFlow
open PairAccounting (pairIndices)

/-! ### Part 1: Sesquilinear form algebra, weak subtraction, and trace linearity -/

private lemma lp_norm_sq_integral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp [inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]

private lemma memLp_star_of_memLp {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : S → ℂ} (hf : MemLp f 2 μ) : MemLp (fun x => star (f x)) 2 μ :=
  (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf |>.congr
      (Eventually.of_forall fun _ => by simp))

private lemma integrable_star_mul {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f g : S → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => star (f x) * g x) μ :=
  (memLp_star_of_memLp hf).integrable_mul hg

private lemma re_integral_star_self {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (f : S → ℂ) : (∫ x, star (f x) * f x ∂μ).re = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hpt : (fun x => star (f x) * f x) = fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    change starRingEnd ℂ (f x) * f x = _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : (∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hpt, h2, Complex.ofReal_re]

/-- Diagonal real part of `yangSesq` equals `kinetic - a * ∑ wall integrals`. -/
private lemma yangSesq_re_diag {n : ℕ} (a : ℝ)
    (v : Cartesian (n + 2) → ℂ) (gv : Fin (n + 2) → Cartesian (n + 2) → ℂ) :
    (yangSesq a v gv v gv).re =
      kinetic gv - a * ∑ p ∈ pairIndices (Fin (n + 2)),
        ∫ w : Cartesian n × ℝ, ‖v (wallPoint p w)‖ ^ 2 := by
  unfold yangSesq kinetic mass wallPoint
  rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.re_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun p _ => re_integral_star_self (gv p)
  · congr 1
    exact Finset.sum_congr rfl fun p _ => re_integral_star_self _

/-- Polarization of `yangSesq` on a difference `v₁ - v₂`. -/
private lemma yangSesq_sub_diag {n : ℕ} (a : ℝ)
    {v₁ v₂ : Cartesian (n + 2) → ℂ} {gv₁ gv₂ : Fin (n + 2) → Cartesian (n + 2) → ℂ}
    (hg₁ : ∀ p, MemLp (gv₁ p) 2 volume) (hg₂ : ∀ p, MemLp (gv₂ p) 2 volume)
    (hw₁ : ∀ p ∈ pairIndices (Fin (n + 2)), MemLp (fun w : Cartesian n × ℝ => v₁ (wallPoint p w)) 2 volume)
    (hw₂ : ∀ p ∈ pairIndices (Fin (n + 2)), MemLp (fun w : Cartesian n × ℝ => v₂ (wallPoint p w)) 2 volume) :
    (yangSesq a (fun y => v₁ y - v₂ y) (fun p y => gv₁ p y - gv₂ p y)
        (fun y => v₁ y - v₂ y) (fun p y => gv₁ p y - gv₂ p y)).re =
      (yangSesq a v₁ gv₁ v₁ gv₁).re - 2 * (yangSesq a v₁ gv₁ v₂ gv₂).re +
        (yangSesq a v₂ gv₂ v₂ gv₂).re := by
  have hexp : yangSesq a (fun y => v₁ y - v₂ y) (fun p y => gv₁ p y - gv₂ p y)
        (fun y => v₁ y - v₂ y) (fun p y => gv₁ p y - gv₂ p y) =
      yangSesq a v₁ gv₁ v₁ gv₁ - yangSesq a v₁ gv₁ v₂ gv₂ -
        yangSesq a v₂ gv₂ v₁ gv₁ + yangSesq a v₂ gv₂ v₂ gv₂ := by
    unfold yangSesq
    have h1 : ∀ p : Fin (n + 2),
        (∫ y, star (gv₁ p y - gv₂ p y) * (gv₁ p y - gv₂ p y)) =
          (∫ y, star (gv₁ p y) * gv₁ p y) - (∫ y, star (gv₁ p y) * gv₂ p y) -
          (∫ y, star (gv₂ p y) * gv₁ p y) + (∫ y, star (gv₂ p y) * gv₂ p y) := fun p => by
      have i11 := integrable_star_mul (hg₁ p) (hg₁ p)
      have i12 := integrable_star_mul (hg₁ p) (hg₂ p)
      have i21 := integrable_star_mul (hg₂ p) (hg₁ p)
      have i22 := integrable_star_mul (hg₂ p) (hg₂ p)
      have i112 : Integrable (fun x => star (gv₁ p x) * gv₁ p x - star (gv₁ p x) * gv₂ p x) volume := i11.sub i12
      have i1123 : Integrable (fun x => star (gv₁ p x) * gv₁ p x - star (gv₁ p x) * gv₂ p x -
          star (gv₂ p x) * gv₁ p x) volume := i112.sub i21
      rw [← integral_sub i11 i12, ← integral_sub i112 i21, ← integral_add i1123 i22]
      refine integral_congr_ae (Eventually.of_forall fun y => by simp [sub_mul, mul_sub]; ring)
    have h2 : ∀ p ∈ pairIndices (Fin (n + 2)),
        (∫ w : Cartesian n × ℝ,
            star (v₁ ((toRelative p.1 (secondIndex p)).symm (w, 0)) -
                  v₂ ((toRelative p.1 (secondIndex p)).symm (w, 0))) *
            (v₁ ((toRelative p.1 (secondIndex p)).symm (w, 0)) -
             v₂ ((toRelative p.1 (secondIndex p)).symm (w, 0)))) =
          (∫ w, star (v₁ (wallPoint p w)) * v₁ (wallPoint p w)) -
          (∫ w, star (v₁ (wallPoint p w)) * v₂ (wallPoint p w)) -
          (∫ w, star (v₂ (wallPoint p w)) * v₁ (wallPoint p w)) +
          (∫ w, star (v₂ (wallPoint p w)) * v₂ (wallPoint p w)) := fun p hp => by
      have i11 := integrable_star_mul (hw₁ p hp) (hw₁ p hp)
      have i12 := integrable_star_mul (hw₁ p hp) (hw₂ p hp)
      have i21 := integrable_star_mul (hw₂ p hp) (hw₁ p hp)
      have i22 := integrable_star_mul (hw₂ p hp) (hw₂ p hp)
      have i112 : Integrable (fun w => star (v₁ (wallPoint p w)) * v₁ (wallPoint p w) -
          star (v₁ (wallPoint p w)) * v₂ (wallPoint p w)) volume := i11.sub i12
      have i1123 : Integrable (fun w => star (v₁ (wallPoint p w)) * v₁ (wallPoint p w) -
          star (v₁ (wallPoint p w)) * v₂ (wallPoint p w) -
          star (v₂ (wallPoint p w)) * v₁ (wallPoint p w)) volume := i112.sub i21
      rw [← integral_sub i11 i12, ← integral_sub i112 i21, ← integral_add i1123 i22]
      refine integral_congr_ae (Eventually.of_forall fun w => by
        dsimp only [wallPoint]; simp [sub_mul, mul_sub]; ring)
    simp_rw [h1]
    have h2_sum : (∑ p ∈ pairIndices (Fin (n + 2)),
        ∫ w : Cartesian n × ℝ,
          star (v₁ ((toRelative p.1 (secondIndex p)).symm (w, 0)) -
                v₂ ((toRelative p.1 (secondIndex p)).symm (w, 0))) *
          (v₁ ((toRelative p.1 (secondIndex p)).symm (w, 0)) -
           v₂ ((toRelative p.1 (secondIndex p)).symm (w, 0)))) =
        (∑ p ∈ pairIndices (Fin (n + 2)), ∫ w, star (v₁ (wallPoint p w)) * v₁ (wallPoint p w)) -
        (∑ p ∈ pairIndices (Fin (n + 2)), ∫ w, star (v₁ (wallPoint p w)) * v₂ (wallPoint p w)) -
        (∑ p ∈ pairIndices (Fin (n + 2)), ∫ w, star (v₂ (wallPoint p w)) * v₁ (wallPoint p w)) +
        (∑ p ∈ pairIndices (Fin (n + 2)), ∫ w, star (v₂ (wallPoint p w)) * v₂ (wallPoint p w)) := by
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [h2_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    dsimp only [wallPoint]
    ring
  rw [hexp]
  have hsym : (yangSesq a v₂ gv₂ v₁ gv₁).re = (yangSesq a v₁ gv₁ v₂ gv₂).re := by
    rw [← star_yangSesq a v₁ gv₁ v₂ gv₂]
    exact Complex.conj_re _
  simp only [Complex.add_re, Complex.sub_re, hsym]
  ring

private lemma isDirectionalWeak_sub {N : ℕ} {v : Cartesian N}
    {u₁ u₂ g₁ g₂ : Cartesian N → ℂ}
    (hu₁ : MemLp u₁ 2 volume) (hu₂ : MemLp u₂ 2 volume)
    (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume)
    (hw₁ : IsDirectionalWeak v u₁ g₁) (hw₂ : IsDirectionalWeak v u₂ g₂) :
    IsDirectionalWeak v (fun y => u₁ y - u₂ y) (fun y => g₁ y - g₂ y) := by
  intro φ hφ hc
  have hφ_mem : MemLp φ 2 volume := compactScalar_memLp hφ.continuous hc
  have hd_mem : MemLp (fun x => fderiv ℝ φ x v) 2 volume :=
    compactScalar_memLp ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (hφ.continuous_fderiv (by norm_num))) (hc.fderiv_apply ℝ _)
  have ig1 : Integrable (fun x => φ x • g₁ x) volume := WeakContact.kernel_pairing_integrable hφ_mem hg₁
  have ig2 : Integrable (fun x => φ x • g₂ x) volume := WeakContact.kernel_pairing_integrable hφ_mem hg₂
  have iu1 : Integrable (fun x => fderiv ℝ φ x v • u₁ x) volume := WeakContact.kernel_pairing_integrable hd_mem hu₁
  have iu2 : Integrable (fun x => fderiv ℝ φ x v • u₂ x) volume := WeakContact.kernel_pairing_integrable hd_mem hu₂
  have hs1 : (∫ x, φ x • (g₁ x - g₂ x)) = (∫ x, φ x • g₁ x) - ∫ x, φ x • g₂ x := by
    rw [← integral_sub ig1 ig2]
    exact integral_congr_ae (Eventually.of_forall fun x => smul_sub _ _ _)
  have hs2 : (∫ x, fderiv ℝ φ x v • (u₁ x - u₂ x)) =
      (∫ x, fderiv ℝ φ x v • u₁ x) - ∫ x, fderiv ℝ φ x v • u₂ x := by
    rw [← integral_sub iu1 iu2]
    exact integral_congr_ae (Eventually.of_forall fun x => smul_sub _ _ _)
  rw [hs1, hs2]
  have e1 := hw₁ φ hφ hc
  have e2 := hw₂ φ hφ hc
  linear_combination e1 - e2

private lemma cartesianTrace_sub_ae {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    {u₁ u₂ g₁ g₂ : Cartesian (n + 2) → ℂ}
    (hu₁ : MemLp u₁ 2 volume) (hu₂ : MemLp u₂ 2 volume)
    (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume) :
    cartesianTrace i j (fun y => u₁ y - u₂ y) (fun y => g₁ y - g₂ y) =ᵐ[volume]
      fun w => cartesianTrace i j u₁ g₁ w - cartesianTrace i j u₂ g₂ w := by
  have hMp : MeasurePreserving (toRelative i j).symm := fromRelative_volume i j
  have hU1 : MemLp (u₁ ∘ (toRelative i j).symm) 2 (volume.prod volume) := hu₁.comp_measurePreserving hMp
  have hU2 : MemLp (u₂ ∘ (toRelative i j).symm) 2 (volume.prod volume) := hu₂.comp_measurePreserving hMp
  have hG1 : MemLp (g₁ ∘ (toRelative i j).symm) 2 (volume.prod volume) := hg₁.comp_measurePreserving hMp
  have hG2 : MemLp (g₂ ∘ (toRelative i j).symm) 2 (volume.prod volume) := hg₂.comp_measurePreserving hMp
  have hU1n := (memLp_two_iff_integrable_sq_norm hU1.aestronglyMeasurable).1 hU1
  have hU2n := (memLp_two_iff_integrable_sq_norm hU2.aestronglyMeasurable).1 hU2
  have hG1n := (memLp_two_iff_integrable_sq_norm hG1.aestronglyMeasurable).1 hG1
  have hG2n := (memLp_two_iff_integrable_sq_norm hG2.aestronglyMeasurable).1 hG2
  filter_upwards [hU1n.prod_right_ae, hU2n.prod_right_ae, hG1n.prod_right_ae, hG2n.prod_right_ae,
    hU1.aestronglyMeasurable.prodMk_left, hU2.aestronglyMeasurable.prodMk_left,
    hG1.aestronglyMeasurable.prodMk_left, hG2.aestronglyMeasurable.prodMk_left] with
    w hu1w hu2w hg1w hg2w hm1 hm2 hm3 hm4
  have mu1 : MemLp (fun r => u₁ ((toRelative i j).symm (w, r))) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm1).2 hu1w
  have mu2 : MemLp (fun r => u₂ ((toRelative i j).symm (w, r))) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm2).2 hu2w
  have mg1 : MemLp (fun r => g₁ ((toRelative i j).symm (w, r))) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm3).2 hg1w
  have mg2 : MemLp (fun r => g₂ ((toRelative i j).symm (w, r))) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm4).2 hg2w
  have he := WeakContact.even_memLp (l := 1) zero_lt_one
  have ho := WeakContact.odd_memLp (l := 1) zero_lt_one
  have iu1 := WeakContact.kernel_pairing_integrable he mu1
  have iu2 := WeakContact.kernel_pairing_integrable he mu2
  have ig1 := WeakContact.kernel_pairing_integrable ho mg1
  have ig2 := WeakContact.kernel_pairing_integrable ho mg2
  unfold cartesianTrace fiberTrace WeakContact.traceAtScale
  simp only [Function.comp_apply, one_smul]
  have h1 : (∫ r, WeakContact.evenKernel 1 r • (u₁ ((toRelative i j).symm (w, r)) - u₂ ((toRelative i j).symm (w, r)))) =
      (∫ r, WeakContact.evenKernel 1 r • u₁ ((toRelative i j).symm (w, r))) -
      (∫ r, WeakContact.evenKernel 1 r • u₂ ((toRelative i j).symm (w, r))) := by
    rw [← integral_sub iu1 iu2]
    exact integral_congr_ae (Eventually.of_forall fun r => smul_sub _ _ _)
  have h2 : (∫ r, WeakContact.oddKernel 1 r • (g₁ ((toRelative i j).symm (w, r)) - g₂ ((toRelative i j).symm (w, r)))) =
      (∫ r, WeakContact.oddKernel 1 r • g₁ ((toRelative i j).symm (w, r))) -
      (∫ r, WeakContact.oddKernel 1 r • g₂ ((toRelative i j).symm (w, r))) := by
    rw [← integral_sub ig1 ig2]
    exact integral_congr_ae (Eventually.of_forall fun r => smul_sub _ _ _)
  rw [h1, h2]
  simp only [Complex.real_smul]
  ring

private lemma relative_partialAt_eq {n : ℕ} {Ψ : Cartesian (n + 2) → ℂ}
    (p : Pair n) (hp : p ∈ pairIndices (Fin (n + 2))) (x : Cartesian (n + 2)) :
    (1 / 2 : ℝ) • (partialAt Ψ p.1 x - partialAt Ψ p.2 x) =
      fderiv ℝ Ψ x (relativeDirection p.1 (secondIndex p)) := by
  have hsec := secondIndex_spec hp
  unfold relativeDirection partialAt
  rw [hsec, map_smul, map_sub]

private lemma memLp_wallPoint_of_continuous_compact {n : ℕ} {Ψ : Cartesian (n + 2) → ℂ}
    (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) (p : Pair n) :
    MemLp (fun w : Cartesian n × ℝ => Ψ (wallPoint p w)) 2 volume := by
  have hc : Continuous fun w : Cartesian n × ℝ => Ψ (wallPoint p w) :=
    hΨc.comp ((fromRelative_continuous p.1 (secondIndex p)).comp (continuous_id.prodMk continuous_const))
  have hk : HasCompactSupport fun w : Cartesian n × ℝ => Ψ (wallPoint p w) := by
    have hcomp_rel : HasCompactSupport (Ψ ∘ (toRelative p.1 (secondIndex p)).symm) :=
      hΨk.comp_isClosedEmbedding (toRelativeHomeomorph p.1 (secondIndex p)).symm.isClosedEmbedding
    refine HasCompactSupport.intro (IsCompact.image hcomp_rel continuous_fst) fun w hw => ?_
    by_contra hnz
    exact hw ⟨(w, 0), subset_closure hnz, rfl⟩
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).integrable_of_hasCompactSupport
      (hk.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)))

private lemma memLp_wallPoint_yangHeatScalar {n : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : Cartesian (n + 2) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) (p : Pair n) :
    MemLp (fun w : Cartesian n × ℝ => yangHeatScalar a t Ψ (wallPoint p w)) 2 volume := by
  have hc : Continuous fun w : Cartesian n × ℝ => yangHeatScalar a t Ψ (wallPoint p w) :=
    (yangHeatScalar_continuous_everywhere ha ht hΨc hΨk).comp
      ((fromRelative_continuous p.1 (secondIndex p)).comp (continuous_id.prodMk continuous_const))
  obtain ⟨K, hK_nn, hK⟩ := yangHeatScalar_all_gaussian_decay ha ht le_rfl hΨc hΨk
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  have hdom : Integrable (fun w : Cartesian n × ℝ =>
      K ^ 2 * Real.exp (-(∑ k : Fin n, (w.1 k) ^ 2 + 2 * (w.2) ^ 2) / (2 * t))) volume := by
    have h1 : Integrable (fun w₁ : Cartesian n => Real.exp (-(∑ k : Fin n, (w₁ k) ^ 2) / (2 * t))) volume := by
      have hrew : (fun w₁ : Cartesian n => Real.exp (-(∑ k : Fin n, (w₁ k) ^ 2) / (2 * t))) =
          fun w₁ => ∏ k : Fin n, Real.exp (-(2 * t)⁻¹ * (w₁ k) ^ 2) := by
        funext w₁; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring
      rw [hrew]; exact integrable_fin_prod _ fun _ => integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))
    have h2 : Integrable (fun c : ℝ => Real.exp (-(2 * c ^ 2) / (2 * t))) volume := by
      have hrew : (fun c : ℝ => Real.exp (-(2 * c ^ 2) / (2 * t))) = fun c => Real.exp (-(t)⁻¹ * c ^ 2) := by
        funext c; congr 1; field_simp [ht.ne']; ring
      rw [hrew]; exact integrable_exp_neg_mul_sq (inv_pos.mpr ht)
    have hprod : Integrable (fun w : Cartesian n × ℝ =>
        Real.exp (-(∑ k : Fin n, (w.1 k) ^ 2) / (2 * t)) * Real.exp (-(2 * (w.2) ^ 2) / (2 * t))) volume := by
      simpa [Measure.volume_eq_prod] using h1.mul_prod h2
    exact (hprod.congr (Eventually.of_forall fun w => by
      dsimp only; rw [← Real.exp_add]; congr 1; ring)).const_mul (K ^ 2)
  refine hdom.mono' (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK t le_rfl le_rfl (wallPoint p w)).1 2
  have hsum : ∑ l : Fin (n + 2), (wallPoint p w l) ^ 2 = ∑ k : Fin n, (w.1 k) ^ 2 + 2 * (w.2) ^ 2 := by
    rw [Fin.sum_univ_succAbove _ p.1, Fin.sum_univ_succAbove _ (secondIndex p)]
    simp only [wallPoint, fromRelative_first, fromRelative_second, fromRelative_spectator,
      zero_div, add_zero, sub_zero]
    ring
  rw [hsum, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] at h1
  convert h1 using 2
  congr 1; ring

/-- Perturbative lower bound `-(shift n (-a)) * mass (Ψ - u s) ≤ Re (yangSesq a (Ψ - u s) (Ψ - u s))`. -/
private lemma yangSesq_sub_perturb_lower {n : ℕ} {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    {Ψ : Cartesian (n + 2) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hΨk : HasCompactSupport Ψ) :
    -(shift n (-a)) * mass (fun y => Ψ y - yangHeatScalar a s Ψ y) ≤
      (yangSesq a (fun y => Ψ y - yangHeatScalar a s Ψ y)
        (fun p y => partialAt Ψ p y - yangHeatPartial a s Ψ p y)
        (fun y => Ψ y - yangHeatScalar a s Ψ y)
        (fun p y => partialAt Ψ p y - yangHeatPartial a s Ψ p y)).re := by
  let u := yangHeatScalar a s Ψ
  let du := fun p => yangHeatPartial a s Ψ p
  let w := fun y => Ψ y - u y
  let gw := fun p y => partialAt Ψ p y - du p y
  have hmem := yangHeatScalar_integrable_and_memLp ha hs hΨ.continuous hΨk
  have hΨ_mem : MemLp Ψ 2 volume := compactMemLp hΨ.continuous hΨk
  have hgradΨ_mem : ∀ p, MemLp (partialAt Ψ p) 2 volume := fun p =>
    compactMemLp ((ContinuousLinearMap.apply ℝ ℂ _).continuous.comp
      (hΨ.continuous_fderiv (by norm_num))) (hΨk.fderiv_apply ℝ _)
  have hw_mem : MemLp w 2 volume := hΨ_mem.sub hmem.1.2
  have hgw_mem : ∀ p, MemLp (gw p) 2 volume := fun p => (hgradΨ_mem p).sub (hmem.2.2.1 p).2
  have hweak : ∀ p, IsDirectionalWeak (Pi.single p 1) w (gw p) := fun p =>
    isDirectionalWeak_sub hΨ_mem hmem.1.2 (hgradΨ_mem p) (hmem.2.2.1 p).2
      (smoothWeak hΨ hΨk (Pi.single p 1)) (isDirectionalWeak_yangHeatScalar ha hs hΨ.continuous hΨk p)
  have hpert := perturb_bound hw_mem hgw_mem hweak (-a)
  have hcontacts_eq : contacts w gw =
      ∑ p ∈ pairIndices (Fin (n + 2)), ∫ z : Cartesian n × ℝ, ‖w (wallPoint p z)‖ ^ 2 := by
    unfold contacts pairContact
    refine Finset.sum_congr rfl fun p hp => ?_
    have hrel_sub : (fun x => (1 / 2 : ℝ) • (gw p.1 x - gw p.2 x)) =
        fun x => (1 / 2 : ℝ) • (partialAt Ψ p.1 x - partialAt Ψ p.2 x) -
                 (1 / 2 : ℝ) • (du p.1 x - du p.2 x) := by
      funext x; dsimp only [gw]; simp only [Complex.real_smul]; ring
    rw [hrel_sub]
    have hg1_mem : MemLp (fun x => (1 / 2 : ℝ) • (partialAt Ψ p.1 x - partialAt Ψ p.2 x)) 2 volume :=
      ((hgradΨ_mem p.1).sub (hgradΨ_mem p.2)).const_smul (1 / 2 : ℝ)
    have hg2_mem : MemLp (fun x => (1 / 2 : ℝ) • (du p.1 x - du p.2 x)) 2 volume :=
      ((hmem.2.2.1 p.1).2.sub (hmem.2.2.1 p.2).2).const_smul (1 / 2 : ℝ)
    have htr_sub := cartesianTrace_sub_ae p.1 (secondIndex p) hΨ_mem hmem.1.2 hg1_mem hg2_mem
    have htr_Ψ : ∀ z : Cartesian n × ℝ,
        cartesianTrace p.1 (secondIndex p) Ψ (fun x => (1 / 2 : ℝ) • (partialAt Ψ p.1 x - partialAt Ψ p.2 x)) z =
          Ψ (wallPoint p z) := fun z => by
      have hfn : (fun x => (1 / 2 : ℝ) • (partialAt Ψ p.1 x - partialAt Ψ p.2 x)) =
          fun x => fderiv ℝ Ψ x (relativeDirection p.1 (secondIndex p)) :=
        funext fun x => relative_partialAt_eq p hp x
      rw [hfn]
      exact cartesianTrace_eq_eval_core p.1 (secondIndex p) hΨ hΨk z
    have htr_u := cartesianTrace_yangHeatScalar_ae ha hs hΨ.continuous hΨk p.1 (secondIndex p)
    rw [secondIndex_spec hp] at htr_u
    refine integral_congr_ae ?_
    filter_upwards [htr_sub, htr_u] with z h1 h2
    rw [h1, htr_Ψ z, h2]
    rfl
  rw [yangSesq_re_diag a w gw, ← hcontacts_eq]
  have h1 : a * contacts w gw ≤ (1 / 2 : ℝ) * kinetic gw + shift n (-a) * mass w := by
    have hle := (abs_le.mp hpert).2
    have hneg : |(-a) * contacts w gw| = a * contacts w gw := by
      rw [abs_mul, abs_neg, abs_of_pos ha, abs_of_nonneg (contacts_nonneg w gw)]
    linarith [hpert, hneg]
  linarith [kinetic_nonneg gw]

/-! ### Part 2: Sharp Single-Configuration Contact Lower Bound via Log-Convexity -/

/-- **Headline Analytic Theorem (Sharp Attractive Contact Lower Bound)**:
For every `n`, spin configuration `σ₀ : Configuration (n + 2)`, attraction `a > 0`, and smooth
compactly supported `blockAntisym σ₀` wavefunction `Ψ`:
  `-(a ^ 2 / 4) * minorityCount σ₀ * mass Ψ ≤ kinetic (partialAt Ψ) - a * ∑_{p<q} ∫ |Ψ|_{x_p=x_q}²`. -/
theorem smooth_blockAntisym_sharp_contact_lower {n : ℕ} {σ₀ : Configuration (n + 2)} {a : ℝ}
    (ha : 0 < a) {Ψ : Cartesian (n + 2) → ℂ}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨk : HasCompactSupport Ψ) (hanti : blockAntisym σ₀ Ψ) :
    -(a ^ 2 / 4) * (minorityCount σ₀ : ℝ) * mass Ψ ≤
      kinetic (partialAt Ψ) - a * ∑ p ∈ pairIndices (Fin (n + 2)),
        ∫ w : Cartesian n × ℝ, ‖Ψ (wallPoint p w)‖ ^ 2 := by
  have hmass_nn : 0 ≤ mass Ψ := integral_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hmass_nn with hzero | hmass_pos
  · -- Degenerate case `mass Ψ = 0`: continuity forces `Ψ = 0` everywhere!
    have hΨ_mem : MemLp Ψ 2 volume := compactMemLp hΨ.continuous hΨk
    have hint_sq : Integrable (fun y : Cartesian (n + 2) => ‖Ψ y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hΨ.continuous.aestronglyMeasurable).mp hΨ_mem
    have hae0 : (fun y : Cartesian (n + 2) => ‖Ψ y‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hzero.symm
    have hΨ0 : Ψ = 0 := by
      have hcont_sq : Continuous fun y : Cartesian (n + 2) => ‖Ψ y‖ ^ 2 := hΨ.continuous.norm.pow 2
      have heq0 : (fun y : Cartesian (n + 2) => ‖Ψ y‖ ^ 2) = 0 :=
        (Continuous.ae_eq_iff_eq volume hcont_sq continuous_const).mp hae0
      funext y
      have : ‖Ψ y‖ ^ 2 = 0 := congrFun heq0 y
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    subst hΨ0
    have hpart0 : ∀ p y, partialAt (0 : Cartesian (n + 2) → ℂ) p y = 0 := fun p y => by
      simp [partialAt]
    simp [mass, kinetic, hpart0]
  -- Non-degenerate case `0 < mass Ψ`!
  let u := fun t => yangHeatScalar a t Ψ
  let dt := fun t => yangHeatTimeDeriv a t Ψ
  let du := fun t p => yangHeatPartial a t Ψ p
  let f : ℝ → ℝ := fun t => if 0 < t then ∫ y : Cartesian (n + 2), ‖u (t / 2) y‖ ^ 2 else mass Ψ
  let f' : ℝ → ℝ := fun t => if 0 < t then (∫ y : Cartesian (n + 2), star (dt (t / 2) y) * u (t / 2) y).re else 0
  have hΨc : Continuous Ψ := hΨ.continuous
  have hΨ_mem : MemLp Ψ 2 volume := compactMemLp hΨc hΨk
  have hgradΨ_mem : ∀ p, MemLp (partialAt Ψ p) 2 volume := fun p =>
    compactMemLp ((ContinuousLinearMap.apply ℝ ℂ _).continuous.comp
      (hΨ.continuous_fderiv (by norm_num))) (hΨk.fderiv_apply ℝ _)
  have hΨ_bd : ∃ Mv ≥ 0, ∀ y, ‖Ψ y‖ ≤ Mv := by
    obtain ⟨M, hM⟩ := hΨc.norm.bounded_above_of_compact_support
      (hΨk.comp_left (g := norm) norm_zero)
    refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
    have hMy := hM y
    rw [norm_norm] at hMy
    exact hMy.trans (le_max_left _ _)
  have hΨ_deriv : ∀ (y : Cartesian (n + 2)) (p : Fin (n + 2)) (s : ℝ),
      Function.update y p s ∈ distinctSet (n + 2) →
      HasDerivAt (fun r => Ψ (Function.update y p r)) (partialAt Ψ p (Function.update y p s)) s := by
    intro y p s _
    have hupd_d : HasDerivAt (fun r => Function.update y p r) (Pi.single p (1 : ℝ)) s := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hj : j = p
      · subst hj
        have hfn : (fun r => Function.update y j r j) = id := funext fun r => Function.update_self j r y
        rw [hfn, Pi.single_eq_same]; exact hasDerivAt_id s
      · have hfn : (fun r => Function.update y p r j) = fun _ => y j := funext fun r => Function.update_of_ne hj r y
        rw [hfn, Pi.single_eq_of_ne hj]; exact hasDerivAt_const s _
    exact (hΨ.differentiable (by norm_num) (Function.update y p s)).hasFDerivAt.comp_hasDerivAt s hupd_d
  -- Step 1: Identities `f t = Re ⟨Ψ, u t⟩` and `f (s₁ + s₂) = Re ⟨u s₁, u s₂⟩`
  have hf_init : ∀ {t : ℝ}, 0 < t → f t = (∫ y : Cartesian (n + 2), star (Ψ y) * u t y).re := by
    intro t ht
    rw [inner_initial_eq_mass ha ht hΨc hΨk, Complex.ofReal_re]
    simp [f, ht, u]
  have hf_add : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → 0 < s₂ →
      f (s₁ + s₂) = (∫ y : Cartesian (n + 2), star (u s₁ y) * u s₂ y).re := by
    intro s₁ s₂ hs₁ hs₂
    rw [semigroup_symmetry ha hs₁ hs₂ hΨc hΨk, Complex.ofReal_re]
    simp [f, add_pos hs₁ hs₂, u]
  -- Step 2: Continuity at `0^+`: `f t → mass Ψ` as `t ↓ 0`
  have hf_lim0 : Tendsto f (𝓝[>] 0) (𝓝 (mass Ψ)) := by
    have hhalf_lim : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_id.div_const (2 : ℝ)).continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact half_pos (show 0 < t from ht)
    have hL2 : Tendsto (fun t : ℝ => ∫ y : Cartesian (n + 2), ‖u (t / 2) y - Ψ y‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_yangHeatScalar_L2 ha hΨc hΨk).comp hhalf_lim
    -- By Minkowski / triangle inequality in `L²`, `|√(f t) - √(mass Ψ)| ≤ √(∫ ‖u(t/2) - Ψ‖²) → 0`!
    have hsqrt_lim : Tendsto (fun t : ℝ => Real.sqrt (f t)) (𝓝[>] 0) (𝓝 (Real.sqrt (mass Ψ))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hL2)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hmt := yangHeatScalar_integrable_and_memLp ha (half_pos ht_pos) hΨc hΨk
      have h1 : Real.sqrt (f t) = ‖hmt.1.2.toLp (u (t / 2))‖ := by
        have hsq := norm_lp_sq hmt.1.2
        simp only [f, if_pos ht_pos, u]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]; rfl
      have h2 : Real.sqrt (mass Ψ) = ‖hΨ_mem.toLp Ψ‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_lp_sq hΨ_mem]
      have h3 : Real.sqrt (∫ y, ‖u (t / 2) y - Ψ y‖ ^ 2) = ‖hmt.1.2.toLp (u (t / 2)) - hΨ_mem.toLp Ψ‖ := by
        have hdiff_mem : MemLp (fun y => u (t / 2) y - Ψ y) 2 volume := hmt.1.2.sub hΨ_mem
        have hsub : hmt.1.2.toLp (u (t / 2)) - hΨ_mem.toLp Ψ = hdiff_mem.toLp (fun y => u (t / 2) y - Ψ y) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub (hmt.1.2.toLp (u (t / 2))) (hΨ_mem.toLp Ψ),
            hmt.1.2.coeFn_toLp, hΨ_mem.coeFn_toLp, hdiff_mem.coeFn_toLp] with y h1' h2' h3' h4'
          rw [h1', h4']; simp only [Pi.sub_apply]
          rw [h2', h3']
        rw [hsub, ← Real.sqrt_sq (norm_nonneg _), norm_lp_sq hdiff_mem]; rfl
      change ‖Real.sqrt (f t) - Real.sqrt (mass Ψ)‖ ≤ Real.sqrt (∫ y : Fin (n + 2) → ℝ, ‖u (t / 2) y - Ψ y‖ ^ 2)
      rw [h1, h2, h3, Real.norm_eq_abs]
      exact abs_norm_sub_norm_le _ _
    have hsq_lim := hsqrt_lim.pow 2
    rw [Real.sq_sqrt hmass_nn] at hsq_lim
    refine hsq_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hf_nn : 0 ≤ f t := by simp only [f, if_pos (show 0 < t from ht)]; exact integral_nonneg fun _ => sq_nonneg _
    exact Real.sq_sqrt hf_nn
  -- Step 3: Strict positivity `∀ t > 0, 0 < f t`
  have hf_pos : ∀ {t : ℝ}, 0 < t → 0 < f t := by
    intro t ht
    have hf_nn : 0 ≤ f t := by simp only [f, if_pos ht]; exact integral_nonneg fun _ => sq_nonneg _
    refine lt_of_le_of_ne hf_nn fun hzero => ?_
    have hstep : ∀ {r : ℝ}, 0 < r → f r = 0 → f (r / 2) = 0 := by
      intro r hr hfr
      have hmr := yangHeatScalar_integrable_and_memLp ha (half_pos hr) hΨc hΨk
      have hint_sq : Integrable (fun y : Cartesian (n + 2) => ‖u (r / 2) y‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hmr.1.2.aestronglyMeasurable).mp hmr.1.2
      simp only [f, if_pos hr] at hfr
      have hae0 : (fun y : Cartesian (n + 2) => ‖u (r / 2) y‖ ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hfr
      rw [hf_init (half_pos hr)]
      have hint0 : (∫ y : Cartesian (n + 2), star (Ψ y) * u (r / 2) y) = 0 := by
        rw [← integral_zero (Cartesian (n + 2)) ℂ]
        refine integral_congr_ae (hae0.mono fun y hy => ?_)
        have hu0 : u (r / 2) y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
        simp [hu0]
      rw [hint0, Complex.zero_re]
    have hpow0 : ∀ k : ℕ, f (t / 2 ^ k) = 0 := by
      intro k
      induction k with
      | zero => simpa using hzero.symm
      | succ k ih =>
        have hk_pos : 0 < t / 2 ^ k := div_pos ht (by positivity)
        have hrew : t / 2 ^ (k + 1) = (t / 2 ^ k) / 2 := by ring
        rw [hrew]
        exact hstep hk_pos ih
    have htend_seq : Tendsto (fun k : ℕ => t / 2 ^ k) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k => div_pos ht (by positivity))
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hzero_lim : Tendsto (fun k : ℕ => f (t / 2 ^ k)) atTop (𝓝 0) := by
      simp_rw [hpow0]; exact tendsto_const_nhds
    have h0_eq : (0 : ℝ) = mass Ψ :=
      tendsto_nhds_unique hzero_lim (hf_lim0.comp htend_seq)
    linarith
  -- Step 4: First derivative `HasDerivAt f (f' t) t` and representations of `f'`
  have hf_deriv_add : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → 0 < s₂ →
      HasDerivAt f (∫ y : Cartesian (n + 2), star (dt s₁ y) * u s₂ y).re (s₁ + s₂) := by
    intro s₁ s₂ hs₁ hs₂
    have hm2 := yangHeatScalar_integrable_and_memLp ha hs₂ hΨc hΨk
    have hd_c := hasDerivAt_inner_yangHeatScalar_left ha hs₁ hΨc hΨk hm2.1.2
    have hd_re : HasDerivAt (fun r => (∫ y : Cartesian (n + 2), star (u r y) * u s₂ y).re)
        (∫ y : Cartesian (n + 2), star (dt s₁ y) * u s₂ y).re s₁ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₁ hd_c
    have hd_f : HasDerivAt (fun r => f (r + s₂))
        (∫ y : Cartesian (n + 2), star (dt s₁ y) * u s₂ y).re ((s₁ + s₂) - s₂) := by
      rw [add_sub_cancel_right]
      refine hd_re.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hs₁] with r hr
      exact hf_add (show 0 < r from hr) hs₂
    have hsub_d : HasDerivAt (fun x : ℝ => x - s₂) 1 (s₁ + s₂) := by
      simpa using (hasDerivAt_id (s₁ + s₂)).sub_const s₂
    have hshift := hd_f.comp (s₁ + s₂) hsub_d
    have hfun : (fun x : ℝ => f (x - s₂ + s₂)) = f := funext fun x => by ring_nf
    simpa [Function.comp_def, hfun] using hshift
  have hf_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt f (f' t) t := by
    intro t ht
    have h1 := hf_deriv_add (half_pos ht) (half_pos ht)
    rw [add_halves] at h1
    simpa only [f', if_pos ht] using h1
  have hf'_eq_add : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → 0 < s₂ →
      f' (s₁ + s₂) = (∫ y : Cartesian (n + 2), star (dt s₁ y) * u s₂ y).re := fun hs₁ hs₂ =>
    (hf_deriv (add_pos hs₁ hs₂)).unique (hf_deriv_add hs₁ hs₂)
  have hf'_eq_init : ∀ {t : ℝ}, 0 < t →
      f' t = (∫ y : Cartesian (n + 2), star (Ψ y) * dt t y).re := by
    intro t ht
    have hd_c := hasDerivAt_inner_yangHeatScalar_right ha ht hΨc hΨk hΨ_mem
    have hd_re : HasDerivAt (fun r => (∫ y : Cartesian (n + 2), star (Ψ y) * u r y).re)
        (∫ y : Cartesian (n + 2), star (Ψ y) * dt t y).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_c
    have hd_f : HasDerivAt f (∫ y : Cartesian (n + 2), star (Ψ y) * dt t y).re t := by
      refine hd_re.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
      exact hf_init (show 0 < r from hr)
    exact (hf_deriv ht).unique hd_f
  -- Step 5: Second derivative `HasDerivAt f' (∫ ‖dt (t/2)‖²) t`, monotonicity of `f'` and `f' / f`!
  have hf'_deriv : ∀ {t : ℝ}, 0 < t →
      HasDerivAt f' (∫ y : Cartesian (n + 2), ‖dt (t / 2) y‖ ^ 2) t := by
    intro t ht
    have hht := half_pos ht
    have hm1 := yangHeatScalar_integrable_and_memLp ha hht hΨc hΨk
    have hd_c := hasDerivAt_inner_yangHeatScalar_right ha hht hΨc hΨk hm1.2.1.2
    have hd_re : HasDerivAt (fun r => (∫ y : Cartesian (n + 2), star (dt (t / 2) y) * u r y).re)
        (∫ y : Cartesian (n + 2), star (dt (t / 2) y) * dt (t / 2) y).re (t / 2) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (t / 2) hd_c
    rw [re_integral_star_self] at hd_re
    have hd_f' : HasDerivAt (fun r => f' (t / 2 + r)) (∫ y, ‖dt (t / 2) y‖ ^ 2) (t - t / 2) := by
      rw [show t - t / 2 = t / 2 by ring]
      refine hd_re.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hht] with r hr
      exact hf'_eq_add hht (show 0 < r from hr)
    have hsub_d : HasDerivAt (fun x : ℝ => x - t / 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (t / 2)
    have hshift := hd_f'.comp t hsub_d
    have hfun : (fun x => f' (t / 2 + (x - t / 2))) = f' := funext fun x => by ring_nf
    simpa [Function.comp_def, hfun] using hshift
  have hf'_mono : MonotoneOn f' (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hf'_deriv ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf'_deriv (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht' : 0 < t := by simpa [interior_Ioi] using ht
    rw [(hf'_deriv ht').deriv]
    exact integral_nonneg fun _ => sq_nonneg _
  have hlogf'_mono : MonotoneOn (fun t => f' t / f t) (Ioi 0) := by
    have hg_deriv : ∀ {t : ℝ}, 0 < t →
        HasDerivAt (fun r => f' r / f r)
          (((∫ y, ‖dt (t / 2) y‖ ^ 2) * f t - (f' t) ^ 2) / (f t) ^ 2) t := by
      intro t ht
      have h1 := (hf'_deriv ht).div (hf_deriv ht) (hf_pos ht).ne'
      convert h1 using 1; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hg_deriv ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht' : 0 < t := by simpa [interior_Ioi] using ht
    rw [(hg_deriv ht').deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    -- Cauchy–Schwarz: `(f' t)^2 ≤ (∫ ‖dt (t/2)‖²) * f t`!
    have hmt := yangHeatScalar_integrable_and_memLp ha (half_pos ht') hΨc hΨk
    have hCS := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      (by constructor <;> norm_num)
      (Eventually.of_forall fun y => norm_nonneg (dt (t / 2) y))
      (Eventually.of_forall fun y => norm_nonneg (u (t / 2) y))
      (by simpa using hmt.2.1.2.norm) (by simpa using hmt.1.2.norm)
    have hf'_abs : |f' t| ≤ Real.sqrt (∫ y, ‖dt (t / 2) y‖ ^ 2) * Real.sqrt (f t) := by
      simp only [f', f, if_pos ht']
      calc |(∫ y, star (dt (t / 2) y) * u (t / 2) y).re|
          ≤ ‖∫ y, star (dt (t / 2) y) * u (t / 2) y‖ := Complex.abs_re_le_norm _
        _ ≤ ∫ y, ‖star (dt (t / 2) y) * u (t / 2) y‖ := norm_integral_le_integral_norm _
        _ = ∫ y, ‖dt (t / 2) y‖ * ‖u (t / 2) y‖ :=
            integral_congr_ae (Eventually.of_forall fun y => by simp [norm_mul])
        _ ≤ (∫ y, ‖dt (t / 2) y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
              (∫ y, ‖u (t / 2) y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hCS
        _ = Real.sqrt (∫ y, ‖dt (t / 2) y‖ ^ 2) * Real.sqrt (∫ y, ‖u (t / 2) y‖ ^ 2) := by
            simp [Real.sqrt_eq_rpow]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hf'_abs 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (hf_pos ht').le] at hsq
    linarith
  -- Step 6: Sharp exponential growth-rate bound `∀ s > 0, f' s / f s ≤ (a^2 * minorityCount σ₀) / 4`!
  let lam0 : ℝ := (a ^ 2 / 4) * (minorityCount σ₀ : ℝ)
  have hlogf'_le : ∀ {s : ℝ}, 0 < s → f' s / f s ≤ lam0 := by
    intro s hs
    -- Show `f' s / f s ≤ lam0 + ((n + 2) * ε^2) / 2` for every `0 < ε` with `8 * ε < a`!
    have h_eps : ∀ {ε : ℝ}, 0 < ε → 8 * ε < a →
        f' s / f s ≤ lam0 + ((n + 2 : ℕ) : ℝ) * ε ^ 2 / 2 := by
      intro ε hε hεa
      obtain ⟨R, hR_sub⟩ := hΨk.isCompact.isBounded.subset_closedBall (0 : Cartesian (n + 2))
      obtain ⟨C, hC_nn, hC⟩ := yangHeatVec_growth_bound (σ₀ := σ₀) ha hε hεa
        (vecOfScalar_continuous hΨc) (vecOfScalar_hasCompactSupport hΨk)
        (vecOfScalar_mem_Vphys hanti) (max R 0)
      let α : ℝ := (a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + ((n + 2 : ℕ) : ℝ) * ε ^ 2
      have hΨ_L1 : Integrable (fun y : Cartesian (n + 2) => ‖Ψ y‖) volume :=
        hΨc.norm.integrable_of_hasCompactSupport (hΨk.comp_left (g := norm) norm_zero)
      let M₀ : ℝ := (∫ y : Cartesian (n + 2), ‖Ψ y‖) * C + 1
      have hM₀_pos : 0 < M₀ := by
        have : 0 ≤ ∫ y : Cartesian (n + 2), ‖Ψ y‖ := integral_nonneg fun _ => norm_nonneg _
        dsimp [M₀]; nlinarith
      -- For every `T ≥ 1`, `f (2 * T) ≤ M₀ * exp (α * T)`!
      have hf_upper : ∀ T : ℝ, 1 ≤ T → f (2 * T) ≤ M₀ * Real.exp (α * T) := by
        intro T hT
        have h2T : 0 < 2 * T := by linarith
        rw [hf_init h2T]
        have hbd_pt : ∀ y : Cartesian (n + 2),
            ‖star (Ψ y) * u (2 * T) y‖ ≤ ‖Ψ y‖ * (C * Real.exp (α * T)) := fun y => by
          rw [norm_mul, norm_star]
          by_cases hy : Ψ y = 0
          · simp [hy]
          · have hy_mem : y ∈ Metric.closedBall (0 : Cartesian (n + 2)) R :=
              hR_sub (subset_tsupport Ψ hy)
            rw [Metric.mem_closedBall, dist_zero_right] at hy_mem
            have hy_coord : ∀ j : Fin (n + 2), |y j| ≤ max R 0 := fun j =>
              ((Real.norm_eq_abs (y j)) ▸ norm_le_pi_norm y j).trans (hy_mem.trans (le_max_left _ _))
            let τ := Tuple.sort (fun i => -y i)
            have hx_coord : ∀ j : Fin (n + 2), |(fun l => y (τ l)) j| ≤ max R 0 := fun j => hy_coord (τ j)
            have hu_le : ‖u (2 * T) y‖ ≤ C * Real.exp (α * T) := by
              have hst := hC T hT (fun l => y (τ l)) hx_coord
              unfold stateNorm at hst
              exact (Finset.single_le_sum (f := fun σ : PermN (n + 2) =>
                ‖yangHeatVec a (2 * T) (vecOfScalar Ψ) (fun l => y (τ l)) σ‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans hst
            exact mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)
        calc (∫ y, star (Ψ y) * u (2 * T) y).re
            ≤ ‖∫ y, star (Ψ y) * u (2 * T) y‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
          _ ≤ ∫ y, ‖star (Ψ y) * u (2 * T) y‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ y, ‖Ψ y‖ * (C * Real.exp (α * T)) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (hΨ_L1.mul_const _) (Eventually.of_forall hbd_pt)
          _ = (∫ y, ‖Ψ y‖) * C * Real.exp (α * T) := by rw [integral_mul_const]; ring
          _ ≤ M₀ * Real.exp (α * T) := by
              dsimp [M₀]; nlinarith [Real.exp_pos (α * T)]
      -- On `[s, 2 * T]`, monotonicity of `(log ∘ f)' = f' / f` gives:
      -- `(f' s / f s) * (2 * T - s) ≤ log (f (2 * T)) - log (f s) ≤ log M₀ + α * T - log (f s)`!
      have h_ineq : ∀ T : ℝ, max 1 s ≤ T →
          (f' s / f s) * (2 * T - s) ≤ Real.log M₀ + α * T - Real.log (f s) := by
        intro T hT
        have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
        have hs2T : s ≤ 2 * T := by linarith [(le_max_right (1 : ℝ) s).trans hT]
        let h : ℝ → ℝ := fun r => Real.log (f r) - (f' s / f s) * r
        have hh_deriv : ∀ r ∈ Icc s (2 * T), HasDerivAt h (f' r / f r - f' s / f s) r := by
          intro r hr
          have hr_pos : 0 < r := lt_of_lt_of_le hs hr.1
          exact ((hf_deriv hr_pos).log (hf_pos hr_pos).ne').sub ((hasDerivAt_id r).const_mul (f' s / f s) |>.congr_deriv (by ring))
        have hh_mono : MonotoneOn h (Icc s (2 * T)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc s (2 * T))
            (fun r hr => (hh_deriv r hr).continuousAt.continuousWithinAt)
            (fun r hr => (hh_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
            (fun r hr => ?_)
          have hr' : r ∈ Icc s (2 * T) := interior_subset hr
          rw [(hh_deriv r hr').deriv]
          exact sub_nonneg.mpr (hlogf'_mono hs (lt_of_lt_of_le hs hr'.1) hr'.1)
        have hle := hh_mono ⟨le_rfl, hs2T⟩ ⟨hs2T, le_rfl⟩ hs2T
        have hlog_upper : Real.log (f (2 * T)) ≤ Real.log M₀ + α * T := by
          calc Real.log (f (2 * T))
              ≤ Real.log (M₀ * Real.exp (α * T)) :=
                Real.log_le_log (hf_pos (by linarith)) (hf_upper T hT1)
            _ = Real.log M₀ + α * T := by
                rw [Real.log_mul hM₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        dsimp only [h] at hle
        calc (f' s / f s) * (2 * T - s)
            = (f' s / f s) * (2 * T) - (f' s / f s) * s := by ring
          _ ≤ Real.log (f (2 * T)) - Real.log (f s) := by linarith only [hle]
          _ ≤ Real.log M₀ + α * T - Real.log (f s) := sub_le_sub_right hlog_upper _
      -- Divide by `2 * T` and send `T → +∞`!
      have hLHS_lim : Tendsto (fun T : ℝ => (f' s / f s) * (1 - s / (2 * T))) atTop (𝓝 (f' s / f s)) := by
        have h1 : Tendsto (fun T : ℝ => s / (2 * T)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (f' s / f s)
      have hRHS_lim : Tendsto (fun T : ℝ => (Real.log M₀ - Real.log (f s)) / (2 * T) + α / 2) atTop (𝓝 (α / 2)) := by
        have h1 : Tendsto (fun T : ℝ => (Real.log M₀ - Real.log (f s)) / (2 * T)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
        simpa using h1.add tendsto_const_nhds
      have hle_lim : f' s / f s ≤ α / 2 := by
        refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim ?_
        filter_upwards [eventually_ge_atTop (max 1 s)] with T hT
        have h2T : 0 < 2 * T := by linarith [(le_max_left (1 : ℝ) s).trans hT]
        have hi := div_le_div_of_nonneg_right (h_ineq T hT) h2T.le
        have hL : (f' s / f s) * (2 * T - s) / (2 * T) = (f' s / f s) * (1 - s / (2 * T)) := by
          field_simp [h2T.ne']
        have hR : (Real.log M₀ + α * T - Real.log (f s)) / (2 * T) =
            (Real.log M₀ - Real.log (f s)) / (2 * T) + α / 2 := by
          field_simp [h2T.ne']; ring
        rwa [hL, hR] at hi
      calc f' s / f s ≤ α / 2 := hle_lim
        _ = lam0 + ((n + 2 : ℕ) : ℝ) * ε ^ 2 / 2 := by dsimp only [α, lam0]; ring
    -- Send `ε ↓ 0`!
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let ε : ℝ := min (a / 16) (Real.sqrt (δ / ((n + 2 : ℕ) : ℝ)))
    have hN_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hε_pos : 0 < ε := lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos hδ hN_pos))
    have hεa : 8 * ε < a := by linarith [min_le_left (a / 16) (Real.sqrt (δ / ((n + 2 : ℕ) : ℝ)))]
    have hε_sq : ε ^ 2 ≤ δ / ((n + 2 : ℕ) : ℝ) := by
      have hle : ε ≤ Real.sqrt (δ / ((n + 2 : ℕ) : ℝ)) := min_le_right _ _
      have h1 := pow_le_pow_left₀ hε_pos.le hle 2
      rwa [Real.sq_sqrt (div_nonneg hδ.le hN_pos.le)] at h1
    have hterm : ((n + 2 : ℕ) : ℝ) * ε ^ 2 / 2 ≤ δ := by
      have h1 := mul_le_mul_of_nonneg_left hε_sq hN_pos.le
      rw [mul_div_cancel₀ _ hN_pos.ne'] at h1
      linarith
    exact (h_eps hε_pos hεa).trans (by linarith)
  have hf'_le : ∀ {s : ℝ}, 0 < s → f' s ≤ lam0 * f s := fun hs =>
    (div_le_iff₀ (hf_pos hs)).mp (hlogf'_le hs)
  -- Step 7: Single-point closure using `q(Ψ - u s) = q(Ψ) + 2 f'(s) - f'(2s) ≤ q(Ψ) + f'(s)`!
  have hpoint_lower : ∀ {s : ℝ}, 0 < s →
      -lam0 * f s - shift n (-a) * mass (fun y => Ψ y - u s y) ≤ (yangSesq a Ψ (partialAt Ψ) Ψ (partialAt Ψ)).re := by
    intro s hs
    have hms := yangHeatScalar_integrable_and_memLp ha hs hΨc hΨk
    have hus_bd : ∃ M ≥ 0, ∀ y, ‖u s y‖ ≤ M := by
      obtain ⟨Ks, hKs_nn, hKs⟩ := yangHeatScalar_all_gaussian_decay ha hs le_rfl hΨc hΨk
      refine ⟨Ks, hKs_nn, fun y => (hKs s le_rfl le_rfl y).1.trans ?_⟩
      have he1 : Real.exp (-(∑ j, (y j) ^ 2) / (4 * s)) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        rw [neg_div]
        exact neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) hs.le))
      calc Ks * Real.exp (-(∑ j, (y j) ^ 2) / (4 * s)) ≤ Ks * 1 := mul_le_mul_of_nonneg_left he1 hKs_nn
        _ = Ks := mul_one Ks
    -- `Re (yangSesq a Ψ (∇Ψ) (u s) (du s)) = -f' s`
    have hcross : (yangSesq a Ψ (partialAt Ψ) (u s) (du s)).re = -f' s := by
      have hwh := weak_heat_equation ha hs hΨc hΨk hΨc hΨ_bd hΨ_mem hgradΨ_mem hΨ_deriv
      rw [hf'_eq_init hs, hwh, Complex.neg_re, neg_neg]
    -- `Re (yangSesq a (u s) (du s) (u s) (du s)) = -f' (2 * s)`
    have hself : (yangSesq a (u s) (du s) (u s) (du s)).re = -f' (2 * s) := by
      have hwh := weak_heat_equation ha hs hΨc hΨk
        (yangHeatScalar_continuous_everywhere ha hs hΨc hΨk) hus_bd hms.1.2
        (fun p => (hms.2.2.1 p).2) (fun y p r hr => (hasDerivAt_yangHeatScalar_slice ha hs hΨc hΨk y p hr).1)
      have hconj : (∫ y : Cartesian (n + 2), star (u s y) * dt s y).re =
          (∫ y : Cartesian (n + 2), star (dt s y) * u s y).re := by
        have h1 : starRingEnd ℂ (∫ y, star (u s y) * dt s y) = ∫ y, star (dt s y) * u s y := by
          rw [← integral_conj]
          exact integral_congr_ae (Eventually.of_forall fun y => by simp [mul_comm])
        rw [← h1, Complex.conj_re]
      have h2s : 2 * s = s + s := by ring
      rw [h2s, hf'_eq_add hs hs, ← hconj, hwh, Complex.neg_re, neg_neg]
    have hpol := yangSesq_sub_diag a hgradΨ_mem (fun p => (hms.2.2.1 p).2)
      (fun p _ => memLp_wallPoint_of_continuous_compact hΨc hΨk p)
      (fun p _ => memLp_wallPoint_yangHeatScalar ha hs hΨc hΨk p)
    have hpert := yangSesq_sub_perturb_lower ha hs hΨ hΨk
    have hf'_inc : f' s ≤ f' (2 * s) :=
      hf'_mono hs (show (0 : ℝ) < 2 * s by linarith only [hs]) (show s ≤ 2 * s by linarith only [hs])
    have hf'_bd := hf'_le hs
    dsimp only [u, du] at hcross hself ⊢
    rw [hcross, hself] at hpol
    linarith only [hpol, hpert, hf'_inc, hf'_bd]
  -- Step 8: Send `s ↓ 0`!
  have hmass_diff_lim : Tendsto (fun s : ℝ => mass (fun y => Ψ y - u s y)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_yangHeatScalar_L2 ha hΨc hΨk).congr fun s => ?_
    unfold mass
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [u]
    rw [norm_sub_rev]
  have hlim_lhs : Tendsto (fun s : ℝ => -lam0 * f s - shift n (-a) * mass (fun y => Ψ y - u s y))
      (𝓝[>] 0) (𝓝 (-lam0 * mass Ψ)) := by
    have h1 := hf_lim0.const_mul (-lam0)
    have h2 := hmass_diff_lim.const_mul (shift n (-a))
    have h3 := h1.sub h2
    rw [mul_zero, sub_zero] at h3
    exact h3
  have hfinal : -lam0 * mass Ψ ≤ (yangSesq a Ψ (partialAt Ψ) Ψ (partialAt Ψ)).re :=
    le_of_tendsto hlim_lhs (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hpoint_lower hs)
  rw [yangSesq_re_diag] at hfinal
  simpa only [lam0, neg_mul] using hfinal

/-! ### Part 3: Lifting to `originalEnergy` and `maYangLimit` -/

/-- **Headline Finite-System Theorem (Sharp Attractive Contact Bound)**:
For all `n, M` with `2 * M ≤ n + 2` and all `a ≥ 0`,
  `-(a ^ 2 / 4) * M ≤ originalEnergy n M (-a)`. -/
theorem originalEnergy_attractive_sharp_lower (n M : ℕ) (hM : 2 * M ≤ n + 2)
    {a : ℝ} (ha : 0 ≤ a) :
    -(a ^ 2 / 4) * (M : ℝ) ≤ originalEnergy n M (-a) := by
  let N : ℕ := n + 2
  let J : ℝ := ((n : ℝ) + 2) / 2 - (M : ℝ)
  have hcastN : ((n : ℝ) + 2) = (N : ℝ) := by dsimp [N]; push_cast; ring
  have hne_w : (WeightInfimum.weightQuotients (n := n) J (-a)).Nonempty := by
    obtain ⟨e, ⟨u, ⟨hferm, hspinZ, _⟩, hm, rfl⟩⟩ := quotients_nonempty n M hM (-a)
    exact ⟨rayleigh (-a) u, u, hferm, hspinZ, hm, rfl⟩
  unfold originalEnergy
  rw [WeightInfimum.finite_contact_weight_full_spin_eq n M hM (-a)]
  apply le_csInf hne_w
  rintro e ⟨p, hferm, hspinZ, hm, rfl⟩
  obtain ⟨seq, hseq_mem, _, hseq_pos, hseq_lim⟩ :=
    exists_weightCore_rayleigh_approximation J (-a) hferm hspinZ hm
  refine ge_of_tendsto hseq_lim ?_
  filter_upwards [hseq_pos] with k hkpos
  obtain ⟨f, hd, hc, hpoint, hzero, hseq_eq⟩ := hseq_mem k
  rw [rayleigh_eq_original (-a) (seq k) hkpos, le_div_iff₀ hkpos]
  unfold totalMass states
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases hw : weight σ = J
  · have hdown : downCount σ = M := by
      have h1 := weight_eq_count σ
      have h2 : (N : ℝ) / 2 - (downCount σ : ℝ) = ((n : ℝ) + 2) / 2 - (M : ℝ) := h1.symm.trans hw
      rw [hcastN] at h2
      have h3 : (downCount σ : ℝ) = (M : ℝ) := by linarith
      exact_mod_cast h3
    have hmin : minorityCount σ = M := by
      rw [minority_eq_down (by rw [hdown]; exact hM), hdown]
    have hanti : blockAntisym σ (f σ) := by
      intro i j hij hσ x
      let τ : Equiv.Perm (Fin N) := Equiv.swap i j
      have hfix : σ ∘ τ.symm = σ := by
        funext r
        rw [Function.comp_apply, Equiv.symm_swap]
        by_cases hr1 : r = i
        · subst hr1; simp [τ, hσ]
        · by_cases hr2 : r = j
          · subst hr2; simp [τ, hσ]
          · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
      have hsgn : exchangeSign τ = -1 := by
        unfold exchangeSign τ
        rw [Equiv.Perm.sign_swap hij]; norm_num
      have h := hpoint τ σ x
      rw [hfix, hsgn, neg_one_smul] at h
      exact h
    have hstate_eq : ‖stateLinear N (seq k σ)‖ ^ 2 = mass (f σ) := by
      rw [hseq_eq, lp_norm_sq_integral]
      unfold mass
      exact integral_congr_ae ((fromSmooth_state_ae (hd σ) (hc σ)).mono
        fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
    have hform_eq : form (-a) (seq k σ).val.1 (fun i => ⇑((seq k σ).val.2.1 i)) =
        kinetic (partialAt (f σ)) +
        (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖f σ x‖ ^ 2) -
        a * (∑ p ∈ pairIndices (Fin N), ∫ w : Cartesian n × ℝ, ‖f σ (wallPoint p w)‖ ^ 2) := by
      unfold form contacts
      rw [CartesianFormComplete.kinetic_graph (seq k σ).val,
        CartesianFormComplete.trap_graph (seq k σ).property]
      unfold kinetic mass
      simp_rw [← traceLinear_norm_sq, hseq_eq]
      have h1 : (∑ i : Fin N, ‖(fromSmooth (hd σ) (hc σ)).val.2.1 i‖ ^ 2) =
          ∑ i : Fin N, ∫ x : Cartesian N, ‖partialAt (f σ) i x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖derivativeLinear i (fromSmooth (hd σ) (hc σ))‖ ^ 2 = _
        rw [lp_norm_sq_integral]
        exact integral_congr_ae ((fromSmooth_derivative_ae (hd σ) (hc σ) i).mono
          fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
      have h2 : (∑ i : Fin N, ‖(fromSmooth (hd σ) (hc σ)).val.2.2 i‖ ^ 2) =
          ∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖f σ x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lp_norm_sq_integral]
        have hmul := (fromSmooth (hd σ) (hc σ)).property.2 i
        have hst := fromSmooth_state_ae (hd σ) (hc σ)
        refine integral_congr_ae ?_
        filter_upwards [hmul, hst] with x hmx hsx
        rw [hmx]
        change ‖x i • ((stateLinear (n + 2)) (fromSmooth (hd σ) (hc σ))) x‖ ^ 2 = _
        rw [hsx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h3 : (∑ p ∈ pairIndices (Fin N), ‖traceLinear p (fromSmooth (hd σ) (hc σ))‖ ^ 2) =
          ∑ p ∈ pairIndices (Fin N), ∫ w : Cartesian n × ℝ, ‖f σ (wallPoint p w)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [lp_norm_sq_integral]
        exact integral_congr_ae ((fromSmooth_trace_eval_ae (hd σ) (hc σ) p hp).mono
          fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
      rw [h1, h2, h3]; ring
    have htrap_nn : 0 ≤ (1 / 2 : ℝ) * (∑ i : Fin N, ∫ x : Cartesian N, (x i) ^ 2 * ‖f σ x‖ ^ 2) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _))
    change -(a ^ 2 / 4) * (M : ℝ) * ‖stateLinear N (seq k σ)‖ ^ 2 ≤ _
    rw [hstate_eq, hform_eq]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, zero_mul, sub_zero]
      linarith [kinetic_nonneg (partialAt (f σ)), htrap_nn]
    · have hsharp := smooth_blockAntisym_sharp_contact_lower ha_pos (hd σ) (hc σ) hanti
      rw [hmin] at hsharp
      linarith
  · have h0 : seq k σ = 0 := by
      rw [hseq_eq]
      exact zero_fromSmooth (hd σ) (hc σ) (hzero σ hw)
    rw [h0]
    change -(a ^ 2 / 4) * (M : ℝ) * ‖stateLinear N (0 : trappedSubmodule N)‖ ^ 2 ≤
      form (-a) (0 : trappedSubmodule N).val.1 (fun i => ⇑((0 : trappedSubmodule N).val.2.1 i))
    rw [map_zero, norm_zero, zero_pow (by norm_num), mul_zero]
    unfold form contacts
    rw [CartesianFormComplete.kinetic_graph (0 : trappedSubmodule N).val,
      CartesianFormComplete.trap_graph (0 : trappedSubmodule N).property]
    have hz1 : ∀ i : Fin N, ‖((0 : trappedSubmodule N).val.2.1 i)‖ ^ 2 = 0 := fun i => by
      change ‖(0 : Ltwo N)‖ ^ 2 = 0; simp
    have hz2 : ∀ i : Fin N, ‖((0 : trappedSubmodule N).val.2.2 i)‖ ^ 2 = 0 := fun i => by
      change ‖(0 : Ltwo N)‖ ^ 2 = 0; simp
    have hz3 : ∀ p : Pair n, pairContact (0 : trappedSubmodule N).val.1
        (fun i => ⇑((0 : trappedSubmodule N).val.2.1 i)) p = 0 := fun p => by
      rw [← traceLinear_norm_sq p (0 : trappedSubmodule N), map_zero, norm_zero, zero_pow (by norm_num)]
    rw [Finset.sum_eq_zero (fun p _ => hz3 p)]
    simp [hz1, hz2]

/-- Scaled finite-system sharp attractive contact bound:
`-(a ^ 2 / 4) * (M / (n + 2)) ≤ originalEnergy n M (-a * √(n + 2)) / (n + 2)^2`. -/
theorem originalEnergy_attractive_scaled_lower (n M : ℕ) (hM : 2 * M ≤ n + 2)
    {a : ℝ} (ha : 0 ≤ a) :
    -(a ^ 2 / 4) * ((M : ℝ) / ((n + 2 : ℕ) : ℝ)) ≤
      originalEnergy n M (-a * Real.sqrt (n + 2 : ℝ)) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hcast : ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
  have h1 := originalEnergy_attractive_sharp_lower n M hM (a := a * Real.sqrt (n + 2 : ℝ)) (by positivity)
  rw [le_div_iff₀ (sq_pos_of_pos hN_pos)]
  have hsq : (a * Real.sqrt (n + 2 : ℝ)) ^ 2 = a ^ 2 * ((n + 2 : ℕ) : ℝ) := by
    rw [mul_pow, hcast, Real.sq_sqrt hN_pos.le]
  rw [hsq] at h1
  have hneg_c : -a * Real.sqrt (n + 2 : ℝ) = -(a * Real.sqrt (n + 2 : ℝ)) := by ring
  rw [hneg_c]
  calc -(a ^ 2 / 4) * ((M : ℝ) / ((n + 2 : ℕ) : ℝ)) * ((n + 2 : ℕ) : ℝ) ^ 2
      = -(a ^ 2 * ((n + 2 : ℕ) : ℝ) / 4) * (M : ℝ) := by field_simp [hN_pos.ne']; ring
    _ ≤ originalEnergy n M (-(a * Real.sqrt (n + 2 : ℝ))) := h1

/-- Sharp limiting attractive lower bound for all `a ≥ 0` and `b ∈ [0, 1/2]`:
`-(a ^ 2 / 4) * (1 / 2 - b) ≤ maYangLimit b (-a)`. -/
theorem maYangLimit_attractive_sharp_lower {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    -(a ^ 2 / 4) * (1 / 2 - b) ≤ maYangLimit b (-a) := by
  obtain ⟨n, M, hA, hN, hb⟩ := exists_admissible_sequence hb0 hb1
  have hlim := tendsto_originalEnergy_scaled (-a) b hb0 hb1 n M hA hN hb
  have hMN : Tendsto (fun k => (M k : ℝ) / ((n k + 2 : ℕ) : ℝ)) atTop (𝓝 (1 / 2 - b)) := by
    have heq : ∀ k, (M k : ℝ) / ((n k + 2 : ℕ) : ℝ) = 1 / 2 - spinFraction (n k) (M k) := fun k => by
      unfold spinFraction
      have hpos : (0 : ℝ) < ((n k + 2 : ℕ) : ℝ) := by positivity
      have hcast : ((n k : ℝ) + 2) = ((n k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; field_simp [hpos.ne']; ring
    simp_rw [heq]
    exact tendsto_const_nhds.sub hb
  have hlhs_lim : Tendsto (fun k => -(a ^ 2 / 4) * ((M k : ℝ) / ((n k + 2 : ℕ) : ℝ)))
      atTop (𝓝 (-(a ^ 2 / 4) * (1 / 2 - b))) :=
    hMN.const_mul _
  refine le_of_tendsto_of_tendsto hlhs_lim hlim (Eventually.of_forall fun k => ?_)
  exact originalEnergy_attractive_scaled_lower (n k) (M k) (hA k) ha

/-- **Strong-attraction endpoint with uniform bounded remainder**:
`∃ C ≥ 0, ∀ a ≥ 1, ∀ b ∈ [0, 1/2], 0 ≤ maYangLimit b (-a) + (a^2/4)*(1/2 - b) ≤ C`. -/
theorem maYangLimit_attractive_bounded_remainder :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 1 ≤ a → ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 →
      0 ≤ maYangLimit b (-a) + (a ^ 2 / 4) * (1 / 2 - b) ∧
      maYangLimit b (-a) + (a ^ 2 / 4) * (1 / 2 - b) ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := maYangLimit_attractive_upper
  refine ⟨C, hC_nn, fun a ha1 b hb0 hb1 => ?_⟩
  have hlo := maYangLimit_attractive_sharp_lower (by linarith : 0 ≤ a) hb0 hb1
  have hhi := hC a ha1 b hb0 hb1
  exact ⟨by linarith, by linarith⟩

/-- **Strong-attraction asymptotic slope**: for every `b ∈ [0, 1/2]`,
`lim_{a → +∞} maYangLimit b (-a) / a² = -(1 / 2 - b) / 4`. -/
theorem tendsto_maYangLimit_attractive_div_sq {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    Tendsto (fun a : ℝ => maYangLimit b (-a) / a ^ 2) atTop (𝓝 (-((1 / 2 - b) / 4))) := by
  obtain ⟨C, _, hC⟩ := maYangLimit_attractive_bounded_remainder
  have hhi_lim : Tendsto (fun a : ℝ => -((1 / 2 - b) / 4) + C / a ^ 2) atTop (𝓝 (-((1 / 2 - b) / 4))) := by
    have h1 : Tendsto (fun a : ℝ => C / a ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num))
    simpa using tendsto_const_nhds.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha1
    have ha_pos : 0 < a := by linarith
    have h1 := (hC a ha1 b hb0 hb1).1
    rw [le_div_iff₀ (sq_pos_of_pos ha_pos)]
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha1
    have ha_pos : 0 < a := by linarith
    have h2 := (hC a ha1 b hb0 hb1).2
    rw [div_le_iff₀ (sq_pos_of_pos ha_pos)]
    have hrew : (-((1 / 2 - b) / 4) + C / a ^ 2) * a ^ 2 = -(a ^ 2 / 4) * (1 / 2 - b) + C := by
      field_simp [ha_pos.ne']; ring
    rw [hrew]; linarith

end MaYang.YangSharpContact
