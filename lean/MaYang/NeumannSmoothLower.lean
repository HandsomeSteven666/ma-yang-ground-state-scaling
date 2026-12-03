import MaYang.NeumannGatedLower
import MaYang.WallGateProduct
import MaYang.SmoothTrappedTrial

/-! Remove the auxiliary collision gate for smooth wall-zero states by the
verified strong cutoff convergence in the actual Cartesian weak graph. -/

open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace MaYang.NeumannSmoothLower
open ManyBodyCoordinates RankShiftSmoothIntegrable NeumannCosineSeed
  NeumannGatedLower SmoothTrappedTrial SpectatorProjection

private theorem norm_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ u, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  simp only [inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]
  apply integral_congr_ae
  filter_upwards with x
  change (↑‖u x‖ ^ 2 : ℂ).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply]

private theorem tendsto_energy_on_smaller_measure {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : ν ≤ μ) {u : ℕ → α → ℂ} {v : α → ℂ}
    (hu : ∀ k, MemLp (u k) 2 μ) (hv : MemLp v 2 μ)
    (hlim : Tendsto (fun k => ∫ x, ‖u k x-v x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖u k x‖^2 ∂ν) atTop (𝓝 (∫ x, ‖v x‖^2 ∂ν)) := by
  let U (k : ℕ) : Lp ℂ 2 ν := ((hu k).mono_measure h).toLp (u k)
  let V : Lp ℂ 2 ν := (hv.mono_measure h).toLp v
  have hU (k : ℕ) : (U k : α → ℂ) =ᵐ[ν] u k := ((hu k).mono_measure h).coeFn_toLp
  have hV : (V : α → ℂ) =ᵐ[ν] v := (hv.mono_measure h).coeFn_toLp
  have he (k : ℕ) : ‖U k - V‖^2 = ∫ x, ‖u k x-v x‖^2 ∂ν := by
    rw [norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U k) V,hU k,hV] with x hx h₁ h₂
    simp only [hx,Pi.sub_apply,h₁,h₂]
  have H : Tendsto (fun k => ‖U k - V‖^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro k; positivity
    · intro k
      change ‖U k-V‖^2 ≤ ∫ x, ‖u k x-v x‖^2 ∂μ
      rw [he]
      exact integral_mono_measure h (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (((hu k).sub hv).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
  have hconv : Tendsto U atTop (𝓝 V) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have H' := Real.continuous_sqrt.continuousAt.tendsto.comp H
    change Tendsto (fun k => Real.sqrt (‖U k-V‖^2)) atTop (𝓝 (Real.sqrt 0)) at H'
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using H'
  have hn (k : ℕ) : ‖U k‖^2 = ∫ x, ‖u k x‖^2 ∂ν := by
    rw [norm_sq_integral]
    exact integral_congr_ae ((hU k).mono (fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx))
  have hnv : ‖V‖^2 = ∫ x, ‖v x‖^2 ∂ν := by
    rw [norm_sq_integral]
    exact integral_congr_ae (hV.mono (fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx))
  have hh : Tendsto (fun k => ‖U k‖^2) atTop (𝓝 (‖V‖^2)) := hconv.norm.pow 2
  simpa only [hn, hnv] using hh

/-- The genuine finite-box hard-core/one-species kinetic bound on smooth
wavefunctions. Compactness of the ambient support does not impose a boundary
condition at either face of the box. -/
theorem smooth_kinetic_lower {n : ℕ} {L : ℝ} (hL : 0 < L)
    {u : Cartesian (n+2) → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hwalls : ∀ (i j : Fin (n+2)), i ≠ j → ∀ x, x i = x j → u x = 0) :
    NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) (n+2) *
      (∫ x, ‖u x‖^2 ∂boxVolume L (n+2)) ≤
      (1/2:ℝ) * (∑ i, ∫ x, ‖partialAt u i x‖^2 ∂boxVolume L (n+2)) := by
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v (k : ℕ) (x : Cartesian (n+2)) := WallGate.allWalls (a k) x • u x
  let g (i : Fin (n+2)) := partialAt u i
  let d (k : ℕ) (i : Fin (n+2)) :=
    WallGate.gatedSlope (a k) u (g i) (Pi.single i 1)
  have hlp : MemLp u 2 volume := compactMemLp hu.continuous hc
  have hg (i : Fin (n+2)) : MemLp (g i) 2 volume :=
    compactMemLp ((ContinuousLinearMap.apply ℝ ℂ _).continuous.comp
      (hu.continuous_fderiv (by norm_num))) (hc.fderiv_apply ℝ _)
  have hweak (i : Fin (n+2)) := smoothWeak hu hc (Pi.single i 1)
  have hz (i : Fin (n+2)) (j : Fin (n+1)) :
      cartesianTrace i j u (fun x => (1/2:ℝ) • (g i x-g (i.succAbove j) x)) =ᵐ[volume] 0 := by
    have hD : (fun x => (1/2:ℝ) • (g i x-g (i.succAbove j) x)) =
        (fun x => fderiv ℝ u x (relativeDirection i j)) := by
      funext x
      simp [g, partialAt, relativeDirection, map_sub, map_smul]
    rw [hD]
    filter_upwards with w
    change cartesianTrace i j u (fun x => fderiv ℝ u x (relativeDirection i j)) w = 0
    rw [cartesianTrace_eq_eval_core _ _ hu hc]
    apply hwalls _ _ (Fin.succAbove_ne i j).symm
    rw [fromRelative_first, fromRelative_second]
    simp
  have hmu : boxVolume L (n+2) ≤ volume := by rw [boxVolume_eq_restrict]; exact Measure.restrict_le_self
  have hd (k : ℕ) (i : Fin (n+2)) : partialAt (v k) i = d k i := by
    funext x
    change fderiv ℝ (fun z => WallGate.allWalls (a k) z • u z) x (Pi.single i 1) = _
    rw [((WallGate.allWalls_contDiff (a k)).differentiable le_rfl x |>.hasFDerivAt.smul
      (hu.differentiable le_rfl x).hasFDerivAt).fderiv]
    simp [d,WallGate.gatedSlope,g,partialAt,add_comm]
  have hlm : Tendsto (fun k => ∫ x, ‖v k x‖^2 ∂boxVolume L (n+2)) atTop
      (𝓝 (∫ x, ‖u x‖^2 ∂boxVolume L (n+2))) :=
    tendsto_energy_on_smaller_measure hmu (fun k => WallGate.allWalls_memLp (a k) hlp) hlp
      (by simpa only [v,sub_smul,one_smul] using WallGate.allWalls_old_energy_tendsto hlp ha ht)
  have hlk (i : Fin (n+2)) :
      Tendsto (fun k => ∫ x, ‖partialAt (v k) i x‖^2 ∂boxVolume L (n+2)) atTop
        (𝓝 (∫ x, ‖partialAt u i x‖^2 ∂boxVolume L (n+2))) := by
    simp only [hd]
    exact tendsto_energy_on_smaller_measure hmu
      (fun k => WallGate.gatedSlope_memLp (a k) (ha k) (Pi.single i 1) hlp (hg i))
      (hg i) (WallGate.gatedSlope_energy_tendsto hlp hg hweak hz ha ht i)
  apply le_of_tendsto_of_tendsto (hlm.const_mul _)
    ((tendsto_finset_sum Finset.univ (fun i _ => hlk i)).const_mul (1/2:ℝ))
  apply Filter.Eventually.of_forall
  intro k
  apply gated_kinetic_lower hL ((WallGate.allWalls_contDiff (a k)).smul hu)
  intro x hbox hseed
  classical
  have H : ¬Function.Injective x := fun h => seed_ne_zero hL x hbox h hseed
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp H
  have c : Continuous (fun z : Cartesian (n+2) => |z j-z i|) :=
    ((continuous_apply j).sub (continuous_apply i)).abs
  have H' : ∀ᶠ z in 𝓝 x, |z j-z i| < a k := c.continuousAt.eventually
    (Iio_mem_nhds (by simp [he,ha k]))
  exact H'.mono (fun z hz => by simp [v, WallGate.allWalls_eq_zero (ha k) hne hz.le])


/-- Includes the empty and one-occupant boxes, whose free filling cost is zero. -/
theorem smooth_kinetic_lower_all {n : ℕ} {L : ℝ} (hL : 0 < L)
    {u : Cartesian n → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hwalls : ∀ (i j : Fin n), i ≠ j → ∀ x, x i = x j → u x = 0) :
    NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) n *
      (∫ x, ‖u x‖^2 ∂boxVolume L n) ≤
      (1/2:ℝ) * (∑ i, ∫ x, ‖partialAt u i x‖^2 ∂boxVolume L n) := by
  cases n with
  | zero => simp [NeumannGrandPotential.neumannCost]
  | succ n =>
    cases n with
    | zero =>
      simp only [Nat.zero_add, NeumannGrandPotential.neumannCost, Finset.range_one,
        Finset.sum_singleton, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
      exact mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) (Finset.sum_nonneg (fun _ _ =>
        integral_nonneg (fun _ => sq_nonneg _)))
    | succ n => exact smooth_kinetic_lower hL hu hc hwalls

end MaYang.NeumannSmoothLower
