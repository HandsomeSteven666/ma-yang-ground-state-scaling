import MaYang.MollifierLtwo
import MaYang.RadialGraph

/-! Strong smooth approximation in the original weak trapped graph. -/
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace MaYang.SmoothGraphCore
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear SmoothTrappedTrial
open PhysicalMollifier MollifierLtwo
variable {N : ℕ}

theorem approximation {p : trappedSubmodule N} {R : ℕ → ℝ}
    (hp : ∀ k, 0 < R k) (hb : ∀ k, R k ≤ 1)
    (ht : Tendsto R atTop (𝓝 0))
    (hs : ∀ k, ContDiff ℝ 1 (smooth (R k) p.val.1))
    (hc : ∀ k, HasCompactSupport (smooth (R k) p.val.1)) :
    Tendsto (fun k => fromSmooth (hs k) (hc k)) atTop (𝓝 p) := by
  apply tendsto_subtype_rng.2
  have hU (k : ℕ) : (fromSmooth (hs k) (hc k)).val.1 =
      smoothLp (R k) (hp k).ne' p.val.1 :=
    Lp.ext ((fromSmooth_state_ae (hs k) (hc k)).trans
      (smoothLp_ae (R k) (hp k).ne' p.val.1).symm)
  have hG (i : Fin N) (k : ℕ) : (fromSmooth (hs k) (hc k)).val.2.1 i =
      smoothLp (R k) (hp k).ne' (p.val.2.1 i) := by
    apply Lp.ext
    filter_upwards [fromSmooth_derivative_ae (hs k) (hc k) i,
      smoothLp_ae (R k) (hp k).ne' (p.val.2.1 i)] with x h1 h2
    exact h1.trans ((smooth_of_weak_partial (hp k).ne' (Lp.memLp _) (p.property.1 i) x).trans h2.symm)
  let err (i : Fin N) (k : ℕ) : Ltwo N :=
    (coordinateError_memLp (hp k) (Lp.memLp p.val.1) i).toLp _
  have hE (i : Fin N) : Tendsto (err i) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he (k : ℕ) : ‖err i k‖ ^ 2 = ∫ x, ‖coordinateError (R k) i p.val.1 x‖ ^ 2 := by
      rw [norm_sq_integral]
      apply integral_congr_ae
      filter_upwards [(coordinateError_memLp (hp k) (Lp.memLp p.val.1) i).coeFn_toLp]
        with x hx
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
    have H : Tendsto (fun k => ‖err i k‖^2) atTop (𝓝 0) := by
      simp_rw [he]
      exact coordinateError_energy_tendsto hp ht (Lp.memLp p.val.1) i
    have S := Real.continuous_sqrt.continuousAt.tendsto.comp H
    change Tendsto (fun k => Real.sqrt (‖err i k‖^2)) atTop (𝓝 (Real.sqrt 0)) at S
    simpa only [sub_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using S
  have he (i : Fin N) (k : ℕ) : (fromSmooth (hs k) (hc k)).val.2.2 i =
       smoothLp (R k) (hp k).ne' (p.val.2.2 i) + err i k := by
    have hm : MemLp (fun x : Cartesian N => x i • p.val.1 x) 2 volume :=
      (Lp.memLp (p.val.2.2 i)).ae_eq (p.property.2 i)
    have H := smooth_congr (R k) (p.property.2 i)
    apply Lp.ext
    filter_upwards [(fromSmooth (hs k) (hc k)).property.2 i,
      fromSmooth_state_ae (hs k) (hc k),
      smoothLp_ae (R k) (hp k).ne' (p.val.2.2 i),
      Lp.coeFn_add (smoothLp (R k) (hp k).ne' (p.val.2.2 i)) (err i k),
      (coordinateError_memLp (hp k) (Lp.memLp p.val.1) i).coeFn_toLp]
      with x h1 h2 h3 h4 h5
    change _ = _ at h1
    rw [h1, h4]
    change _ = smoothLp (R k) (hp k).ne' (p.val.2.2 i) x + err i k x
    change (fromSmooth (hs k) (hc k)).val.1 x = _ at h2
    rw [h2, h3, H]
    exact smooth_coordinate_mul (hp k).ne' (Lp.memLp p.val.1) i hm x |>.trans
      (congrArg (_ + ·) h5.symm)
  have U : Tendsto (fun k => (fromSmooth (hs k) (hc k)).val.1) atTop (𝓝 p.val.1) := by
    simp_rw [hU]
    exact smoothLp_tendsto hp hb ht _
  have G (i : Fin N) : Tendsto (fun k => (fromSmooth (hs k) (hc k)).val.2.1 i)
      atTop (𝓝 (p.val.2.1 i)) := by
    simp_rw [hG]
    exact smoothLp_tendsto hp hb ht _
  have T (i : Fin N) : Tendsto (fun k => (fromSmooth (hs k) (hc k)).val.2.2 i)
      atTop (𝓝 (p.val.2.2 i)) := by
    simp_rw [he]
    simpa only [add_zero] using (smoothLp_tendsto hp hb ht (p.val.2.2 i)).add (hE i)
  exact U.prodMk_nhds ((tendsto_pi_nhds.2 G).prodMk_nhds (tendsto_pi_nhds.2 T))


open PhysicalSpin RadialGraph SlaterCutoff FermionicSector

/-- A purely geometric wall-free test core, without auxiliary bounds on graph data. -/
def smoothWallFree (N : ℕ) : Set (Configuration N → trappedSubmodule N) :=
  {q | ∃ u : Configuration N → Cartesian N → ℂ,
    ∃ hs : ∀ σ, ContDiff ℝ 1 (u σ), ∃ hc : ∀ σ, HasCompactSupport (u σ),
    (∀ σ x, x ∈ tsupport (u σ) → Function.Injective x) ∧
    q = fun σ => fromSmooth (hs σ) (hc σ)}

theorem boundedSeparated_subset_smoothClosure (J : ℝ) :
    boundedSeparated N J ⊆ closure (smoothWallFree N) := by
  intro p hp
  obtain ⟨_, a, ha, K, hK, hS, hW⟩ := hp
  let c : ℝ := min 1 (a/8)
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  let R := fun k => c * (radius k)⁻¹
  have hR (k : ℕ) : 0 < R k := mul_pos hc (inv_pos.mpr (radius_pos k))
  have hInv (k : ℕ) : (radius k)⁻¹ ≤ 1 :=
    le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using radius_inverse_norm k)
  have hRc (k : ℕ) : R k ≤ c := mul_le_of_le_one_right hc.le (hInv k)
  have hR1 (k : ℕ) : R k ≤ 1 := (hRc k).trans (min_le_left ..)
  have hRa (k : ℕ) : 8 * R k ≤ a := by
    have h := (hRc k).trans (show c ≤ a/8 from min_le_right ..)
    linarith
  have ht : Tendsto R atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul radius_inverse_tendsto
  let u (k : ℕ) (σ : Configuration N) := smooth (R k) (p σ).val.1
  have hsep (k : ℕ) (σ : Configuration N) :=
    smooth_separated hK (Lp.memLp (p σ).val.1) (hR k) (hRa k) (hS σ) (hW σ)
  have hs (k : ℕ) (σ : Configuration N) : ContDiff ℝ 1 (u k σ) :=
    (hsep k σ).1.of_le (by norm_num)
  have hcomp (k : ℕ) (σ : Configuration N) : HasCompactSupport (u k σ) :=
    (hsep k σ).2.1
  have hInject (k : ℕ) (σ : Configuration N) (x : Cartesian N)
      (hx : x ∈ tsupport (u k σ)) : Function.Injective x := by
    intro i j h
    by_contra hij
    have hclosed : IsClosed {y : Cartesian N | a/2 ≤ |y j - y i|} :=
      isClosed_le continuous_const (((continuous_apply j).sub (continuous_apply i)).abs)
    have hsub : Function.support (u k σ) ⊆ {y : Cartesian N | a/2 ≤ |y j - y i|} := by
      intro y hy
      change a/2 ≤ |y j - y i|
      by_contra hn
      exact hy ((hsep k σ).2.2 i j hij y (le_of_lt (lt_of_not_ge hn)))
    have hx' := (closure_minimal hsub hclosed) hx
    change a/2 ≤ |x j - x i| at hx'
    rw [h, sub_self, abs_zero] at hx'
    linarith
  apply mem_closure_of_tendsto
    (tendsto_pi_nhds.2 (fun σ => approximation hR hR1 ht (fun k => hs k σ)
      (fun k => hcomp k σ)))
  exact Eventually.of_forall fun k => ⟨u k, hs k, hcomp k, hInject k, rfl⟩

open SpectatorProjection in
theorem zeroContact_mem_closure_smoothWallFree {n : ℕ} (J : ℝ)
    {p : Configuration (n+2) → trappedSubmodule (n+2)} (hp : p ∈ physicalGraph (n+2) J)
    (hz : ∀ σ (i : Fin (n+2)) (j : Fin (n+1)),
      cartesianTrace i j (p σ).val.1
        (fun x => (1/2:ℝ) • ((p σ).val.2.1 i x - (p σ).val.2.1 (i.succAbove j) x))
        =ᵐ[volume] 0) :
    p ∈ closure (smoothWallFree (n+2)) := by
  have H := closure_mono (boundedSeparated_subset_smoothClosure (N:=n+2) J)
    (zeroContact_mem_closure_boundedSeparated J hp hz)
  rwa [closure_closure] at H

end MaYang.SmoothGraphCore
