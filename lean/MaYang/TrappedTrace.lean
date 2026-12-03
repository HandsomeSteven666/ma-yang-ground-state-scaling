import MaYang.TrappedHilbert
import MaYang.RepulsivePenalty
import MaYang.MollifierLtwo

/-! The trace of each actual coincidence plane is bounded on the original
trapped graph and therefore survives the Hilbert convex-tail passage. -/

open MeasureTheory Filter
open scoped Topology
namespace MaYang.TrappedTrace
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear CartesianContactSum
open CartesianTraceLinear SpectatorProjection MollifierLtwo
variable {n : ℕ}

theorem secondIndex_of_ne {p : Pair n} (hp : p.2 ≠ p.1) :
    p.1.succAbove (secondIndex p) = p.2 := by
  unfold secondIndex
  rw [dif_pos hp]
  exact Classical.choose_spec (Fin.exists_succAbove_eq hp)

private theorem norm_state_le (u : trappedSubmodule (n+2)) : ‖u.val.1‖ ≤ ‖u‖ := by
  change ‖u.val.1‖ ≤ max ‖u.val.1‖ ‖u.val.2‖
  exact le_max_left _ _

private theorem norm_derivative_le (u : trappedSubmodule (n+2)) (i : Fin (n+2)) :
    ‖u.val.2.1 i‖ ≤ ‖u‖ := by
  have h1 : ‖u.val.2.1 i‖ ≤ ‖u.val.2.1‖ := norm_le_pi_norm _ _
  have h2 : ‖u.val.2.1‖ ≤ ‖u.val.2‖ := le_max_left _ _
  have h3 : ‖u.val.2‖ ≤ ‖u‖ := le_max_right _ _
  exact h1.trans (h2.trans h3)

theorem traceLinear_norm_le (p : Pair n) (hp : p.2 ≠ p.1)
    (u : trappedSubmodule (n+2)) : ‖traceLinear p u‖ ≤ ‖u‖ := by
  let v : Ltwo (n+2) := (1/2 : ℝ) • (u.val.2.1 p.1 - u.val.2.1 p.2)
  have hV : ‖v‖ ≤ ‖u‖ := by
    dsimp [v]
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    have h := (norm_sub_le (u.val.2.1 p.1) (u.val.2.1 p.2)).trans
      (add_le_add (norm_derivative_le u p.1) (norm_derivative_le u p.2))
    change _ ≤ ‖u.val‖ + ‖u.val‖ at h
    linarith
  have hva : (⇑v : State n) =ᵐ[volume]
      fun x => (1/2 : ℝ) • (u.val.2.1 p.1 x - u.val.2.1 p.2 x) := by
    filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (u.val.2.1 p.1 - u.val.2.1 p.2),
      Lp.coeFn_sub (u.val.2.1 p.1) (u.val.2.1 p.2)] with x hs hd
    change ((1/2 : ℝ) • (u.val.2.1 p.1 - u.val.2.1 p.2)) x = _
    rw [hs, Pi.smul_apply, hd, Pi.sub_apply]
  have hI : mass (fun x => (1/2 : ℝ) • (u.val.2.1 p.1 x - u.val.2.1 p.2 x)) = ‖v‖^2 := by
    rw [norm_sq_integral]
    exact integral_congr_ae (hva.mono (fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx.symm))
  have h := cartesianTrace_from_partials_bound p.1 (secondIndex p)
      (l := 1) zero_lt_one (Lp.memLp u.val.1) (fun k => Lp.memLp (u.val.2.1 k))
      u.property.1
  change (∫ w, ‖cartesianTrace p.1 (secondIndex p) u.val.1
       (fun x => (1/2 : ℝ) • (u.val.2.1 p.1 x -
          u.val.2.1 (p.1.succAbove (secondIndex p)) x)) w‖^2) ≤ _ at h
  rw [secondIndex_of_ne hp] at h
  change pairContact u.val.1 (fun k => ⇑(u.val.2.1 k)) p ≤
    (1/(2*1))*mass (fun x => (1/2 : ℝ) • (u.val.2.1 p.1 x - u.val.2.1 p.2 x)) +
    (1/2)*mass u.val.1 at h
  rw [← traceLinear_norm_sq, hI, show mass u.val.1 = ‖u.val.1‖^2 from (norm_sq_integral _).symm] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hV2 := (sq_le_sq₀ (norm_nonneg v) (norm_nonneg u)).mpr hV
  have hU2 := (sq_le_sq₀ (norm_nonneg u.val.1) (norm_nonneg u)).mpr (norm_state_le u)
  linarith

noncomputable def traceCLM (p : Pair n) (hp : p.2 ≠ p.1) :
    trappedSubmodule (n+2) →L[ℝ] Lp ℂ 2 (volume : Measure (Cartesian n × ℝ)) :=
  (traceLinear p).mkContinuous 1 (fun u => by simpa using traceLinear_norm_le p hp u)

open TrappedHilbert HilbertConvexTail

theorem trace_of_mem_all_tail {σ : Type*} [Fintype σ]
    {x : ℕ → graph (n+2) σ} {z : graph (n+2) σ} (hz : ∀ k, z ∈ closedTail x k)
    (a : σ) (p : Pair n) (hp : p.2 ≠ p.1)
    (ht : Tendsto (fun k => traceLinear p (lowerGraph (x k) a)) atTop (𝓝 0)) :
    traceLinear p (lowerGraph z a) = 0 :=
  image_of_mem_all_tail hz ((traceCLM p hp).comp (lowerCLM (n+2) σ a)) ht

end MaYang.TrappedTrace
