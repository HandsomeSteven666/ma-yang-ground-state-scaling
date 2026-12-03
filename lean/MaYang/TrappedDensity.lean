import MaYang.SmoothGraphCore

/-! Compact smooth packets are dense in the whole weak trapped graph. -/
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace MaYang.TrappedDensity
open ManyBodyCoordinates TrappedGraphLinear SmoothTrappedTrial
open PhysicalMollifier RadialGraph SlaterCutoff SmoothGraphCore
variable {N : ℕ}

def smoothCore (N : ℕ) : Set (trappedSubmodule N) :=
  {p | ∃ u : Cartesian N → ℂ, ∃ hu : ContDiff ℝ 1 u, ∃ hc : HasCompactSupport u,
    p = fromSmooth hu hc}

theorem smooth_compact_of_ae {K : Set (Cartesian N)} (hK : IsCompact K)
    {R : ℝ} (hR : R ≠ 0) {u : Cartesian N → ℂ}
    (hk : ∀ᵐ x ∂(volume : Measure (Cartesian N)), x ∉ K → u x = 0) :
    HasCompactSupport (smooth R u) := by
  classical
  let v := K.indicator u
  have he : u =ᵐ[volume] v := by
    filter_upwards [hk] with x hx
    by_cases h : x ∈ K
    · exact (indicator_of_mem h u).symm
    · rw [hx h]
      exact (indicator_of_not_mem h u).symm
  rw [smooth_congr R he]
  apply smooth_compact hR
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra h
  exact hx (indicator_of_not_mem h u)

theorem compactGraph_mem_closure {p : trappedSubmodule N} {K : Set (Cartesian N)}
    (hK : IsCompact K)
    (hk : ∀ᵐ x ∂(volume : Measure (Cartesian N)), x ∉ K → p.val.1 x = 0) :
    p ∈ closure (smoothCore N) := by
  let R := fun k => (radius k)⁻¹
  have hp (k : ℕ) : 0 < R k := inv_pos.mpr (radius_pos k)
  have hb (k : ℕ) : R k ≤ 1 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using radius_inverse_norm k)
  have hs (k : ℕ) : ContDiff ℝ 1 (smooth (R k) p.val.1) :=
    (smooth_contDiff (hp k).ne' (Lp.memLp p.val.1)).of_le (by norm_num)
  have hc (k : ℕ) : HasCompactSupport (smooth (R k) p.val.1) :=
    smooth_compact_of_ae hK (hp k).ne' hk
  exact mem_closure_of_tendsto (approximation hp hb radius_inverse_tendsto hs hc)
    (Eventually.of_forall fun k => ⟨_,hs k,hc k,rfl⟩)

theorem smoothCore_dense : Dense (smoothCore N) := by
  intro p
  have H := mem_closure_of_tendsto
    (truncate_tendsto p radius_inverse_norm radius_inverse_tendsto)
    (Eventually.of_forall fun k => by
      obtain ⟨K,hK,hk⟩ := truncate_compact_state (radius k) (radius_pos k).ne' p
      exact compactGraph_mem_closure hK hk)
  rwa [closure_closure] at H

end MaYang.TrappedDensity
