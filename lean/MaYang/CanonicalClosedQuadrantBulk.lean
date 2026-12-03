import MaYang.CanonicalPolarizedFiber
import MaYang.CanonicalVacuumBulk

/-! Continuum homogeneous Dirichlet thermodynamic limits on the full
closed quadrant, at each fixed physical coupling. -/
open Filter
open scoped Topology
namespace MaYang.CanonicalClosedQuadrantBulk
open PhysicalSpin SpinWeights CanonicalAttractiveBulkRay CanonicalHomogeneousDirichlet CanonicalBulkInterior
  CanonicalPolarizedBulk CanonicalPolarizedFiber CanonicalBulkRationalRay CanonicalVacuumBulk CanonicalBulkConvexity CanonicalRepulsiveBulkRay
variable {d : ℕ}

theorem energy_flip (x L c : ℝ) (σ : Configuration d) :
    energy x L c (flip σ) = energy x L c σ := by
  unfold energy
  congr 1
  ext E
  constructor <;> rintro ⟨u,hd,hc,hi,hs,hm,hE⟩
  · exact ⟨u,hd,hc,hi,(flip_antisym σ u).1 hs,hm,hE⟩
  · exact ⟨u,hd,hc,hi,(flip_antisym σ u).2 hs,hm,hE⟩

def swapPath {D U : ℝ} (P : DensityPath D U) : DensityPath U D :=
  ⟨P.V,P.volume_pos,P.volume_atTop,P.N,fun j => flip (P.spin j),
    by simpa only [flip_downCount, upCount] using P.up_limit,
    by
      refine P.down_limit.congr fun j => ?_
      unfold upCount
      rw [flip_downCount,Nat.sub_sub_self (downCount_le (P.spin j))]⟩

theorem tendsto_dilute_other {D : ℝ} (P : DensityPath D 0) (hD : 0 < D) (c : ℝ) :
    Tendsto (P.normalized c) atTop (𝓝 (D^3*polarizedConstant)) := by
  apply (tendsto_dilute (swapPath P) hD c).congr
  intro j
  unfold DensityPath.normalized
  simp only [swapPath, energy_flip]

noncomputable def quadrantBulk (c D U : ℝ) : ℝ :=
  if D = 0 then U^3*polarizedConstant else
  if U = 0 then D^3*polarizedConstant else bulk c (D,U)

theorem tendsto_quadrantBulk {D U : ℝ} (hD : 0 ≤ D) (hU : 0 ≤ U) (P : DensityPath D U) (c : ℝ) :
    Tendsto (P.normalized c) atTop (𝓝 (quadrantBulk c D U)) := by
  rcases hD.eq_or_lt with rfl | hD
  · rcases hU.eq_or_lt with rfl | hU
    · simpa [quadrantBulk] using tendsto_vacuum P c
    · simpa only [quadrantBulk, if_pos rfl] using tendsto_dilute P hU c
  · rcases hU.eq_or_lt with rfl | hU
    · simpa only [quadrantBulk, if_neg hD.ne', if_pos rfl] using tendsto_dilute_other P hD c
    · simpa only [quadrantBulk, if_neg hD.ne', if_neg hU.ne'] using tendsto_bulk c D U hD hU P

theorem tendsto_quadrantBulk_translated {D U : ℝ} (hD : 0 ≤ D) (hU : 0 ≤ U)
    (P : DensityPath D U) (a : ℕ → ℝ) (c : ℝ) :
    Tendsto (fun j => energy (a j) (P.V j) c (P.spin j)/P.V j) atTop
      (𝓝 (quadrantBulk c D U)) := by
  by_cases hz : D+U = 0
  · have hD0 : D = 0 := by linarith
    have hU0 : U = 0 := by linarith
    subst D
    subst U
    simpa [quadrantBulk] using tendsto_vacuum_translated P a c
  · apply (tendsto_quadrantBulk hD hU P c).congr'
    have hpos : 0 < D+U := lt_of_le_of_ne (add_nonneg hD hU) (Ne.symm hz)
    have hN := index_atTop_of_ratio P.volume_atTop (total_density_limit P) hpos
    filter_upwards [hN.eventually (eventually_ge_atTop (2:ℕ))] with j hj
    dsimp only [DensityPath.normalized]
    rw [energy_translation 0 (a j) (P.V j) c (P.volume_pos j) hj]

end MaYang.CanonicalClosedQuadrantBulk
