import MaYang.CanonicalBulkMinority

/-! The vacuum-density boundary for the physical homogeneous Dirichlet energy. -/
open Set Filter
open scoped Topology BigOperators

namespace MaYang.CanonicalVacuumBulk
open PhysicalSpin SpinWeights TrappedGraphLinear CanonicalHomogeneousDirichlet
  CanonicalHomogeneousGraph CanonicalRepulsiveBulkRay CanonicalBulkInterior
  CanonicalBulkMinority CanonicalBulkPadding CanonicalBulkRationalRay CanonicalAttractiveBulkRay
variable {d : ℕ}

theorem energy_zero_particles (x L c : ℝ) (hL : 0 < L) (σ : Configuration 0) :
    energy x L c σ = 0 := by
  have hz : ∀ E ∈ values x L c σ, E = 0 := by
    rintro E ⟨u,hd,hc,_,_,_,rfl⟩
    rw [homogeneous_small c (by decide : 0 ≤ 1)]
    simp [kinetic]
  apply le_antisymm
  · obtain ⟨E,hE⟩ := values_nonempty x L c hL σ
    exact (csInf_le (values_bddBelow x L c hL σ) hE).trans (hz E hE).le
  · exact le_csInf (values_nonempty x L c hL σ) fun E hE => (hz E hE).ge

theorem energy_small_nonneg (x L c : ℝ) (hL : 0 < L) (σ : Configuration d)
    (hd' : d ≤ 1) : 0 ≤ energy x L c σ := by
  apply le_csInf (values_nonempty x L c hL σ)
  rintro E ⟨u,hd,hc,_,_,hm,rfl⟩
  rw [homogeneous_small c hd']
  exact div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)) hm.le

theorem energy_attractive_lower_count (x L a : ℝ) (hL : 0 < L) (ha : 0 < a)
    (σ : Configuration d) :
    -((14/3)*a^2*(minorityCount σ:ℝ)) ≤ energy x L (-a) σ := by
  rcases d with _ | _ | n
  · exact (neg_nonpos.mpr (by positivity)).trans (energy_small_nonneg x L (-a) hL σ (by decide))
  · exact (neg_nonpos.mpr (by positivity)).trans (energy_small_nonneg x L (-a) hL σ (by decide))
  · convert attractive_energy_lower x L hL σ ha zero_lt_one le_rfl using 1
    ring

theorem energy_upper_all_counts (x L c : ℝ) (hL : 0 < L) (σ : Configuration d) :
    energy x L c σ ≤ paddingConstant * (d:ℝ)^3 / L^2 := by
  rcases d with _ | n
  · simp [energy_zero_particles x L c hL σ]
  · exact energy_padding_bound _ (Nat.succ_pos _) x L c hL σ

theorem total_density_limit {D U : ℝ} (P : DensityPath D U) :
    Tendsto (fun j => (P.N j:ℝ)/P.V j) atTop (𝓝 (D+U)) := by
  apply (P.down_limit.add P.up_limit).congr
  intro j
  have h : downCount (P.spin j) + upCount (P.spin j) = P.N j := by
    unfold upCount
    have h := downCount_le (P.spin j)
    omega
  rw [← add_div, ← Nat.cast_add, h]

theorem tendsto_vacuum_translated (P : DensityPath 0 0) (x : ℕ → ℝ) (c : ℝ) :
    Tendsto (fun j => energy (x j) (P.V j) c (P.spin j)/P.V j) atTop (𝓝 0) := by
  have hD := total_density_limit P
  rw [add_zero] at hD
  have hU := (hD.pow 3).const_mul paddingConstant
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero] at hU
  have hB (j : ℕ) : energy (x j) (P.V j) c (P.spin j)/P.V j ≤ paddingConstant * ((P.N j:ℝ)/P.V j)^3 := by
    have h := div_le_div_of_nonneg_right
      (energy_upper_all_counts (x j) (P.V j) c (P.volume_pos j) (P.spin j)) (P.volume_pos j).le
    change energy (x j) (P.V j) c (P.spin j)/P.V j ≤ _ at h
    convert h using 1
    field_simp [(P.volume_pos j).ne']
    left; ring
  by_cases hc : 0 ≤ c
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
      (fun j => div_nonneg (energy_nonneg (x j) (P.V j) c (P.volume_pos j) hc (P.spin j))
        (P.volume_pos j).le) hB
  · let a := -c
    have ha : 0 < a := neg_pos.mpr (lt_of_not_ge hc)
    have hca : -a = c := neg_neg _
    have hT := (minority_density_limit P).const_mul (-((14/3)*a^2))
    rw [min_self,mul_zero] at hT
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hT hU _ hB
    intro j
    have h := div_le_div_of_nonneg_right
      (energy_attractive_lower_count (x j) (P.V j) a (P.volume_pos j) ha (P.spin j)) (P.volume_pos j).le
    rw [hca] at h
    change _ ≤ energy (x j) (P.V j) c (P.spin j)/P.V j at h
    convert h using 1
    ring

theorem tendsto_vacuum (P : DensityPath 0 0) (c : ℝ) :
    Tendsto (P.normalized c) atTop (𝓝 0) :=
  tendsto_vacuum_translated P (fun _ => 0) c

end MaYang.CanonicalVacuumBulk
