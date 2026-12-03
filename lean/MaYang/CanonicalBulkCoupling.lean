import MaYang.CanonicalBulkFiniteLower

/-! Quantitative dependence on signed coupling for physical homogeneous boxes.
The proof controls the contact quotient of variational tests by comparing
at one strictly lower coupling and invoking the actual stability bound. -/
open Filter Set
open scoped Topology ContDiff BigOperators
namespace MaYang.CanonicalBulkCoupling
open ManyBodyCoordinates PhysicalSpin TrappedGraphLinear SmoothTrappedTrial CanonicalTensorEnergy
  CanonicalHomogeneousGraph CanonicalHomogeneousDirichlet CanonicalBulkMinority
  CanonicalVacuumBulk CanonicalBulkPadding CanonicalBulkInterior CanonicalClosedQuadrantBulk
  CanonicalBulkUniform CanonicalBulkConvexity
variable {d : ℕ}

noncomputable def physicalContact (v : trappedSubmodule d) : ℝ :=
  homogeneous 1 v - homogeneous 0 v

theorem physicalContact_nonneg (v : trappedSubmodule d) : 0 ≤ physicalContact v := by
  unfold physicalContact
  rcases d with _ | _ | d
  · rw [homogeneous_small 1 (by omega),homogeneous_small 0 (by omega),sub_self]
  · rw [homogeneous_small 1 (by omega),homogeneous_small 0 (by omega),sub_self]
  · rw [homogeneous_components,homogeneous_components,one_mul,zero_mul,add_zero,add_sub_cancel_left]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem homogeneous_affine (c c' : ℝ) (v : trappedSubmodule d) :
    homogeneous c' v = homogeneous c v + (c'-c)*physicalContact v := by
  unfold physicalContact
  rcases d with _ | _ | d
  · simp only [homogeneous_small _ (by decide : 0 ≤ 1),sub_self,mul_zero,add_zero]
  · simp only [homogeneous_small _ (by decide : 1 ≤ 1),sub_self,mul_zero,add_zero]
  · simp only [homogeneous_components]
    ring

noncomputable def stabilityCoeff (B : ℝ) : ℝ := (14/3)*(B+1)^2

theorem stabilityCoeff_nonneg (B : ℝ) : 0 ≤ stabilityCoeff B := by
  unfold stabilityCoeff
  positivity

theorem lower_at_reference (B : ℝ) (hB : 0 ≤ B) (x L : ℝ) (hL : 0 < L)
    (σ : Configuration d) :
    -(stabilityCoeff B*(d:ℝ)) ≤ energy x L (-(B+1)) σ := by
  have hm : (minorityCount σ:ℝ) ≤ (d:ℝ) := by
    exact_mod_cast (min_le_left _ _).trans (CanonicalAttractiveBulkRay.downCount_le σ)
  have hb := energy_attractive_lower_count x L (B+1) hL (by linarith) σ
  exact (neg_le_neg (mul_le_mul_of_nonneg_left hm (stabilityCoeff_nonneg B))).trans hb

set_option maxHeartbeats 1200000 in
theorem energy_secant (B : ℝ) (hB : 0 ≤ B) (x L : ℝ) (hL : 0 < L)
    (σ : Configuration d) {c c' : ℝ} (hc : -B ≤ c) (hcc : c ≤ c') :
    energy x L c' σ ≤ energy x L c σ +
      (c'-c)*(energy x L c σ + stabilityCoeff B*(d:ℝ)) := by
  let K := stabilityCoeff B*(d:ℝ)
  let δ := c'-c
  have hδ : 0 ≤ δ := sub_nonneg.mpr hcc
  have hδ1 : 0 < 1+δ := by linarith
  have hE : (energy x L c' σ - δ*K)/(1+δ) ≤ energy x L c σ := by
    apply le_csInf (values_nonempty x L c hL σ)
    rintro uE ⟨u,hd,hu,hi,hs,hm,rfl⟩
    let v := fromSmooth hd hu
    let M := ‖stateLinear d v‖^2
    let A := homogeneous c v / M
    let a := -(B+1)
    let T := physicalContact v / M
    have hT : 0 ≤ T := div_nonneg (physicalContact_nonneg v) hm.le
    have haM : 1 ≤ c-a := by dsimp [a]; linarith
    have ha : -K ≤ homogeneous a v / M := by
      apply (lower_at_reference B hB x L hL σ).trans
      exact csInf_le (values_bddBelow x L a hL σ)
        (show homogeneous a v/M ∈ values x L a σ from ⟨u,hd,hu,hi,hs,hm,rfl⟩)
    have hshift (b : ℝ) : homogeneous b v / M = A + (b-c)*T := by
      rw [homogeneous_affine c b,add_div,mul_div_assoc]
    have hTbound : T ≤ A+K := by
      rw [hshift a] at ha
      have hmul := mul_le_mul_of_nonneg_right haM hT
      linarith
    have hr := csInf_le (values_bddBelow x L c' hL σ)
      (show homogeneous c' v/M ∈ values x L c' σ from ⟨u,hd,hu,hi,hs,hm,rfl⟩)
    rw [hshift c'] at hr
    have hh := hr.trans (add_le_add_left (mul_le_mul_of_nonneg_left hTbound hδ) A)
    apply (div_le_iff₀ hδ1).2
    change energy x L c' σ - δ*K ≤ A*(1+δ)
    change energy x L c' σ ≤ A + δ*(A+K) at hh
    linarith only [hh]
  have h := (div_le_iff₀ hδ1).mp hE
  change energy x L c' σ ≤ energy x L c σ +
      δ*(energy x L c σ + K)
  linarith only [h]

noncomputable def couplingSlope (B R : ℝ) : ℝ :=
  paddingConstant*R^3 + stabilityCoeff B*R

theorem couplingSlope_nonneg {B R : ℝ} (hR : 0 ≤ R) : 0 ≤ couplingSlope B R :=
  add_nonneg (mul_nonneg paddingConstant_nonneg (pow_nonneg hR _))
    (mul_nonneg (stabilityCoeff_nonneg B) hR)

theorem normalized_secant (B R : ℝ) (hB : 0 ≤ B) (x L : ℝ) (hL : 0 < L)
    (σ : Configuration d) (hρ : (d:ℝ)/L ≤ R)
    {c c' : ℝ} (hc : -B ≤ c) (hcc : c ≤ c') :
    energy x L c' σ / L - energy x L c σ / L ≤ (c'-c)*couplingSlope B R := by
  have hr := energy_secant B hB x L hL σ hc hcc
  have hb := div_le_div_of_nonneg_right (sub_le_iff_le_add'.2 hr) hL.le
  rw [sub_div,mul_div_assoc,add_div,mul_div_assoc] at hb
  have hU := div_le_div_of_nonneg_right (energy_upper_all_counts x L c hL σ) hL.le
  have he : paddingConstant*(d:ℝ)^3/L^2/L = paddingConstant*((d:ℝ)/L)^3 := by
    field_simp [hL.ne']
    left
    ring
  rw [he] at hU
  have h0 : 0 ≤ (d:ℝ)/L := div_nonneg (Nat.cast_nonneg _) hL.le
  have hup := hU.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hρ 3) paddingConstant_nonneg)
  have hlo := mul_le_mul_of_nonneg_left hρ (stabilityCoeff_nonneg B)
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add hup hlo) (sub_nonneg.mpr hcc))

theorem normalized_coupling_lipschitz (B R : ℝ) (hB : 0 ≤ B) (x L : ℝ) (hL : 0 < L)
    (σ : Configuration d) (hρ : (d:ℝ)/L ≤ R)
    {c c' : ℝ} (hc : -B ≤ c) (hc' : -B ≤ c') :
    dist (energy x L c' σ / L) (energy x L c σ / L) ≤ couplingSlope B R * dist c' c := by
  wlog hcc : c ≤ c' generalizing c c'
  · have h := this hc' hc (le_of_not_ge hcc)
    rwa [dist_comm (energy x L c σ/L),dist_comm c] at h
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hcc),
    abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right (energy_mono_coupling x L hL σ hcc) hL.le)),
    mul_comm (couplingSlope B R)]
  exact normalized_secant B R hB x L hL σ hρ hc hcc

theorem tendsto_quadrantBulk_varying_coupling {D U c : ℝ} (hD : 0 ≤ D) (hU : 0 ≤ U)
    (P : DensityPath D U) (x C : ℕ → ℝ) (hC : Tendsto C atTop (𝓝 c)) :
    Tendsto (fun j => energy (x j) (P.V j) (C j) (P.spin j)/P.V j) atTop
      (𝓝 (quadrantBulk c D U)) := by
  let B : ℝ := |c|+1
  let R : ℝ := D+U+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcc : -B ≤ c := by dsimp [B]; linarith only [neg_abs_le c]
  have hCe : ∀ᶠ j in atTop, -B ≤ C j := by
    refine (hC.eventually (lt_mem_nhds ?_)).mono fun _ h => h.le
    dsimp [B]
    linarith only [neg_abs_le c]
  have hρ : ∀ᶠ j in atTop, (P.N j:ℝ)/P.V j ≤ R := by
    refine ((total_density_limit P).eventually (gt_mem_nhds ?_)).mono fun _ h => h.le
    dsimp [R]
    linarith
  have hV := tendsto_quadrantBulk_translated hD hU P x c
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he := Metric.tendsto_nhds.1 hV (ε/2) (half_pos hε)
  have hh : Tendsto (fun j => couplingSlope B R * dist (C j) c) atTop (𝓝 0) := by
    have ht := (hC.dist (tendsto_const_nhds (x := c))).const_mul (couplingSlope B R)
    simpa only [dist_self,mul_zero] using ht
  filter_upwards [he,hh.eventually (gt_mem_nhds (half_pos hε)),hρ,hCe] with j hj hδ hρj hCj
  have h := normalized_coupling_lipschitz B R hB (x j) (P.V j) (P.volume_pos j)
    (P.spin j) hρj hcc hCj
  exact (dist_triangle _ (energy (x j) (P.V j) c (P.spin j) / P.V j) _).trans_lt
    (by linarith only [h,hδ,hj])

end MaYang.CanonicalBulkCoupling
