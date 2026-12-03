import MaYang.CanonicalBulkMinority
import MaYang.NeumannSpinBlocks

/-! The Neumann filling cost is a lower bound for the actual physical
Dirichlet energy, including the dilute-spin bulk boundary. -/
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace MaYang.CanonicalFreeBulkLower
open ManyBodyCoordinates PhysicalSpin TrappedGraphLinear SmoothTrappedTrial
  SpinOrbitComponent CanonicalSmoothScalar CanonicalBoxLowerLift CanonicalBoxScaling CanonicalIntervalMeasures
  CanonicalDirichletWhole CanonicalHomogeneousGraph CanonicalHomogeneousDirichlet
  CanonicalRepulsiveBulkRay CanonicalAttractiveBulkRay CanonicalBulkRationalRay
  CanonicalBulkInterior CanonicalBulkConvexity CanonicalBulkMinority
  NeumannGatedLower NeumannGrandPotential SpinWeights RankShiftSmoothIntegrable
variable {d : ℕ}

theorem boxIntegral_congr_global (L : ℝ) {f g : Cartesian d → ℂ}
    (h : f =ᵐ[volume] g) :
    (∫ x, ‖f x‖^2 ∂boxVolume L d) = boxIntegral 0 L (fun x => ‖g x‖^2) := by
  rw [boxVolume_eq_restrict]
  have hr : f =ᵐ[(volume : Measure (Cartesian d)).restrict (intervalBox (fun _ : Fin d => Icc 0 L))] g :=
    ae_mono Measure.restrict_le_self h
  unfold boxIntegral
  rw [zero_add]
  apply integral_congr_ae
  exact hr.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h

set_option maxHeartbeats 1500000 in
theorem kinetic_neumann_lower {u : Cartesian d → ℂ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (σ : Configuration d)
    (hs : blockAntisym σ u) (L : ℝ) (hL : 0 < L)
    (hi : tsupport u ⊆ intervalBox (fun _ : Fin d => Icc 0 L)) :
    (neumannCost (boxCoeff L) (downCount σ) + neumannCost (boxCoeff L) (upCount σ)) *
        ‖stateLinear d (fromSmooth hd hc)‖^2 ≤ kinetic (fromSmooth hd hc) := by
  let v := fromSmooth hd hc
  have hsc := fromSmooth_scalarSector hd hc hs
  have hh := NeumannSpinBlocks.spin_component_lower hL (extend_fermionic hsc) σ
  rw [extend_base hsc] at hh
  change (neumannCost (boxCoeff L) (d-downCount σ) + neumannCost (boxCoeff L) (downCount σ)) *
      NeumannGraphLower.boxMass L (stateLinear d v) ≤
      (1/2:ℝ)*∑ i : Fin d, NeumannGraphLower.boxMass L (derivativeLinear i v) at hh
  have hm : NeumannGraphLower.boxMass L (stateLinear d v) =
      CanonicalBoxScaling.boxMass 0 L u := by
    apply boxIntegral_congr_global
    exact fromSmooth_state_ae hd hc
  have hk (i : Fin d) : NeumannGraphLower.boxMass L (derivativeLinear i v) =
      boxIntegral 0 L (fun x => ‖partialAt u i x‖^2) := by
    apply boxIntegral_congr_global
    exact fromSmooth_derivative_ae hd hc i
  rw [hm] at hh
  simp_rw [hk] at hh
  change (neumannCost (boxCoeff L) (d-downCount σ) + neumannCost (boxCoeff L) (downCount σ)) *
      CanonicalBoxScaling.boxMass 0 L u ≤ boxKinetic 0 L u at hh
  rw [boxMass_eq_graph hd hc 0 L (by simpa using hi),
    boxKinetic_eq_graph hd hc 0 L (by simpa using hi)] at hh
  simpa only [upCount,add_comm] using hh

theorem homogeneous_zero_eq_kinetic (v : trappedSubmodule d) :
    homogeneous 0 v = kinetic v := by
  rcases d with _ | _ | d
  · exact homogeneous_small 0 (by omega) _
  · exact homogeneous_small 0 (by omega) _
  · rw [homogeneous_components,zero_mul,add_zero]

set_option maxHeartbeats 1000000 in
theorem free_energy_neumann_lower (L : ℝ) (hL : 0 < L) (σ : Configuration d) :
    neumannCost (boxCoeff L) (downCount σ) + neumannCost (boxCoeff L) (upCount σ)
      ≤ energy 0 L 0 σ := by
  apply le_csInf (values_nonempty 0 L 0 hL σ)
  rintro E ⟨u,hd,hc,hi,hs,hm,rfl⟩
  apply (le_div_iff₀ hm).2
  rw [homogeneous_zero_eq_kinetic]
  exact kinetic_neumann_lower hd hc σ hs L hL
    (fun _ hx i hi' => by simpa only [zero_add] using Ioo_subset_Icc_self (hi hx i hi'))

theorem repulsive_energy_neumann_lower (L : ℝ) (hL : 0 < L) (σ : Configuration d)
    {c : ℝ} (hc : 0 ≤ c) :
    neumannCost (boxCoeff L) (downCount σ) + neumannCost (boxCoeff L) (upCount σ)
      ≤ energy 0 L c σ :=
  (free_energy_neumann_lower L hL σ).trans (energy_mono_coupling 0 L hL σ hc)

theorem neumannCost_per_length_tendsto {V : ℕ → ℝ} {N : ℕ → ℕ} {ρ : ℝ}
    (hV : ∀ j, 0 < V j) (hVinf : Tendsto V atTop atTop)
    (hN : Tendsto (fun j => (N j:ℝ)/V j) atTop (𝓝 ρ)) :
    Tendsto (fun j => neumannCost (boxCoeff (V j)) (N j)/V j) atTop
      (𝓝 (Real.pi^2*ρ^3/6)) := by
  have hinv : Tendsto (fun j => (V j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hVinf
  have h₁ := hN.sub hinv
  have h₂ := (hN.const_mul (2:ℝ)).sub hinv
  have h := ((hN.mul h₁).mul h₂).const_mul (Real.pi^2/12)
  convert h using 1
  · funext j
    rw [neumann_box_levels]
    field_simp [(hV j).ne']; ring
  · congr 1
    ring

noncomputable def fermiDensity (D U : ℝ) : ℝ := Real.pi^2*(D^3+U^3)/6

noncomputable def DensityPath.neumannNormalized {D U : ℝ} (P : DensityPath D U) (j : ℕ) : ℝ :=
  (neumannCost (boxCoeff (P.V j)) (downCount (P.spin j)) +
    neumannCost (boxCoeff (P.V j)) (upCount (P.spin j)))/P.V j

theorem tendsto_neumannNormalized {D U : ℝ} (P : DensityPath D U) :
    Tendsto (DensityPath.neumannNormalized P) atTop (𝓝 (fermiDensity D U)) := by
  have hd := neumannCost_per_length_tendsto P.volume_pos P.volume_atTop P.down_limit
  have hu := neumannCost_per_length_tendsto P.volume_pos P.volume_atTop P.up_limit
  convert hd.add hu using 1
  · funext j
    simp [DensityPath.neumannNormalized,add_div]
  · congr 1
    unfold fermiDensity
    ring

theorem neumannNormalized_le {D U : ℝ} (P : DensityPath D U) (j : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    DensityPath.neumannNormalized P j ≤ P.normalized c j :=
  div_le_div_of_nonneg_right
    (repulsive_energy_neumann_lower (P.V j) (P.volume_pos j) (P.spin j) hc) (P.volume_pos j).le

theorem repulsive_limit_lower {D U F c : ℝ} (P : DensityPath D U) (hc : 0 ≤ c)
    (hF : Tendsto (P.normalized c) atTop (𝓝 F)) : fermiDensity D U ≤ F :=
  le_of_tendsto_of_tendsto (tendsto_neumannNormalized P) hF
    (Eventually.of_forall fun j => neumannNormalized_le P j hc)

theorem attractive_dilute_eventually_above {D U a z : ℝ} (P : DensityPath D U)
    (hN : ∀ᶠ j in atTop, 2 ≤ P.N j) (ha : 0 < a) (hm : min D U = 0)
    (hz : z < fermiDensity D U) :
    ∀ᶠ j in atTop, z < P.normalized (-a) j := by
  let F := fermiDensity D U
  let θ : ℝ := min (1/2) ((F-z)/(2*(|F|+1)))
  have hA : 0 < |F|+1 := by positivity
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos (sub_pos.mpr hz) (by positivity))
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hθ2 : θ ≤ (F-z)/(2*(|F|+1)) := min_le_right _ _
  have hθ3 := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hA)).mp hθ2
  have hθF := mul_le_mul_of_nonneg_left (le_abs_self F) hθ.le
  have hzF : z < (1-θ)*F := by
    change z < F at hz
    nlinarith only [hθ3,hθF,hθ.le,hz]
  have hlim := ((tendsto_neumannNormalized P).const_mul (1-θ)).sub
    ((minority_density_limit P).const_mul ((14/3)*a^2/θ))
  rw [hm,mul_zero,sub_zero] at hlim
  refine ((hlim.eventually (lt_mem_nhds hzF)).and hN).mono ?_
  intro j hj
  have hl := normalized_attractive_lower P j hj.2 ha hθ hθ1
  exact hj.1.trans_le ((sub_le_sub_right
    (mul_le_mul_of_nonneg_left (neumannNormalized_le P j (le_refl 0))
      (sub_nonneg.mpr hθ1)) _).trans hl)

theorem attractive_dilute_limit_lower {D U F a : ℝ} (P : DensityPath D U)
    (hN : ∀ᶠ j in atTop, 2 ≤ P.N j) (ha : 0 < a) (hm : min D U = 0)
    (hF : Tendsto (P.normalized (-a)) atTop (𝓝 F)) : fermiDensity D U ≤ F := by
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  exact ge_of_tendsto hF ((attractive_dilute_eventually_above P hN ha hm hz).mono
    fun _ hj => hj.le)

end MaYang.CanonicalFreeBulkLower
