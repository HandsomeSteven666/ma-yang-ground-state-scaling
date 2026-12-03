import MaYang.SlaterCutoff

/-! The actual physical Rayleigh quotient of the contact-zero chamber packets. -/
open MeasureTheory Filter
open scoped BigOperators ContDiff Topology
namespace MaYang.GatedRayleigh
open ManyBodyCoordinates TrappedGraphLinear PhysicalLadderEnergy PhysicalSpin
open CartesianContactSum CartesianFormComplete SlaterGates PacketNorm ChamberIntegral
variable {n : ℕ}

noncomputable def massIntegral (u : Configuration (n+2) → D n) : ℝ :=
  ∫ x, ∑ σ : Configuration (n+2), ‖stateLinear (n+2) (u σ) x‖ ^ 2

noncomputable def kineticIntegral (u : Configuration (n+2) → D n) : ℝ :=
  ∫ x, ∑ σ : Configuration (n+2), ∑ k : Fin (n+2), ‖derivativeLinear k (u σ) x‖ ^ 2

noncomputable def trapIntegral (u : Configuration (n+2) → D n) : ℝ :=
  ∫ x, trapWeight x * ∑ σ : Configuration (n+2), ‖stateLinear (n+2) (u σ) x‖ ^ 2

theorem totalMass_eq_integral (u : Configuration (n+2) → D n) :
    totalMass u = massIntegral u := by
  unfold massIntegral totalMass states
  rw [integral_finset_sum _ (fun σ _ => (Lp.memLp (stateLinear (n+2) (u σ))).integrable_norm_pow
    (by norm_num : 2 ≠ 0))]
  simp_rw [← mass_lp]
  rfl

theorem totalKinetic_eq_integral (u : Configuration (n+2) → D n) :
    (∑ σ, kinetic (fun k => ⇑((u σ).val.2.1 k))) = (1/2:ℝ) * kineticIntegral u := by
  have hi (σ : Configuration (n+2)) (k : Fin (n+2)) :
      Integrable (fun x => ‖derivativeLinear k (u σ) x‖ ^ 2) volume :=
    (Lp.memLp (derivativeLinear k (u σ))).integrable_norm_pow (by norm_num : 2 ≠ 0)
  unfold kineticIntegral kinetic mass
  rw [← Finset.mul_sum, integral_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun k _ => hi σ k))]
  simp_rw [integral_finset_sum _ (fun k _ => hi _ k)]
  rfl

theorem totalTrap_eq_integral (u : Configuration (n+2) → D n) :
    (∑ σ, trap (u σ).val.1) = (1/2:ℝ) * trapIntegral u := by
  classical
  have hsmall (σ : Configuration (n+2)) (k : Fin (n+2)) :
      Integrable (fun x => x k ^ 2 * ‖stateLinear (n+2) (u σ) x‖ ^ 2) volume := by
    refine ((Lp.memLp (multiplierLinear k (u σ))).integrable_norm_pow
      (by norm_num : 2 ≠ 0)).congr ?_
    filter_upwards [(u σ).property.2 k] with x hx
    change multiplierLinear k (u σ) x = x k • stateLinear (n+2) (u σ) x at hx
    rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have mex (x : Cartesian (n+2)) :
      trapWeight x * ∑ σ, ‖stateLinear (n+2) (u σ) x‖ ^ 2 =
      ∑ σ, ∑ k, x k ^ 2 * ‖stateLinear (n+2) (u σ) x‖ ^ 2 := by
    rw [Finset.mul_sum]
    simp only [trapWeight,Finset.sum_mul]
  unfold trapIntegral trap mass
  simp_rw [mex]
  rw [← Finset.mul_sum, integral_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun k _ => hsmall σ k))]
  simp_rw [integral_finset_sum _ (fun k _ => hsmall _ k),norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

theorem rayleigh_eq_integrals_of_trace_zero (c : ℝ) (u : Configuration (n+2) → D n)
    (hm : 0 < totalMass u)
    (hz : ∀ σ p, p ∈ PairAccounting.pairIndices (Fin (n+2)) →
      CartesianTraceLinear.traceLinear p (u σ) = 0) :
    rayleigh c u = ((1/2:ℝ)*kineticIntegral u + (1/2:ℝ)*trapIntegral u) / massIntegral u := by
  have he (σ : Configuration (n+2)) :
      contacts (u σ).val.1 (fun k => ⇑((u σ).val.2.1 k)) = 0 := by
    unfold contacts
    apply Finset.sum_eq_zero
    intro p hp
    rw [← CartesianTraceLinear.traceLinear_norm_sq p (u σ),hz σ p hp,norm_zero]
    norm_num
  rw [rayleigh_eq_original c u hm,totalMass_eq_integral]
  simp only [form,he,mul_zero,add_zero,Finset.sum_add_distrib,totalKinetic_eq_integral,
    totalTrap_eq_integral]


theorem compact_energy_eq_integrals {A : Cartesian (n+2) → ℂ}
    (ha : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    SlaterCutoff.energy A =
      (1/2:ℝ) * (∫ x, ∑ k : Fin (n+2), ‖fderiv ℝ A x (Pi.single k 1)‖ ^ 2) +
      (1/2:ℝ) * (∫ x, trapWeight x * ‖A x‖ ^ 2) := by
  have hi (k : Fin (n+2)) :
      Integrable (fun x => ‖fderiv ℝ A x (Pi.single k 1)‖ ^ 2) volume := by
    have h := (ha.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk
      (continuous_const (y := (Pi.single k 1 : Cartesian (n+2)))))
    exact (h.norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ (Pi.single k 1)).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hj (k : Fin (n+2)) : Integrable (fun x => x k ^ 2 * ‖A x‖ ^ 2) volume :=
    (((continuous_apply k).pow 2).mul (ha.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left
  unfold SlaterCutoff.energy trapWeight
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (fun k _ => hi k),integral_finset_sum _ (fun k _ => hj k),
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

open SlaterCutoff GateLimit

theorem gatedRayleigh_tendsto {cut : Cartesian (n+2) → ℝ}
    (hc : ContDiff ℝ 1 cut) (hcc : HasCompactSupport cut)
    (hs : ∀ τ x, cut (FermionicSector.permCoordinates τ x) = cut x)
    (v : Configuration (n+2) → ℝ) (hv : 0 < ∑ σ, v σ ^ 2)
    (ha : 0 < ∫ x, ‖cutoffSlater cut x‖ ^ 2) (c : ℝ) :
    Tendsto (fun j => rayleigh c (gatedGraph (radius j)⁻¹ hc hcc v)) atTop
      (𝓝 (energy (cutoffSlater cut) / (∫ x, ‖cutoffSlater cut x‖ ^ 2))) ∧
    ∀ᶠ j in atTop, 0 < totalMass (gatedGraph (radius j)⁻¹ hc hcc v) := by
  let U (j : ℕ) := gatedGraph (radius j)⁻¹ hc hcc v
  let s := ∑ σ, v σ ^ 2
  let a := ∫ x, ‖cutoffSlater cut x‖ ^ 2
  have hpos j : 0 < (radius j)⁻¹ := inv_pos.mpr (radius_pos j)
  have hm : Tendsto (fun j => massIntegral (U j)) atTop (𝓝 (s*a)) :=
    gatedGraph_mass_tendsto hc hcc hs v hpos radius_inverse_tendsto
  have hk := gatedGraph_kinetic_tendsto hc hcc hs v hpos radius_inverse_tendsto
  have ht := gatedGraph_trap_tendsto hc hcc hs v hpos radius_inverse_tendsto
  have hpa : 0 < s*a := mul_pos hv ha
  have he := hm.eventually (Ioi_mem_nhds hpa)
  have hpm : ∀ᶠ j in atTop, 0 < totalMass (U j) := by
    filter_upwards [he] with j hj
    rw [totalMass_eq_integral]
    exact hj
  refine ⟨?_, hpm⟩
  have hlim : Tendsto (fun j => ((1/2:ℝ)*kineticIntegral (U j) +
      (1/2:ℝ)*trapIntegral (U j)) / massIntegral (U j)) atTop
      (𝓝 (s*energy (cutoffSlater cut)/(s*a))) := by
    rw [compact_energy_eq_integrals (cutoffSlater_smooth hc)
      (hcc.of_isClosed_subset isClosed_closure cutoff_tsupport)]
    rw [mul_add]
    simp_rw [mul_left_comm s (1/2:ℝ)]
    exact ((tendsto_const_nhds.mul hk).add (tendsto_const_nhds.mul ht)).div hm hpa.ne'
  rw [mul_div_mul_left _ _ hv.ne'] at hlim
  apply Tendsto.congr' _ hlim
  filter_upwards [hpm] with j hj
  symm
  exact rayleigh_eq_integrals_of_trace_zero c (U j) hj
    (fun σ p hp => gatedGraph_contact_zero _ hc hcc v σ p hp)


open SpectatorProjection in
theorem top_zeroContact_lt_oscillator_add (n M : ℕ) (hM : 2*M ≤ n+2)
    (c δ : ℝ) (hδ : 0 < δ) :
    ∃ u : Configuration (n+2) → D n,
      jointSector ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) u ∧
      0 < totalMass u ∧
      (∀ σ (i : Fin (n+2)) (j : Fin (n+1)),
        cartesianTrace i j (u σ).val.1
          (fun x => (1/2:ℝ) • ((u σ).val.2.1 i x - (u σ).val.2.1 (i.succAbove j) x))
          =ᵐ[volume] 0) ∧
      rayleigh c u < (n+2:ℝ)^2/2 + δ := by
  let N := n+2
  let J : ℝ := (n+2:ℝ)/2-M
  let A (k : ℕ) := cutoffSlater (spatial (N := N) (radius k))
  let m (k : ℕ) := ∫ x, ‖A k x‖ ^ 2
  let B : ℝ := (n+2:ℝ)^2/2 + δ
  have hm : Tendsto m atTop (𝓝 1) :=
    cutoff_spatial_mass_tendsto radius_inverse_tendsto
  have hE : Tendsto (fun k => energy (A k)) atTop (𝓝 ((n+2:ℝ)^2/2)) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,N,A] using cutoff_spatial_energy_tendsto
      (N := N) radius_inverse_norm radius_inverse_tendsto
  have hR : Tendsto (fun k => energy (A k) / m k) atTop (𝓝 ((n+2:ℝ)^2/2)) := by
    simpa only [div_one] using hE.div hm one_ne_zero
  have hb : (n+2:ℝ)^2/2 < B := lt_add_of_pos_right _ hδ
  obtain ⟨k,hkm,hkr⟩ := ((hm.eventually (Ioi_mem_nhds zero_lt_one)).and
    (hR.eventually (Iio_mem_nhds hb))).exists
  obtain ⟨v,hv,hv0⟩ := SpinTrial.physical_spin_exists (n+2) M hM
  have hv' : v ∈ highestWeight J := by simpa only [J,Nat.cast_add,Nat.cast_ofNat] using hv
  have hVm : 0 < ∑ σ, v σ ^ 2 := by
    classical
    obtain ⟨σ,hσ⟩ : ∃ σ, v σ ≠ 0 := by
      by_contra! hn
      exact hv0 (funext hn)
    exact (sq_pos_of_ne_zero hσ).trans_le
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ σ))
  let hc := spatial_smooth (N := N) (radius k)
  let hcc := spatial_compact (N := N) (radius_pos k).ne'
  let U (j : ℕ) := gatedGraph (radius j)⁻¹ hc hcc v
  obtain ⟨ht, hp⟩ := gatedRayleigh_tendsto hc hcc (spatial_permute (radius k)) v hVm hkm c
  obtain ⟨j,hpj,hrj⟩ := (hp.and (ht.eventually (Iio_mem_nhds hkr))).exists
  refine ⟨U j, ?_, hpj, gatedGraph_ordered_trace_zero _ hc hcc v, hrj⟩
  exact (PhysicalSpinDecomposition.top_sector_iff J (U j)).2
    ⟨gatedGraph_fermionic _ hc hcc v,gatedGraph_highest _ J hc hcc v hv'⟩

theorem top_quotient_lt_oscillator_add (n M : ℕ) (hM : 2*M ≤ n+2)
    (c δ : ℝ) (hδ : 0 < δ) :
    ∃ e ∈ quotients (n := n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c,
      e < (n+2:ℝ)^2/2 + δ := by
  obtain ⟨u,hu,hm,_,hE⟩ := top_zeroContact_lt_oscillator_add n M hM c δ hδ
  exact ⟨rayleigh c u, ⟨u,hu,hm,rfl⟩, hE⟩

theorem top_infimum_le_oscillator (n M : ℕ) (hM : 2*M ≤ n+2) (c : ℝ) :
    sInf (quotients (n := n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c) ≤ (n+2:ℝ)^2/2 := by
  let Q := quotients (n := n) ((n+2:ℝ)/2-M) ((n+2:ℝ)/2-M) c
  have hQ : BddBelow Q := by
    use -(CartesianContactSum.shift n c + 1)
    rintro e ⟨u,_,hm,rfl⟩
    have h : 0 ≤ shiftedEnergy c u := Finset.sum_nonneg fun σ _ =>
      shifted_nonneg c (u σ).property
    have hd := div_nonneg h hm.le
    change -(CartesianContactSum.shift n c + 1) ≤ shiftedEnergy c u / totalMass u -
      (CartesianContactSum.shift n c + 1)
    linarith
  by_contra! h
  obtain ⟨e,he,he'⟩ := top_quotient_lt_oscillator_add n M hM c
    (sInf Q - (n+2:ℝ)^2/2) (sub_pos.mpr h)
  have hh : sInf Q ≤ e := csInf_le hQ he
  linarith

theorem full_spin_infimum_le_oscillator (n M : ℕ) (hM : 2*M ≤ n+2) (c : ℝ) :
    sInf (PhysicalSpinDecomposition.fullQuotients (n := n) ((n+2:ℝ)/2-M) c) ≤
      (n+2:ℝ)^2/2 := by
  rw [ChamberPacket.physical_spin_infima_eq n M c hM]
  exact top_infimum_le_oscillator n M hM c

end MaYang.GatedRayleigh
