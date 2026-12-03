import MaYang.HighestProjection
import MaYang.SpinWeightDensity
import MaYang.SlaterCutoff
import MaYang.TrappedCompact
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Positive overlap with a signed nonvanishing reference in the trapped graph. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators InnerProductSpace
namespace MaYang.ProjectionOverlap
open ManyBodyCoordinates PhysicalSpin PhysicalLadderEnergy HighestProjection SpinProjectionLift SameSpinGate
  ModulusBulk CartesianWeakGraph CartesianFormComplete TrappedCompact FermionicSector

variable {N : ℕ}
local notation "X" => Cartesian N
local notation "Rtwo" => Lp ℝ 2 (volume : Measure X)

noncomputable def normProfile (v : Ltwo N) : Rtwo :=
  lipschitzWith_one_norm.compLp norm_zero v

theorem normProfile_ae (v : Ltwo N) :
    (⇑(normProfile v) : X → ℝ) =ᵐ[volume] fun x => ‖v x‖ :=
  lipschitzWith_one_norm.coeFn_compLp norm_zero v

theorem continuous_normProfile : Continuous (normProfile (N := N)) :=
  lipschitzWith_one_norm.continuous_compLp norm_zero

noncomputable def absOverlap (u v : Ltwo N) : ℝ :=
  ⟪normProfile u, normProfile v⟫_ℝ

theorem absOverlap_integrable (u v : Ltwo N) :
    Integrable (fun x : X => ‖u x‖ * ‖v x‖) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (normProfile u) (normProfile v)).congr
  filter_upwards [normProfile_ae u, normProfile_ae v] with x hu hv
  simp [hu,hv,mul_comm]

theorem absOverlap_eq_integral (u v : Ltwo N) :
    absOverlap u v = ∫ x : X, ‖u x‖ * ‖v x‖ := by
  rw [absOverlap,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [normProfile_ae u, normProfile_ae v] with x hu hv
  simp [hu,hv,mul_comm]

theorem absOverlap_nonneg (u v : Ltwo N) : 0 ≤ absOverlap u v := by
  rw [absOverlap_eq_integral]
  exact integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem absOverlap_pos (u v : Ltwo N)
    (hu : ∀ᵐ x : X ∂volume, u x ≠ 0) (hv : v ≠ 0) : 0 < absOverlap u v := by
  apply lt_of_le_of_ne (absOverlap_nonneg u v)
  intro h
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x : X =>
    mul_nonneg (norm_nonneg (u x)) (norm_nonneg (v x))) (absOverlap_integrable u v)).1
      ((absOverlap_eq_integral u v).symm.trans h.symm)
  apply hv
  apply Lp.ext
  filter_upwards [hu,h0,Lp.coeFn_zero ℂ 2 (volume : Measure X)] with x hx he hz
  rw [hz]
  exact norm_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (norm_ne_zero_iff.mpr hx))

theorem continuous_absOverlap_right (u : Ltwo N) : Continuous (absOverlap u) :=
  continuous_const.inner continuous_normProfile

theorem stateInner_eq_integral (u v : Ltwo N) :
    stateInner u v = ∫ x : X, (⟪u x,v x⟫_ℂ).re := by
  change (⟪u,v⟫_ℂ).re = _
  rw [L2.inner_def]
  exact (integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) u v)).symm

theorem seedSign_mul_eq_abs (a : ℝ) : seedSign a * a = |a| := by
  by_cases hp : 0 < a
  · simp [seedSign,hp,abs_of_pos hp]
  by_cases hn : a < 0
  · simp [seedSign,hp,hn,abs_of_neg hn]
  have hz : a = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  simp [hz]

variable {n : ℕ}

theorem signed_stateInner_eq_absOverlap {Φ : Cartesian (n+2) → ℝ}
    {q v u : Ltwo (n+2)}
    (hq : (⇑q : Cartesian (n+2) → ℂ) =ᵐ[volume] fun x => (seedSign (Φ x) * ‖u x‖ : ℝ))
    (hv : (⇑v : Cartesian (n+2) → ℂ) =ᵐ[volume] fun x => (Φ x : ℂ)) :
    stateInner q v = absOverlap v u := by
  rw [stateInner_eq_integral,absOverlap_eq_integral]
  apply integral_congr_ae
  filter_upwards [hq,hv] with x hqx hvx
  rw [hqx,hvx]
  rw [RCLike.inner_apply']
  simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs]
  rw [mul_comm (seedSign (Φ x)) _,mul_assoc,seedSign_mul_eq_abs,mul_comm]

theorem signed_stateInner_eq_own_absOverlap {Φ : Cartesian (n+2) → ℝ}
    {q v u : Ltwo (n+2)}
    (hq : (⇑q : Cartesian (n+2) → ℂ) =ᵐ[volume] fun x => (seedSign (Φ x) * ‖u x‖ : ℝ))
    (hv : (⇑v : Cartesian (n+2) → ℂ) =ᵐ[volume] fun x => (Φ x : ℂ)) :
    stateInner q v = absOverlap v q := by
  rw [stateInner_eq_integral,absOverlap_eq_integral]
  apply integral_congr_ae
  filter_upwards [hq,hv] with x hqx hvx
  rw [hqx,hvx]
  rw [RCLike.inner_apply']
  simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs]
  by_cases hp : 0 < Φ x
  · simp [seedSign,hp,abs_of_pos hp,abs_of_nonneg (norm_nonneg _),mul_comm]
  by_cases hn : Φ x < 0
  · simp [seedSign,hp,hn,abs_of_neg hn,abs_of_nonneg (norm_nonneg _),mul_comm]
  have hz : Φ x = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  simp [hz]

theorem positive_sum_absOverlap {ι : Type*} [Fintype ι] (active : Set ι)
    (v q : ι → Ltwo N) (hoff : ∀ i ∉ active, q i = 0)
    (hv : ∀ i ∈ active, ∀ᵐ x : X ∂volume, v i x ≠ 0)
    (hq : ∃ i, q i ≠ 0) : 0 < ∑ i, absOverlap (v i) (q i) := by
  classical
  obtain ⟨i,hi⟩ := hq
  have ha : i ∈ active := by
    by_contra h
    exact hi (hoff i h)
  exact (absOverlap_pos (v i) (q i) (hv i ha) hi).trans_le
    (Finset.single_le_sum (f := fun j => absOverlap (v j) (q j))
      (fun j _ => absOverlap_nonneg _ _) (Finset.mem_univ i))

theorem exists_positive_overlap_subseq {ι : Type*} [Fintype ι]
    (active : Set ι) (v : ι → Ltwo (n+2)) (p : ℕ → ι → D n)
    (hv : ∀ i ∈ active, ∀ᵐ x : Cartesian (n+2) ∂volume, v i x ≠ 0)
    (hoff : ∀ k i, i ∉ active → p k i = 0)
    (hmass : ∀ k, (∑ i, ‖(p k i).val.1‖^2) = 1)
    (c B : ℝ) (hB : 0 ≤ B) (he : ∀ k i, shifted c (p k i).val ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ k in atTop, ε ≤ ∑ i, absOverlap (v i) (p (φ k) i).val.1 := by
  classical
  have hs (k : ℕ) (i : ι) :
      (1/4 : ℝ) * (∑ j, ‖(p k i).val.2.1 j‖^2) +
      (1/2 : ℝ) * (∑ j, ‖(p k i).val.2.2 j‖^2) + ‖(p k i).val.1‖^2 ≤ B := by
    have h := (CartesianContactSum.shifted_form_bounds (Lp.memLp (p k i).val.1)
      (fun j => Lp.memLp ((p k i).val.2.1 j)) (p k i).property.1 c).1
    change (1/2 : ℝ) * CartesianContactSum.kinetic (fun j => ⇑((p k i).val.2.1 j)) +
      CartesianContactSum.trap (p k i).val.1 + CartesianContactSum.mass (p k i).val.1
      ≤ shifted c (p k i).val at h
    rw [kinetic_graph, trap_graph (p k i).property, mass_lp] at h
    linarith [he k i]
  have hd (k : ℕ) (i : ι) : 0 ≤ ∑ j, ‖(p k i).val.2.1 j‖^2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have ht (k : ℕ) (i : ι) : 0 ≤ ∑ j, ‖(p k i).val.2.2 j‖^2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  obtain ⟨q,φ,hφ,hl⟩ := trapped_spin_subseq (N := n+2)
    (M := Real.sqrt B) (D := 4*B) (T := 2*B)
    (Real.sqrt_nonneg B) (by positivity) p
      (fun k i => (Real.le_sqrt (norm_nonneg _) hB).2 (by linarith [hs k i, hd k i, ht k i]))
      (fun k i => by linarith [hs k i, sq_nonneg ‖(p k i).val.1‖, ht k i])
      (fun k i => by linarith [hs k i, sq_nonneg ‖(p k i).val.1‖, hd k i])
  have hqoff (i : ι) (hi : i ∉ active) : q i = 0 := by
    have hh := (continuous_apply i).continuousAt.tendsto.comp hl
    have H : Tendsto (fun _ : ℕ => (0 : Ltwo (n+2))) atTop (𝓝 (q i)) := by
      convert hh using 1
      funext k
      change (0 : Ltwo (n+2)) = (p (φ k) i).val.1
      simp [hoff _ _ hi]
    exact tendsto_nhds_unique H tendsto_const_nhds
  have hsum : (∑ i, ‖q i‖^2) = 1 := by
    have hc : Continuous (fun f : ι → Ltwo (n+2) => ∑ i, ‖f i‖^2) :=
      continuous_finset_sum _ fun i _ => ((continuous_apply i).norm).pow 2
    have hh := hc.continuousAt.tendsto.comp hl
    have heq : (fun k : ℕ => ∑ i, ‖(p (φ k) i).val.1‖^2) = fun _ => (1 : ℝ) :=
      funext fun k => hmass (φ k)
    change Tendsto (fun k : ℕ => ∑ i, ‖(p (φ k) i).val.1‖^2) atTop (𝓝 (∑ i, ‖q i‖^2)) at hh
    rw [heq] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hqn : ∃ i, q i ≠ 0 := by
    by_cases H : ∃ i, q i ≠ 0
    · exact H
    · exfalso
      have hz (i : ι) : q i = 0 := not_not.mp (fun hi => H ⟨i,hi⟩)
      simp [hz] at hsum
  have hpos := positive_sum_absOverlap active v q hqoff hv hqn
  have hc : Continuous (fun f : ι → Ltwo (n+2) => ∑ i, absOverlap (v i) (f i)) :=
    continuous_finset_sum _ fun i _ => (continuous_absOverlap_right (v i)).comp (continuous_apply i)
  have hh := hc.continuousAt.tendsto.comp hl
  refine ⟨φ,hφ,(∑ i, absOverlap (v i) (q i))/2,by positivity,?_⟩
  exact (hh.eventually (eventually_gt_nhds (by linarith))).mono fun _ h => h.le

theorem stateInner_sq_sum_le (u v : Configuration (n+2) → D n) :
    (∑ σ, stateInner (states u σ) (states v σ))^2 ≤ totalMass u * totalMass v := by
  letI : InnerProductSpace ℝ (Ltwo (n+2)) := physicalRealInner (n+2)
  have h₁ : |∑ σ, stateInner (states u σ) (states v σ)| ≤
      ∑ σ, ‖states u σ‖ * ‖states v σ‖ := by
    calc
      _ ≤ ∑ σ, |stateInner (states u σ) (states v σ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun σ _ => by
        exact abs_real_inner_le_norm _ _
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun σ => ‖states u σ‖) (fun σ => ‖states v σ‖)
  calc
    _ = |∑ σ, stateInner (states u σ) (states v σ)|^2 := (sq_abs _).symm
    _ ≤ (∑ σ, ‖states u σ‖ * ‖states v σ‖)^2 :=
      pow_le_pow_left₀ (abs_nonneg _) h₁ _
    _ ≤ _ := h₂

theorem positive_projected_mass {J : ℝ} {v : Configuration (n+2) → D n}
    (hv : states v ∈ highestWeight J) (p : ℕ → Configuration (n+2) → D n)
    (active : Set (Configuration (n+2)))
    (hvn : ∀ σ ∈ active, ∀ᵐ x : Cartesian (n+2) ∂volume, states v σ x ≠ 0)
    (hoff : ∀ k σ, σ ∉ active → p k σ = 0)
    (hmass : ∀ k, totalMass (p k) = 1)
    (hsign : ∀ k σ, stateInner (states (p k) σ) (states v σ) =
      absOverlap (states v σ) (states (p k) σ))
    (c B : ℝ) (hB : 0 ≤ B) (he : ∀ k, shiftedEnergy c (p k) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, η ≤ totalMass (packet J (p (φ k))) := by
  classical
  have hpart (k : ℕ) (σ : Configuration (n+2)) : shifted c (p k σ).val ≤ B :=
    (Finset.single_le_sum (f := fun ρ => shifted c (p k ρ).val)
       (fun ρ _ => shifted_nonneg c (p k ρ).property) (Finset.mem_univ σ)).trans (he k)
  obtain ⟨φ,hφ,ε,hε,hh⟩ := exists_positive_overlap_subseq active (states v) p
    hvn hoff hmass c B hB hpart
  have hV : 0 ≤ totalMass v := Finset.sum_nonneg fun σ _ => sq_nonneg _
  refine ⟨φ,hφ,ε^2/(totalMass v+1),by positivity,?_⟩
  filter_upwards [hh] with k hk
  change ε ≤ ∑ σ, absOverlap (states v σ) (states (p (φ k)) σ) at hk
  have ho : ε ≤ ∑ σ, stateInner (states (packet J (p (φ k))) σ) (states v σ) := by
    rw [packet_overlap J (p (φ k)) hv]
    simpa only [hsign] using hk
  have hs := (pow_le_pow_left₀ hε.le ho 2).trans
    (stateInner_sq_sum_le (packet J (p (φ k))) v)
  apply (div_le_iff₀ (by linarith : 0 < totalMass v+1)).2
  have hp : 0 ≤ totalMass (packet J (p (φ k))) := Finset.sum_nonneg fun σ _ => sq_nonneg _
  nlinarith

theorem approximate_highest_energy_of_signed_sequence {J I : ℝ}
    {v : Configuration (n+2) → D n} (hv : states v ∈ highestWeight J)
    (p : ℕ → Configuration (n+2) → D n) (active : Set (Configuration (n+2)))
    (hvn : ∀ σ ∈ active, ∀ᵐ x : Cartesian (n+2) ∂volume, states v σ x ≠ 0)
    (hoff : ∀ k σ, σ ∉ active → p k σ = 0)
    (hmass : ∀ k, totalMass (p k) = 1)
    (hsign : ∀ k σ, stateInner (states (p k) σ) (states v σ) =
      absOverlap (states v σ) (states (p k) σ))
    (hf : ∀ k, states (p k) ∈ antisymmetric) (hZ : ∀ k, spinZ (states (p k)) = J • states (p k))
    (c B : ℝ) (hB : 0 ≤ B) (he : ∀ k, shiftedEnergy c (p k) ≤ B)
    (hl : Tendsto (fun k => shiftedEnergy c (p k)) atTop (𝓝 I))
    (hbound : ∀ u : Configuration (n+2) → D n, states u ∈ antisymmetric →
      spinZ (states u) = J • states u → 0 < totalMass u →
      I * totalMass u ≤ shiftedEnergy c u) :
    ∀ δ : ℝ, 0 < δ → ∃ u : Configuration (n+2) → D n,
      states u ∈ antisymmetric ∧ states u ∈ highestWeight J ∧ 0 < totalMass u ∧
      shiftedEnergy c u ≤ (I+δ) * totalMass u := by
  classical
  obtain ⟨φ,hφ,η,hη,hηev⟩ := positive_projected_mass hv p active hvn hoff hmass hsign c B hB he
  intro δ hδ
  have hlim := hl.comp hφ.tendsto_atTop
  have hev := hlim.eventually (eventually_lt_nhds (show I < I+δ*η by linarith [mul_pos hδ hη]))
  obtain ⟨k,hk,hk'⟩ := (hηev.and hev).exists
  let u := packet J (p (φ k))
  let w := p (φ k) - u
  have hu : 0 < totalMass u := hη.trans_le hk
  have hw := packet_complement J (hf (φ k)) (hZ (φ k))
  have hwm : 0 ≤ totalMass w := Finset.sum_nonneg fun σ _ => sq_nonneg _
  have hwe : I * totalMass w ≤ shiftedEnergy c w := by
    rcases hwm.eq_or_lt with hz | hp
    · rw [← hz, mul_zero]
      exact Finset.sum_nonneg fun σ _ => shifted_nonneg c (w σ).property
    · exact hbound w hw.1 hw.2 hp
  obtain ⟨hm,he'⟩ := packet_split J c (p (φ k))
  change totalMass (p (φ k)) = totalMass u + totalMass w at hm
  change shiftedEnergy c (p (φ k)) = shiftedEnergy c u + shiftedEnergy c w at he'
  rw [hmass] at hm
  change shiftedEnergy c (p (φ k)) < I+δ*η at hk'
  have heδ := mul_le_mul_of_nonneg_left (show η ≤ totalMass u from hk) hδ.le
  refine ⟨u,packet_fermionic J (hf (φ k)),packet_highest J _,hu,?_⟩
  nlinarith [congrArg (fun z : ℝ => I*z) hm]

open SpinWeightDensity SpinSmoothDensity ModulusSpin SmoothTrappedTrial TrappedGraphLinear

theorem exists_signed_of_weightCore {J : ℝ} {u v : Configuration (n+2) → D n}
    (hu : u ∈ weightCore J) (hm : 0 < totalMass u)
    (Φ : Configuration (n+2) → Cartesian (n+2) → ℝ)
    (hv : ∀ σ, (⇑(states v σ) : Cartesian (n+2) → ℂ) =ᵐ[volume] fun x => (Φ σ x : ℂ))
    (hΦ : ∀ (τ : Equiv.Perm (Fin (n+2))) σ x,
      Φ (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ * Φ σ x)
    (hcΦ : ∀ σ, Continuous (Φ σ))
    (hn : ∀ σ, weight σ = J → ∀ x, Φ σ x = 0 →
      ∃ i j, i ≠ j ∧ σ i = σ j ∧ x i = x j) :
    ∃ q : Configuration (n+2) → D n,
      states q ∈ antisymmetric ∧ spinZ (states q) = J • states q ∧
      (∀ σ, weight σ ≠ J → q σ = 0) ∧ totalMass q = totalMass u ∧
      (∀ σ, stateInner (states q σ) (states v σ) = absOverlap (states v σ) (states q σ)) ∧
      ∀ c, rayleigh c q ≤ rayleigh c u := by
  obtain ⟨f,hd,hc,hf,hzero,rfl⟩ := hu
  let active : Set (Configuration (n+2)) := {σ | weight σ = J}
  have hr (k : ℕ) : 0 < (SlaterCutoff.radius k)⁻¹ :=
    inv_pos.mpr (SlaterCutoff.radius_pos k)
  obtain ⟨q,hq,ha,ho,hcomp⟩ := exists_spin_graph_signed_modulus hr
    SlaterCutoff.radius_inverse_tendsto hr SlaterCutoff.radius_inverse_tendsto active
    hΦ hcΦ hf hd hc hzero hn
  have hM := equal_totalMass _ q (fun σ => (hcomp σ).1)
  refine ⟨q,ha,spinZ_eq_of_zero_off_weight J q ho,ho,hM,?_,fun c => ?_⟩
  · intro σ
    apply signed_stateInner_eq_own_absOverlap (Φ := Φ σ)
      (u := stateLinear (n+2) (fromSmooth (hd σ) (hc σ))) _ (hv σ)
    apply (hq σ).trans
    filter_upwards [fromSmooth_state_ae (hd σ) (hc σ)] with x hx
    change ((seedSign (Φ σ x) * ‖f σ x‖ : ℝ) : ℂ) = _
    rw [hx]
  · exact rayleigh_le_of_components hM hm c (fun σ => (hcomp σ).2.2 c)

end MaYang.ProjectionOverlap
