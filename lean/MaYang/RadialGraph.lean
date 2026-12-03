import MaYang.WallGateGraph
import MaYang.SlaterCutoff

/-! Compact radial truncation on the original trapped spin form domain. -/
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace MaYang.RadialGraph
open ManyBodyCoordinates CartesianWeak CartesianWeakGraph CartesianFormComplete
open TrappedGraphLinear FermionicSector PhysicalSpin SlaterCutoff

variable {N : ℕ}

private theorem multiply_memLp {χ : Cartesian N → ℝ} (hc : Continuous χ) {C : ℝ}
    (hb : ∀ x, ‖χ x‖ ≤ C) {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => χ x • u x) 2 volume := by
  apply hu.of_le_mul (c := C) (hc.aestronglyMeasurable.smul hu.aestronglyMeasurable)
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

theorem spatial_memLp (R : ℝ) {u : Cartesian N → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => spatial R x • u x) 2 volume :=
  multiply_memLp (spatial_smooth R).continuous
    (fun x => by simpa only [Real.norm_of_nonneg (spatial_nonneg R x)] using spatial_le_one R x) hu

noncomputable def spatialSlope (R : ℝ) (u g : Cartesian N → ℂ) (v : Cartesian N)
    (x : Cartesian N) : ℂ :=
  spatial R x • g x + fderiv ℝ (spatial R) x v • u x

theorem spatialSlope_memLp (R : ℝ) (v : Cartesian N)
    {u g : Cartesian N → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) :
    MemLp (spatialSlope R u g v) 2 volume := by
  obtain ⟨C,_,hC⟩ := spatial_derivative_bound (N := N)
  exact (spatial_memLp R hg).add (multiply_memLp
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((spatial_smooth R).continuous_fderiv (by norm_num))) (hC R · v) hu)

noncomputable def multLp (a : ℝ) : Ltwo N →ₗ[ℝ] Ltwo N where
  toFun u := (spatial_memLp a (Lp.memLp u)).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(spatial_memLp a (Lp.memLp (u+v))).coeFn_toLp,
      (spatial_memLp a (Lp.memLp u)).coeFn_toLp, (spatial_memLp a (Lp.memLp v)).coeFn_toLp,
      Lp.coeFn_add u v,
      Lp.coeFn_add ((spatial_memLp a (Lp.memLp u)).toLp _)
        ((spatial_memLp a (Lp.memLp v)).toLp _)] with x h0 h1 h2 h3 h4
    rw [h0,h4]
    simp only [h3,Pi.add_apply,h1,h2,smul_add]
  map_smul' b u := by
    apply Lp.ext
    filter_upwards [(spatial_memLp a (Lp.memLp (b • u))).coeFn_toLp,
      (spatial_memLp a (Lp.memLp u)).coeFn_toLp, Lp.coeFn_smul b u,
      Lp.coeFn_smul b ((spatial_memLp a (Lp.memLp u)).toLp _)] with x h0 h1 h2 h3
    change ((spatial_memLp a (Lp.memLp (b • u))).toLp _) x =
      (b • (spatial_memLp a (Lp.memLp u)).toLp _) x
    rw [h0,h3]
    simp only [Pi.smul_apply,h1,h2]
    exact smul_comm _ _ _

theorem multLp_ae (a : ℝ) (u : Ltwo N) :
    (⇑(multLp a u) : Cartesian N → ℂ) =ᵐ[volume] fun x => spatial a x • u x :=
  (spatial_memLp a (Lp.memLp u)).coeFn_toLp

theorem multLp_permPullback (a : ℝ) (π : Equiv.Perm (Fin N)) (u : Ltwo N) :
    permPullback π (multLp a u) = multLp a (permPullback π u) := by
  apply Lp.ext
  let H := volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) π
  have ht : MeasurePreserving (permCoordinates π) := H
  filter_upwards [Lp.coeFn_compMeasurePreserving (multLp a u) ht,
    Lp.coeFn_compMeasurePreserving u ht, multLp_ae a (permPullback π u),
    ht.quasiMeasurePreserving.ae_eq_comp (multLp_ae a u)] with x h1 h2 h3 h4
  rw [h3]
  change (permPullback π (multLp a u)) x = _ at h1
  change (permPullback π u) x = _ at h2
  rw [h1,h2]
  change (multLp a u) (permCoordinates π x) = spatial a x • u (permCoordinates π x)
  change (multLp a u) (permCoordinates π x) = _ at h4
  rw [h4]; simp only [Function.comp_apply,spatial_permute]

noncomputable def truncate (a : ℝ) (p : trappedSubmodule N) :
    trappedSubmodule N := by
  let u : Ltwo N := p.val.1
  let g : Fin N → Ltwo N := p.val.2.1
  let G (i : Fin N) : Ltwo N :=
    (spatialSlope_memLp a (Pi.single i 1) (Lp.memLp u) (Lp.memLp (g i))).toLp _
  refine ⟨(multLp a u,G,fun i => multLp a (p.val.2.2 i)),?_,?_⟩
  · intro i
    exact SmoothTrappedTrial.weak_congr (multLp_ae a u).symm
      (spatialSlope_memLp a (Pi.single i 1) (Lp.memLp u) (Lp.memLp (g i))).coeFn_toLp.symm
      (directionalWeak_smul_multiplier (Lp.memLp u) (Lp.memLp (g i)) (p.property.1 i) (spatial_smooth a))
  · intro i
    change (⇑(multLp a (p.val.2.2 i)) : Cartesian N → ℂ) =ᵐ[volume]
      fun x => x i • multLp a u x
    filter_upwards [multLp_ae a (p.val.2.2 i), multLp_ae a u, p.property.2 i] with x h1 h2 h3
    rw [h1,h2,h3]
    exact smul_comm _ _ _

theorem truncate_state (a : ℝ) (p : trappedSubmodule N) :
    (truncate a p).val.1 = multLp a p.val.1 := rfl

theorem truncate_derivative_ae (a : ℝ) (p : trappedSubmodule N)
    (i : Fin N) :
    (⇑((truncate a p).val.2.1 i) : Cartesian N → ℂ) =ᵐ[volume]
      spatialSlope a p.val.1 (p.val.2.1 i) (Pi.single i 1) :=
  (spatialSlope_memLp a (Pi.single i 1) (Lp.memLp p.val.1) (Lp.memLp (p.val.2.1 i))).coeFn_toLp

theorem truncate_trap_ae (a : ℝ) (p : trappedSubmodule N)
    (i : Fin N) :
    (⇑((truncate a p).val.2.2 i) : Cartesian N → ℂ) =ᵐ[volume]
      fun x => spatial a x • p.val.2.2 i x :=
  multLp_ae a (p.val.2.2 i)

theorem multLp_highestWeight (a J : ℝ) {u : Configuration N → Ltwo N}
    (hu : u ∈ highestWeight J) : (fun σ => multLp a (u σ)) ∈ highestWeight J := by
  refine ⟨?_,?_⟩
  · funext σ
    have h := congrFun hu.1 σ
    change weight σ • u σ = J • u σ at h
    change weight σ • multLp a (u σ) = J • multLp a (u σ)
    rw [← map_smul, h, map_smul]
  · funext σ
    have h := congrFun hu.2 σ
    change spinRaise u σ = 0 at h
    have Hi (i : Fin N) :
        (if σ i then multLp a (u (Function.update σ i false)) else 0) =
          multLp a (if σ i then u (Function.update σ i false) else 0) := by
      split <;> simp
    change (∑ i, if σ i then multLp a (u (Function.update σ i false)) else 0) = 0
    simp_rw [Hi, ← map_sum]
    change multLp a (spinRaise u σ) = 0
    rw [h,map_zero]

theorem multLp_antisymmetric (a : ℝ) {u : Configuration N → Ltwo N}
    (hu : u ∈ antisymmetric) : (fun σ => multLp a (u σ)) ∈ antisymmetric := by
  intro π
  funext σ
  have h := congrFun (hu π) σ
  change permPullback π (u (σ ∘ π.symm)) = exchangeSign π • u σ at h
  change permPullback π (multLp a (u (σ ∘ π.symm))) = exchangeSign π • multLp a (u σ)
  rw [multLp_permPullback, h, map_smul]

theorem truncate_physical (a : ℝ) (J : ℝ)
    {p : Configuration N → trappedSubmodule N} (hp : p ∈ physicalGraph N J) :
    (fun σ => truncate a (p σ)) ∈ physicalGraph N J :=
  ⟨multLp_highestWeight a J hp.1, multLp_antisymmetric a hp.2⟩


private theorem integral_sq_sub_lp (u v : Ltwo N) :
    ‖u-v‖^2 = ∫ x, ‖u x-v x‖^2 := by
  have h : ‖u-v‖^2 = ∫ x, ‖(u-v) x‖^2 := by
    rw [@norm_sq_eq_re_inner ℂ _ _ _ _ (u-v), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) (u-v) (u-v))]
    simp only [inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]
    apply integral_congr_ae
    filter_upwards with x
    change (↑‖(u-v) x‖ ^ 2 : ℂ).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply]
  rw [h]
  exact integral_congr_ae ((Lp.coeFn_sub u v).mono fun x h =>
    congrArg (fun z : ℂ => ‖z‖^2) h)

private theorem lp_tendsto_of_square_error
    {u : ℕ → Ltwo N} {v : Ltwo N} {z : ℕ → Cartesian N → ℂ}
    (he : ∀ k, (⇑(u k) : Cartesian N → ℂ) =ᵐ[volume] z k)
    (ht : Tendsto (fun k => ∫ x, ‖z k x - v x‖^2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h (k : ℕ) : ‖u k-v‖^2 = ∫ x, ‖z k x-v x‖^2 :=
    (integral_sq_sub_lp (u k) v).trans (integral_congr_ae
      ((he k).mono fun x hh => congrArg (fun w : ℂ => ‖w-v x‖^2) hh))
  have H : Tendsto (fun k => ‖u k-v‖^2) atTop (𝓝 0) := by
    simp_rw [h]
    exact ht
  have H' := Real.continuous_sqrt.continuousAt.tendsto.comp H
  change Tendsto (fun k => Real.sqrt (‖u k-v‖^2)) atTop (𝓝 (Real.sqrt 0)) at H'
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H'

private theorem spatial_old_error {z : Cartesian N → ℂ} (hz : MemLp z 2 volume)
    {R : ℕ → ℝ} (ht : Tendsto (fun k => (R k)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖spatial (R k) x • z x - z x‖^2) atTop (𝓝 0) := by
  let E (k : ℕ) (x : Cartesian N) := (spatial (R k) x - 1) • z x
  have H : Tendsto (fun k => ∫ x, ‖E k x‖^2) atTop (𝓝 (∫ _x : Cartesian N, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖z x‖^2)
    · intro k
      exact (((spatial_smooth (R k)).continuous.sub continuous_const).aestronglyMeasurable.smul
        hz.aestronglyMeasurable).norm.pow 2
    · exact hz.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
    · intro k
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul]
      have h1 : ‖spatial (R k) x - 1‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [spatial_nonneg (R k) x],
          by linarith [spatial_le_one (R k) x]⟩
      apply pow_le_pow_left₀ (by positivity) _ _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (z x))
    · filter_upwards with x
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [spatial_eventually_one ht x] with k hk
      simp [E, hk]
  simpa [E, sub_smul] using H

private theorem spatial_slope_error {u g : Cartesian N → ℂ}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (v : Cartesian N)
    {R : ℕ → ℝ} (hb : ∀ k, ‖(R k)⁻¹‖ ≤ 1)
    (ht : Tendsto (fun k => (R k)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖spatialSlope (R k) u g v x - g x‖^2) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := spatial_derivative_bound (N := N)
  let D := C * ‖v‖
  let bd := fun x : Cartesian N => 2 * ‖g x‖^2 + (2 * D^2) * ‖u x‖^2
  have hgi := hg.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hui := hu.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have H : Tendsto (fun k => ∫ x, ‖spatialSlope (R k) u g v x - g x‖^2)
      atTop (𝓝 (∫ _x : Cartesian N, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence bd
    · intro k
      exact ((spatialSlope_memLp (R k) v hu hg).aestronglyMeasurable.sub
        hg.aestronglyMeasurable).norm.pow 2
    · exact (hgi.const_mul 2).add (hui.const_mul (2 * D^2))
    · intro k
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have he : spatialSlope (R k) u g v x - g x =
          (spatial (R k) x - 1) • g x + fderiv ℝ (spatial (R k)) x v • u x := by
        unfold spatialSlope
        rw [sub_smul,one_smul]
        abel
      have h1 : ‖spatial (R k) x - 1‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [spatial_nonneg (R k) x],
          by linarith [spatial_le_one (R k) x]⟩
      have h2 : ‖fderiv ℝ (spatial (R k)) x v‖ ≤ D :=
        (hbound _ _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hC (hb k)) (norm_nonneg _))
      have h3 : ‖spatialSlope (R k) u g v x - g x‖ ≤ ‖g x‖ + D * ‖u x‖ := by
        rw [he]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h1)
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      calc
        _ ≤ (‖g x‖ + D * ‖u x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ ≤ bd x := by dsimp [bd]; nlinarith [sq_nonneg (‖g x‖ - D * ‖u x‖)]
    · filter_upwards with x
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [spatial_eventually_one ht x] with k hk
      simp [spatialSlope, hk, spatial_derivative_zero_of_one hk]
  simpa using H

theorem multLp_tendsto (u : Ltwo N) {R : ℕ → ℝ}
    (ht : Tendsto (fun k => (R k)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun k => multLp (R k) u) atTop (𝓝 u) :=
  lp_tendsto_of_square_error (fun k => multLp_ae (R k) u) (spatial_old_error (Lp.memLp u) ht)

theorem truncate_tendsto (p : trappedSubmodule N) {R : ℕ → ℝ}
    (hb : ∀ k, ‖(R k)⁻¹‖ ≤ 1) (ht : Tendsto (fun k => (R k)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun k => truncate (R k) p) atTop (𝓝 p) := by
  apply tendsto_subtype_rng.2
  have hU := multLp_tendsto p.val.1 ht
  have hG (i : Fin N) :
      Tendsto (fun k => (truncate (R k) p).val.2.1 i) atTop (𝓝 (p.val.2.1 i)) :=
    lp_tendsto_of_square_error (fun k => truncate_derivative_ae (R k) p i)
      (spatial_slope_error (Lp.memLp p.val.1) (Lp.memLp (p.val.2.1 i)) (Pi.single i 1) hb ht)
  have hT (i : Fin N) :
      Tendsto (fun k => (truncate (R k) p).val.2.2 i) atTop (𝓝 (p.val.2.2 i)) :=
    multLp_tendsto (p.val.2.2 i) ht
  exact hU.prodMk_nhds ((tendsto_pi_nhds.2 hG).prodMk_nhds (tendsto_pi_nhds.2 hT))

theorem truncate_physical_tendsto (p : Configuration N → trappedSubmodule N) {R : ℕ → ℝ}
    (hb : ∀ k, ‖(R k)⁻¹‖ ≤ 1) (ht : Tendsto (fun k => (R k)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun k σ => truncate (R k) (p σ)) atTop (𝓝 p) :=
  tendsto_pi_nhds.2 (fun σ => truncate_tendsto (p σ) hb ht)

/-- Compact truncation keeps every existing a.e. support restriction. -/
theorem truncate_preserves_zero (R : ℝ) (p : trappedSubmodule N) (A : Set (Cartesian N))
    (h : ∀ᵐ x ∂(volume : Measure (Cartesian N)), x ∈ A → p.val.1 x = 0) :
    ∀ᵐ x ∂(volume : Measure (Cartesian N)), x ∈ A → (truncate R p).val.1 x = 0 := by
  filter_upwards [multLp_ae R p.val.1,h] with x hx hp hA
  change multLp R p.val.1 x = 0
  rw [hx, hp hA, smul_zero]

theorem truncate_compact_state (R : ℝ) (hR : R ≠ 0) (p : trappedSubmodule N) :
    ∃ K : Set (Cartesian N), IsCompact K ∧
      ∀ᵐ x ∂(volume : Measure (Cartesian N)), x ∉ K → (truncate R p).val.1 x = 0 := by
  refine ⟨tsupport (spatial R), spatial_compact hR, ?_⟩
  filter_upwards [multLp_ae R p.val.1] with x hx h
  change multLp R p.val.1 x = 0
  have h0 : spatial R x = 0 := by
    by_contra hh
    exact h (subset_closure (show x ∈ Function.support (spatial R) from hh))
  rw [hx,h0,zero_smul]

open SpectatorProjection

/-- The intermediate, not necessarily smooth, compact physically admissible core. -/
def boundedSeparated (N : ℕ) (J : ℝ) :
    Set (Configuration N → trappedSubmodule N) :=
  { q | q ∈ physicalGraph N J ∧
    ∃ a > 0, ∃ K : Set (Cartesian N), IsCompact K ∧
      (∀ σ, ∀ᵐ x ∂(volume : Measure (Cartesian N)), x ∉ K → (q σ).val.1 x = 0) ∧
      (∀ σ (i j : Fin N), i ≠ j →
        ∀ᵐ x ∂(volume : Measure (Cartesian N)), |x j - x i| ≤ a → (q σ).val.1 x = 0) }

theorem gate_mem_closure_boundedSeparated (a : ℝ) (ha : 0 < a) (J : ℝ)
    {p : Configuration N → trappedSubmodule N} (hp : p ∈ physicalGraph N J) :
    (fun σ => WallGate.gateGraph a ha (p σ)) ∈ closure (boundedSeparated N J) := by
  let q := fun σ => WallGate.gateGraph a ha (p σ)
  apply mem_closure_of_tendsto
    (truncate_physical_tendsto q radius_inverse_norm radius_inverse_tendsto)
  filter_upwards with k
  refine ⟨truncate_physical _ _ (WallGate.gateGraph_physical a ha J hp),
    a, ha, tsupport (spatial (radius k)), spatial_compact (radius_pos k).ne', ?_, ?_⟩
  · intro σ
    filter_upwards [multLp_ae (radius k) (q σ).val.1] with x hx h
    change multLp (radius k) (q σ).val.1 x = 0
    have h0 : spatial (radius k) x = 0 := by
      by_contra hh
      exact h (subset_closure (show x ∈ Function.support (spatial (radius k)) from hh))
    rw [hx,h0,zero_smul]
  · intro σ i j hij
    exact truncate_preserves_zero (radius k) (q σ) {x | |x j - x i| ≤ a}
      (WallGate.gateGraph_zero_near_wall a ha (p σ) hij)

/-- Every physical zero-contact state is in the graph closure of bounded,
wall-separated physical states, before convolution is imposed. -/
theorem zeroContact_mem_closure_boundedSeparated {n : ℕ} (J : ℝ)
    {p : Configuration (n+2) → trappedSubmodule (n+2)} (hp : p ∈ physicalGraph (n+2) J)
    (hz : ∀ σ (i : Fin (n+2)) (j : Fin (n+1)),
      cartesianTrace i j (p σ).val.1
        (fun x => (1/2:ℝ) • ((p σ).val.2.1 i x - (p σ).val.2.1 (i.succAbove j) x))
        =ᵐ[volume] 0) :
    p ∈ closure (boundedSeparated (n+2) J) := by
  let a := fun k => (radius k)⁻¹
  have ha : ∀ k, 0 < a k := fun k => inv_pos.mpr (radius_pos k)
  have H := mem_closure_of_tendsto
    (WallGate.gateGraph_physical_tendsto p hz ha radius_inverse_tendsto)
    (Eventually.of_forall fun k => gate_mem_closure_boundedSeparated (a k) (ha k) J hp)
  rwa [closure_closure] at H

end MaYang.RadialGraph
