import MaYang.WallGateProduct
import MaYang.SmoothTrappedTrial

/-! The common wall cutoff acts on the actual physical spin form domain. -/
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace MaYang.WallGate
open ManyBodyCoordinates CartesianWeak CartesianWeakGraph CartesianFormComplete
open TrappedGraphLinear FermionicSector PhysicalSpin

variable {N : ℕ}

noncomputable def multLp (a : ℝ) : Ltwo N →ₗ[ℝ] Ltwo N where
  toFun u := (allWalls_memLp a (Lp.memLp u)).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(allWalls_memLp a (Lp.memLp (u+v))).coeFn_toLp,
      (allWalls_memLp a (Lp.memLp u)).coeFn_toLp, (allWalls_memLp a (Lp.memLp v)).coeFn_toLp,
      Lp.coeFn_add u v,
      Lp.coeFn_add ((allWalls_memLp a (Lp.memLp u)).toLp _)
        ((allWalls_memLp a (Lp.memLp v)).toLp _)] with x h0 h1 h2 h3 h4
    rw [h0,h4]
    simp only [h3,Pi.add_apply,h1,h2,smul_add]
  map_smul' b u := by
    apply Lp.ext
    filter_upwards [(allWalls_memLp a (Lp.memLp (b • u))).coeFn_toLp,
      (allWalls_memLp a (Lp.memLp u)).coeFn_toLp, Lp.coeFn_smul b u,
      Lp.coeFn_smul b ((allWalls_memLp a (Lp.memLp u)).toLp _)] with x h0 h1 h2 h3
    change ((allWalls_memLp a (Lp.memLp (b • u))).toLp _) x =
      (b • (allWalls_memLp a (Lp.memLp u)).toLp _) x
    rw [h0,h3]
    simp only [Pi.smul_apply,h1,h2]
    exact smul_comm _ _ _

theorem multLp_ae (a : ℝ) (u : Ltwo N) :
    (⇑(multLp a u) : Cartesian N → ℂ) =ᵐ[volume] fun x => allWalls a x • u x :=
  (allWalls_memLp a (Lp.memLp u)).coeFn_toLp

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
  change (multLp a u) (permCoordinates π x) = allWalls a x • u (permCoordinates π x)
  change (multLp a u) (permCoordinates π x) = _ at h4
  rw [h4]; simp only [Function.comp_apply,allWalls_permute]

noncomputable def gateGraph (a : ℝ) (ha : 0 < a) (p : trappedSubmodule N) :
    trappedSubmodule N := by
  let u : Ltwo N := p.val.1
  let g : Fin N → Ltwo N := p.val.2.1
  let G (i : Fin N) : Ltwo N :=
    (gatedSlope_memLp a ha (Pi.single i 1) (Lp.memLp u) (Lp.memLp (g i))).toLp _
  refine ⟨(multLp a u,G,fun i => multLp a (p.val.2.2 i)),?_,?_⟩
  · intro i
    exact SmoothTrappedTrial.weak_congr (multLp_ae a u).symm
      (gatedSlope_memLp a ha (Pi.single i 1) (Lp.memLp u) (Lp.memLp (g i))).coeFn_toLp.symm
      (gatedSlope_weak a (Pi.single i 1) (Lp.memLp u) (Lp.memLp (g i)) (p.property.1 i))
  · intro i
    change (⇑(multLp a (p.val.2.2 i)) : Cartesian N → ℂ) =ᵐ[volume]
      fun x => x i • multLp a u x
    filter_upwards [multLp_ae a (p.val.2.2 i), multLp_ae a u, p.property.2 i] with x h1 h2 h3
    rw [h1,h2,h3]
    exact smul_comm _ _ _

theorem gateGraph_state (a : ℝ) (ha : 0 < a) (p : trappedSubmodule N) :
    (gateGraph a ha p).val.1 = multLp a p.val.1 := rfl

theorem gateGraph_derivative_ae (a : ℝ) (ha : 0 < a) (p : trappedSubmodule N)
    (i : Fin N) :
    (⇑((gateGraph a ha p).val.2.1 i) : Cartesian N → ℂ) =ᵐ[volume]
      gatedSlope a p.val.1 (p.val.2.1 i) (Pi.single i 1) :=
  (gatedSlope_memLp a ha (Pi.single i 1) (Lp.memLp p.val.1) (Lp.memLp (p.val.2.1 i))).coeFn_toLp

theorem gateGraph_trap_ae (a : ℝ) (ha : 0 < a) (p : trappedSubmodule N)
    (i : Fin N) :
    (⇑((gateGraph a ha p).val.2.2 i) : Cartesian N → ℂ) =ᵐ[volume]
      fun x => allWalls a x • p.val.2.2 i x :=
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

theorem gateGraph_physical (a : ℝ) (ha : 0 < a) (J : ℝ)
    {p : Configuration N → trappedSubmodule N} (hp : p ∈ physicalGraph N J) :
    (fun σ => gateGraph a ha (p σ)) ∈ physicalGraph N J :=
  ⟨multLp_highestWeight a J hp.1, multLp_antisymmetric a hp.2⟩


open SpectatorProjection

private theorem integral_sq_sub_lp {n : ℕ} (u v : Ltwo (n+2)) :
    ‖u-v‖^2 = ∫ x, ‖u x-v x‖^2 := by
  rw [← mass_lp (u-v)]
  exact integral_congr_ae ((Lp.coeFn_sub u v).mono fun x h =>
    congrArg (fun z : ℂ => ‖z‖^2) h)

private theorem lp_tendsto_of_square_error {n : ℕ}
    {u : ℕ → Ltwo (n+2)} {v : Ltwo (n+2)} {z : ℕ → Cartesian (n+2) → ℂ}
    (he : ∀ k, (⇑(u k) : Cartesian (n+2) → ℂ) =ᵐ[volume] z k)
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

theorem multLp_tendsto {n : ℕ} (u : Ltwo (n+2))
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => multLp (a k) u) atTop (𝓝 u) := by
  apply lp_tendsto_of_square_error (fun k => multLp_ae (a k) u)
  simpa only [sub_smul,one_smul] using allWalls_old_energy_tendsto (Lp.memLp u) ha ht

theorem gateGraph_tendsto {n : ℕ} (p : trappedSubmodule (n+2))
    (hz : ∀ (i : Fin (n+2)) (j : Fin (n+1)),
      cartesianTrace i j p.val.1
        (fun x => (1/2:ℝ) • (p.val.2.1 i x - p.val.2.1 (i.succAbove j) x))
        =ᵐ[volume] 0)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => gateGraph (a k) (ha k) p) atTop (𝓝 p) := by
  apply tendsto_subtype_rng.2
  have hU := multLp_tendsto p.val.1 ha ht
  have hG (i : Fin (n+2)) :
      Tendsto (fun k => (gateGraph (a k) (ha k) p).val.2.1 i) atTop (𝓝 (p.val.2.1 i)) :=
    lp_tendsto_of_square_error (fun k => gateGraph_derivative_ae (a k) (ha k) p i)
      (gatedSlope_energy_tendsto (Lp.memLp p.val.1) (fun j => Lp.memLp (p.val.2.1 j))
        p.property.1 hz ha ht i)
  have hT (i : Fin (n+2)) :
      Tendsto (fun k => (gateGraph (a k) (ha k) p).val.2.2 i) atTop (𝓝 (p.val.2.2 i)) :=
    multLp_tendsto (p.val.2.2 i) ha ht
  exact hU.prodMk_nhds ((tendsto_pi_nhds.2 hG).prodMk_nhds (tendsto_pi_nhds.2 hT))

theorem gateGraph_zero_near_wall (a : ℝ) (ha : 0 < a) (p : trappedSubmodule N)
    {i j : Fin N} (hij : i ≠ j) :
    ∀ᵐ x ∂(volume : Measure (Cartesian N)), |x j - x i| ≤ a →
      (gateGraph a ha p).val.1 x = 0 := by
  filter_upwards [multLp_ae a p.val.1] with x hx hgap
  change multLp a p.val.1 x = 0
  rw [hx, allWalls_eq_zero ha hij hgap, zero_smul]

theorem gateGraph_physical_tendsto {n : ℕ} (p : Configuration (n+2) → trappedSubmodule (n+2))
    (hz : ∀ σ (i : Fin (n+2)) (j : Fin (n+1)),
      cartesianTrace i j (p σ).val.1
        (fun x => (1/2:ℝ) • ((p σ).val.2.1 i x - (p σ).val.2.1 (i.succAbove j) x))
        =ᵐ[volume] 0)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k σ => gateGraph (a k) (ha k) (p σ)) atTop (𝓝 p) :=
  tendsto_pi_nhds.2 (fun σ => gateGraph_tendsto (p σ) (hz σ) ha ht)

end MaYang.WallGate
