import MaYang.TrappedDensity

/-! Smooth compact approximants of a fermionic spin packet retain
antisymmetry pointwise. No highest-weight hypothesis is needed for density. -/
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace MaYang.SpinSmoothDensity
open ManyBodyCoordinates TrappedGraphLinear SmoothTrappedTrial
open PhysicalSpin FermionicSector CartesianWeakGraph
open PhysicalMollifier RadialGraph SlaterCutoff SmoothGraphCore TrappedDensity
variable {N : ℕ}

def pointAntisym (f : Configuration N → Cartesian N → ℂ) : Prop :=
  ∀ (τ : Equiv.Perm (Fin N)) σ x,
    f (σ ∘ τ.symm) (permCoordinates τ x) = exchangeSign τ • f σ x

theorem smooth_pointAntisym (R : ℝ) {u : Configuration N → Ltwo N}
    (hu : u ∈ antisymmetric) :
    pointAntisym (fun σ => smooth R (u σ)) := by
  intro τ σ x
  have h := congrFun (hu τ) σ
  change exchange τ u σ = exchangeSign τ • u σ at h
  have hAE := (exchange_apply_ae τ u σ).symm.trans
    (h ▸ Lp.coeFn_smul (exchangeSign τ) (u σ))
  have hcomp : ((u (σ ∘ τ.symm) : Cartesian N → ℂ) ∘ permCoordinates τ)
      =ᵐ[volume] exchangeSign τ • (u σ : Cartesian N → ℂ) := by
    filter_upwards [hAE] with z hz
    change u (σ ∘ τ.symm) (permCoordinates τ z) = _
    rw [show permCoordinates τ z = (fun i => z (τ.symm i)) from funext (permCoordinates_apply τ z)]
    exact hz
  change smooth R (u (σ ∘ τ.symm)) (permCoordinates τ x) = exchangeSign τ • smooth R (u σ) x
  rw [← smooth_permute R τ, smooth_congr R hcomp, smooth_smul]
  rfl

/-- The smooth representatives vanish at coincident same-spin coordinates. -/
theorem point_same_spin_wall_zero {f : Configuration N → Cartesian N → ℂ}
    (hf : pointAntisym f) (σ : Configuration N) (i j : Fin N) (hij : i≠j)
    (hs : σ i = σ j) (x : Cartesian N) (hx : x i = x j) : f σ x = 0 := by
  let τ : Equiv.Perm (Fin N) := Equiv.swap i j
  have hfix (A : Type) (g : Fin N → A) (hg : g i=g j) : g ∘ τ.symm = g := by
    funext a
    by_cases hi : a=i
    · subst a; simp [τ,hg]
    by_cases hj : a=j
    · subst a; simp [τ,hg]
    simp [τ,Equiv.swap_apply_of_ne_of_ne hi hj]
  have hc : permCoordinates τ x = x := by
    funext a
    rw [permCoordinates_apply]
    exact congrFun (hfix ℝ x hx) a
  have hsign : exchangeSign τ = -1 := by
    unfold τ exchangeSign
    rw [Equiv.Perm.sign_swap hij]
    norm_num
  have H := hf τ σ x
  rw [hfix Bool σ hs,hc,hsign,neg_one_smul] at H
  have hzero : (2:ℂ)*f σ x = 0 := by linear_combination H
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

def antisymCore (N : ℕ) : Set (Configuration N → trappedSubmodule N) :=
  {p | ∃ f : Configuration N → Cartesian N → ℂ,
    ∃ hd : ∀ σ, ContDiff ℝ 1 (f σ), ∃ hc : ∀ σ, HasCompactSupport (f σ),
    pointAntisym f ∧ p = fun σ => fromSmooth (hd σ) (hc σ)}

theorem compactGraph_mem_closure {p : Configuration N → trappedSubmodule N}
    (hp : (fun σ => (p σ).val.1) ∈ antisymmetric)
    (hK : ∀ σ : Configuration N, ∃ K : Set (Cartesian N), IsCompact K ∧
      ∀ᵐ x ∂(volume : Measure (Cartesian N)), x ∉ K → (p σ).val.1 x = 0) :
    p ∈ closure (antisymCore N) := by
  let R := fun k => (radius k)⁻¹
  have hr (k : ℕ) : 0 < R k := inv_pos.mpr (radius_pos k)
  have hb (k : ℕ) : R k ≤ 1 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using radius_inverse_norm k)
  let f (k : ℕ) (σ : Configuration N) := smooth (R k) (p σ).val.1
  have hd (k : ℕ) (σ : Configuration N) : ContDiff ℝ 1 (f k σ) :=
    (smooth_contDiff (hr k).ne' (Lp.memLp (p σ).val.1)).of_le (by norm_num)
  have hc (k : ℕ) (σ : Configuration N) : HasCompactSupport (f k σ) := by
    obtain ⟨_,hK,hz⟩ := hK σ
    exact smooth_compact_of_ae hK (hr k).ne' hz
  apply mem_closure_of_tendsto (tendsto_pi_nhds.2 (fun σ =>
    approximation hr hb radius_inverse_tendsto (fun k => hd k σ) (fun k => hc k σ)))
  exact Eventually.of_forall fun k => ⟨f k,hd k,hc k,smooth_pointAntisym (R k) hp,rfl⟩

theorem graph_mem_closure {p : Configuration N → trappedSubmodule N}
    (hp : (fun σ => (p σ).val.1) ∈ antisymmetric) :
    p ∈ closure (antisymCore N) := by
  have hT : Tendsto (fun k σ => truncate (radius k) (p σ)) atTop (𝓝 p) :=
    tendsto_pi_nhds.2 (fun σ => truncate_tendsto (p σ) radius_inverse_norm radius_inverse_tendsto)
  have hM : ∀ᶠ k : ℕ in atTop, (fun σ => truncate (radius k) (p σ)) ∈ closure (antisymCore N) := by
    apply Eventually.of_forall
    intro k
    apply compactGraph_mem_closure
    · simpa only [truncate_state] using multLp_antisymmetric (radius k) hp
    · intro σ
      exact truncate_compact_state (radius k) (radius_pos k).ne' (p σ)
  have H := mem_closure_of_tendsto hT hM
  rwa [closure_closure] at H

end MaYang.SpinSmoothDensity
