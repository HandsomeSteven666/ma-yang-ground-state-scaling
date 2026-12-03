import MaYang.SpinProjectionLift
import Mathlib.Analysis.InnerProductSpace.Projection

/-! The genuine finite real orthogonal projection onto the scalar highest
weight, in the site configuration basis used by the physical graph. -/
open scoped BigOperators RealInnerProductSpace

namespace MaYang.HighestProjection
open PhysicalSpin SpinProjectionLift SpinAlgebra
variable {N : ℕ}
local notation "C" => Configuration N
local notation "E" => EuclideanSpace ℝ C

def scalarHighest (J : ℝ) : Submodule ℝ E where
  carrier := {x | (fun i => x i) ∈ highestWeight J}
  zero_mem' := by
    constructor <;> funext i <;> simp [spinZ,spinRaise]
  add_mem' := by
    intro x y hx hy
    change (fun i => x i) ∈ highestWeight J at hx
    change (fun i => y i) ∈ highestWeight J at hy
    constructor
    · funext i
      have hx' : weight i • x i = J • x i := congrFun hx.1 i
      have hy' : weight i • y i = J • y i := congrFun hy.1 i
      change weight i • (x i + y i) = J • (x i + y i)
      rw [smul_add,smul_add,hx',hy']
    · funext i
      have hx' : spinRaise (fun j => x j) i = 0 := congrFun hx.2 i
      have hy' : spinRaise (fun j => y j) i = 0 := congrFun hy.2 i
      have he (j : Fin N) :
          (if i j then x (Function.update i j false) + y (Function.update i j false) else 0) =
          (if i j then x (Function.update i j false) else 0) +
          (if i j then y (Function.update i j false) else 0) := by
        cases hi : i j <;> simp [hi]
      change (∑ j, if i j then x (Function.update i j false) + y (Function.update i j false) else 0) = 0
      simp_rw [he,Finset.sum_add_distrib]
      simp only [spinRaise] at hx' hy'
      rw [hx',hy',add_zero]
  smul_mem' := by
    intro r x hx
    change (fun i => x i) ∈ highestWeight J at hx
    constructor
    · funext i
      have h : weight i • x i = J • x i := congrFun hx.1 i
      change weight i • (r • x i) = J • (r • x i)
      rw [smul_comm (weight i) r, smul_comm J r,h]
    · have h := spinRaise_smul r (fun i => x i)
      change spinRaise (r • (fun i => x i)) = 0
      rw [h,hx.2,smul_zero]

noncomputable def proj (J : ℝ) : E →ₗ[ℝ] E :=
  (scalarHighest (N := N) J).subtype.comp
    ((scalarHighest (N := N) J).orthogonalProjection : E →ₗ[ℝ] (scalarHighest J))

theorem proj_mem (J : ℝ) (x : E) : proj J x ∈ scalarHighest J :=
  ((scalarHighest (N := N) J).orthogonalProjection x).property

theorem proj_fixes (J : ℝ) {x : E} (hx : x ∈ scalarHighest J) : proj J x = x :=
  (Submodule.orthogonalProjection_eq_self_iff (K := scalarHighest J)).2 hx

theorem proj_idempotent (J : ℝ) (x : E) : proj J (proj J x) = proj J x :=
  proj_fixes J (proj_mem J x)

noncomputable def matrix (J : ℝ) : Matrix C C ℝ :=
  fun i j => proj J (EuclideanSpace.single j 1) i

theorem matrix_highest (J : ℝ) (ρ : C) :
    (fun σ => matrix J σ ρ) ∈ highestWeight J :=
  proj_mem J (EuclideanSpace.single ρ 1)

theorem matrix_symmetric (J : ℝ) : (matrix (N := N) J).transpose = matrix J := by
  ext i j
  have hh := Submodule.inner_orthogonalProjection_left_eq_right
    (scalarHighest (N := N) J) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  change ⟪proj J (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ =
    ⟪EuclideanSpace.single i 1, proj J (EuclideanSpace.single j 1)⟫ at hh
  simpa [matrix,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left] using hh

theorem matrix_apply_coords (J : ℝ) (x : E) (i : C) :
    lift (matrix J) (fun j => x j) i = proj J x i := by
  have hr : (∑ j : C, x j • EuclideanSpace.single j 1) = x := by
    simpa only [EuclideanSpace.basisFun_repr,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
      using ((EuclideanSpace.basisFun C ℝ).toBasis.sum_repr x)
  let D : E →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (C → ℝ)).toLinearMap
  let L := D.comp (proj J)
  have hh := congrArg L hr
  simp only [map_sum,map_smul] at hh
  change (∑ j : C, x j * proj J (EuclideanSpace.single j 1) i) = proj J x i at hh
  simpa [lift,matrix,mul_comm] using hh

theorem matrix_idempotent (J : ℝ) : matrix (N := N) J * matrix J = matrix J := by
  ext i j
  change (∑ k, matrix J i k * (proj J (EuclideanSpace.single j 1)) k) = _
  change lift (matrix J) (fun k => proj J (EuclideanSpace.single j 1) k) i =
    proj J (EuclideanSpace.single j 1) i
  rw [matrix_apply_coords,proj_idempotent]


open SpinExchange

theorem label_action_highest {J : ℝ} {f : C → ℝ} (hf : f ∈ highestWeight J)
    (τ : Equiv.Perm (Fin N)) : (fun σ => f (σ ∘ τ.symm)) ∈ highestWeight J := by
  constructor
  · funext σ
    have h := congrFun hf.1 (σ ∘ τ.symm)
    change weight (σ ∘ τ.symm) • f (σ ∘ τ.symm) = J • f (σ ∘ τ.symm) at h
    change weight σ • f (σ ∘ τ.symm) = J • f (σ ∘ τ.symm)
    rwa [perm_weight] at h
  · funext σ
    have hh := congrFun hf.2 (σ ∘ τ.symm)
    change (∑ k, if σ (τ.symm k) then f (Function.update (σ ∘ τ.symm) k false) else 0) = 0 at hh
    change (∑ i, if σ i then f ((Function.update σ i false) ∘ τ.symm) else 0) = 0
    trans (∑ k, if σ (τ.symm k) then f (Function.update (σ ∘ τ.symm) k false) else 0)
    · apply Fintype.sum_equiv τ
      intro i
      rw [Equiv.symm_apply_apply,perm_update]
    · exact hh

noncomputable def iso (τ : Equiv.Perm (Fin N)) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (labelPerm τ)

theorem iso_apply (τ : Equiv.Perm (Fin N)) (x : E) (σ : C) :
    iso τ x σ = x (σ ∘ τ) := rfl

theorem iso_symm (τ : Equiv.Perm (Fin N)) : (iso τ).symm = iso τ.symm := by
  unfold iso
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

theorem iso_highest {J : ℝ} {x : E} (hx : x ∈ scalarHighest J)
    (τ : Equiv.Perm (Fin N)) : iso τ x ∈ scalarHighest J := by
  change (fun σ => iso τ x σ) ∈ highestWeight J
  simp only [iso_apply]
  exact label_action_highest hx τ.symm

theorem proj_iso (J : ℝ) (τ : Equiv.Perm (Fin N)) (x : E) :
    proj J (iso τ x) = iso τ (proj J x) := by
  let K := scalarHighest (N := N) J
  change (K.orthogonalProjection (iso τ x) : E) = _
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (iso_highest (proj_mem J x) τ)
  intro w hw
  have hw' : (iso τ).symm w ∈ K := by rw [iso_symm]; exact iso_highest hw τ.symm
  have h := Submodule.orthogonalProjection_inner_eq_zero (K := K) x _ hw'
  rw [← (iso τ).inner_map_map, map_sub, LinearIsometryEquiv.apply_symm_apply] at h
  exact h

theorem matrix_invariant (J : ℝ) (τ : Equiv.Perm (Fin N)) (σ ρ : C) :
    matrix J (σ ∘ τ.symm) (ρ ∘ τ.symm) = matrix J σ ρ := by
  have hh := proj_iso J τ (EuclideanSpace.single ρ 1)
  have hi : iso τ (EuclideanSpace.single ρ 1) =
      EuclideanSpace.single (ρ ∘ τ.symm) 1 :=
    EuclideanSpace.piLpCongrLeft_single (labelPerm τ) ρ 1
  rw [hi] at hh
  have he := congrArg (fun z : E => z (σ ∘ τ.symm)) hh
  change _ = iso τ (proj J (EuclideanSpace.single ρ 1)) (σ ∘ τ.symm) at he
  rw [iso_apply] at he
  have hσ : (σ ∘ τ.symm) ∘ τ = σ := by funext i; simp
  rwa [hσ] at he


theorem lift_highest {H : Type*} [AddCommGroup H] [Module ℝ H] (J : ℝ) (u : C → H) :
    lift (matrix J) u ∈ highestWeight J :=
  lift_columns_highest J _ (matrix_highest J) u

theorem lift_fixes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : ℝ) {u : C → H} (hu : u ∈ highestWeight J) :
    lift (matrix J) u = u := by
  funext σ
  let v := lift (matrix J) u σ - u σ
  let D : H →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
  let x : E := (WithLp.equiv 2 (C → ℝ)).symm (fun ρ => D (u ρ))
  have hx : x ∈ scalarHighest J := by
    change (fun ρ => D (u ρ)) ∈ highestWeight J
    constructor
    · rw [← SpinEnergyTransport.map_Z,hu.1]
      funext ρ
      exact D.map_smul J (u ρ)
    · rw [← SpinEnergyTransport.map_raise,hu.2]
      funext ρ
      exact D.map_zero
  have he := (congrFun (lift_map D (matrix J) u) σ).trans
    ((matrix_apply_coords J x σ).trans (congrArg (fun z : E => z σ) (proj_fixes J hx)))
  change ⟪v,lift (matrix J) u σ⟫ = ⟪v,u σ⟫ at he
  have hv : ⟪v,v⟫ = 0 := by
    change ⟪v,lift (matrix J) u σ-u σ⟫ = 0
    rw [inner_sub_right,he,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hv)

section Physical
open FermionicSector PhysicalLadderEnergy ManyBodyCoordinates CartesianWeakGraph
open TrappedGraphLinear
variable {n : ℕ}
noncomputable local instance physicalRealInner (N : ℕ) : InnerProductSpace ℝ (Ltwo N) :=
  InnerProductSpace.rclikeToReal ℂ _

noncomputable def packet (J : ℝ) (u : Configuration (n+2) → D n) : Configuration (n+2) → D n :=
  lift (matrix J) u

theorem packet_states (J : ℝ) (u : Configuration (n+2) → D n) :
    states (packet J u) = lift (matrix J) (states u) :=
  lift_map (stateLinear (n+2)) _ u

theorem packet_highest (J : ℝ) (u : Configuration (n+2) → D n) :
    states (packet J u) ∈ highestWeight J := by
  rw [packet_states]
  exact lift_highest J _

theorem packet_fermionic (J : ℝ) {u : Configuration (n+2) → D n}
    (hu : states u ∈ antisymmetric) : states (packet J u) ∈ antisymmetric := by
  rw [packet_states]
  exact lift_preserves_antisym _ (matrix_invariant J) hu

theorem packet_fixes (J : ℝ) {u : Configuration (n+2) → D n}
    (hu : states u ∈ highestWeight J) : packet J u = u := by
  have he := (packet_states J u).trans (lift_fixes J hu)
  funext σ
  exact stateLinear_injective (n+2) (congrFun he σ)

theorem packet_split (J c : ℝ) (u : Configuration (n+2) → D n) :
    totalMass u = totalMass (packet J u) + totalMass (u-packet J u) ∧
    shiftedEnergy c u = shiftedEnergy c (packet J u) + shiftedEnergy c (u-packet J u) :=
  ⟨split_totalMass _ (matrix_symmetric J) (matrix_idempotent J) u,
    split_shiftedEnergy _ (matrix_symmetric J) (matrix_idempotent J) c u⟩


noncomputable def stateInner (a b : Ltwo N) : ℝ :=
  @inner ℝ _ (physicalRealInner N).toInner a b

theorem packet_overlap (J : ℝ) (u : Configuration (n+2) → D n)
    {v : Configuration (n+2) → D n} (hv : states v ∈ highestWeight J) :
    (∑ σ, stateInner (states (packet J u) σ) (states v σ)) =
      ∑ σ, stateInner (states u σ) (states v σ) := by
  rw [packet_states]
  calc
    _ = ∑ σ, stateInner (states u σ) (lift (matrix J).transpose (states v) σ) :=
      @lift_adjoint (Configuration (n+2)) _ (Ltwo (n+2)) _ (physicalRealInner (n+2))
        (matrix J) (states u) (states v)
    _ = _ := by rw [matrix_symmetric,lift_fixes J hv]

theorem packet_complement (J : ℝ) {u : Configuration (n+2) → D n}
    (hf : states u ∈ antisymmetric) (hz : spinZ (states u) = J • states u) :
    states (u-packet J u) ∈ antisymmetric ∧
      spinZ (states (u-packet J u)) = J • states (u-packet J u) := by
  have hs : states (u-packet J u) = states u-states (packet J u) := by
    funext σ
    exact (stateLinear (n+2)).map_sub (u σ) (packet J u σ)
  have hp := packet_fermionic J hf
  have hZ := (packet_highest J u).1
  rw [hs]
  constructor
  · intro τ
    funext σ
    have h₁ := congrFun (hf τ) σ
    have h₂ := congrFun (hp τ) σ
    change permPullback τ (states u (σ ∘ τ.symm)) = exchangeSign τ • states u σ at h₁
    change permPullback τ (states (packet J u) (σ ∘ τ.symm)) =
      exchangeSign τ • states (packet J u) σ at h₂
    change permPullback τ (states u (σ ∘ τ.symm)-states (packet J u) (σ ∘ τ.symm)) =
      exchangeSign τ • (states u σ-states (packet J u) σ)
    rw [map_sub,h₁,h₂,smul_sub]
  · funext σ
    have h₁ := congrFun hz σ
    have h₂ := congrFun hZ σ
    change weight σ • states u σ = J • states u σ at h₁
    change weight σ • states (packet J u) σ = J • states (packet J u) σ at h₂
    change weight σ • (states u σ-states (packet J u) σ) =
      J • (states u σ-states (packet J u) σ)
    rw [smul_sub,smul_sub,h₁,h₂]

end Physical
end MaYang.HighestProjection
