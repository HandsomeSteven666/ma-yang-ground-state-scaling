import MaYang.SlaterPointSeed

/-! A real symmetric projection on finitely many spin labels lifts
to exact energy splittings in every physical linear graph slot. -/
open scoped BigOperators RealInnerProductSpace

namespace MaYang.SpinProjectionLift
open PhysicalSpin
variable {I : Type*} [Fintype I]
variable {H K : Type*} [AddCommGroup H] [Module ℝ H]

noncomputable def lift (A : Matrix I I ℝ) (u : I → H) : I → H :=
  fun i => ∑ j, A i j • u j

theorem lift_map [AddCommGroup K] [Module ℝ K] (D : H →ₗ[ℝ] K)
    (A : Matrix I I ℝ) (u : I → H) :
    (fun i => D (lift A u i)) = lift A (fun i => D (u i)) := by
  funext i
  simp [lift,map_sum]

theorem lift_sub (A : Matrix I I ℝ) (u v : I → H) :
    lift A (u-v) = lift A u-lift A v := by
  funext i
  simp [lift,smul_sub,Finset.sum_sub_distrib]

theorem lift_mul (A B : Matrix I I ℝ) (u : I → H) :
    lift (A*B) u = lift A (lift B u) := by
  funext i
  simp only [lift,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_comm

section Hilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem lift_adjoint (A : Matrix I I ℝ) (u v : I → V) :
    (∑ i, ⟪lift A u i, v i⟫) = ∑ j, ⟪u j, lift A.transpose v j⟫ := by
  simp only [lift,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    Matrix.transpose_apply]
  exact Finset.sum_comm

theorem lift_orthogonal (A : Matrix I I ℝ) (hs : A.transpose = A) (hi : A*A = A)
    (u : I → V) :
    (∑ i, ⟪lift A u i, (u-lift A u) i⟫) = 0 := by
  rw [lift_adjoint,hs,lift_sub,← lift_mul,hi,sub_self]
  simp

theorem lift_split_norm (A : Matrix I I ℝ) (hs : A.transpose = A) (hi : A*A = A)
    (u : I → V) :
    (∑ i, ‖u i‖^2) = (∑ i, ‖lift A u i‖^2) + (∑ i, ‖(u-lift A u) i‖^2) := by
  let v := lift A u
  let w := u-v
  have huv : u = v+w := by dsimp [w]; abel
  calc
    _ = ∑ i, ‖v i + w i‖^2 := by exact congrArg (fun z : I → V => ∑ i, ‖z i‖^2) huv
    _ = (∑ i, ‖v i‖^2) + (∑ i, ‖w i‖^2) := by
      simp_rw [norm_add_sq_real,Finset.sum_add_distrib,← Finset.mul_sum]
      change (∑ i, ‖v i‖^2) + 2 * (∑ i, ⟪v i,w i⟫) + (∑ i, ‖w i‖^2) = _
      have ho := lift_orthogonal A hs hi u
      change (∑ i, ⟪v i,w i⟫) = 0 at ho
      rw [ho]
      ring

theorem lift_split_mapped (A : Matrix I I ℝ) (hs : A.transpose = A) (hi : A*A = A)
    (D : H →ₗ[ℝ] V) (u : I → H) :
    (∑ i, ‖D (u i)‖^2) = (∑ i, ‖D (lift A u i)‖^2) +
      (∑ i, ‖D ((u-lift A u) i)‖^2) := by
  have h := lift_split_norm A hs hi (fun i => D (u i))
  rw [← lift_map] at h
  simpa only [Pi.sub_apply,map_sub] using h

end Hilbert

section Physical
open MeasureTheory ManyBodyCoordinates CartesianWeakGraph CartesianFormComplete
open TrappedGraphLinear CartesianTraceLinear CartesianContactSum PhysicalLadderEnergy
variable {n : ℕ}

noncomputable local instance (N : ℕ) : InnerProductSpace ℝ (Ltwo N) :=
  InnerProductSpace.rclikeToReal ℂ _
noncomputable local instance (N : ℕ) :
    InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure (Cartesian N × ℝ))) :=
  InnerProductSpace.rclikeToReal ℂ _

theorem split_totalMass (A : Matrix (Configuration (n+2)) (Configuration (n+2)) ℝ)
    (hs : A.transpose = A) (hi : A*A = A) (u : Configuration (n+2) → D n) :
    totalMass u = totalMass (lift A u) + totalMass (u-lift A u) :=
  lift_split_mapped A hs hi (stateLinear (n+2)) u

set_option maxHeartbeats 900000 in
theorem split_shiftedEnergy (A : Matrix (Configuration (n+2)) (Configuration (n+2)) ℝ)
    (hs : A.transpose = A) (hi : A*A = A) (c : ℝ) (u : Configuration (n+2) → D n) :
    shiftedEnergy c u = shiftedEnergy c (lift A u) + shiftedEnergy c (u-lift A u) := by
  have hm := lift_split_mapped A hs hi (stateLinear (n+2)) u
  have hd (k : Fin (n+2)) := lift_split_mapped A hs hi (derivativeLinear k) u
  have hw (k : Fin (n+2)) := lift_split_mapped A hs hi (multiplierLinear k) u
  have ht (p : Pair n) := lift_split_mapped A hs hi (traceLinear p) u
  simp_rw [shiftedEnergy,shifted_components,Finset.sum_add_distrib,← Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Configuration (n+2)))) (t := (Finset.univ : Finset (Fin (n+2)))),
    Finset.sum_comm (s := (Finset.univ : Finset (Configuration (n+2)))) (t := PairAccounting.pairIndices (Fin (n+2)))]
  simp_rw [hm,hd,hw,ht,Finset.sum_add_distrib]
  ring

end Physical

section Exchange
open FermionicSector ManyBodyCoordinates CartesianWeakGraph
variable {N : ℕ}

def labelPerm (τ : Equiv.Perm (Fin N)) : Equiv.Perm (Configuration N) where
  toFun σ := σ ∘ τ.symm
  invFun σ := σ ∘ τ
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

theorem lift_exchange (A : Matrix (Configuration N) (Configuration N) ℝ)
    (τ : Equiv.Perm (Fin N))
    (h : ∀ σ ρ, A (σ ∘ τ.symm) (ρ ∘ τ.symm) = A σ ρ)
    (u : Configuration N → Ltwo N) :
    exchange τ (lift A u) = lift A (exchange τ u) := by
  funext σ
  change permPullback τ (∑ j, A (σ ∘ τ.symm) j • u j) =
    ∑ j, A σ j • permPullback τ (u (j ∘ τ.symm))
  simp only [map_sum,map_smul]
  symm
  apply Fintype.sum_equiv (labelPerm τ)
  intro ρ
  change A σ ρ • permPullback τ (u (ρ ∘ τ.symm)) =
    A (σ ∘ τ.symm) (ρ ∘ τ.symm) • permPullback τ (u (ρ ∘ τ.symm))
  rw [h]

theorem lift_preserves_antisym (A : Matrix (Configuration N) (Configuration N) ℝ)
    (h : ∀ (τ : Equiv.Perm (Fin N)) σ ρ,
      A (σ ∘ τ.symm) (ρ ∘ τ.symm) = A σ ρ)
    {u : Configuration N → Ltwo N} (hu : u ∈ antisymmetric) :
    lift A u ∈ antisymmetric := by
  intro τ
  rw [lift_exchange A τ (h τ),hu τ]
  funext σ
  simp only [lift,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end Exchange

section SpinConditions
variable {N : ℕ}

theorem lift_columns_highest (J : ℝ) (A : Matrix (Configuration N) (Configuration N) ℝ)
    (h : ∀ ρ, (fun σ => A σ ρ) ∈ highestWeight J) (u : Configuration N → H) :
    lift A u ∈ highestWeight J := by
  constructor
  · funext σ
    simp only [spinZ,lift,Pi.smul_apply,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro ρ _
    have hh := congrFun (h ρ).1 σ
    change weight σ * A σ ρ = J * A σ ρ at hh
    rw [hh]
  · funext σ
    have he (i : Fin N) :
        (if σ i then lift A u (Function.update σ i false) else 0) =
          ∑ ρ, (if σ i then A (Function.update σ i false) ρ else 0) • u ρ := by
      cases hi : σ i <;> simp [hi,lift]
    change (∑ i, if σ i then lift A u (Function.update σ i false) else 0) = 0
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro ρ _
    rw [← Finset.sum_smul]
    have hs := congrFun (h ρ).2 σ
    change (∑ i, if σ i then A (Function.update σ i false) ρ else 0) = 0 at hs
    rw [hs,zero_smul]

end SpinConditions
end MaYang.SpinProjectionLift
