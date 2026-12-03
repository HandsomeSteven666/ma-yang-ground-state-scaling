import Mathlib.Analysis.InnerProductSpace.Basic

/-! The projection occupation bound used on fixed-site antisymmetric fibers. -/
open scoped BigOperators InnerProductSpace
namespace MaYang.PauliOccupation

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthogonal family of components of one vector can spend at most
the squared norm of that vector. -/
theorem components_le (s : Finset ι) (u : H) (v : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i,v j⟫_ℝ = 0)
    (hproj : ∀ i ∈ s, ⟪v i,u⟫_ℝ = ‖v i‖^2) :
    (∑ i ∈ s, ‖v i‖^2) ≤ ‖u‖^2 := by
  classical
  let w := ∑ i ∈ s, v i
  have hi : ⟪w,u⟫_ℝ = ∑ i ∈ s, ‖v i‖^2 := by
    rw [sum_inner]
    exact Finset.sum_congr rfl hproj
  have hw : ‖w‖^2 = ∑ i ∈ s, ‖v i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold w
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
    · exact real_inner_self_eq_norm_sq _
    · intro j hj hji
      exact horth i hi j hj (Ne.symm hji)
  have hd := sq_nonneg ‖w-u‖
  rw [norm_sub_sq_real,hi,hw] at hd
  linarith only [hd]

/-- The occupation inequality for coordinate projections. The vanishing
mixed projection is required only on the actual vector. -/
theorem projections_le (s : Finset ι) (u : H) (P : ι → H →L[ℝ] H)
    (hsym : ∀ i ∈ s, ∀ x y, ⟪P i x,y⟫_ℝ = ⟪x,P i y⟫_ℝ)
    (hidem : ∀ i ∈ s, P i (P i u) = P i u)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i (P j u) = 0) :
    (∑ i ∈ s, ‖P i u‖^2) ≤ ‖u‖^2 := by
  apply components_le s u (fun i => P i u)
  · intro i hi j hj h
    rw [hsym i hi,hcross i hi j hj h,inner_zero_right]
  · intro i hi
    rw [← real_inner_self_eq_norm_sq,← hsym i hi,hidem i hi]

/-- Symmetric double occupation vanishes on a vector odd under the same
exchange. This uses no assertion about a particular physical projection. -/
theorem double_apply_zero_of_exchange (A T : H →L[ℝ] H) (u : H)
    (hodd : T u = -u) (heven : A (T u) = A u) : A u = 0 := by
  rw [hodd, map_neg] at heven
  have hz : (2:ℝ) • A u = 0 := by
    calc
      _ = A u + A u := two_smul ℝ _
      _ = -(A u)+A u := congrArg (fun x => x+A u) heven.symm
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.1 hz).resolve_left (by norm_num)

section Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem complex_components_le (s : Finset ι) (u : E) (v : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i≠j → ⟪v i,v j⟫_ℂ = 0)
    (hproj : ∀ i ∈ s, ⟪v i,u⟫_ℂ = ((‖v i‖^2:ℝ):ℂ)) :
    (∑ i ∈ s, ‖v i‖^2) ≤ ‖u‖^2 := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  apply components_le s u v
  · intro i hi j hj hij
    change (⟪v i,v j⟫_ℂ).re = _
    simp [horth i hi j hj hij]
  · intro i hi
    change (⟪v i,u⟫_ℂ).re = _
    rw [hproj i hi,Complex.ofReal_re]

end Complex

end MaYang.PauliOccupation
