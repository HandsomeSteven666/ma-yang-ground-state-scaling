import MaYang.CartesianFormComplete

/-! Real linearity of the original weak trapped domain. -/
open MeasureTheory Filter
namespace MaYang.TrappedGraphLinear
open ManyBodyCoordinates CartesianWeak CartesianWeakGraph CartesianFormComplete
variable {N : ℕ}

private theorem integral_zeroLp (k : Cartesian N → ℝ) :
    (∫ x, k x • (0 : Ltwo N) x) = 0 := by
  have h : (fun x => k x • (0 : Ltwo N) x) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian N))] with x hx
    rw [hx]
    simp
  rw [integral_congr_ae h,integral_zero]

theorem trapped_zero (N : ℕ) : (0 : Space N) ∈ trappedGraph N := by
  refine ⟨?_,?_⟩
  · intro k φ _ _
    change (∫ x, φ x • (0 : Ltwo N) x) +
      (∫ x, fderiv ℝ φ x (Pi.single k 1) • (0 : Ltwo N) x) = 0
    rw [integral_zeroLp,integral_zeroLp,add_zero]
  · intro k
    change (⇑(0 : Ltwo N) : Cartesian N → ℂ) =ᵐ[volume] fun x => x k • (0 : Ltwo N) x
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian N))] with x hx
    simp only [hx, Pi.zero_apply, smul_zero]

private theorem integral_smul_lp (c : ℝ) (k : Cartesian N → ℝ) (u : Ltwo N) :
    (∫ x, k x • (c • u) x) = c • (∫ x, k x • u x) := by
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c u] with x hx
  change k x • (c • u) x = c • (k x • u x)
  rw [hx]
  exact smul_comm (k x) c (u x)

theorem trapped_smul (c : ℝ) {p : Space N} (hp : p ∈ trappedGraph N) : c • p ∈ trappedGraph N := by
  refine ⟨?_,?_⟩
  · intro i φ hφ hc
    change (∫ x, φ x • (c • p.2.1 i) x) +
      (∫ x, fderiv ℝ φ x (Pi.single i 1) • (c • p.1) x) = 0
    rw [integral_smul_lp,integral_smul_lp,← smul_add,hp.1 i φ hφ hc,smul_zero]
  · intro i
    change (⇑(c • p.2.2 i) : Cartesian N → ℂ) =ᵐ[volume] fun x => x i • (c • p.1) x
    filter_upwards [Lp.coeFn_smul c (p.2.2 i),Lp.coeFn_smul c p.1,hp.2 i] with x h1 h2 h3
    rw [h1,h2]
    simp only [Pi.smul_apply,h3]
    exact smul_comm _ _ _

noncomputable def trappedSubmodule (N : ℕ) : Submodule ℝ (Space N) where
  carrier := trappedGraph N
  zero_mem' := trapped_zero N
  add_mem' := fun {p q} hp hq => by
    have h := trapped_graph_sub hp (trapped_graph_sub (trapped_zero N) hq)
    simpa only [zero_sub,sub_neg_eq_add] using h
  smul_mem' := trapped_smul

theorem trappedSubmodule_closed (N : ℕ) :
    IsClosed (trappedSubmodule N : Set (Space N)) :=
  trapped_graph_closed N

noncomputable def stateLinear (N : ℕ) : trappedSubmodule N →ₗ[ℝ] Ltwo N where
  toFun p := p.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stateLinear_injective (N : ℕ) : Function.Injective (stateLinear N) :=
  fun p q he => Subtype.ext (graph_state_injective p.property q.property he)

noncomputable def derivativeLinear (k : Fin N) : trappedSubmodule N →ₗ[ℝ] Ltwo N where
  toFun p := p.val.2.1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def multiplierLinear (k : Fin N) : trappedSubmodule N →ₗ[ℝ] Ltwo N where
  toFun p := p.val.2.2 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end MaYang.TrappedGraphLinear
