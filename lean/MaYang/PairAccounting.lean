import MaYang.WeakContactGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact finite counting for the original relative velocity
(∂ᵢ−∂ⱼ)/2 and the kinetic factor 1/2. -/

open scoped BigOperators RealInnerProductSpace

namespace MaYang.PairAccounting

variable {I H : Type*} [Fintype I] [LinearOrder I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pairIndices (I : Type*) [Fintype I] [LinearOrder I] : Finset (I × I) :=
  Finset.univ.filter fun p => p.1 < p.2

noncomputable def relativeVelocity (v : I → H) (p : I × I) : H :=
  (1 / 2 : ℝ) • (v p.1 - v p.2)

noncomputable def kinetic (v : I → H) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ‖v i‖ ^ 2

omit [LinearOrder I] in
private theorem sum_ordered_norm_sq (v : I → H) :
    (∑ i, ∑ j, ‖v i - v j‖^2) =
      2 * ((Fintype.card I : ℝ) * ∑ i, ‖v i‖^2) - 2 * ‖∑ i, v i‖^2 := by
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

theorem sum_pair_twice (f : I × I → ℝ) (hs : ∀ p, f p.swap = f p)
    (hd : ∀ i, f (i,i) = 0) :
    (∑ p : I × I, f p) = 2 * ∑ p ∈ pairIndices I, f p := by
  classical
  let a : Finset (I × I) := Finset.univ.filter (fun p : I × I => p.1 < p.2)
  let b : Finset (I × I) := Finset.univ.filter (fun p : I × I => p.2 < p.1)
  have hab : Disjoint a b := by
    refine Finset.disjoint_left.2 (fun p ha hb => ?_)
    exact (not_le_of_gt (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hb).2.le
  have hsum : ∑ p ∈ a, f p = ∑ p ∈ b, f p := by
    apply Finset.sum_equiv (Equiv.prodComm I I)
    · intro p
      simp [a,b]
    · intro p _
      exact (hs p).symm
  have ha : a ∪ b ⊆ Finset.univ := by simp
  have hfull : ∑ p ∈ a ∪ b, f p = ∑ p : I × I, f p := by
    apply Finset.sum_subset ha
    intro p _ hp
    have hEq : p.1 = p.2 := by
      rcases lt_trichotomy p.1 p.2 with hlt | h | hgt
      · exact (hp (Finset.mem_union_left _ (by simp [a,hlt]))).elim
      · exact h
      · exact (hp (Finset.mem_union_right _ (by simp [b,hgt]))).elim
    obtain ⟨i,j⟩ := p
    change i = j at hEq
    subst j
    exact hd i
  rw [← hfull, Finset.sum_union hab, ← hsum, two_mul]
  rfl

/-- Exact unordered relative kinetic identity, retaining the
center-of-mass momentum correction. -/
theorem sum_relativeVelocity_sq (v : I → H) :
    (∑ p ∈ pairIndices I, ‖relativeVelocity v p‖^2) =
      ((Fintype.card I : ℝ) * ∑ i, ‖v i‖^2) / 4 - ‖∑ i, v i‖^2 / 4 := by
  let f : I × I → ℝ := fun p => ‖v p.1 - v p.2‖^2
  have hh := sum_pair_twice f (fun p => by simp [f, norm_sub_rev]) (fun i => by simp [f])
  rw [Fintype.sum_prod_type] at hh
  have h := sum_ordered_norm_sq v
  change (∑ i, ∑ j, ‖v i - v j‖^2) = _ at hh
  simp only [relativeVelocity, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    mul_pow, ← Finset.mul_sum]
  change (1/2 : ℝ)^2 * (∑ p ∈ pairIndices I, f p) = _
  linarith only [hh,h]

theorem sum_relativeVelocity_le_kinetic (v : I → H) :
    (∑ p ∈ pairIndices I, ‖relativeVelocity v p‖^2) ≤
      ((Fintype.card I : ℝ) / 2) * kinetic v := by
  rw [sum_relativeVelocity_sq, kinetic]
  nlinarith only [sq_nonneg ‖∑ i, v i‖]

/-- After weak derivative transport and the per-pair trace estimates,
summing them costs N/(4ℓ) times the original kinetic form. Here D
represents squared contact traces and M the state mass. This algebraic
interface does not assert any unproved transport or Hamiltonian facts. -/
theorem sum_contact_bound (v : I → H) (D : I × I → ℝ) (M ℓ : ℝ)
    (hℓ : 0 < ℓ) (h : ∀ p ∈ pairIndices I, D p ≤
      (1/(2*ℓ))*‖relativeVelocity v p‖^2 + (ℓ/2)*M) :
    (∑ p ∈ pairIndices I, D p) ≤
      (Fintype.card I : ℝ)/(4*ℓ) * kinetic v + ((pairIndices I).card : ℝ)*(ℓ/2)*M := by
  have hc := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hc
  apply hc.trans
  have hk := mul_le_mul_of_nonneg_left (sum_relativeVelocity_le_kinetic v)
    (by positivity : 0 ≤ (1/(2*ℓ) : ℝ))
  convert add_le_add_right hk (((pairIndices I).card : ℝ) * (ℓ / 2 * M)) using 1 <;>
    field_simp <;> ring


/-- Number of physical contacts, each unordered pair counted exactly once. -/
theorem pairIndices_card :
    2 * (pairIndices I).card = Fintype.card I * (Fintype.card I - 1) := by
  classical
  let f : I × I → ℝ := fun p => if p.1 = p.2 then 0 else 1
  have h := sum_pair_twice f (fun p => by simp [f,eq_comm]) (fun i => by simp [f])
  have hL : (∑ p : I × I, f p) = ((Finset.univ : Finset I).offDiag.card : ℝ) := by
    let S : Finset (I × I) := (Finset.univ : Finset I).offDiag
    calc
      _ = ∑ p ∈ S, f p := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro p _ hp
        have he : p.1 = p.2 := by simpa [S, Finset.mem_offDiag] using hp
        simp [f,he]
      _ = ∑ _p ∈ S, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [f,(Finset.mem_offDiag.mp hp).2.2]
      _ = _ := by simp [S]
  have hR : (∑ p ∈ pairIndices I, f p) = ((pairIndices I).card : ℝ) := by
    calc
      _ = ∑ _p ∈ pairIndices I, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        simp [f,ne_of_lt hlt]
      _ = _ := by simp
  rw [hL,hR] at h
  have hn : (Finset.univ : Finset I).offDiag.card = 2 * (pairIndices I).card := by
    exact_mod_cast h
  rw [← hn, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]

/-- The contact sum is infinitesimally form bounded with respect to
the original kinetic expression, once the coordinate trace bounds
have been obtained. The coefficient of the mass is explicit. -/
theorem contacts_infinitesimal (v : I → H) (D : I × I → ℝ) (M ε : ℝ)
    (hε : 0 < ε) (h : ∀ ℓ > 0, ∀ p ∈ pairIndices I, D p ≤
      (1/(2*ℓ))*‖relativeVelocity v p‖^2 + (ℓ/2)*M) :
    (∑ p ∈ pairIndices I, D p) ≤ ε * kinetic v +
      ((pairIndices I).card : ℝ)*((Fintype.card I + 1 : ℝ)/(8*ε))*M := by
  let ℓ : ℝ := (Fintype.card I + 1 : ℝ)/(4*ε)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hkin : 0 ≤ kinetic v := by unfold kinetic; positivity
  have hcoef : (Fintype.card I : ℝ)/(4*ℓ) ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < 4*ℓ)).2
    have hh : 4*ℓ*ε = (Fintype.card I : ℝ) + 1 := by dsimp [ℓ]; field_simp; ring
    nlinarith
  refine (sum_contact_bound v D M ℓ hℓ (h ℓ hℓ)).trans ?_
  have hM : (ℓ/2) = (Fintype.card I + 1 : ℝ)/(8*ε) := by dsimp [ℓ]; ring
  rw [hM]
  exact add_le_add (mul_le_mul_of_nonneg_right hcoef hkin) (by ring_nf; rfl)
end MaYang.PairAccounting
