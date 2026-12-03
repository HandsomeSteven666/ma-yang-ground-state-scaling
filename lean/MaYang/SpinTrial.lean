import MaYang.SpinWeights

/-! Explicit nonzero highest-weight spin coefficients for physical labels. -/
open scoped BigOperators
namespace MaYang.SpinTrial
open PhysicalSpin SpinWeights
variable {M N : ℕ}

def left (σ : Configuration (M+N)) : Configuration M := σ ∘ Fin.castAdd N
def right (σ : Configuration (M+N)) : Configuration N := σ ∘ Fin.natAdd M

noncomputable def tensor (u : Configuration M → ℝ) (v : Configuration N → ℝ) :
    Configuration (M+N) → ℝ := fun σ => u (left σ) * v (right σ)

theorem weight_tensor (σ : Configuration (M+N)) :
    weight σ = weight (left σ) + weight (right σ) := by
  unfold weight
  exact Fin.sum_univ_add _

private theorem left_update_left (σ : Configuration (M+N)) (i : Fin M) (b : Bool) :
    left (Function.update σ (Fin.castAdd N i) b) = Function.update (left σ) i b := by
  funext j
  by_cases h : j = i
  · subst j
    simp [left]
  · have he : Fin.castAdd N j ≠ Fin.castAdd N i := by
      intro hh
      exact h (Fin.ext (by simpa using congrArg Fin.val hh))
    simp [left,Function.update_of_ne h,Function.update_of_ne he]

private theorem right_update_right (σ : Configuration (M+N)) (i : Fin N) (b : Bool) :
    right (Function.update σ (Fin.natAdd M i) b) = Function.update (right σ) i b := by
  funext j
  by_cases h : j = i
  · subst j
    simp [right]
  · have he : Fin.natAdd M j ≠ Fin.natAdd M i := by
      intro hh
      have hv := congrArg Fin.val hh
      simp at hv
      exact h (Fin.ext (by omega))
    simp [right,Function.update_of_ne h,Function.update_of_ne he]

private theorem right_update_left (σ : Configuration (M+N)) (i : Fin M) (b : Bool) :
    right (Function.update σ (Fin.castAdd N i) b) = right σ := by
  funext j
  have h : Fin.natAdd M j ≠ Fin.castAdd N i := by
    intro he
    have hu := congrArg Fin.val he
    simp at hu
    omega
  simp [right,Function.update_of_ne h]

private theorem left_update_right (σ : Configuration (M+N)) (i : Fin N) (b : Bool) :
    left (Function.update σ (Fin.natAdd M i) b) = left σ := by
  funext j
  have h : Fin.castAdd N j ≠ Fin.natAdd M i := by
    intro he
    have hu := congrArg Fin.val he
    simp at hu
    omega
  simp [left,Function.update_of_ne h]

theorem tensor_raise (u : Configuration M → ℝ) (v : Configuration N → ℝ) :
    spinRaise (tensor u v) = tensor (spinRaise u) v + tensor u (spinRaise v) := by
  funext σ
  simp only [spinRaise,tensor,Fin.sum_univ_add,Pi.add_apply]
  rw [Finset.sum_mul,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change (if σ (Fin.castAdd N i) then _ else _) = _
    have hi : left σ i = σ (Fin.castAdd N i) := rfl
    cases h : σ (Fin.castAdd N i) <;>
      simp [h,hi,left_update_left,right_update_left]
  · apply Finset.sum_congr rfl
    intro i _
    have hi : right σ i = σ (Fin.natAdd M i) := rfl
    cases h : σ (Fin.natAdd M i) <;>
      simp [h,hi,left_update_right,right_update_right]

theorem tensor_highest {a b : ℝ} {u : Configuration M → ℝ} {v : Configuration N → ℝ}
    (hu : u ∈ highestWeight a) (hv : v ∈ highestWeight b) :
    tensor u v ∈ highestWeight (a+b) := by
  refine ⟨?_,?_⟩
  · funext σ
    have h₁ := congrFun hu.1 (left σ)
    have h₂ := congrFun hv.1 (right σ)
    change weight (left σ) * u (left σ) = a * u (left σ) at h₁
    change weight (right σ) * v (right σ) = b * v (right σ) at h₂
    change weight σ * (u (left σ) * v (right σ)) = (a+b) * (u (left σ) * v (right σ))
    rw [weight_tensor]
    linear_combination (v (right σ)) * h₁ + (u (left σ)) * h₂
  · rw [tensor_raise,hu.2,hv.2]
    funext σ
    simp [tensor]

theorem tensor_ne_zero {u : Configuration M → ℝ} {v : Configuration N → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) : tensor u v ≠ 0 := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, u a ≠ 0 := by
    by_contra! hn
    exact hu (funext hn)
  obtain ⟨b,hb⟩ : ∃ b, v b ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  intro h
  have h' := congrFun h (Fin.addCases a b)
  exact mul_ne_zero ha hb (by simpa [tensor,left,right,Function.comp_def] using h')

noncomputable def allUp (K : ℕ) (σ : Configuration K) : ℝ :=
  if ∀ i, σ i = true then 1 else 0

theorem allUp_highest (K : ℕ) : allUp K ∈ highestWeight ((K:ℝ)/2) := by
  refine ⟨?_,?_⟩
  · funext σ
    by_cases h : ∀ i, σ i = true
    · have hw : weight σ = (K:ℝ)/2 := by simp [weight,h,nsmul_eq_mul,div_eq_mul_inv]
      simp [spinZ,allUp,h,hw]
    · simp [spinZ,allUp,h]
  · funext σ
    simp only [spinRaise,Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have h : ¬ ∀ j, Function.update σ i false j = true := by
      intro he
      have hf := he i
      simp at hf
    simp [allUp,h]

theorem allUp_ne_zero (K : ℕ) : allUp K ≠ 0 := by
  intro he
  have h := congrFun he (fun _ => true)
  norm_num [allUp] at h

noncomputable def singlet (σ : Configuration 2) : ℝ :=
  (if σ 0 then 1 else 0) - (if σ 1 then 1 else 0)

theorem singlet_highest : singlet ∈ highestWeight (0:ℝ) := by
  refine ⟨?_,?_⟩
  · funext σ
    cases h0 : σ 0 <;> cases h1 : σ 1 <;>
      norm_num [singlet,spinZ,weight,Fin.sum_univ_two,h0,h1]
  · funext σ
    cases h0 : σ 0 <;> cases h1 : σ 1 <;>
      norm_num [singlet,spinRaise,Fin.sum_univ_two,h0,h1,Function.update_of_ne]

theorem singlet_ne_zero : singlet ≠ 0 := by
  intro he
  have h := congrFun he (fun j => decide (j = 0))
  norm_num [singlet] at h

theorem paired_spin_exists (M : ℕ) :
    ∃ u : Configuration (2*M) → ℝ, u ∈ highestWeight (0:ℝ) ∧ u ≠ 0 := by
  induction M with
  | zero =>
    exact ⟨allUp 0, by simpa using allUp_highest 0, allUp_ne_zero 0⟩
  | succ M ih =>
    obtain ⟨u,hu,hn⟩ := ih
    rw [Nat.mul_succ]
    refine ⟨tensor u singlet, ?_, tensor_ne_zero hn singlet_ne_zero⟩
    simpa using tensor_highest hu singlet_highest

theorem physical_spin_exists (N M : ℕ) (h : 2*M ≤ N) :
    ∃ u : Configuration N → ℝ, u ∈ highestWeight ((N:ℝ)/2-M) ∧ u ≠ 0 := by
  obtain ⟨K,hK⟩ := Nat.exists_eq_add_of_le h
  subst N
  obtain ⟨v,hv,hvn⟩ := paired_spin_exists M
  refine ⟨tensor v (allUp K), ?_, tensor_ne_zero hvn (allUp_ne_zero K)⟩
  have he : ((↑(2*M+K):ℝ)/2-M) = (K:ℝ)/2 := by push_cast; ring
  rw [he]
  simpa using tensor_highest hv (allUp_highest K)

end MaYang.SpinTrial
