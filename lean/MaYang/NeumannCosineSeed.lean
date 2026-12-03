import MaYang.NeumannGrandPotential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! Cosine Slater determinant on the finite Neumann box. -/

open scoped BigOperators Polynomial
open Polynomial

namespace MaYang.NeumannCosineSeed

private theorem cosinePoly_natDegree (j : ℕ) :
    (Polynomial.Chebyshev.C ℝ (j : ℤ)).natDegree = j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [Polynomial.Chebyshev.C_zero, natDegree_ofNat]
  | one => simp [Polynomial.Chebyshev.C_one]
  | more j h₀ h₁ =>
      have h₁nz : Polynomial.Chebyshev.C ℝ (↑(j+1) : ℤ) ≠ 0 := by
        intro h
        rw [h, natDegree_zero] at h₁
        omega
      have hm : (X * Polynomial.Chebyshev.C ℝ (↑(j+1) : ℤ)).natDegree = j+2 := by
        rw [natDegree_mul X_ne_zero h₁nz, natDegree_X, h₁]
        omega
      have hlt : (Polynomial.Chebyshev.C ℝ (↑j : ℤ)).natDegree <
          (X * Polynomial.Chebyshev.C ℝ (↑(j+1) : ℤ)).natDegree := by omega
      rw [show (↑(j+2) : ℤ) = (j:ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.C_add_two, ← Nat.cast_succ, natDegree_sub_eq_left_of_natDegree_lt hlt, hm]

private theorem cosinePoly_ne_zero (j : ℕ) : Polynomial.Chebyshev.C ℝ (j : ℤ) ≠ 0 := by
  cases j with
  | zero => simp [Polynomial.Chebyshev.C_zero]
  | succ j =>
      intro h
      have hD := cosinePoly_natDegree (j+1)
      rw [h, natDegree_zero] at hD
      omega

private theorem eval_matrix_factor {n : ℕ} (v : Fin n → ℝ) (p : Fin n → ℝ[X])
    (h_deg : ∀ j, (p j).natDegree = j) :
    (Matrix.of fun i j => (p j).eval (v i)) =
      Matrix.vandermonde v * Matrix.of (fun (i j : Fin n) => (p j).coeff (i : ℕ)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
  conv_lhs => rw [(p j).as_sum_range' n (h_deg j ▸ j.isLt)]
  rw [Polynomial.eval_finset_sum, ← Fin.sum_univ_eq_sum_range]
  simp [mul_comm]

private theorem cosinePoly_eval (j : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.C ℝ (j : ℤ)).eval (2 * Real.cos θ) =
      2 * Real.cos ((j : ℝ)*θ) := by
  have h := congrArg (fun p : ℝ[X] => p.eval (Real.cos θ))
    (Polynomial.Chebyshev.C_comp_two_mul_X ℝ (j : ℤ))
  convert h using 1 <;> simp [Polynomial.eval_comp]

/-- The unnormalized determinant of the first n Neumann modes, rows particles. -/
noncomputable def seed {n : ℕ} (L : ℝ) (x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun (i j : Fin n) => Real.cos ((j : ℝ) * (Real.pi * x i / L))).det

/-- The finite-box seed vanishes only at collisions on the closed cube. -/
theorem seed_ne_zero {n : ℕ} {L : ℝ} (hL : 0 < L) (x : Fin n → ℝ)
    (hbox : ∀ i, x i ∈ Set.Icc 0 L) (hx : Function.Injective x) : seed L x ≠ 0 := by
  classical
  let p (j : Fin n) := Polynomial.Chebyshev.C ℝ (j.val : ℤ)
  let v (i : Fin n) := 2 * Real.cos (Real.pi * x i / L)
  have hd (j : Fin n) : (p j).natDegree = j := cosinePoly_natDegree j
  have hv : Function.Injective v := by
    intro i j h
    apply hx
    have hxπ (i : Fin n) : Real.pi * x i / L ∈ Set.Icc 0 Real.pi := by
      refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le (hbox i).1) hL.le, ?_⟩
      exact (div_le_iff₀ hL).mpr (mul_le_mul_of_nonneg_left (hbox i).2 Real.pi_pos.le)
    have h' := Real.strictAntiOn_cos.injOn (hxπ i) (hxπ j) (by dsimp [v] at h; linarith)
    have h'' := (div_left_inj' hL.ne').mp h'
    exact (mul_right_inj' Real.pi_ne_zero).mp h''
  have hcc : (Matrix.of fun (i j : Fin n) => (p j).coeff i).det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular (Matrix.matrixOfPolynomials_blockTriangular p
      (fun j => (hd j).le))]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro j _
    simp only [Matrix.of_apply]
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (cosinePoly_ne_zero j)
  have hh : (Matrix.of fun i j => (p j).eval (v i)).det ≠ 0 := by
    rw [eval_matrix_factor v p hd, Matrix.det_mul]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv) hcc
  have he : (Matrix.of fun i j => (p j).eval (v i)) =
      (2 : ℝ) • (Matrix.of fun (i j : Fin n) => Real.cos ((j : ℝ) * (Real.pi * x i / L))) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, p, v]
    exact cosinePoly_eval j _
  rw [he, Matrix.det_smul] at hh
  exact fun hz => hh (by rw [← seed, hz, mul_zero])


/-- The seed is zero on any same-species collision face. -/
theorem seed_eq_zero_of_collision {n : ℕ} (L : ℝ) (x : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (hx : x i = x j) : seed L x = 0 := by
  unfold seed
  apply Matrix.det_zero_of_row_eq hij
  ext k
  simp [hx]

noncomputable def frequency {n : ℕ} (L : ℝ) (j : Fin n) : ℝ :=
  (j : ℝ) * Real.pi / L

noncomputable def mode {n : ℕ} (L : ℝ) (j : Fin n) (t : ℝ) : ℝ :=
  Real.cos (frequency L j * t)

noncomputable def slope {n : ℕ} (L : ℝ) (j : Fin n) (t : ℝ) : ℝ :=
  -frequency L j * Real.sin (frequency L j * t)

theorem hasDerivAt_mode {n : ℕ} (L : ℝ) (j : Fin n) (t : ℝ) :
    HasDerivAt (mode L j) (slope L j t) t := by
  convert ((hasDerivAt_id t).const_mul (frequency L j)).cos using 1
  simp [slope, mul_comm]

theorem hasDerivAt_slope {n : ℕ} (L : ℝ) (j : Fin n) (t : ℝ) :
    HasDerivAt (slope L j) (-(frequency L j)^2 * mode L j t) t := by
  convert (((hasDerivAt_id t).const_mul (frequency L j)).sin.const_mul
    (-frequency L j)) using 1
  simp only [id_eq, mode]
  ring

@[simp] theorem slope_zero {n : ℕ} (L : ℝ) (j : Fin n) : slope L j 0 = 0 := by
  simp [slope]

@[simp] theorem slope_right {n : ℕ} {L : ℝ} (hL : 0 < L) (j : Fin n) : slope L j L = 0 := by
  have h : frequency L j * L = (j : ℝ) * Real.pi := by
    simp [frequency, hL.ne']
  rw [slope, h]
  change -frequency L j * Real.sin ((j.val : ℝ) * Real.pi) = 0
  simp

private noncomputable def spectator {n : ℕ} (L : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).erase (σ.symm i), mode L j (x (σ j))

private theorem spectator_update {n : ℕ} (L : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℝ) :
    spectator L (Function.update x i t) σ i = spectator L x σ i := by
  apply Finset.prod_congr rfl
  intro j hj
  have h : σ j ≠ i := by
    intro he
    exact (Finset.ne_of_mem_erase hj) (by simpa using congrArg σ.symm he)
  rw [Function.update_of_ne h]

private noncomputable def signedWeight {n : ℕ} (L : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) * spectator L x σ i

private theorem seed_row_expansion {n : ℕ} (L : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    seed L x = ∑ σ : Equiv.Perm (Fin n), signedWeight L x σ i * mode L (σ.symm i) (x i) := by
  unfold seed
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  have hm (j : Fin n) : Real.cos ((j : ℝ) * (Real.pi * x (σ j) / L)) =
      mode L j (x (σ j)) := by
    unfold mode frequency
    congr 1
    ring
  simp only [Matrix.of_apply, hm, signedWeight, spectator, mul_assoc]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (σ.symm i))]
  simp

/-- Actual first Cartesian derivative of the cosine determinant. -/
noncomputable def first {n : ℕ} (L : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), signedWeight L x σ i * slope L (σ.symm i) (x i)

/-- Actual second Cartesian derivative of the cosine determinant. -/
noncomputable def second {n : ℕ} (L : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), signedWeight L x σ i *
    (-(frequency L (σ.symm i))^2 * mode L (σ.symm i) (x i))

theorem hasDerivAt_seed_slice {n : ℕ} (L : ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun z => seed L (Function.update x i z))
      (first L (Function.update x i t) i) t := by
  simp only [first, Function.update_self, signedWeight, spectator_update]
  convert (HasDerivAt.sum (u := Finset.univ) (fun σ (_ : σ ∈ Finset.univ) =>
    (hasDerivAt_mode L (σ.symm i) t).const_mul (signedWeight L x σ i))) using 1
  funext z
  simp [seed_row_expansion L (Function.update x i z) i, signedWeight, spectator_update]

theorem hasDerivAt_first_slice {n : ℕ} (L : ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun z => first L (Function.update x i z) i)
      (second L (Function.update x i t) i) t := by
  simpa only [first, second, Function.update_self, signedWeight, spectator_update] using
    (HasDerivAt.sum (u := Finset.univ) (fun (σ : Equiv.Perm (Fin n)) _ =>
      (hasDerivAt_slope L (σ.symm i) t).const_mul (signedWeight L x σ i)))

/-- No derivative boundary term on either exterior coordinate face. -/
theorem first_zero_on_exterior {n : ℕ} {L : ℝ} (hL : 0 < L) (x : Fin n → ℝ) (i : Fin n)
    (h : x i = 0 ∨ x i = L) : first L x i = 0 := by
  rcases h with h|h <;> simp [first, h, slope_right hL]


private noncomputable def determinantTerm {n : ℕ} (L : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, mode L j (x (σ j))

private theorem signedWeight_mode {n : ℕ} (L : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    signedWeight L x σ i * mode L (σ.symm i) (x i) = determinantTerm L x σ := by
  simp only [signedWeight, spectator, determinantTerm, mul_assoc]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (σ.symm i))]
  simp

/-- The Cartesian Laplacian has eigenvalue twice the finite-box filling cost. -/
theorem seed_laplacian {n : ℕ} (L : ℝ) (x : Fin n → ℝ) :
    (∑ i, second L x i) =
      -2 * NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) n *
        seed L x := by
  classical
  have ht (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      signedWeight L x σ i * (-(frequency L (σ.symm i))^2 * mode L (σ.symm i) (x i)) =
        -(frequency L (σ.symm i))^2 * determinantTerm L x σ := by
    rw [← signedWeight_mode L x σ i]
    ring
  have he : (∑ j : Fin n, -(frequency L j)^2) =
      -2 * NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) n := by
    rw [NeumannGrandPotential.neumannCost, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold frequency NeumannGrandPotential.boxCoeff
    ring
  simp only [second, ht]
  rw [Finset.sum_comm]
  have hh (σ : Equiv.Perm (Fin n)) :
      (∑ i : Fin n, -(frequency L (σ.symm i))^2 * determinantTerm L x σ) =
        (-2 * NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) n) *
          determinantTerm L x σ := by
    rw [← Finset.sum_mul]
    congr 1
    calc
      _ = ∑ j : Fin n, -(frequency L j)^2 :=
        Equiv.sum_comp σ.symm (fun j => -(frequency L j)^2)
      _ = _ := he
  simp_rw [hh]
  rw [← Finset.mul_sum]
  congr 1
  by_cases hn : n = 0
  · subst n
    simp [seed,determinantTerm]
  · obtain i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    rw [seed_row_expansion L x i]
    simp only [signedWeight_mode]


theorem continuous_seed {n : ℕ} (L : ℝ) : Continuous (seed (n := n) L) := by
  unfold seed
  simp only [Matrix.det_apply', Matrix.of_apply]
  fun_prop

theorem continuous_second {n : ℕ} (L : ℝ) (i : Fin n) :
    Continuous (fun x : Fin n → ℝ => second L x i) := by
  unfold second signedWeight spectator mode
  fun_prop


theorem continuous_first {n : ℕ} (L : ℝ) (i : Fin n) :
    Continuous (fun x : Fin n → ℝ => first L x i) := by
  unfold first signedWeight spectator slope mode
  fun_prop

/-- Relabeling the coordinates acts by the permutation sign on the seed. -/
theorem seed_permute {n : ℕ} (L : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    seed L (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * seed L x := by
  unfold seed
  exact
    (Matrix.det_permute σ
      (Matrix.of fun (i j : Fin n) => Real.cos ((j : ℝ) * (Real.pi * x i / L))))

end MaYang.NeumannCosineSeed
