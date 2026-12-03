import MaYang.CanonicalBulkMinority
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Finite-dimensional Yang S-matrix algebra on `ℂ[S_N]`, wall continuity and
jump identities, Yang-Baxter equation, and pigeonhole annihilation of string
clusters on the two-species physical subspace `Vphys`. -/

open Set Finset Function
open scoped BigOperators ComplexOrder

namespace MaYang.YangMatrix

open PhysicalSpin SpinWeights CanonicalBulkMinority CanonicalBulkRationalRay

abbrev PermN (N : ℕ) := Equiv.Perm (Fin N)

/-- The finite-dimensional complex state space `ℂ[S_N]`. -/
abbrev StateVec (N : ℕ) := PermN N → ℂ

/-- Right-multiplication representation of `S_N` on `StateVec N`:
`(rightAct s v) τ = v (τ * s)`. This is a left group action (`rightAct (s₁ * s₂) = rightAct s₁ * rightAct s₂`)
and commutes with left multiplication (particle-label permutations). -/
def rightAct {N : ℕ} (s : PermN N) : Module.End ℂ (StateVec N) where
  toFun v τ := v (τ * s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rightAct_apply {N : ℕ} (s : PermN N) (v : StateVec N) (τ : PermN N) :
    rightAct s v τ = v (τ * s) := rfl

theorem rightAct_one {N : ℕ} : rightAct (1 : PermN N) = 1 :=
  LinearMap.ext fun v => funext fun τ => by simp

theorem rightAct_mul {N : ℕ} (s₁ s₂ : PermN N) :
    rightAct (s₁ * s₂) = rightAct s₁ * rightAct s₂ :=
  LinearMap.ext fun v => funext fun τ => by simp [Module.End.mul_apply, mul_assoc]

theorem rightAct_swap_sq {N : ℕ} (i j : Fin N) :
    rightAct (Equiv.swap i j) * rightAct (Equiv.swap i j) = 1 := by
  rw [← rightAct_mul, Equiv.swap_mul_self, rightAct_one]

/-- The adjacent transposition `s_i = swap(i, i+1)` for `i + 1 < N`. -/
def adjSwap {N : ℕ} (i : ℕ) (hi : i + 1 < N) : PermN N :=
  Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩

theorem adjSwap_sq {N : ℕ} (i : ℕ) (hi : i + 1 < N) :
    adjSwap i hi * adjSwap i hi = 1 :=
  Equiv.swap_mul_self _ _

theorem adjSwap_braid {N : ℕ} (i : ℕ) (hi : i + 2 < N) :
    adjSwap i (by omega) * adjSwap (i + 1) hi * adjSwap i (by omega) =
      adjSwap (i + 1) hi * adjSwap i (by omega) * adjSwap (i + 1) hi := by
  ext k
  simp only [adjSwap, Equiv.Perm.mul_apply]
  have h01 : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have h12 : (⟨i + 1, by omega⟩ : Fin N) ≠ ⟨i + 2, hi⟩ := by intro h; simp [Fin.ext_iff] at h
  have h02 : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 2, hi⟩ := by intro h; simp [Fin.ext_iff] at h
  by_cases hk0 : k = ⟨i, by omega⟩
  · subst hk0; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, h01, h12, h02, h01.symm, h12.symm, h02.symm]
  · by_cases hk1 : k = ⟨i + 1, by omega⟩
    · subst hk1; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, h01, h12, h02, h01.symm, h12.symm, h02.symm]
    · by_cases hk2 : k = ⟨i + 2, hi⟩
      · subst hk2; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, h01, h12, h02, h01.symm, h12.symm, h02.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne, hk0, hk1, hk2]

theorem adjSwap_comm {N : ℕ} {i j : ℕ} (hi : i + 1 < N) (hj : j + 1 < N)
    (hdist : i + 1 < j ∨ j + 1 < i) :
    adjSwap i hi * adjSwap j hj = adjSwap j hj * adjSwap i hi := by
  ext k
  simp only [adjSwap, Equiv.Perm.mul_apply]
  have h1 : (⟨i, by omega⟩ : Fin N) ≠ ⟨j, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
  have h2 : (⟨i, by omega⟩ : Fin N) ≠ ⟨j + 1, hj⟩ := by intro h; simp [Fin.ext_iff] at h; omega
  have h3 : (⟨i + 1, hi⟩ : Fin N) ≠ ⟨j, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
  have h4 : (⟨i + 1, hi⟩ : Fin N) ≠ ⟨j + 1, hj⟩ := by intro h; simp [Fin.ext_iff] at h; omega
  by_cases hk1 : k = ⟨i, by omega⟩
  · subst hk1; simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]
  · by_cases hk2 : k = ⟨i + 1, hi⟩
    · subst hk2; simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]
    · by_cases hk3 : k = ⟨j, by omega⟩
      · subst hk3; simp [Equiv.swap_apply_of_ne_of_ne, h1.symm, h2.symm, h3.symm, h4.symm]
      · by_cases hk4 : k = ⟨j + 1, hj⟩
        · subst hk4; simp [Equiv.swap_apply_of_ne_of_ne, h1.symm, h2.symm, h3.symm, h4.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne, hk1, hk2, hk3, hk4]

/-! ### The Yang S-matrix `Y_i(u) = (u * rightAct s_i - i a) / (u + i a)` -/

noncomputable def yangNum {N : ℕ} (a : ℝ) (s : PermN N) (u : ℂ) : Module.End ℂ (StateVec N) :=
  u • rightAct s - ((Complex.I * (a : ℂ)) • (1 : Module.End ℂ (StateVec N)))

noncomputable def yangDen (a : ℝ) (u : ℂ) : ℂ :=
  u + Complex.I * (a : ℂ)

noncomputable def yangS {N : ℕ} (a : ℝ) (s : PermN N) (u : ℂ) : Module.End ℂ (StateVec N) :=
  (yangDen a u)⁻¹ • yangNum a s u

theorem yangNum_mul_inv {N : ℕ} (a : ℝ) (s : PermN N) (hs : s * s = 1) (u : ℂ) :
    yangNum a s u * yangNum a s (-u) = (yangDen a u * yangDen a (-u)) • 1 := by
  refine LinearMap.ext fun v => funext fun τ => ?_
  unfold yangNum yangDen
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rightAct_apply]
  have hτ : τ * s * s = τ := by rw [mul_assoc, hs, mul_one]
  rw [hτ]
  ring

theorem yangS_inv {N : ℕ} (a : ℝ) (s : PermN N) (hs : s * s = 1) {u : ℂ}
    (hu1 : yangDen a u ≠ 0) (hu2 : yangDen a (-u) ≠ 0) :
    yangS a s u * yangS a s (-u) = 1 := by
  unfold yangS
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, yangNum_mul_inv a s hs u,
    smul_smul, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero hu1 hu2), one_smul]

theorem yangS_zero {N : ℕ} {a : ℝ} (ha : a ≠ 0) (s : PermN N) :
    yangS a s 0 = -1 := by
  have hden : yangDen a 0 = Complex.I * (a : ℂ) := by simp [yangDen]
  have hne : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
  unfold yangS yangNum
  rw [hden, zero_smul, zero_sub, smul_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Key antisymmetrizer cancellation: `Y(u) * (1 - rightAct s) = -(1 - rightAct s)` identically! -/
theorem yangS_mul_antisym {N : ℕ} (a : ℝ) (s : PermN N) (hs : s * s = 1) {u : ℂ}
    (hu : yangDen a u ≠ 0) :
    yangS a s u * (1 - rightAct s) = -(1 - rightAct s) := by
  refine LinearMap.ext fun v => funext fun τ => ?_
  unfold yangS yangNum
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, rightAct_apply]
  have hτ : τ * s * s = τ := by rw [mul_assoc, hs, mul_one]
  rw [hτ]
  have hcalc : u * (v (τ * s) - v τ) - Complex.I * (a : ℂ) * (v τ - v (τ * s)) =
      -(yangDen a u) * (v τ - v (τ * s)) := by
    unfold yangDen; ring
  rw [hcalc, ← mul_assoc, mul_neg, inv_mul_cancel₀ hu, neg_one_mul, neg_sub]

/-- Yang-Baxter equation for the numerators `yangNum` (valid for ALL `u, v ∈ ℂ`). -/
theorem yangNum_braid {N : ℕ} (a : ℝ) (s₁ s₂ : PermN N)
    (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) (hbraid : s₁ * s₂ * s₁ = s₂ * s₁ * s₂)
    (u v : ℂ) :
    yangNum a s₁ u * yangNum a s₂ (u + v) * yangNum a s₁ v =
      yangNum a s₂ v * yangNum a s₁ (u + v) * yangNum a s₂ u := by
  refine LinearMap.ext fun w => funext fun τ => ?_
  simp only [yangNum, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rightAct_apply]
  have h1 : τ * s₁ * s₁ = τ := by rw [mul_assoc, hs₁, mul_one]
  have h2 : τ * s₂ * s₂ = τ := by rw [mul_assoc, hs₂, mul_one]
  have hb : τ * s₁ * s₂ * s₁ = τ * s₂ * s₁ * s₂ := by
    calc τ * s₁ * s₂ * s₁ = τ * (s₁ * s₂ * s₁) := by simp [mul_assoc]
      _ = τ * (s₂ * s₁ * s₂) := by rw [hbraid]
      _ = τ * s₂ * s₁ * s₂ := by simp [mul_assoc]
  rw [h1, h2, hb]
  ring

theorem yangS_braid {N : ℕ} (a : ℝ) (s₁ s₂ : PermN N)
    (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) (hbraid : s₁ * s₂ * s₁ = s₂ * s₁ * s₂)
    (u v : ℂ) :
    yangS a s₁ u * yangS a s₂ (u + v) * yangS a s₁ v =
      yangS a s₂ v * yangS a s₁ (u + v) * yangS a s₂ u := by
  unfold yangS
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [yangNum_braid a s₁ s₂ hs₁ hs₂ hbraid u v]
  congr 1
  ring

theorem yangS_comm {N : ℕ} (a : ℝ) {s₁ s₂ : PermN N} (hc : s₁ * s₂ = s₂ * s₁) (u v : ℂ) :
    yangS a s₁ u * yangS a s₂ v = yangS a s₂ v * yangS a s₁ u := by
  refine LinearMap.ext fun w => funext fun τ => ?_
  simp only [yangS, yangNum, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rightAct_apply]
  have h1 : τ * s₁ * s₂ = τ * s₂ * s₁ := by rw [mul_assoc, hc, ← mul_assoc]
  rw [h1]
  ring

/-! ### Wall continuity & jump algebra for a single pair `{π, π * s_i}` -/

theorem wall_continuity_pair {N : ℕ} (a : ℝ) (s : PermN N) (hs : s * s = 1) {u : ℂ}
    (hu : yangDen a u ≠ 0) :
    (rightAct s - 1) * (1 + yangS a s u) = 0 := by
  refine LinearMap.ext fun w => funext fun τ => ?_
  simp only [yangS, yangNum, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, rightAct_apply]
  have hτ : τ * s * s = τ := by rw [mul_assoc, hs, mul_one]
  rw [hτ]
  have h1 : w (τ * s) + (yangDen a u)⁻¹ * (u * w τ - Complex.I * (a : ℂ) * w (τ * s)) -
      (w τ + (yangDen a u)⁻¹ * (u * w (τ * s) - Complex.I * (a : ℂ) * w τ)) =
      (1 - (yangDen a u)⁻¹ * (u + Complex.I * (a : ℂ))) * (w (τ * s) - w τ) := by ring
  rw [h1]
  change (1 - (yangDen a u)⁻¹ * yangDen a u) * (w (τ * s) - w τ) = 0
  rw [inv_mul_cancel₀ hu, sub_self, zero_mul]

theorem wall_jump_pair {N : ℕ} (a : ℝ) (s : PermN N) (hs : s * s = 1) {u : ℂ}
    (hu : yangDen a u ≠ 0) :
    (Complex.I * u) • ((1 + rightAct s) * (1 - yangS a s u)) =
      (-2 * (a : ℂ)) • (1 + yangS a s u) := by
  refine LinearMap.ext fun w => funext fun τ => ?_
  simp only [yangS, yangNum, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, rightAct_apply]
  have hτ : τ * s * s = τ := by rw [mul_assoc, hs, mul_one]
  rw [hτ]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hd : yangDen a u = u + Complex.I * (a : ℂ) := rfl
  field_simp [hu]
  rw [hd]
  linear_combination
    (2 * (a : ℂ) * u * w τ + 2 * (a : ℂ) * u * w (τ * s)) * hI

/-! ### Physical two-species antisymmetric subspace `Vphys` and pigeonhole annihilation -/

/-- The physical subspace of `StateVec N`: antisymmetric under left multiplication by
same-species transpositions `swap p q` (where `σ₀ p = σ₀ q`). -/
noncomputable def Vphys {N : ℕ} (σ₀ : Configuration N) : Submodule ℂ (StateVec N) where
  carrier := {v | ∀ (p q : Fin N), p ≠ q → σ₀ p = σ₀ q → ∀ τ : PermN N,
    v (Equiv.swap p q * τ) = -v τ}
  add_mem' ha hb p q hpq hσ τ := by
    simp only [Pi.add_apply, ha p q hpq hσ τ, hb p q hpq hσ τ]; ring
  zero_mem' _ _ _ _ _ := by simp
  smul_mem' c v hv p q hpq hσ τ := by
    simp only [Pi.smul_apply, smul_eq_mul, hv p q hpq hσ τ]; ring

theorem rightAct_mem_Vphys {N : ℕ} {σ₀ : Configuration N} (s : PermN N)
    {v : StateVec N} (hv : v ∈ Vphys σ₀) : rightAct s v ∈ Vphys σ₀ := by
  intro p q hpq hσ τ
  simp only [rightAct_apply, mul_assoc]
  exact hv p q hpq hσ (τ * s)

theorem yangS_mem_Vphys {N : ℕ} {σ₀ : Configuration N} (a : ℝ) (s : PermN N) (u : ℂ)
    {v : StateVec N} (hv : v ∈ Vphys σ₀) : yangS a s u v ∈ Vphys σ₀ := by
  unfold yangS yangNum
  exact (Vphys σ₀).smul_mem _ ((Vphys σ₀).sub_mem ((Vphys σ₀).smul_mem _ (rightAct_mem_Vphys s hv))
    ((Vphys σ₀).smul_mem _ hv))

private theorem perm_mul_swap {N : ℕ} (τ : PermN N) (i j : Fin N) :
    τ * Equiv.swap i j = Equiv.swap (τ i) (τ j) * τ := by
  ext k
  simp only [Equiv.Perm.mul_apply]
  by_cases hki : k = i
  · subst hki; simp [Equiv.swap_apply_left]
  · by_cases hkj : k = j
    · subst hkj; simp [Equiv.swap_apply_right]
    · have h1 : τ k ≠ τ i := fun h => hki (τ.injective h)
      have h2 : τ k ≠ τ j := fun h => hkj (τ.injective h)
      simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Any `v ∈ Vphys σ₀` that is fixed by `rightAct (swap i j)` for all `i, j ∈ B` vanishes
whenever `|B| ≥ 3` (pigeonhole exclusion of 3-body and larger clusters). -/
theorem Vphys_zero_of_sym_card_ge_three {N : ℕ} {σ₀ : Configuration N}
    {v : StateVec N} (hv : v ∈ Vphys σ₀) {B : Finset (Fin N)} (hB : 3 ≤ B.card)
    (hsym : ∀ i ∈ B, ∀ j ∈ B, rightAct (Equiv.swap i j) v = v) : v = 0 := by
  funext τ
  have hcard : (Finset.image (fun i => σ₀ (τ i)) B).card < B.card := by
    have h2 : (Finset.image (fun i => σ₀ (τ i)) B).card ≤ 2 :=
      (Finset.card_le_univ _).trans (by decide)
    omega
  obtain ⟨i, hi, j, hj, hij, hσ⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (fun x hx => Finset.mem_image_of_mem _ hx)
  have hfix : v (τ * Equiv.swap i j) = v τ := congrFun (hsym i hi j hj) τ
  have hneg : v (τ * Equiv.swap i j) = -v τ := by
    rw [perm_mul_swap]
    exact hv (τ i) (τ j) (fun h => hij (τ.injective h)) hσ τ
  exact complex_eq_zero_of_eq_neg (hfix.symm.trans hneg)

/-- Any `v ∈ Vphys σ₀` fixed by `p` pairwise disjoint swaps vanishes whenever `p > minorityCount σ₀`. -/
theorem Vphys_zero_of_disjoint_dimers {N : ℕ} {σ₀ : Configuration N}
    {v : StateVec N} (hv : v ∈ Vphys σ₀) {p : ℕ} (hp : minorityCount σ₀ < p)
    (a b : Fin p → Fin N)
    (hab : ∀ k, a k ≠ b k)
    (hdisj : ∀ k l, k ≠ l → a k ≠ a l ∧ a k ≠ b l ∧ b k ≠ a l ∧ b k ≠ b l)
    (hsym : ∀ k, rightAct (Equiv.swap (a k) (b k)) v = v) : v = 0 := by
  funext τ
  by_contra hnz
  have hopp : ∀ k : Fin p, σ₀ (τ (a k)) ≠ σ₀ (τ (b k)) := by
    intro k hσ
    have hfix : v (τ * Equiv.swap (a k) (b k)) = v τ := congrFun (hsym k) τ
    have hneg : v (τ * Equiv.swap (a k) (b k)) = -v τ := by
      rw [perm_mul_swap]
      exact hv (τ (a k)) (τ (b k)) (fun h => hab k (τ.injective h)) hσ τ
    exact hnz (complex_eq_zero_of_eq_neg (hfix.symm.trans hneg))
  let pickDown (k : Fin p) : Fin N := if σ₀ (τ (a k)) = false then τ (a k) else τ (b k)
  let pickUp (k : Fin p) : Fin N := if σ₀ (τ (a k)) = true then τ (a k) else τ (b k)
  have hDown_spin (k : Fin p) : σ₀ (pickDown k) = false := by
    dsimp [pickDown]
    split_ifs with h
    · exact h
    · cases ha' : σ₀ (τ (a k)) <;> cases hb' : σ₀ (τ (b k))
      · exact absurd (ha'.trans hb'.symm) (hopp k)
      · exact absurd ha' h
      · rfl
      · exact absurd (ha'.trans hb'.symm) (hopp k)
  have hUp_spin (k : Fin p) : σ₀ (pickUp k) = true := by
    dsimp [pickUp]
    split_ifs with h
    · exact h
    · cases ha' : σ₀ (τ (a k)) <;> cases hb' : σ₀ (τ (b k))
      · exact absurd (ha'.trans hb'.symm) (hopp k)
      · rfl
      · exact absurd ha' h
      · exact absurd (ha'.trans hb'.symm) (hopp k)
  have hDown_inj : Function.Injective pickDown := by
    intro k l heq
    by_contra hne
    obtain ⟨h1, h2, h3, h4⟩ := hdisj k l hne
    dsimp only [pickDown] at heq
    by_cases hk : σ₀ (τ (a k)) = false <;> by_cases hl : σ₀ (τ (a l)) = false
    · rw [if_pos hk, if_pos hl] at heq; exact h1 (τ.injective heq)
    · rw [if_pos hk, if_neg hl] at heq; exact h2 (τ.injective heq)
    · rw [if_neg hk, if_pos hl] at heq; exact h3 (τ.injective heq)
    · rw [if_neg hk, if_neg hl] at heq; exact h4 (τ.injective heq)
  have hUp_inj : Function.Injective pickUp := by
    intro k l heq
    by_contra hne
    obtain ⟨h1, h2, h3, h4⟩ := hdisj k l hne
    dsimp only [pickUp] at heq
    by_cases hk : σ₀ (τ (a k)) = true <;> by_cases hl : σ₀ (τ (a l)) = true
    · rw [if_pos hk, if_pos hl] at heq; exact h1 (τ.injective heq)
    · rw [if_pos hk, if_neg hl] at heq; exact h2 (τ.injective heq)
    · rw [if_neg hk, if_pos hl] at heq; exact h3 (τ.injective heq)
    · rw [if_neg hk, if_neg hl] at heq; exact h4 (τ.injective heq)
  have hp_le_down : p ≤ downCount σ₀ := by
    have hsub : Finset.image pickDown Finset.univ ⊆ Finset.univ.filter (fun i => σ₀ i = false) := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDown_spin k⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hDown_inj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hp_le_up : p ≤ upCount σ₀ := by
    have hsub : Finset.image pickUp Finset.univ ⊆ Finset.univ.filter (fun i => σ₀ i = true) := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUp_spin k⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hUp_inj, Finset.card_univ, Fintype.card_fin] at hcard
    have hup : (Finset.univ.filter (fun i : Fin N => σ₀ i = true)).card = upCount σ₀ := by
      unfold upCount downCount
      have htot := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ)
        (p := fun i : Fin N => σ₀ i = false)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      have hcomp : Finset.univ.filter (fun i : Fin N => ¬ σ₀ i = false) =
          Finset.univ.filter (fun i : Fin N => σ₀ i = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases σ₀ i <;> decide
      rw [hcomp] at htot
      omega
    omega
  unfold minorityCount at hp
  omega

end MaYang.YangMatrix
