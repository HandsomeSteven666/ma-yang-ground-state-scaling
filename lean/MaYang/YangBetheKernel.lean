import MaYang.YangMatrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Data.Finset.Sort

/-! Bethe-Yang kernel `A_π(z)` and eigenfunction `Φ(x; z)` constructed by coset
induction on `S_N`, avoiding Matsumoto's theorem. Establishes:
1. Wall cocycle `A_{π * s_i}(z) = Y_i(z_{π(i)} - z_{π(i+1)}) * A_π(z)`;
2. Momentum cocycle `A_{s_k * π}(s_k z) = A_π(z) * Y_k(z_{k+1} - z_k)`;
3. Wall continuity `(R_{s_i} - 1) Φ = 0` and wall jump `(∂_i - ∂_{i+1})(1 + R_{s_i}) Φ = -2a Φ`;
4. Yang symmetry `Φ(x; s_k z) = Φ(x; z) * Y_k(z_{k+1} - z_k)` and diagonal vanishing `Φ(x; z) = 0` on `z_j = z_l`;
5. Exact polynomial-denominator clearing `P(x; z) = (∏_{j < l} (z_j - z_l + ia)) Φ(x; z)`,
   holomorphy of `A_π(z)` away from its inversion poles `{j < l | π⁻¹ j > π⁻¹ l}`,
   and preservation of the physical subspace `Vphys σ₀`. -/

open Set Finset Function Complex
open scoped BigOperators

namespace MaYang.YangBetheKernel

open PhysicalSpin YangMatrix

/-! ### Coset shift permutations `shiftUp` and inversion pairs -/

/-- The right-shift cycle `s_{m-1} * s_{m-2} * ... * s_k` sending `k ↦ m` and shifting
`k+1..m` down by 1, fixing all indices outside `[k, m]`. Defined by recursion on `m - k`. -/
def shiftUp {N : ℕ} (k m : ℕ) (hkm : k ≤ m) (hm : m < N) : PermN N :=
  if h : k = m then 1
  else shiftUp (k + 1) m (by omega) hm * adjSwap k (by omega)
termination_by m - k

theorem shiftUp_self {N : ℕ} (m : ℕ) (hm : m < N) :
    shiftUp m m le_rfl hm = 1 := by
  rw [shiftUp]; simp

theorem shiftUp_step {N : ℕ} (k m : ℕ) (hkm : k < m) (hm : m < N) :
    shiftUp k m (le_of_lt hkm) hm = shiftUp (k + 1) m hkm hm * adjSwap k (by omega) := by
  rw [shiftUp]; simp [Nat.ne_of_lt hkm]

theorem shiftUp_apply_eq {N : ℕ} (k m : ℕ) (hkm : k ≤ m) (hm : m < N) :
    shiftUp k m hkm hm ⟨k, by omega⟩ = ⟨m, hm⟩ := by
  induction h : m - k generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq; simp [shiftUp_self]
  | succ d ih =>
    have hlt : k < m := by omega
    rw [shiftUp_step k m hlt hm, Equiv.Perm.mul_apply]
    have hswap : adjSwap (N := N) k (by omega) ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
      simp [adjSwap]
    rw [hswap]
    exact ih (k + 1) (by omega) (by omega)

theorem shiftUp_apply_lt {N : ℕ} (k m : ℕ) (hkm : k ≤ m) (hm : m < N)
    (j : Fin N) (hj : j.val < k) :
    shiftUp k m hkm hm j = j := by
  induction h : m - k generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq; simp [shiftUp_self]
  | succ d ih =>
    have hlt : k < m := by omega
    rw [shiftUp_step k m hlt hm, Equiv.Perm.mul_apply]
    have hne1 : j ≠ ⟨k, by omega⟩ := by intro heq; rw [heq] at hj; exact lt_irrefl _ hj
    have hne2 : j ≠ ⟨k + 1, by omega⟩ := by intro heq; rw [heq] at hj; dsimp at hj; omega
    rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact ih (k + 1) (by omega) (by omega) (by omega)

theorem shiftUp_apply_gt {N : ℕ} (k m : ℕ) (hkm : k ≤ m) (hm : m < N)
    (j : Fin N) (hj : m < j.val) :
    shiftUp k m hkm hm j = j := by
  induction h : m - k generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq; simp [shiftUp_self]
  | succ d ih =>
    have hlt : k < m := by omega
    rw [shiftUp_step k m hlt hm, Equiv.Perm.mul_apply]
    have hne1 : j ≠ ⟨k, by omega⟩ := by intro heq; rw [heq] at hj; dsimp at hj; omega
    have hne2 : j ≠ ⟨k + 1, by omega⟩ := by intro heq; rw [heq] at hj; dsimp at hj; omega
    rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact ih (k + 1) (by omega) (by omega)

theorem shiftUp_apply_between {N : ℕ} (k m : ℕ) (hkm : k ≤ m) (hm : m < N)
    (j : Fin N) (hlo : k < j.val) (hhi : j.val ≤ m) :
    shiftUp k m hkm hm j = ⟨j.val - 1, by omega⟩ := by
  induction h : m - k generalizing k with
  | zero => omega
  | succ d ih =>
    have hlt : k < m := by omega
    rw [shiftUp_step k m hlt hm, Equiv.Perm.mul_apply]
    by_cases hjk : j.val = k + 1
    · have hj_eq : j = ⟨k + 1, by omega⟩ := Fin.ext hjk
      have hswap : adjSwap (N := N) k (by omega) j = ⟨k, by omega⟩ := by
        simp [adjSwap, hj_eq]
      rw [hswap, shiftUp_apply_lt (k + 1) m (by omega) hm ⟨k, by omega⟩ (by simp)]
      exact Fin.ext (by simp [hjk])
    · have hne1 : j ≠ ⟨k, by omega⟩ := by intro heq; rw [heq] at hlo; dsimp at hlo; omega
      have hne2 : j ≠ ⟨k + 1, by omega⟩ := by intro heq; apply hjk; simpa using congrArg Fin.val heq
      rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih (k + 1) (by omega) (by omega) (by omega)

theorem shiftUp_comm_adjSwap_lt {N : ℕ} (k m i : ℕ) (hkm : k ≤ m) (hm : m < N)
    (hi : i + 1 < k) :
    shiftUp k m hkm hm * adjSwap i (by omega) = adjSwap i (by omega) * shiftUp k m hkm hm := by
  induction h : m - k generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq; simp [shiftUp_self]
  | succ d ih =>
    have hlt : k < m := by omega
    rw [shiftUp_step k m hlt hm, mul_assoc, adjSwap_comm (by omega) (by omega) (Or.inr hi),
      ← mul_assoc, ih (k + 1) (by omega) (by omega) (by omega), mul_assoc]

theorem shiftUp_mul_adjSwap_gt {N : ℕ} (k m i : ℕ) (hkm : k ≤ m) (hm : m < N)
    (hki : k < i) (him : i < m) :
    shiftUp k m hkm hm * adjSwap i (by omega) = adjSwap (i - 1) (by omega) * shiftUp k m hkm hm := by
  have hi1_lt : i - 1 + 1 < N := by omega
  refine Equiv.ext fun j => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hj1 : j = ⟨i, by omega⟩
  · subst hj1
    rw [adjSwap, Equiv.swap_apply_left]
    rw [shiftUp_apply_between k m hkm hm ⟨i + 1, by omega⟩ (by simp; omega) (by simp; omega)]
    rw [shiftUp_apply_between k m hkm hm ⟨i, by omega⟩ (by simp; omega) (by simp; omega)]
    have hsub1 : (⟨i + 1 - 1, by omega⟩ : Fin N) = ⟨i, by omega⟩ := Fin.ext (by simp)
    rw [hsub1]
    have hswap : adjSwap (i - 1) hi1_lt ⟨i - 1, by omega⟩ = ⟨i - 1 + 1, hi1_lt⟩ := by
      simp [adjSwap]
    rw [hswap]
    exact Fin.ext (by simp; omega)
  · by_cases hj2 : j = ⟨i + 1, by omega⟩
    · subst hj2
      rw [adjSwap, Equiv.swap_apply_right]
      rw [shiftUp_apply_between k m hkm hm ⟨i, by omega⟩ (by simp; omega) (by simp; omega)]
      rw [shiftUp_apply_between k m hkm hm ⟨i + 1, by omega⟩ (by simp; omega) (by simp; omega)]
      have hsub1 : (⟨i + 1 - 1, by omega⟩ : Fin N) = ⟨i - 1 + 1, hi1_lt⟩ := Fin.ext (by simp; omega)
      rw [hsub1]
      simp [adjSwap]
    · rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hne1 : shiftUp k m hkm hm j ≠ ⟨i - 1, by omega⟩ := by
        intro heq
        have hj_lt : ¬ j.val < k := by
          intro hlt
          rw [shiftUp_apply_lt k m hkm hm j hlt] at heq
          have : j.val = i - 1 := congrArg Fin.val heq
          omega
        have hj_eq : j.val ≠ k := by
          intro hkeq
          have hjf : j = ⟨k, by omega⟩ := Fin.ext hkeq
          rw [hjf, shiftUp_apply_eq] at heq
          have : m = i - 1 := congrArg Fin.val heq
          omega
        have hj_gt : ¬ m < j.val := by
          intro hgt
          rw [shiftUp_apply_gt k m hkm hm j hgt] at heq
          have : j.val = i - 1 := congrArg Fin.val heq
          omega
        rw [shiftUp_apply_between k m hkm hm j (by omega) (by omega)] at heq
        have hval : j.val - 1 = i - 1 := congrArg Fin.val heq
        exact hj1 (Fin.ext (by dsimp; omega))
      have hne2 : shiftUp k m hkm hm j ≠ ⟨i - 1 + 1, hi1_lt⟩ := by
        intro heq
        have hj_lt : ¬ j.val < k := by
          intro hlt
          rw [shiftUp_apply_lt k m hkm hm j hlt] at heq
          have : j.val = i - 1 + 1 := congrArg Fin.val heq
          omega
        have hj_eq : j.val ≠ k := by
          intro hkeq
          have hjf : j = ⟨k, by omega⟩ := Fin.ext hkeq
          rw [hjf, shiftUp_apply_eq] at heq
          have : m = i - 1 + 1 := congrArg Fin.val heq
          omega
        have hj_gt : ¬ m < j.val := by
          intro hgt
          rw [shiftUp_apply_gt k m hkm hm j hgt] at heq
          have : j.val = i - 1 + 1 := congrArg Fin.val heq
          omega
        rw [shiftUp_apply_between k m hkm hm j (by omega) (by omega)] at heq
        have hval : j.val - 1 = i - 1 + 1 := congrArg Fin.val heq
        exact hj2 (Fin.ext (by dsimp; omega))
      rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-! ### Coset-inductive definition of `yangA` and its numerator `yangAPoly` -/

/-- The left product `Y_k(z_{π(k+1)} - z_m) * ... * Y_{m-1}(z_{π(m)} - z_m)` corresponding
to `shiftUp k m`. -/
noncomputable def yangShift {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ)
    (k m : ℕ) (hkm : k ≤ m) (hm : m < N) : Module.End ℂ (StateVec N) :=
  if h : k = m then 1
  else yangS a (adjSwap k (by omega)) (z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩) *
    yangShift a π z (k + 1) m (by omega) hm
termination_by m - k

theorem yangShift_self {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ)
    (m : ℕ) (hm : m < N) :
    yangShift a π z m m le_rfl hm = 1 := by
  rw [yangShift]; simp

theorem yangShift_step {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ)
    (k m : ℕ) (hkm : k < m) (hm : m < N) :
    yangShift a π z k m (le_of_lt hkm) hm =
      yangS a (adjSwap k (by omega)) (z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩) *
        yangShift a π z (k + 1) m hkm hm := by
  rw [yangShift]; simp [Nat.ne_of_lt hkm]

theorem yangShift_congr {N : ℕ} (a : ℝ) (π₁ π₂ : PermN N) (z : Fin N → ℂ)
    (k m : ℕ) (hkm : k ≤ m) (hm : m < N)
    (hπ : ∀ r : ℕ, k ≤ r → (hr : r < m) → π₁ ⟨r + 1, by omega⟩ = π₂ ⟨r + 1, by omega⟩) :
    yangShift a π₁ z k m hkm hm = yangShift a π₂ z k m hkm hm := by
  induction h : m - k generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq; simp [yangShift_self]
  | succ d ih =>
    have hlt : k < m := by omega
    rw [yangShift_step a π₁ z k m hlt hm, yangShift_step a π₂ z k m hlt hm,
      hπ k le_rfl hlt, ih (k + 1) (by omega) (fun r hr1 hr2 => hπ r (by omega) hr2) (by omega)]

theorem yangS_comm_yangShift {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ)
    (k m : ℕ) (hkm : k ≤ m) (hm : m < N) (i : ℕ) (hi : i + 1 < N)
    (hfar : i + 1 < k ∨ m < i) :
    yangS a (adjSwap i hi) u * yangShift a π z k m hkm hm =
      yangShift a π z k m hkm hm * yangS a (adjSwap i hi) u := by
  induction h : m - k generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq; simp [yangShift_self]
  | succ d ih =>
    have hlt : k < m := by omega
    rw [yangShift_step a π z k m hlt hm, ← mul_assoc]
    have hdist : i + 1 < k ∨ k + 1 < i := by omega
    rw [yangS_comm a (adjSwap_comm hi (by omega) hdist), mul_assoc,
      ih (k + 1) (by omega) (by omega) (by omega), ← mul_assoc]

/-- Braid push-through for `yangShift` when `k < i < m`:
`Y_i(z_{π(i)} - z_{π(i+1)}) * yangShift π k m = yangShift (π * s_i) k m * Y_{i-1}(z_{π(i)} - z_{π(i+1)})`. -/
theorem yangS_mul_yangShift_gt {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ)
    (k m i : ℕ) (hkm : k ≤ m) (hm : m < N) (hki : k < i) (him : i < m) :
    yangS a (adjSwap i (by omega)) (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, by omega⟩)) *
      yangShift a π z k m hkm hm =
      yangShift a (π * adjSwap i (by omega)) z k m hkm hm *
        yangS a (adjSwap (i - 1) (by omega)) (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, by omega⟩)) := by
  have hiN : i + 1 < N := by omega
  have hi1N : i - 1 + 1 < N := by omega
  let si : PermN N := adjSwap i hiN
  let si1 : PermN N := adjSwap (i - 1) hi1N
  change yangS a si (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)) * yangShift a π z k m hkm hm =
    yangShift a (π * si) z k m hkm hm * yangS a si1 (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩))
  induction h : m - k generalizing k with
  | zero => omega
  | succ d ih =>
    have hlt : k < m := by omega
    by_cases hki1 : k + 1 = i
    · have hkm2 : k + 1 < m := by omega
      rw [yangShift_step a π z k m hlt hm, yangShift_step a π z (k + 1) m hkm2 hm]
      rw [yangShift_step a (π * si) z k m hlt hm,
        yangShift_step a (π * si) z (k + 1) m hkm2 hm]
      have hkeq : k = i - 1 := by omega
      have hk1eq : (⟨k + 1, by omega⟩ : Fin N) = ⟨i, by omega⟩ := Fin.ext hki1
      have hk2eq : (⟨k + 1 + 1, by omega⟩ : Fin N) = ⟨i + 1, hiN⟩ := Fin.ext (by dsimp; omega)
      have hswap_k : adjSwap (N := N) k (by omega) = si1 := by
        simp only [si1, adjSwap, hkeq]
      have hswap_k1 : adjSwap (N := N) (k + 1) (by omega) = si := by
        simp only [si, adjSwap, hki1]
      have harg1 : (π * si) ⟨k + 1, by omega⟩ = π ⟨i + 1, hiN⟩ := by
        rw [Equiv.Perm.mul_apply, hk1eq]; dsimp only [si]; rw [adjSwap, Equiv.swap_apply_left]
      have harg2 : (π * si) ⟨k + 1 + 1, by omega⟩ = π ⟨i, by omega⟩ := by
        rw [Equiv.Perm.mul_apply, hk2eq]; dsimp only [si]; rw [adjSwap, Equiv.swap_apply_right]
      rw [harg1, harg2, hk1eq, hk2eq]
      have htail : yangShift a (π * si) z (k + 1 + 1) m (by omega) hm =
          yangShift a π z (k + 1 + 1) m (by omega) hm := by
        refine yangShift_congr a _ _ z (k + 1 + 1) m (by omega) hm fun r hr1 hr2 => ?_
        rw [Equiv.Perm.mul_apply]
        have hne1 : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨i, by omega⟩ := by
          intro heq; simp [Fin.ext_iff] at heq; omega
        have hne2 : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨i + 1, hiN⟩ := by
          intro heq; simp [Fin.ext_iff] at heq; omega
        dsimp only [si]; rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [htail]
      have hcomm_tail : yangS a si1 (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)) *
            yangShift a π z (k + 1 + 1) m (by omega) hm =
          yangShift a π z (k + 1 + 1) m (by omega) hm *
            yangS a si1 (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)) :=
        yangS_comm_yangShift a π z (k + 1 + 1) m (by omega) hm (i - 1) hi1N (Or.inl (by omega))
      have hbraid_s : si1 * si * si1 = si * si1 * si := by
        have hb := adjSwap_braid (N := N) (i - 1) (by omega)
        have hi_eq : i - 1 + 1 = i := by omega
        simpa only [si, si1, hi_eq] using hb
      have hbraid_y := yangS_braid a si si1 (adjSwap_sq _ _) (adjSwap_sq _ _) hbraid_s.symm
        (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩))
        (z (π ⟨i + 1, hiN⟩) - z ⟨m, hm⟩)
      have hsum : (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)) +
          (z (π ⟨i + 1, hiN⟩) - z ⟨m, hm⟩) = z (π ⟨i, by omega⟩) - z ⟨m, hm⟩ := by ring
      rw [hsum] at hbraid_y
      rw [hswap_k, hswap_k1]
      calc yangS a si (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)) *
            (yangS a si1 (z (π ⟨i, by omega⟩) - z ⟨m, hm⟩) *
              (yangS a si (z (π ⟨i + 1, hiN⟩) - z ⟨m, hm⟩) *
                yangShift a π z (k + 1 + 1) m (by omega) hm))
          = (yangS a si (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)) *
              yangS a si1 (z (π ⟨i, by omega⟩) - z ⟨m, hm⟩) *
              yangS a si (z (π ⟨i + 1, hiN⟩) - z ⟨m, hm⟩)) *
              yangShift a π z (k + 1 + 1) m (by omega) hm := by simp only [mul_assoc]
        _ = (yangS a si1 (z (π ⟨i + 1, hiN⟩) - z ⟨m, hm⟩) *
              yangS a si (z (π ⟨i, by omega⟩) - z ⟨m, hm⟩) *
              yangS a si1 (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩))) *
              yangShift a π z (k + 1 + 1) m (by omega) hm := by rw [hbraid_y]
        _ = yangS a si1 (z (π ⟨i + 1, hiN⟩) - z ⟨m, hm⟩) *
              (yangS a si (z (π ⟨i, by omega⟩) - z ⟨m, hm⟩) *
                (yangS a si1 (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)) *
                  yangShift a π z (k + 1 + 1) m (by omega) hm)) := by simp only [mul_assoc]
        _ = yangS a si1 (z (π ⟨i + 1, hiN⟩) - z ⟨m, hm⟩) *
              (yangS a si (z (π ⟨i, by omega⟩) - z ⟨m, hm⟩) *
                (yangShift a π z (k + 1 + 1) m (by omega) hm *
                  yangS a si1 (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)))) := by
              rw [hcomm_tail]
        _ = yangS a si1 (z (π ⟨i + 1, hiN⟩) - z ⟨m, hm⟩) *
              (yangS a si (z (π ⟨i, by omega⟩) - z ⟨m, hm⟩) *
                yangShift a π z (k + 1 + 1) m (by omega) hm) *
              yangS a si1 (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)) := by
              simp only [mul_assoc]
    · have hki2 : k + 1 < i := by omega
      rw [yangShift_step a π z k m hlt hm, yangShift_step a (π * si) z k m hlt hm]
      have harg : (π * si) ⟨k + 1, by omega⟩ = π ⟨k + 1, by omega⟩ := by
        rw [Equiv.Perm.mul_apply]
        have hne1 : (⟨k + 1, by omega⟩ : Fin N) ≠ ⟨i, by omega⟩ := by
          intro heq; simp [Fin.ext_iff] at heq; omega
        have hne2 : (⟨k + 1, by omega⟩ : Fin N) ≠ ⟨i + 1, hiN⟩ := by
          intro heq; simp [Fin.ext_iff] at heq; omega
        dsimp only [si]; rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [harg, ← mul_assoc,
        yangS_comm a (adjSwap_comm hiN (by omega) (Or.inr hki2)), mul_assoc,
        ih (k + 1) (by omega) hki2 (by omega), ← mul_assoc]

/-- Auxiliary coset-inductive definition of `yangA_aux a m hm π z` for permutations `π`
fixing all `j ≥ m`. -/
noncomputable def yangAAux {N : ℕ} (a : ℝ) (z : Fin N → ℂ) :
    (m : ℕ) → m ≤ N → PermN N → Module.End ℂ (StateVec N)
  | 0, _, _ => 1
  | m + 1, hm, π =>
    let k := (π⁻¹ ⟨m, by omega⟩).val
    if hkm : k ≤ m then
      yangShift a π z k m hkm (by omega) *
        yangAAux a z m (by omega) (π * (shiftUp k m hkm (by omega))⁻¹)
    else 1

/-- The Bethe-Yang matrix `A_π(z)` for any `π ∈ S_N`. -/
noncomputable def yangA {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ) :
    Module.End ℂ (StateVec N) :=
  yangAAux a z N le_rfl π

/-- Predicate that `π` fixes all indices `j ≥ m`. -/
def FixesAbove {N : ℕ} (m : ℕ) (π : PermN N) : Prop :=
  ∀ j : Fin N, m ≤ j.val → π j = j

theorem fixesAbove_inv_le {N : ℕ} {m : ℕ} {π : PermN N} (hπ : FixesAbove (m + 1) π)
    (hm : m < N) : (π⁻¹ ⟨m, hm⟩).val ≤ m := by
  by_contra hgt
  push_neg at hgt
  have hfix : π (π⁻¹ ⟨m, hm⟩) = π⁻¹ ⟨m, hm⟩ := hπ (π⁻¹ ⟨m, hm⟩) (by omega)
  rw [Equiv.Perm.apply_inv_self] at hfix
  have : m = (π⁻¹ ⟨m, hm⟩).val := congrArg Fin.val hfix
  omega

theorem fixesAbove_quot {N : ℕ} {m : ℕ} {π : PermN N} (hπ : FixesAbove (m + 1) π)
    (hm : m < N) :
    FixesAbove m (π * (shiftUp (π⁻¹ ⟨m, hm⟩).val m (fixesAbove_inv_le hπ hm) hm)⁻¹) := by
  intro j hj
  rw [Equiv.Perm.mul_apply]
  by_cases hjm : j.val = m
  · have hjf : j = ⟨m, hm⟩ := Fin.ext hjm
    rw [hjf]
    have hinv : (shiftUp (π⁻¹ ⟨m, hm⟩).val m (fixesAbove_inv_le hπ hm) hm)⁻¹ ⟨m, hm⟩ =
        ⟨(π⁻¹ ⟨m, hm⟩).val, by omega⟩ :=
      (Equiv.symm_apply_eq _).mpr (shiftUp_apply_eq _ _ _ _).symm
    rw [hinv]
    have heq : (⟨(π⁻¹ ⟨m, hm⟩).val, by omega⟩ : Fin N) = π⁻¹ ⟨m, hm⟩ := Fin.ext rfl
    rw [heq, Equiv.Perm.apply_inv_self]
  · have hjgt : m < j.val := by omega
    have hinv : (shiftUp (π⁻¹ ⟨m, hm⟩).val m (fixesAbove_inv_le hπ hm) hm)⁻¹ j = j :=
      (Equiv.symm_apply_eq _).mpr (shiftUp_apply_gt _ _ _ _ j hjgt).symm
    rw [hinv]
    exact hπ j (by omega)

theorem yangAAux_one {N : ℕ} (a : ℝ) (z : Fin N → ℂ) (m : ℕ) (hm : m ≤ N) :
    yangAAux a z m hm 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [yangAAux, inv_one, Equiv.Perm.coe_one, id_eq, le_refl, ↓reduceDIte,
      yangShift_self, shiftUp_self, one_mul, mul_one]
    exact ih (by omega)

theorem yangA_one {N : ℕ} (a : ℝ) (z : Fin N → ℂ) :
    yangA a 1 z = 1 :=
  yangAAux_one a z N le_rfl

/-- Pole-free domain where `z_j - z_l + i a ≠ 0` for all `j ≠ l`. -/
def PoleFree {N : ℕ} (a : ℝ) (z : Fin N → ℂ) : Prop :=
  ∀ j l : Fin N, j ≠ l → yangDen a (z j - z l) ≠ 0

/-- Wall cocycle for `yangAAux`: `A_{π * s_i}(z) = Y_i(z_{π(i)} - z_{π(i+1)}) * A_π(z)`
for all `π` fixing `j ≥ m` and `i + 1 < m`. -/
theorem yangAAux_mul_adjSwap {N : ℕ} (a : ℝ) {z : Fin N → ℂ} (hz : PoleFree a z)
    (m : ℕ) (hm : m ≤ N) (π : PermN N) (hπ : FixesAbove m π)
    (i : ℕ) (hi : i + 1 < m) :
    yangAAux a z m hm (π * adjSwap i (by omega)) =
      yangS a (adjSwap i (by omega)) (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, by omega⟩)) *
        yangAAux a z m hm π := by
  induction m generalizing π i with
  | zero => omega
  | succ m ih =>
    have hmN : m < N := by omega
    have hπs : FixesAbove (m + 1) (π * adjSwap i (by omega)) := by
      intro j hj
      rw [Equiv.Perm.mul_apply]
      have hne1 : j ≠ ⟨i, by omega⟩ := by intro heq; rw [heq] at hj; dsimp at hj; omega
      have hne2 : j ≠ ⟨i + 1, by omega⟩ := by intro heq; rw [heq] at hj; dsimp at hj; omega
      rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact hπ j hj
    set k := (π⁻¹ ⟨m, hmN⟩).val with hk_def
    have hkm : k ≤ m := fixesAbove_inv_le hπ hmN
    let π' := π * (shiftUp k m hkm hmN)⁻¹
    have hπ'_fix : FixesAbove m π' := fixesAbove_quot hπ hmN
    have hAπ : yangAAux a z (m + 1) hm π =
        yangShift a π z k m hkm hmN * yangAAux a z m (by omega) π' := by
      simp only [yangAAux, ← hk_def, hkm, ↓reduceDIte, π']
    set σ := π * adjSwap i (by omega)
    set k' := (σ⁻¹ ⟨m, hmN⟩).val with hk'_def
    have hk'm : k' ≤ m := fixesAbove_inv_le hπs hmN
    have hAσ : yangAAux a z (m + 1) hm σ =
        yangShift a σ z k' m hk'm hmN *
          yangAAux a z m (by omega) (σ * (shiftUp k' m hk'm hmN)⁻¹) := by
      simp only [yangAAux, ← hk'_def, hk'm, ↓reduceDIte]
    have hσinv : σ⁻¹ ⟨m, hmN⟩ = adjSwap i (by omega) (π⁻¹ ⟨m, hmN⟩) := by
      simp [σ, mul_inv_rev, adjSwap, Equiv.Perm.mul_apply]
    -- 4 cases for `i` vs `k`
    have hiN : i + 1 < N := by omega
    by_cases hik : i = k
    · -- Case 1: `i = k`
      have hkm_lt : k < m := by omega
      have hk'_val : k' = k + 1 := by
        rw [hk'_def, hσinv]
        have h1 : π⁻¹ ⟨m, hmN⟩ = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, adjSwap, Equiv.swap_apply_left]
        dsimp; omega
      have hquot : σ * (shiftUp k' m hk'm hmN)⁻¹ = π' := by
        have hsu : shiftUp k m hkm hmN = shiftUp k' m hk'm hmN * adjSwap i hiN := by
          have h1 := shiftUp_step k m hkm_lt hmN
          simpa only [hk'_val, hik] using h1
        simp only [π', σ, hsu, mul_inv_rev, ← mul_assoc]
        have hinv_s : (adjSwap (N := N) i hiN)⁻¹ = adjSwap i hiN := Equiv.swap_inv _ _
        rw [hinv_s]
      have hshift_eq : yangShift a π z k m hkm hmN =
          yangS a (adjSwap i hiN) (z (π ⟨i + 1, hiN⟩) - z (π ⟨i, by omega⟩)) *
            yangShift a σ z k' m hk'm hmN := by
        have hπk : π ⟨i, by omega⟩ = ⟨m, hmN⟩ := by
          have : (⟨i, by omega⟩ : Fin N) = π⁻¹ ⟨m, hmN⟩ := Fin.ext (by dsimp; omega)
          rw [this, Equiv.Perm.apply_inv_self]
        rw [hπk]
        calc yangShift a π z k m hkm hmN
            = yangS a (adjSwap k (by omega)) (z (π ⟨k + 1, by omega⟩) - z ⟨m, hmN⟩) *
                yangShift a π z (k + 1) m hkm_lt hmN := yangShift_step a π z k m hkm_lt hmN
          _ = yangS a (adjSwap i hiN) (z (π ⟨i + 1, hiN⟩) - z ⟨m, hmN⟩) *
                yangShift a σ z k' m hk'm hmN := by
              congr 1
              · simp only [hik]
              · simp only [hk'_val]
                refine yangShift_congr a π σ z (k + 1) m hkm_lt hmN fun r hr1 hr2 => ?_
                rw [Equiv.Perm.mul_apply]
                have hne1 : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨i, by omega⟩ := by
                  intro heq; simp [Fin.ext_iff] at heq; omega
                have hne2 : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨i + 1, hiN⟩ := by
                  intro heq; simp [Fin.ext_iff] at heq; omega
                rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hne_π : π ⟨i, by omega⟩ ≠ π ⟨i + 1, hiN⟩ := by
        intro h; have := π.injective h; simp [Fin.ext_iff] at this
      have hinv := yangS_inv a (adjSwap i hiN) (adjSwap_sq _ _)
        (hz _ _ hne_π) (by simpa [neg_sub] using hz _ _ hne_π.symm)
      rw [hAσ, hAπ, hquot, hshift_eq, ← mul_assoc, ← mul_assoc]
      have hneg : -(z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)) =
          z (π ⟨i + 1, hiN⟩) - z (π ⟨i, by omega⟩) := by ring
      rw [← hneg, hinv, one_mul]
    · by_cases hi1k : i + 1 = k
      · -- Case 2: `i + 1 = k`
        have hk'_val : k' = i := by
          rw [hk'_def, hσinv]
          have h1 : π⁻¹ ⟨m, hmN⟩ = ⟨i + 1, hiN⟩ := Fin.ext (by dsimp; omega)
          rw [h1, adjSwap, Equiv.swap_apply_right]
        have hquot : σ * (shiftUp k' m hk'm hmN)⁻¹ = π' := by
          have hsu : shiftUp k' m hk'm hmN = shiftUp k m hkm hmN * adjSwap i hiN := by
            have hik_lt : i < m := by omega
            have h1 := shiftUp_step i m hik_lt hmN
            simpa only [hk'_val, hi1k] using h1
          simp only [π', σ, hsu, mul_inv_rev, ← mul_assoc]
          have hsq : adjSwap i hiN * (adjSwap i hiN)⁻¹ = 1 := mul_inv_cancel _
          rw [mul_assoc π, hsq, mul_one]
        have hπk : π ⟨i + 1, hiN⟩ = ⟨m, hmN⟩ := by
          have : (⟨i + 1, hiN⟩ : Fin N) = π⁻¹ ⟨m, hmN⟩ := Fin.ext (by dsimp; omega)
          rw [this, Equiv.Perm.apply_inv_self]
        have hσi1 : σ ⟨i + 1, hiN⟩ = π ⟨i, by omega⟩ := by
          rw [Equiv.Perm.mul_apply, adjSwap, Equiv.swap_apply_right]
        have hshift_eq : yangShift a σ z k' m hk'm hmN =
            yangS a (adjSwap i hiN) (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hiN⟩)) *
              yangShift a π z k m hkm hmN := by
          have hik_lt : k' < m := by omega
          rw [yangShift_step a σ z k' m hik_lt hmN, hπk]
          congr 1
          · simp only [hk'_val, hσi1]
          · simp only [hk'_val, hi1k]
            refine yangShift_congr a σ π z k m hkm hmN fun r hr1 hr2 => ?_
            rw [Equiv.Perm.mul_apply]
            have hne1 : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨i, by omega⟩ := by
              intro heq; simp [Fin.ext_iff] at heq; omega
            have hne2 : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨i + 1, hiN⟩ := by
              intro heq; simp [Fin.ext_iff] at heq; omega
            rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        rw [hAσ, hAπ, hquot, hshift_eq, mul_assoc]
      · by_cases hilt : i + 1 < k
        · -- Case 3: `i + 1 < k`
          have hk'_val : k' = k := by
            rw [hk'_def, hσinv]
            have hne1 : π⁻¹ ⟨m, hmN⟩ ≠ ⟨i, by omega⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            have hne2 : π⁻¹ ⟨m, hmN⟩ ≠ ⟨i + 1, hiN⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          have hquot : σ * (shiftUp k' m hk'm hmN)⁻¹ = π' * adjSwap i hiN := by
            have hcomm : shiftUp k m hkm hmN * adjSwap i hiN =
                adjSwap i hiN * shiftUp k m hkm hmN :=
              shiftUp_comm_adjSwap_lt k m i hkm hmN hilt
            have hinv_comm : adjSwap i hiN * (shiftUp k m hkm hmN)⁻¹ =
                (shiftUp k m hkm hmN)⁻¹ * adjSwap i hiN := by
              have h1 : (shiftUp k m hkm hmN)⁻¹ * adjSwap i hiN * shiftUp k m hkm hmN = adjSwap i hiN := by
                rw [mul_assoc, ← hcomm, inv_mul_cancel_left]
              calc adjSwap i hiN * (shiftUp k m hkm hmN)⁻¹
                  = ((shiftUp k m hkm hmN)⁻¹ * adjSwap i hiN * shiftUp k m hkm hmN) * (shiftUp k m hkm hmN)⁻¹ := by
                    rw [h1]
                _ = (shiftUp k m hkm hmN)⁻¹ * adjSwap i hiN := by
                    rw [mul_assoc, mul_inv_cancel, mul_one]
            simp only [σ, π', hk'_val, mul_assoc, hinv_comm]
          have hshift_eq : yangShift a σ z k' m hk'm hmN = yangShift a π z k m hkm hmN := by
            simp only [hk'_val]
            refine yangShift_congr a σ π z k m hkm hmN fun r hr1 hr2 => ?_
            rw [Equiv.Perm.mul_apply]
            have hne1 : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨i, by omega⟩ := by
              intro heq; simp [Fin.ext_iff] at heq; omega
            have hne2 : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨i + 1, hiN⟩ := by
              intro heq; simp [Fin.ext_iff] at heq; omega
            rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          have hπ'_i : π' ⟨i, by omega⟩ = π ⟨i, by omega⟩ := by
            simp only [π', Equiv.Perm.mul_apply]
            have hinv : (shiftUp k m hkm hmN)⁻¹ ⟨i, by omega⟩ = ⟨i, by omega⟩ :=
              (Equiv.symm_apply_eq _).mpr (shiftUp_apply_lt k m hkm hmN ⟨i, by omega⟩ (by simp; omega)).symm
            rw [hinv]
          have hπ'_i1 : π' ⟨i + 1, hiN⟩ = π ⟨i + 1, hiN⟩ := by
            simp only [π', Equiv.Perm.mul_apply]
            have hinv : (shiftUp k m hkm hmN)⁻¹ ⟨i + 1, hiN⟩ = ⟨i + 1, hiN⟩ :=
              (Equiv.symm_apply_eq _).mpr (shiftUp_apply_lt k m hkm hmN ⟨i + 1, hiN⟩ (by simp; omega)).symm
            rw [hinv]
          have hih := ih (by omega) π' hπ'_fix i (by omega)
          rw [hπ'_i, hπ'_i1] at hih
          rw [hAσ, hAπ, hquot, hshift_eq, hih, ← mul_assoc, ← mul_assoc,
            yangS_comm_yangShift a π z k m hkm hmN i hiN (Or.inl hilt)]
        · -- Case 4: `k < i`
          have hki : k < i := by omega
          have him : i < m := by omega
          have hi1N : i - 1 + 1 < N := by omega
          have hk'_val : k' = k := by
            rw [hk'_def, hσinv]
            have hne1 : π⁻¹ ⟨m, hmN⟩ ≠ ⟨i, by omega⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            have hne2 : π⁻¹ ⟨m, hmN⟩ ≠ ⟨i + 1, hiN⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          have hquot : σ * (shiftUp k' m hk'm hmN)⁻¹ = π' * adjSwap (i - 1) hi1N := by
            have hcomm : shiftUp k m hkm hmN * adjSwap i hiN =
                adjSwap (i - 1) hi1N * shiftUp k m hkm hmN :=
              shiftUp_mul_adjSwap_gt k m i hkm hmN hki him
            have hinv_comm : adjSwap i hiN * (shiftUp k m hkm hmN)⁻¹ =
                (shiftUp k m hkm hmN)⁻¹ * adjSwap (i - 1) hi1N := by
              have h1 : (shiftUp k m hkm hmN)⁻¹ * adjSwap (i - 1) hi1N * shiftUp k m hkm hmN =
                  adjSwap i hiN := by
                rw [mul_assoc, ← hcomm, inv_mul_cancel_left]
              rw [← h1, mul_assoc, mul_inv_cancel, mul_one]
            simp only [σ, π', hk'_val, mul_assoc, hinv_comm]
          have hπ'_i : π' ⟨i - 1, by omega⟩ = π ⟨i, by omega⟩ := by
            simp only [π', Equiv.Perm.mul_apply]
            have hinv : (shiftUp k m hkm hmN)⁻¹ ⟨i - 1, by omega⟩ = ⟨i, by omega⟩ :=
              (Equiv.symm_apply_eq _).mpr
                (shiftUp_apply_between k m hkm hmN ⟨i, by omega⟩ (by simp; omega) (by simp; omega)).symm
            rw [hinv]
          have hπ'_i1 : π' ⟨i - 1 + 1, hi1N⟩ = π ⟨i + 1, hiN⟩ := by
            simp only [π', Equiv.Perm.mul_apply]
            have hinv : (shiftUp k m hkm hmN)⁻¹ ⟨i - 1 + 1, hi1N⟩ = ⟨i + 1, hiN⟩ := by
              apply (Equiv.symm_apply_eq _).mpr
              have h1 := shiftUp_apply_between k m hkm hmN ⟨i + 1, hiN⟩ (by simp; omega) (by simp; omega)
              have h2 : (⟨i + 1 - 1, by omega⟩ : Fin N) = ⟨i - 1 + 1, hi1N⟩ := Fin.ext (by simp; omega)
              rw [h2] at h1
              exact h1.symm
            rw [hinv]
          have hih := ih (by omega) π' hπ'_fix (i - 1) (by omega)
          rw [hπ'_i, hπ'_i1] at hih
          rw [hAσ, hAπ, hquot, hih, ← mul_assoc, ← mul_assoc,
            yangS_mul_yangShift_gt a π z k m i hkm hmN hki him]
          simp only [hk'_val, σ]

/-- Main wall cocycle for `yangA`: `A_{π * s_i}(z) = Y_i(z_{π(i)} - z_{π(i+1)}) * A_π(z)`. -/
theorem yangA_mul_adjSwap {N : ℕ} (a : ℝ) {z : Fin N → ℂ} (hz : PoleFree a z)
    (π : PermN N) (i : ℕ) (hi : i + 1 < N) :
    yangA a (π * adjSwap i hi) z =
      yangS a (adjSwap i hi) (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hi⟩)) * yangA a π z :=
  yangAAux_mul_adjSwap a hz N le_rfl π (fun j hj => absurd j.isLt (not_lt_of_ge hj)) i hi

/-- Helper: every `π ∈ PermN N` is in the subgroup generated by `{adjSwap i hi}`. -/
private theorem perm_induction_adjSwap {N : ℕ} {P : PermN N → Prop}
    (h1 : P 1)
    (hstep : ∀ π (i : ℕ) (hi : i + 1 < N), P π → P (π * adjSwap i hi)) :
    ∀ π : PermN N, P π := by
  have haux : ∀ (m : ℕ), m ≤ N → ∀ π : PermN N, FixesAbove m π → P π := by
    intro m
    induction m with
    | zero =>
      intro _ π hπ
      have hπ1 : π = 1 := Equiv.ext fun j => hπ j (Nat.zero_le _)
      rw [hπ1]; exact h1
    | succ m ih =>
      intro hm π hπ
      have hmN : m < N := by omega
      set k := (π⁻¹ ⟨m, hmN⟩).val
      have hkm : k ≤ m := fixesAbove_inv_le hπ hmN
      have hπ' : P (π * (shiftUp k m hkm hmN)⁻¹) := ih (by omega) _ (fixesAbove_quot hπ hmN)
      have hmul_shift : ∀ (r : ℕ) (hrm : r ≤ m) (σ : PermN N), P σ →
          P (σ * shiftUp r m hrm hmN) := by
        intro r hrm σ hσ
        induction hd : m - r generalizing r σ with
        | zero =>
          have hreq : r = m := by omega
          subst hreq; simpa [shiftUp_self] using hσ
        | succ d ihd =>
          have hlt : r < m := by omega
          rw [shiftUp_step r m hlt hmN, ← mul_assoc]
          exact hstep _ r (by omega) (ihd (r + 1) (by omega) σ hσ (by omega))
      have := hmul_shift k hkm _ hπ'
      simpa [mul_assoc] using this
  intro π
  exact haux N le_rfl π (fun j hj => absurd j.isLt (not_lt_of_ge hj))

/-- Dual (momentum) cocycle: `A_{s_k * π}(z ∘ s_k) = A_π(z) * Y_k(z_{k+1} - z_k)`. -/
theorem yangA_adjSwap_mul {N : ℕ} (a : ℝ) {z : Fin N → ℂ} (hz : PoleFree a z)
    (π : PermN N) (k : ℕ) (hk : k + 1 < N) :
    yangA a (adjSwap k hk * π) (z ∘ adjSwap k hk) =
      yangA a π z * yangS a (adjSwap k hk) (z ⟨k + 1, hk⟩ - z ⟨k, by omega⟩) := by
  have hzk : PoleFree a (z ∘ adjSwap k hk) := by
    intro j l hjl
    exact hz _ _ (fun h => hjl ((adjSwap k hk).injective h))
  refine perm_induction_adjSwap (P := fun π =>
      yangA a (adjSwap k hk * π) (z ∘ adjSwap k hk) =
        yangA a π z * yangS a (adjSwap k hk) (z ⟨k + 1, hk⟩ - z ⟨k, by omega⟩)) ?_ ?_ π
  · -- Base case `π = 1`
    have h1 := yangA_mul_adjSwap a hzk 1 k hk
    simp only [one_mul, mul_one, yangA_one, Equiv.Perm.coe_one, id_eq, Function.comp_apply] at h1 ⊢
    rw [h1]
    have hswap1 : adjSwap k hk ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by simp [adjSwap]
    have hswap2 : adjSwap k hk ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by simp [adjSwap]
    rw [hswap1, hswap2]
  · -- Inductive step `π * s_i`
    intro σ i hi ih
    rw [← mul_assoc, yangA_mul_adjSwap a hzk (adjSwap k hk * σ) i hi,
      yangA_mul_adjSwap a hz σ i hi, ih, mul_assoc]
    congr 1
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    have hsq : ∀ x : Fin N, adjSwap k hk (adjSwap k hk x) = x := fun x => by
      have := Equiv.Perm.congr_fun (adjSwap_sq k hk) x
      simpa [Equiv.Perm.mul_apply] using this
    rw [hsq, hsq]

theorem yangShift_mem_Vphys {N : ℕ} {σ₀ : Configuration N} (a : ℝ) (π : PermN N)
    (z : Fin N → ℂ) (k m : ℕ) (hkm : k ≤ m) (hm : m < N)
    {v : StateVec N} (hv : v ∈ Vphys σ₀) :
    yangShift a π z k m hkm hm v ∈ Vphys σ₀ := by
  induction h : m - k generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq; simpa [yangShift_self] using hv
  | succ d ih =>
    have hlt : k < m := by omega
    rw [yangShift_step a π z k m hlt hm, Module.End.mul_apply]
    exact yangS_mem_Vphys a _ _ (ih (k + 1) (by omega) (by omega))

theorem yangAAux_mem_Vphys {N : ℕ} {σ₀ : Configuration N} (a : ℝ) (z : Fin N → ℂ)
    (m : ℕ) (hm : m ≤ N) (π : PermN N) {v : StateVec N} (hv : v ∈ Vphys σ₀) :
    yangAAux a z m hm π v ∈ Vphys σ₀ := by
  induction m generalizing π with
  | zero => exact hv
  | succ m ih =>
    simp only [yangAAux]
    split_ifs with hkm
    · rw [Module.End.mul_apply]
      exact yangShift_mem_Vphys a π z _ m hkm (by omega) (ih (by omega) _)
    · exact hv

theorem yangA_mem_Vphys {N : ℕ} {σ₀ : Configuration N} (a : ℝ) (π : PermN N)
    (z : Fin N → ℂ) {v : StateVec N} (hv : v ∈ Vphys σ₀) :
    yangA a π z v ∈ Vphys σ₀ :=
  yangAAux_mem_Vphys a z N le_rfl π hv

/-! ### The Bethe-Yang eigenfunction `yangPhi` -/

/-- Plane-wave exponential `exp(i ∑_j z_{π(j)} x_j)`. -/
noncomputable def planeWave {N : ℕ} (x : Fin N → ℝ) (π : PermN N) (z : Fin N → ℂ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin N, z (π j) * (x j : ℂ))

/-- The Bethe-Yang matrix-valued eigenfunction `Φ(x; z) = ∑_π exp(i ∑ z_{π(j)} x_j) A_π(z)`. -/
noncomputable def yangPhi {N : ℕ} (a : ℝ) (x : Fin N → ℝ) (z : Fin N → ℂ) :
    Module.End ℂ (StateVec N) :=
  ∑ π : PermN N, planeWave x π z • yangA a π z

/-- Helper: partition a sum over `PermN N` by pairing `π` with `π * s_i`. -/
theorem sum_pair_right_adjSwap {N : ℕ} {M : Type*} [AddCommMonoid M]
    (i : ℕ) (hi : i + 1 < N) (f : PermN N → M) :
    ∑ π : PermN N, f π + ∑ π : PermN N, f π =
      ∑ π : PermN N, (f π + f (π * adjSwap i hi)) := by
  rw [Finset.sum_add_distrib]
  congr 1
  symm
  exact Fintype.sum_equiv (Equiv.mulRight (adjSwap i hi)) _ _ (fun _ => rfl)

/-- Wall continuity: `(rightAct s_i - 1) * Φ(x; z) = 0` on the wall `x_i = x_{i+1}`. -/
theorem yangPhi_wall_continuity {N : ℕ} (a : ℝ) {x : Fin N → ℝ} {z : Fin N → ℂ}
    (hz : PoleFree a z) (i : ℕ) (hi : i + 1 < N)
    (hwall : x ⟨i, by omega⟩ = x ⟨i + 1, hi⟩) :
    (rightAct (adjSwap i hi) - 1) * yangPhi a x z = 0 := by
  have hpw : ∀ π : PermN N, planeWave x (π * adjSwap i hi) z = planeWave x π z := by
    intro π
    unfold planeWave
    congr 2
    rw [← Fintype.sum_equiv (adjSwap i hi) _ _ (fun j => ?_)]
    simp only [Equiv.Perm.mul_apply]
    have hx : x ((adjSwap i hi) j) = x j := by
      by_cases hj1 : j = ⟨i, by omega⟩
      · subst hj1; simp [adjSwap, hwall]
      · by_cases hj2 : j = ⟨i + 1, hi⟩
        · subst hj2; simp [adjSwap, hwall]
        · simp [adjSwap, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    have hsq : adjSwap i hi (adjSwap i hi j) = j := by
      have := Equiv.Perm.congr_fun (adjSwap_sq i hi) j
      simpa [Equiv.Perm.mul_apply] using this
    rw [hx, hsq]
  have h2 : (2 : ℂ) • ((rightAct (adjSwap i hi) - 1) * yangPhi a x z) = 0 := by
    rw [two_smul, ← mul_add]
    unfold yangPhi
    rw [sum_pair_right_adjSwap i hi, Finset.mul_sum]
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [hpw π, yangA_mul_adjSwap a hz π i hi, ← smul_add, Algebra.mul_smul_comm]
    have hfactor : yangA a π z +
        yangS a (adjSwap i hi) (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hi⟩)) * yangA a π z =
        (1 + yangS a (adjSwap i hi) (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hi⟩))) * yangA a π z := by
      rw [add_mul, one_mul]
    rw [hfactor, ← mul_assoc]
    have hne : π ⟨i, by omega⟩ ≠ π ⟨i + 1, hi⟩ := by
      intro h; have := π.injective h; simp [Fin.ext_iff] at this
    rw [wall_continuity_pair a (adjSwap i hi) (adjSwap_sq i hi) (hz _ _ hne), zero_mul, smul_zero]
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2).resolve_left h2ne

/-- Algebraic wall jump identity (the `(∂_i - ∂_{i+1})` derivative of `Φ` on `x_i = x_{i+1}`):
`(1 + rightAct s_i) * ∑_π i (z_{π(i)} - z_{π(i+1)}) exp(...) A_π(z) = (-2a) • Φ(x; z)`. -/
theorem yangPhi_wall_jump {N : ℕ} (a : ℝ) {x : Fin N → ℝ} {z : Fin N → ℂ}
    (hz : PoleFree a z) (i : ℕ) (hi : i + 1 < N)
    (hwall : x ⟨i, by omega⟩ = x ⟨i + 1, hi⟩) :
    (1 + rightAct (adjSwap i hi)) *
      (∑ π : PermN N, (Complex.I * (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hi⟩)) * planeWave x π z) •
        yangA a π z) =
      (-2 * (a : ℂ)) • yangPhi a x z := by
  have hpw : ∀ π : PermN N, planeWave x (π * adjSwap i hi) z = planeWave x π z := by
    intro π
    unfold planeWave
    congr 2
    rw [← Fintype.sum_equiv (adjSwap i hi) _ _ (fun j => ?_)]
    simp only [Equiv.Perm.mul_apply]
    have hx : x ((adjSwap i hi) j) = x j := by
      by_cases hj1 : j = ⟨i, by omega⟩
      · subst hj1; simp [adjSwap, hwall]
      · by_cases hj2 : j = ⟨i + 1, hi⟩
        · subst hj2; simp [adjSwap, hwall]
        · simp [adjSwap, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    have hsq : adjSwap i hi (adjSwap i hi j) = j := by
      have := Equiv.Perm.congr_fun (adjSwap_sq i hi) j
      simpa [Equiv.Perm.mul_apply] using this
    rw [hx, hsq]
  have h2 : (2 : ℂ) • ((1 + rightAct (adjSwap i hi)) *
      (∑ π : PermN N, (Complex.I * (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hi⟩)) * planeWave x π z) •
        yangA a π z)) = (2 : ℂ) • ((-2 * (a : ℂ)) • yangPhi a x z) := by
    rw [two_smul, ← mul_add, two_smul, ← smul_add]
    unfold yangPhi
    rw [sum_pair_right_adjSwap i hi, sum_pair_right_adjSwap i hi, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hπ1 : (π * adjSwap i hi) ⟨i, by omega⟩ = π ⟨i + 1, hi⟩ := by
      simp [Equiv.Perm.mul_apply, adjSwap]
    have hπ2 : (π * adjSwap i hi) ⟨i + 1, hi⟩ = π ⟨i, by omega⟩ := by
      simp [Equiv.Perm.mul_apply, adjSwap]
    rw [hpw π, hπ1, hπ2, yangA_mul_adjSwap a hz π i hi]
    set u := z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hi⟩)
    have hneg : z (π ⟨i + 1, hi⟩) - z (π ⟨i, by omega⟩) = -u := by ring
    rw [hneg]
    have hlhs : (Complex.I * u * planeWave x π z) • yangA a π z +
        (Complex.I * (-u) * planeWave x π z) • (yangS a (adjSwap i hi) u * yangA a π z) =
        (planeWave x π z) • ((Complex.I * u) • ((1 - yangS a (adjSwap i hi) u) * yangA a π z)) := by
      rw [sub_mul, one_mul, smul_sub, smul_sub, smul_smul, smul_smul]
      have h1 : planeWave x π z * (Complex.I * u) = Complex.I * u * planeWave x π z := by ring
      have h2' : Complex.I * -u * planeWave x π z = -(Complex.I * u * planeWave x π z) := by ring
      rw [h1, h2', sub_eq_add_neg, ← neg_smul]
    have hrhs : planeWave x π z • yangA a π z +
        planeWave x π z • (yangS a (adjSwap i hi) u * yangA a π z) =
        planeWave x π z • ((1 + yangS a (adjSwap i hi) u) * yangA a π z) := by
      rw [add_mul, one_mul, smul_add]
    rw [hlhs, hrhs, Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← mul_assoc]
    have hne : π ⟨i, by omega⟩ ≠ π ⟨i + 1, hi⟩ := by
      intro h; have := π.injective h; simp [Fin.ext_iff] at this
    rw [← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc,
      wall_jump_pair a (adjSwap i hi) (adjSwap_sq i hi) (hz _ _ hne),
      smul_comm (planeWave x π z) (-2 * (a : ℂ)), Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hsub : (2 : ℂ) • ((1 + rightAct (adjSwap i hi)) *
      (∑ π : PermN N, (Complex.I * (z (π ⟨i, by omega⟩) - z (π ⟨i + 1, hi⟩)) * planeWave x π z) •
        yangA a π z) - (-2 * (a : ℂ)) • yangPhi a x z) = 0 := by
    rw [smul_sub, h2, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left h2ne)

/-- Yang symmetry of `Φ`: `Φ(x; z ∘ s_k) = Φ(x; z) * Y_k(z_{k+1} - z_k)`. -/
theorem yangPhi_swap_z {N : ℕ} (a : ℝ) (x : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : PoleFree a z) (k : ℕ) (hk : k + 1 < N) :
    yangPhi a x (z ∘ adjSwap k hk) =
      yangPhi a x z * yangS a (adjSwap k hk) (z ⟨k + 1, hk⟩ - z ⟨k, by omega⟩) := by
  unfold yangPhi
  rw [Finset.sum_mul]
  rw [← Fintype.sum_equiv (Equiv.mulLeft (adjSwap k hk)) _ _ (fun π => ?_)]
  change planeWave x π z • yangA a π z * yangS a (adjSwap k hk) (z ⟨k + 1, hk⟩ - z ⟨k, by omega⟩) =
    planeWave x (adjSwap k hk * π) (z ∘ adjSwap k hk) • yangA a (adjSwap k hk * π) (z ∘ adjSwap k hk)
  have hpw : planeWave x (adjSwap k hk * π) (z ∘ adjSwap k hk) = planeWave x π z := by
    unfold planeWave
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    have hsq : adjSwap k hk (adjSwap k hk (π j)) = π j := by
      have := Equiv.Perm.congr_fun (adjSwap_sq k hk) (π j)
      simpa [Equiv.Perm.mul_apply] using this
    rw [hsq]
  rw [hpw, yangA_adjSwap_mul a hz π k hk, Algebra.smul_mul_assoc]

/-- Diagonal vanishing on adjacent spectral coordinates: `Φ(x; z) = 0` whenever `z_k = z_{k+1}`. -/
theorem yangPhi_eq_zero_of_adj_eq {N : ℕ} {a : ℝ} (ha : a ≠ 0) (x : Fin N → ℝ)
    {z : Fin N → ℂ} (hz : PoleFree a z) (k : ℕ) (hk : k + 1 < N)
    (heq : z ⟨k, by omega⟩ = z ⟨k + 1, hk⟩) :
    yangPhi a x z = 0 := by
  have hcomp : z ∘ adjSwap k hk = z := by
    funext j
    simp only [Function.comp_apply, adjSwap]
    by_cases hj1 : j = ⟨k, by omega⟩
    · subst hj1; simp [heq]
    · by_cases hj2 : j = ⟨k + 1, hk⟩
      · subst hj2; simp [heq]
      · simp [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  have hsym := yangPhi_swap_z a x hz k hk
  rw [hcomp, heq, sub_self, yangS_zero ha] at hsym
  have hsym' : yangPhi a x z = -yangPhi a x z := by
    refine LinearMap.ext fun v => funext fun τ => ?_
    have h1 := congrFun (congrArg (fun T => T v) hsym) τ
    simpa using h1
  have h2 : (2 : ℂ) • yangPhi a x z = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [hsym']
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Inversion-pair denominator clearing and entire `yangPhiPoly` -/

/-- Ordered pairs `(j, l)` with `j < l`. -/
def upperPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Inversion pairs of `π⁻¹`: pairs `(j, l)` with `j < l` and `π⁻¹ j > π⁻¹ l`. -/
def invPairs {N : ℕ} (π : PermN N) : Finset (Fin N × Fin N) :=
  (upperPairs N).filter fun p => π⁻¹ p.2 < π⁻¹ p.1

/-- Product of all upper-pair denominators `∏_{j < l} (z_j - z_l + i a)`. -/
noncomputable def fullYangDen {N : ℕ} (a : ℝ) (z : Fin N → ℂ) : ℂ :=
  ∏ p ∈ upperPairs N, yangDen a (z p.1 - z p.2)

/-- Product of inversion-pair denominators for `π`: `∏_{(j, l) ∈ invPairs π} (z_j - z_l + i a)`. -/
noncomputable def permYangDen {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ) : ℂ :=
  ∏ p ∈ invPairs π, yangDen a (z p.1 - z p.2)

/-- Numerator-only version of `yangShift`: product of `yangNum` factors (no denominators!). -/
noncomputable def yangShiftNum {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ)
    (k m : ℕ) (hkm : k ≤ m) (hm : m < N) : Module.End ℂ (StateVec N) :=
  if h : k = m then 1
  else yangNum a (adjSwap k (by omega)) (z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩) *
    yangShiftNum a π z (k + 1) m (by omega) hm
termination_by m - k

/-- Denominator product of `yangShift`: `∏_{r = k}^{m-1} yangDen a (z_{π(r+1)} - z_m)`. -/
noncomputable def yangShiftDen {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ)
    (k m : ℕ) (hkm : k ≤ m) (hm : m < N) : ℂ :=
  if h : k = m then 1
  else yangDen a (z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩) *
    yangShiftDen a π z (k + 1) m (by omega) hm
termination_by m - k

theorem yangShift_eq_inv_smul_num {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ)
    (k m : ℕ) (hkm : k ≤ m) (hm : m < N) :
    yangShift a π z k m hkm hm =
      (yangShiftDen a π z k m hkm hm)⁻¹ • yangShiftNum a π z k m hkm hm := by
  induction h : m - k generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq; rw [yangShift, yangShiftDen, yangShiftNum]; simp
  | succ d ih =>
    have hlt : k < m := by omega
    rw [yangShift_step a π z k m hlt hm]
    rw [yangShiftDen, yangShiftNum]
    simp only [Nat.ne_of_lt hlt, ↓reduceDIte]
    rw [ih (k + 1) (by omega) (by omega), yangS, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, mul_inv]

/-- Auxiliary numerator-only version of `yangAAux` (polynomial in `z`, zero divisions!). -/
noncomputable def yangANumAux {N : ℕ} (a : ℝ) (z : Fin N → ℂ) :
    (m : ℕ) → m ≤ N → PermN N → Module.End ℂ (StateVec N)
  | 0, _, _ => 1
  | m + 1, hm, π =>
    let k := (π⁻¹ ⟨m, by omega⟩).val
    if hkm : k ≤ m then
      yangShiftNum a π z k m hkm (by omega) *
        yangANumAux a z m (by omega) (π * (shiftUp k m hkm (by omega))⁻¹)
    else 1

/-- Auxiliary denominator product of `yangAAux`. -/
noncomputable def yangADenAux {N : ℕ} (a : ℝ) (z : Fin N → ℂ) :
    (m : ℕ) → m ≤ N → PermN N → ℂ
  | 0, _, _ => 1
  | m + 1, hm, π =>
    let k := (π⁻¹ ⟨m, by omega⟩).val
    if hkm : k ≤ m then
      yangShiftDen a π z k m hkm (by omega) *
        yangADenAux a z m (by omega) (π * (shiftUp k m hkm (by omega))⁻¹)
    else 1

theorem yangAAux_eq_inv_smul_num {N : ℕ} (a : ℝ) (z : Fin N → ℂ)
    (m : ℕ) (hm : m ≤ N) (π : PermN N) :
    yangAAux a z m hm π =
      (yangADenAux a z m hm π)⁻¹ • yangANumAux a z m hm π := by
  induction m generalizing π with
  | zero => simp [yangAAux, yangADenAux, yangANumAux]
  | succ m ih =>
    simp only [yangAAux, yangADenAux, yangANumAux]
    split_ifs with hkm
    · rw [yangShift_eq_inv_smul_num, ih (by omega), Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, mul_inv]
    · simp

/-- Exact identification: `yangADenAux` equals the product over `invPairs π`! -/
theorem yangADenAux_eq_permYangDen {N : ℕ} (a : ℝ) (z : Fin N → ℂ)
    (m : ℕ) (hm : m ≤ N) (π : PermN N) (hπ : FixesAbove m π) :
    yangADenAux a z m hm π = permYangDen a π z := by
  induction m generalizing π with
  | zero =>
    have hπ1 : π = 1 := Equiv.ext fun j => hπ j (Nat.zero_le _)
    subst hπ1
    simp only [yangADenAux, permYangDen, invPairs, upperPairs, inv_one, Equiv.Perm.coe_one, id_eq]
    have hemp : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).filter
        (fun p : Fin N × Fin N => p.2 < p.1) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty,
        iff_false, not_and]; intro h1 h2; exact lt_asymm h1 h2
    rw [hemp, Finset.prod_empty]
  | succ m ih =>
    have hmN : m < N := by omega
    set k := (π⁻¹ ⟨m, hmN⟩).val with hk_def
    have hkm : k ≤ m := fixesAbove_inv_le hπ hmN
    let π' := π * (shiftUp k m hkm hmN)⁻¹
    have hπ'_fix : FixesAbove m π' := fixesAbove_quot hπ hmN
    simp only [yangADenAux, ← hk_def, hkm, ↓reduceDIte]
    rw [ih (by omega) π' hπ'_fix]
    let S_top : Finset (Fin N × Fin N) := (invPairs π).filter fun p => p.2 = ⟨m, hmN⟩
    let S_rest : Finset (Fin N × Fin N) := (invPairs π).filter fun p => p.2 ≠ ⟨m, hmN⟩
    have hpart : permYangDen a π z =
        (∏ p ∈ S_top, yangDen a (z p.1 - z p.2)) * (∏ p ∈ S_rest, yangDen a (z p.1 - z p.2)) := by
      unfold permYangDen
      exact (Finset.prod_filter_mul_prod_filter_not (invPairs π) (fun p => p.2 = ⟨m, hmN⟩) _).symm
    rw [hpart]
    congr 1
    · -- `yangShiftDen` equals product over `S_top`
      have hshift_prod : ∀ (r : ℕ) (hrm : r ≤ m),
          yangShiftDen a π z r m hrm hmN =
            ∏ t ∈ (Finset.Ico r m).attach, yangDen a (z (π ⟨t.1 + 1, by
              have := (Finset.mem_Ico.mp t.2).2; omega⟩) - z ⟨m, hmN⟩) := by
        intro r hrm
        induction hd : m - r generalizing r with
        | zero =>
          have hreq : r = m := by omega
          subst hreq
          have hemp : (Finset.Ico r r).attach = ∅ := by simp
          rw [yangShiftDen, hemp]; simp
        | succ d ihd =>
          have hlt : r < m := by omega
          rw [yangShiftDen]; simp only [Nat.ne_of_lt hlt, ↓reduceDIte]
          rw [ihd (r + 1) (by omega) (by omega)]
          have hIco : Finset.Ico r m = insert r (Finset.Ico (r + 1) m) := by
            ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hprod_eq : (∏ t ∈ (Finset.Ico r m).attach,
                yangDen a (z (π ⟨t.1 + 1, by have := (Finset.mem_Ico.mp t.2).2; omega⟩) - z ⟨m, hmN⟩)) =
              yangDen a (z (π ⟨r + 1, by omega⟩) - z ⟨m, hmN⟩) *
                ∏ t ∈ (Finset.Ico (r + 1) m).attach,
                  yangDen a (z (π ⟨t.1 + 1, by have := (Finset.mem_Ico.mp t.2).2; omega⟩) - z ⟨m, hmN⟩) := by
            let f : ℕ → ℂ := fun t => if ht : t < m then yangDen a (z (π ⟨t + 1, by omega⟩) - z ⟨m, hmN⟩) else 1
            have h1 : ∀ (s : Finset ℕ) (hs : ∀ t ∈ s, t < m),
                (∏ t ∈ s.attach, yangDen a (z (π ⟨t.1 + 1, by have := hs t.1 t.2; omega⟩) - z ⟨m, hmN⟩)) =
                  ∏ t ∈ s, f t := by
              intro s hs
              rw [← Finset.prod_attach s f]
              refine Finset.prod_congr rfl fun t _ => ?_
              simp [f, hs t.1 t.2]
            rw [h1 (Finset.Ico r m) (fun t ht => (Finset.mem_Ico.mp ht).2),
              h1 (Finset.Ico (r + 1) m) (fun t ht => (Finset.mem_Ico.mp ht).2),
              hIco, Finset.prod_insert (by simp)]
            simp [f, hlt]
          rw [hprod_eq]
      rw [hshift_prod k hkm]
      refine Finset.prod_bij (fun t _ => (π ⟨t.1 + 1, by have := (Finset.mem_Ico.mp t.2).2; omega⟩, ⟨m, hmN⟩)) ?_ ?_ ?_ ?_
      · intro t _
        have ht := Finset.mem_Ico.mp t.2
        simp only [S_top, invPairs, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt_m : (π ⟨t.1 + 1, by omega⟩).val < m := by
          have hle : (π ⟨t.1 + 1, by omega⟩).val ≤ m := by
            rcases le_or_gt (π ⟨t.1 + 1, by omega⟩).val m with hle | hgt
            · exact hle
            · have := hπ (π ⟨t.1 + 1, by omega⟩) (by omega)
              have h1 := π.injective this
              have : t.1 + 1 = (π ⟨t.1 + 1, by omega⟩).val := congrArg Fin.val h1.symm
              omega
          have hne : π ⟨t.1 + 1, by omega⟩ ≠ ⟨m, hmN⟩ := by
            intro heq
            have h1 : (⟨t.1 + 1, by omega⟩ : Fin N) = π⁻¹ ⟨m, hmN⟩ := by
              rw [← heq, Equiv.Perm.inv_apply_self]
            have : t.1 + 1 = k := congrArg Fin.val h1
            omega
          have : (π ⟨t.1 + 1, by omega⟩).val ≠ m := fun h => hne (Fin.ext h)
          omega
        refine ⟨⟨hlt_m, ?_⟩, trivial⟩
        rw [Equiv.Perm.inv_apply_self]
        exact Fin.lt_def.mpr (by change (π⁻¹ ⟨m, hmN⟩).val < t.1 + 1; rw [← hk_def]; omega)
      · intro t₁ _ t₂ _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 := π.injective heq.1
        have hval := congrArg Fin.val h1
        dsimp at hval
        exact Subtype.ext (by omega)
      · intro p hp
        simp only [S_top, invPairs, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨⟨h12, hinv⟩, hp2⟩ := hp
        rw [hp2] at h12 hinv
        have hlt_pos : k < (π⁻¹ p.1).val := by simpa [hk_def] using hinv
        have hle_m : (π⁻¹ p.1).val ≤ m := by
          rcases le_or_gt (π⁻¹ p.1).val m with hle | hgt
          · exact hle
          · have hfix := hπ (π⁻¹ p.1) (by omega)
            rw [Equiv.Perm.apply_inv_self] at hfix
            have : p.1.val = (π⁻¹ p.1).val := congrArg Fin.val hfix
            have : p.1.val < m := h12
            omega
        refine ⟨⟨(π⁻¹ p.1).val - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, Finset.mem_attach _ _, ?_⟩
        refine Prod.ext ?_ hp2.symm
        have hidx : (⟨(π⁻¹ p.1).val - 1 + 1, by omega⟩ : Fin N) = π⁻¹ p.1 :=
          Fin.ext (by simp; omega)
        dsimp only
        rw [hidx, Equiv.Perm.apply_inv_self]
      · intro t _; rfl
    · -- `invPairs π' = S_rest`
      unfold permYangDen
      congr 1
      ext p
      simp only [S_rest, invPairs, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      have hπ'_inv : ∀ x : Fin N, π'⁻¹ x = shiftUp k m hkm hmN (π⁻¹ x) := by
        intro x; simp [π', mul_inv_rev, Equiv.Perm.mul_apply]
      have hmono : ∀ x y : Fin N, x.val ≤ m → y.val ≤ m → x ≠ ⟨k, by omega⟩ → y ≠ ⟨k, by omega⟩ →
          (shiftUp k m hkm hmN x < shiftUp k m hkm hmN y ↔ x < y) := by
        intro x y hxm hym hxk hyk
        have hval : ∀ w : Fin N, w.val ≤ m → w ≠ ⟨k, by omega⟩ →
            (shiftUp k m hkm hmN w).val = if w.val < k then w.val else w.val - 1 := by
          intro w hwm hwk
          by_cases hlt : w.val < k
          · rw [if_pos hlt, shiftUp_apply_lt k m hkm hmN w hlt]
          · rw [if_neg hlt]
            have hgt : k < w.val := by
              have : w.val ≠ k := fun h => hwk (Fin.ext h)
              omega
            rw [shiftUp_apply_between k m hkm hmN w hgt hwm]
        simp only [Fin.lt_def, hval x hxm hxk, hval y hym hyk]
        have hxk' : x.val ≠ k := fun h => hxk (Fin.ext h)
        have hyk' : y.val ≠ k := fun h => hyk (Fin.ext h)
        split_ifs <;> omega
      constructor
      · intro ⟨h12, hinv⟩
        have hp2_lt : p.2.val < m := by
          rcases lt_or_ge p.2.val m with hlt | hge
          · exact hlt
          · have hfix : π'⁻¹ p.2 = p.2 := (Equiv.symm_apply_eq _).mpr (hπ'_fix p.2 hge).symm
            rw [hfix] at hinv
            have hp1_lt : (π'⁻¹ p.1).val < m := by
              rcases lt_or_ge (π'⁻¹ p.1).val m with hlt1 | hge1
              · exact hlt1
              · have hfix1 : π' (π'⁻¹ p.1) = π'⁻¹ p.1 := hπ'_fix _ hge1
                rw [Equiv.Perm.apply_inv_self] at hfix1
                have : p.1.val = (π'⁻¹ p.1).val := congrArg Fin.val hfix1
                have : p.1.val < p.2.val := h12
                omega
            have : p.2.val < (π'⁻¹ p.1).val := hinv
            omega
        have hp1_lt : p.1.val < m := lt_trans h12 hp2_lt
        have hp1_ne_m : π⁻¹ p.1 ≠ ⟨k, by omega⟩ := by
          intro heq
          have h1 : p.1 = π ⟨k, by omega⟩ := by rw [← heq, Equiv.Perm.apply_inv_self]
          have h2 : (⟨k, by omega⟩ : Fin N) = π⁻¹ ⟨m, hmN⟩ := Fin.ext rfl
          rw [h2, Equiv.Perm.apply_inv_self] at h1
          rw [h1] at hp1_lt; exact lt_irrefl _ hp1_lt
        have hp2_ne_m : π⁻¹ p.2 ≠ ⟨k, by omega⟩ := by
          intro heq
          have h1 : p.2 = π ⟨k, by omega⟩ := by rw [← heq, Equiv.Perm.apply_inv_self]
          have h2 : (⟨k, by omega⟩ : Fin N) = π⁻¹ ⟨m, hmN⟩ := Fin.ext rfl
          rw [h2, Equiv.Perm.apply_inv_self] at h1
          rw [h1] at hp2_lt; exact lt_irrefl _ hp2_lt
        have hp1_le_m : (π⁻¹ p.1).val ≤ m := by
          rcases le_or_gt (π⁻¹ p.1).val m with hle | hgt
          · exact hle
          · have hfix := hπ (π⁻¹ p.1) (by omega)
            rw [Equiv.Perm.apply_inv_self] at hfix
            have : p.1.val = (π⁻¹ p.1).val := congrArg Fin.val hfix
            omega
        have hp2_le_m : (π⁻¹ p.2).val ≤ m := by
          rcases le_or_gt (π⁻¹ p.2).val m with hle | hgt
          · exact hle
          · have hfix := hπ (π⁻¹ p.2) (by omega)
            rw [Equiv.Perm.apply_inv_self] at hfix
            have : p.2.val = (π⁻¹ p.2).val := congrArg Fin.val hfix
            omega
        rw [hπ'_inv, hπ'_inv, hmono _ _ hp2_le_m hp1_le_m hp2_ne_m hp1_ne_m] at hinv
        refine ⟨⟨h12, hinv⟩, fun heq => ?_⟩
        rw [heq] at hp2_lt; exact lt_irrefl _ hp2_lt
      · intro ⟨⟨h12, hinv⟩, hp2_ne⟩
        have hp2_lt : p.2.val < m := by
          have hp2_le : p.2.val ≤ m := by
            rcases le_or_gt p.2.val m with hle | hgt
            · exact hle
            · have hfix : π⁻¹ p.2 = p.2 := (Equiv.symm_apply_eq _).mpr (hπ p.2 (by omega)).symm
              rw [hfix] at hinv
              have hp1_le : (π⁻¹ p.1).val ≤ m := by
                rcases le_or_gt (π⁻¹ p.1).val m with hle1 | hgt1
                · exact hle1
                · have hfix1 := hπ (π⁻¹ p.1) (by omega)
                  rw [Equiv.Perm.apply_inv_self] at hfix1
                  have : p.1.val = (π⁻¹ p.1).val := congrArg Fin.val hfix1
                  have : p.1.val < p.2.val := h12
                  omega
              have : p.2.val < (π⁻¹ p.1).val := hinv
              omega
          have : p.2.val ≠ m := fun h => hp2_ne (Fin.ext h)
          omega
        have hp1_lt : p.1.val < m := lt_trans h12 hp2_lt
        have hp1_ne_m : π⁻¹ p.1 ≠ ⟨k, by omega⟩ := by
          intro heq
          have h1 : p.1 = π ⟨k, by omega⟩ := by rw [← heq, Equiv.Perm.apply_inv_self]
          have h2 : (⟨k, by omega⟩ : Fin N) = π⁻¹ ⟨m, hmN⟩ := Fin.ext rfl
          rw [h2, Equiv.Perm.apply_inv_self] at h1
          rw [h1] at hp1_lt; exact lt_irrefl _ hp1_lt
        have hp2_ne_m : π⁻¹ p.2 ≠ ⟨k, by omega⟩ := by
          intro heq
          have h1 : p.2 = π ⟨k, by omega⟩ := by rw [← heq, Equiv.Perm.apply_inv_self]
          have h2 : (⟨k, by omega⟩ : Fin N) = π⁻¹ ⟨m, hmN⟩ := Fin.ext rfl
          rw [h2, Equiv.Perm.apply_inv_self] at h1
          rw [h1] at hp2_lt; exact lt_irrefl _ hp2_lt
        have hp1_le_m : (π⁻¹ p.1).val ≤ m := by
          rcases le_or_gt (π⁻¹ p.1).val m with hle | hgt
          · exact hle
          · have hfix := hπ (π⁻¹ p.1) (by omega)
            rw [Equiv.Perm.apply_inv_self] at hfix
            have : p.1.val = (π⁻¹ p.1).val := congrArg Fin.val hfix
            omega
        have hp2_le_m : (π⁻¹ p.2).val ≤ m := by
          rcases le_or_gt (π⁻¹ p.2).val m with hle | hgt
          · exact hle
          · have hfix := hπ (π⁻¹ p.2) (by omega)
            rw [Equiv.Perm.apply_inv_self] at hfix
            have : p.2.val = (π⁻¹ p.2).val := congrArg Fin.val hfix
            omega
        refine ⟨h12, ?_⟩
        rw [hπ'_inv, hπ'_inv, hmono _ _ hp2_le_m hp1_le_m hp2_ne_m hp1_ne_m]
        exact hinv

/-- Numerator-only `yangANum` (polynomial in `z`, zero denominators). -/
noncomputable def yangANum {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ) :
    Module.End ℂ (StateVec N) :=
  yangANumAux a z N le_rfl π

/-- Exact factorization: `yangA a π z = (permYangDen a π z)⁻¹ • yangANum a π z`. -/
theorem yangA_eq_inv_smul_num {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ) :
    yangA a π z = (permYangDen a π z)⁻¹ • yangANum a π z := by
  unfold yangA yangANum
  rw [yangAAux_eq_inv_smul_num,
    yangADenAux_eq_permYangDen a z N le_rfl π (fun j hj => absurd j.isLt (not_lt_of_ge hj))]

/-- Non-inversion pairs of `π⁻¹`: pairs `(j, l)` with `j < l` and `π⁻¹ j < π⁻¹ l`. -/
def nonInvPairs {N : ℕ} (π : PermN N) : Finset (Fin N × Fin N) :=
  (upperPairs N).filter fun p => ¬ (π⁻¹ p.2 < π⁻¹ p.1)

/-- Polynomial-cleared `A_π(z)` multiplied by `fullYangDen a z`: completely entire in `z`! -/
noncomputable def yangAPoly {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ) :
    Module.End ℂ (StateVec N) :=
  (∏ p ∈ nonInvPairs π, yangDen a (z p.1 - z p.2)) • yangANum a π z

/-- Polynomial-cleared `Φ(x; z)` multiplied by `fullYangDen a z`: completely entire in `z`! -/
noncomputable def yangPhiPoly {N : ℕ} (a : ℝ) (x : Fin N → ℝ) (z : Fin N → ℂ) :
    Module.End ℂ (StateVec N) :=
  ∑ π : PermN N, planeWave x π z • yangAPoly a π z

theorem fullYangDen_eq_mul {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ) :
    fullYangDen a z = permYangDen a π z * ∏ p ∈ nonInvPairs π, yangDen a (z p.1 - z p.2) := by
  unfold fullYangDen permYangDen invPairs nonInvPairs
  exact (Finset.prod_filter_mul_prod_filter_not (upperPairs N) (fun p => π⁻¹ p.2 < π⁻¹ p.1) _).symm

theorem fullYangDen_smul_yangA {N : ℕ} (a : ℝ) (π : PermN N) {z : Fin N → ℂ}
    (hden : permYangDen a π z ≠ 0) :
    fullYangDen a z • yangA a π z = yangAPoly a π z := by
  rw [yangA_eq_inv_smul_num, smul_smul, fullYangDen_eq_mul a π z, mul_comm (permYangDen a π z),
    mul_assoc, mul_inv_cancel₀ hden, mul_one]
  rfl

theorem fullYangDen_smul_yangPhi {N : ℕ} (a : ℝ) (x : Fin N → ℝ) {z : Fin N → ℂ}
    (hden : fullYangDen a z ≠ 0) :
    fullYangDen a z • yangPhi a x z = yangPhiPoly a x z := by
  unfold yangPhi yangPhiPoly
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hπ : permYangDen a π z ≠ 0 := by
    intro h0
    apply hden
    rw [fullYangDen_eq_mul a π z, h0, zero_mul]
  rw [smul_comm, fullYangDen_smul_yangA a π hπ]

/-! ### Continuity, holomorphy, and polynomial-exponential bounds of `yangPhiPoly` -/

/-- Entrywise representation `(yangShiftNum ... v) τ` is a sum of continuous/entire functions. -/
theorem yangNum_continuous {N : ℕ} (a : ℝ) (s : PermN N) (v : StateVec N) (τ : PermN N) :
    Continuous fun u : ℂ => yangNum a s u v τ := by
  unfold yangNum
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rightAct_apply]
  exact (continuous_id.mul continuous_const).sub continuous_const

/-- Helper: entrywise differentiability of a composition of `LinearMap` families on `StateVec N`. -/
theorem end_mul_differentiable {N : ℕ} {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {F G : α → Module.End ℂ (StateVec N)}
    (hF : ∀ (v : StateVec N) (τ : PermN N), Differentiable ℂ fun z => F z v τ)
    (hG : ∀ (v : StateVec N) (τ : PermN N), Differentiable ℂ fun z => G z v τ)
    (v : StateVec N) (τ : PermN N) :
    Differentiable ℂ fun z => (F z * G z) v τ := by
  -- Express `(F z (G z v)) τ = ∑ σ, (G z v σ) * (F z (Pi.single σ 1) τ)`!
  have hexp : ∀ z : α, (F z * G z) v τ =
      ∑ σ : PermN N, G z v σ * F z (Pi.single σ 1) τ := by
    intro z
    rw [Module.End.mul_apply]
    have hv : G z v = ∑ σ : PermN N, G z v σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
      funext ρ
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp [Finset.sum_apply]
  simp_rw [hexp]
  exact Differentiable.sum fun σ _ => (hG v σ).mul (hF (Pi.single σ 1) τ)

theorem yangShiftNum_differentiable {N : ℕ} (a : ℝ) (π : PermN N) (k m : ℕ)
    (hkm : k ≤ m) (hm : m < N) (v : StateVec N) (τ : PermN N) :
    Differentiable ℂ fun z : Fin N → ℂ => yangShiftNum a π z k m hkm hm v τ := by
  induction h : m - k generalizing k v τ with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq
    have hconst : ∀ z : Fin N → ℂ, yangShiftNum a π z k k le_rfl hm v τ = v τ := by
      intro z; rw [yangShiftNum]; simp
    simp_rw [hconst]
    exact differentiable_const _
  | succ d ih =>
    have hlt : k < m := by omega
    have hstep : ∀ z : Fin N → ℂ, yangShiftNum a π z k m hkm hm =
        yangNum a (adjSwap k (by omega)) (z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩) *
          yangShiftNum a π z (k + 1) m (by omega) hm := by
      intro z; rw [yangShiftNum]; simp [Nat.ne_of_lt hlt]
    simp_rw [hstep]
    refine end_mul_differentiable ?_ (fun w ρ => ih (k + 1) (by omega) w ρ (by omega)) v τ
    intro w ρ
    simp only [yangNum, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rightAct_apply]
    exact (((differentiable_apply (π ⟨k + 1, by omega⟩)).sub
      (differentiable_apply (⟨m, hm⟩ : Fin N))).mul
      (differentiable_const _)).sub (differentiable_const _)

theorem yangANum_differentiable {N : ℕ} (a : ℝ) (π : PermN N) (v : StateVec N) (τ : PermN N) :
    Differentiable ℂ fun z : Fin N → ℂ => yangANum a π z v τ := by
  have haux : ∀ (m : ℕ) (hm : m ≤ N) (σ : PermN N) (w : StateVec N) (ρ : PermN N),
      Differentiable ℂ fun z : Fin N → ℂ => yangANumAux a z m hm σ w ρ := by
    intro m
    induction m with
    | zero => intro _ _ _ _; exact differentiable_const _
    | succ m ih =>
      intro hm σ w ρ
      simp only [yangANumAux]
      split_ifs with hkm
      · exact end_mul_differentiable
          (fun u τ' => yangShiftNum_differentiable a σ _ m hkm (by omega) u τ')
          (fun u τ' => ih (by omega) _ u τ') w ρ
      · exact differentiable_const _
  exact haux N le_rfl π v τ

private theorem differentiable_finset_prod {ι α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ fun z => ∏ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem yangAPoly_differentiable {N : ℕ} (a : ℝ) (π : PermN N) (v : StateVec N) (τ : PermN N) :
    Differentiable ℂ fun z : Fin N → ℂ => yangAPoly a π z v τ := by
  unfold yangAPoly
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  refine Differentiable.mul ?_ (yangANum_differentiable a π v τ)
  exact differentiable_finset_prod _ _ fun p _ =>
    ((differentiable_apply p.1).sub (differentiable_apply p.2)).add (differentiable_const _)

theorem yangPhiPoly_differentiable {N : ℕ} (a : ℝ) (x : Fin N → ℝ) (v : StateVec N) (τ : PermN N) :
    Differentiable ℂ fun z : Fin N → ℂ => yangPhiPoly a x z v τ := by
  unfold yangPhiPoly
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Differentiable.sum fun π _ => Differentiable.mul ?_ (yangAPoly_differentiable a π v τ)
  unfold planeWave
  exact Differentiable.cexp ((differentiable_const _).mul
    (Differentiable.sum fun j _ => (differentiable_apply (π j)).mul (differentiable_const _)))

/-! ### Diagonal vanishing of `yangPhiPoly` on EVERY hyperplane `z_j = z_l` (`j < l`) -/

/-- Helper: polynomial-exponential vanishing on a dense open subset of `{z_j = z_l}` extends
to all of `{z_j = z_l}` by continuity! -/
theorem yangPhiPoly_eq_zero_of_eq {N : ℕ} {a : ℝ} (ha : a ≠ 0) (x : Fin N → ℝ)
    {z : Fin N → ℂ} {j l : Fin N} (hjl : j ≠ l) (heq : z j = z l) :
    yangPhiPoly a x z = 0 := by
  -- First prove for `z` in `PoleFree a z` by swapping `j, l` into adjacent positions `(0, 1)`
  -- via a sequence of adjacent transpositions!
  -- Actually even simpler: for ANY `z` with `z j = z l` and `PoleFree a z`, prove `yangPhi a x z = 0`
  -- by induction on `|j.val - l.val|` using `yangPhi_swap_z`!
  have hpf : ∀ (w : Fin N → ℂ), PoleFree a w →
      ∀ (p q : Fin N), p < q → w p = w q → yangPhi a x w = 0 := by
    intro w hw p q hpq hwpq
    induction hd : q.val - p.val generalizing w p q with
    | zero => exact absurd (Fin.ext (by omega)) (ne_of_lt hpq)
    | succ d ih =>
      by_cases hd0 : d = 0
      · -- Adjacent `q.val = p.val + 1`!
        have hp1 : p.val + 1 < N := by omega
        have hqeq : q = ⟨p.val + 1, hp1⟩ := Fin.ext (by dsimp; omega)
        have hpeq : p = ⟨p.val, by omega⟩ := Fin.ext rfl
        rw [hpeq, hqeq] at hwpq
        exact yangPhi_eq_zero_of_adj_eq ha x hw p.val hp1 hwpq
      · -- Swap `p` with `p + 1` to reduce distance `q - p` by 1!
        have hp1 : p.val + 1 < N := by omega
        let w' := w ∘ adjSwap p.val hp1
        have hw' : PoleFree a w' := by
          intro r s hrs
          exact hw _ _ (fun h => hrs ((adjSwap p.val hp1).injective h))
        have hsym := yangPhi_swap_z a x hw p.val hp1
        have hp' : (⟨p.val + 1, hp1⟩ : Fin N) < q := Fin.mk_lt_mk.mpr (by omega)
        have hw'eq : w' ⟨p.val + 1, hp1⟩ = w' q := by
          simp only [w', Function.comp_apply]
          have h1 : adjSwap p.val hp1 ⟨p.val + 1, hp1⟩ = p := by
            simp [adjSwap, Fin.ext_iff]
          have hne1 : q ≠ ⟨p.val, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : q ≠ ⟨p.val + 1, hp1⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : adjSwap p.val hp1 q = q := by
            rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rw [h1, h2, hwpq]
        have hzero : yangPhi a x w' = 0 := ih w' hw' ⟨p.val + 1, hp1⟩ q hp' hw'eq (by simp; omega)
        -- `yangPhi a x w' = yangPhi a x w * Y_p(w_{p+1} - w_p)` and `Y_p` is invertible on `PoleFree`!
        have hne : (⟨p.val + 1, hp1⟩ : Fin N) ≠ ⟨p.val, by omega⟩ := by
          intro h; simp [Fin.ext_iff] at h
        have hinv := yangS_inv a (adjSwap p.val hp1) (adjSwap_sq _ _)
          (hw _ _ hne) (by simpa [neg_sub] using hw _ _ hne.symm)
        calc yangPhi a x w = yangPhi a x w * 1 := (mul_one _).symm
          _ = yangPhi a x w * (yangS a (adjSwap p.val hp1) (w ⟨p.val + 1, hp1⟩ - w ⟨p.val, by omega⟩) *
                yangS a (adjSwap p.val hp1) (-(w ⟨p.val + 1, hp1⟩ - w ⟨p.val, by omega⟩))) := by
              rw [hinv]
          _ = (yangPhi a x w * yangS a (adjSwap p.val hp1) (w ⟨p.val + 1, hp1⟩ - w ⟨p.val, by omega⟩)) *
                yangS a (adjSwap p.val hp1) (-(w ⟨p.val + 1, hp1⟩ - w ⟨p.val, by omega⟩)) := by
              rw [mul_assoc]
          _ = yangPhi a x w' * yangS a (adjSwap p.val hp1) (-(w ⟨p.val + 1, hp1⟩ - w ⟨p.val, by omega⟩)) := by
              rw [← hsym]
          _ = 0 := by rw [hzero, zero_mul]
  -- Now perturb `z` slightly along `c : Fin N → ℝ` (with `c j = c l` and all other `c_r` distinct)
  -- to get `z_t = z + t * c` with `z_t j = z_t l` and `PoleFree a z_t` for small `t > 0`,
  -- then send `t → 0` by continuity of `yangPhiPoly`!
  refine LinearMap.ext fun v => funext fun τ => ?_
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  -- Choose real perturbation `c : Fin N → ℝ`: `c r = if r = l then j.val else r.val`
  let c : Fin N → ℂ := fun r => if r = l then (j.val : ℂ) else (r.val : ℂ)
  have hcj : c j = c l := by simp [c, hjl]
  have hcne : ∀ r s : Fin N, r ≠ s → ({r, s} : Finset (Fin N)) ≠ {j, l} → c r ≠ c s := by
    intro r s hrs hpair
    simp only [c]
    by_cases hrl : r = l
    · subst hrl
      rw [if_pos rfl, if_neg hrs.symm]
      intro h
      have hsj : s = j := Fin.ext (Nat.cast_injective h.symm)
      subst hsj
      exact hpair (by ext u; simp [or_comm])
    · by_cases hsl : s = l
      · subst hsl
        rw [if_neg hrl, if_pos rfl]
        intro h
        have hrj : r = j := Fin.ext (Nat.cast_injective h)
        subst hrj
        exact hpair rfl
      · rw [if_neg hrl, if_neg hsl]
        intro h
        exact hrs (Fin.ext (Nat.cast_injective h))
  -- For small positive `t ∈ (0, δ)`, `z + t • c` is `PoleFree a`!
  let zt (t : ℝ) : Fin N → ℂ := fun r => z r + (t : ℂ) * c r
  have hzt_eq : ∀ t : ℝ, zt t j = zt t l := fun t => by simp [zt, heq, hcj]
  -- Find `δ > 0` such that `PoleFree a (zt t)` for all `t ∈ (0, δ)`
  have hpf_small : ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → PoleFree a (zt t) := by
    -- For each pair `(r, s)` with `r ≠ s`, `yangDen a (zt t r - zt t s) = (z r - z s + i a) + t * (c r - c s)`
    -- vanishes for at most ONE `t ∈ ℝ` (if `c r ≠ c s`), and NEVER vanishes if `{r, s} = {j, l}` (since `i a ≠ 0`)!
    have hbad : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
        ∃ δ_p > 0, ∀ t : ℝ, 0 < t → t < δ_p → yangDen a (zt t p.1 - zt t p.2) ≠ 0 := by
      intro ⟨r, s⟩ hrs
      by_cases hpair : ({r, s} : Finset (Fin N)) = {j, l}
      · refine ⟨1, zero_lt_one, fun t _ _ => ?_⟩
        have hzt_rs : zt t r = zt t s := by
          have hr : r ∈ ({j, l} : Finset (Fin N)) := by rw [← hpair]; simp
          have hs : s ∈ ({j, l} : Finset (Fin N)) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
          rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
          · rfl
          · exact hzt_eq t
          · exact (hzt_eq t).symm
          · rfl
        rw [hzt_rs, sub_self, yangDen, zero_add]
        exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
      · have hcdiff : c r - c s ≠ 0 := sub_ne_zero.mpr (hcne r s hrs hpair)
        by_cases h0 : yangDen a (z r - z s) = 0
        · refine ⟨1, zero_lt_one, fun t ht _ => ?_⟩
          have hlin : yangDen a (zt t r - zt t s) =
              yangDen a (z r - z s) + (t : ℂ) * (c r - c s) := by
            simp only [yangDen, zt]; ring
          rw [hlin, h0, zero_add]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) hcdiff
        · let δp := ‖yangDen a (z r - z s)‖ / (2 * ‖c r - c s‖)
          have hδp : 0 < δp := div_pos (norm_pos_iff.mpr h0)
            (mul_pos two_pos (norm_pos_iff.mpr hcdiff))
          refine ⟨δp, hδp, fun t ht hlt hzero => ?_⟩
          have hlin : yangDen a (zt t r - zt t s) =
              yangDen a (z r - z s) + (t : ℂ) * (c r - c s) := by
            simp only [yangDen, zt]; ring
          rw [hlin] at hzero
          have h1 : yangDen a (z r - z s) = -((t : ℂ) * (c r - c s)) := eq_neg_of_add_eq_zero_left hzero
          have h2 : ‖yangDen a (z r - z s)‖ = |t| * ‖c r - c s‖ := by
            rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_pos ht] at h2
          have h3 : t * ‖c r - c s‖ < δp * ‖c r - c s‖ :=
            mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hcdiff)
          have h4 : δp * ‖c r - c s‖ = ‖yangDen a (z r - z s)‖ / 2 := by
            dsimp [δp]; field_simp [ne_of_gt (norm_pos_iff.mpr hcdiff)]; ring
          linarith [norm_pos_iff.mpr h0]
    let S := Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2
    choose δ_fn hδ_pos hδ_ok using fun p : S => hbad p.1 (Finset.mem_filter.mp p.2).2
    by_cases hS : S.Nonempty
    · let δ := (Finset.univ : Finset S).inf' (by
          obtain ⟨p, hp⟩ := hS; exact ⟨⟨p, hp⟩, Finset.mem_univ _⟩) δ_fn
      refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun p _ => hδ_pos p, fun t ht hlt r s hrs => ?_⟩
      have hp : (r, s) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩
      exact hδ_ok ⟨(r, s), hp⟩ t ht (lt_of_lt_of_le hlt (Finset.inf'_le δ_fn (Finset.mem_univ _)))
    · refine ⟨1, zero_lt_one, fun _ _ _ r s hrs => ?_⟩
      exact absurd ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩⟩ hS
  obtain ⟨δ, hδ, hpf_t⟩ := hpf_small
  have hzero_t : ∀ t : ℝ, 0 < t → t < δ → yangPhiPoly a x (zt t) v τ = 0 := by
    intro t ht hlt
    have hpf' := hpf_t t ht hlt
    have hden : fullYangDen a (zt t) ≠ 0 := by
      unfold fullYangDen
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hpf' p.1 p.2 (ne_of_lt hp)
    have hphi : yangPhi a x (zt t) = 0 := by
      rcases lt_or_gt_of_ne hjl with hlt' | hgt'
      · exact hpf (zt t) hpf' j l hlt' (hzt_eq t)
      · exact hpf (zt t) hpf' l j hgt' (hzt_eq t).symm
    have h1 := fullYangDen_smul_yangPhi a x hden
    rw [hphi, smul_zero] at h1
    rw [← h1]; rfl
  -- Continuity of `t ↦ yangPhiPoly a x (zt t) v τ` at `t = 0`!
  have hcont : Continuous fun t : ℝ => yangPhiPoly a x (zt t) v τ := by
    have h1 : Continuous fun z' : Fin N → ℂ => yangPhiPoly a x z' v τ :=
      (yangPhiPoly_differentiable a x v τ).continuous
    have h2 : Continuous zt := continuous_pi fun r =>
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact h1.comp h2
  have hlim : Filter.Tendsto (fun n : ℕ => yangPhiPoly a x (zt (δ / (n + 2 : ℝ))) v τ)
      Filter.atTop (nhds (yangPhiPoly a x (zt 0) v τ)) := by
    have ht0 : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    exact (hcont.tendsto 0).comp ht0
  have hev : ∀ n : ℕ, yangPhiPoly a x (zt (δ / (n + 2 : ℝ))) v τ = 0 := fun n => by
    apply hzero_t
    · positivity
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
  have hzt0 : zt 0 = z := by funext r; simp [zt]
  rw [← hzt0]
  exact tendsto_nhds_unique hlim (by simp [hev])

/-! ### Uniform polynomial-exponential bounds on `yangANum` and `yangPhiPoly` -/

/-- Simple `ℓ^∞` bound on `‖(yangNum a s u) v‖` in terms of `‖v‖` (max entry norm). -/
noncomputable def stateNorm {N : ℕ} (v : StateVec N) : ℝ :=
  ∑ τ : PermN N, ‖v τ‖

theorem stateNorm_nonneg {N : ℕ} (v : StateVec N) : 0 ≤ stateNorm v :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_apply_le_stateNorm {N : ℕ} (v : StateVec N) (τ : PermN N) :
    ‖v τ‖ ≤ stateNorm v :=
  Finset.single_le_sum (fun σ _ => norm_nonneg (v σ)) (Finset.mem_univ τ)

theorem stateNorm_rightAct {N : ℕ} (s : PermN N) (v : StateVec N) :
    stateNorm (rightAct s v) = stateNorm v := by
  unfold stateNorm
  exact Fintype.sum_equiv (Equiv.mulRight s) _ _ (fun _ => rfl)

theorem stateNorm_smul {N : ℕ} (c : ℂ) (v : StateVec N) :
    stateNorm (c • v) = ‖c‖ * stateNorm v := by
  unfold stateNorm
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]

theorem stateNorm_add_le {N : ℕ} (v w : StateVec N) :
    stateNorm (v + w) ≤ stateNorm v + stateNorm w := by
  unfold stateNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun τ _ => norm_add_le (v τ) (w τ)

theorem stateNorm_sub_le {N : ℕ} (v w : StateVec N) :
    stateNorm (v - w) ≤ stateNorm v + stateNorm w := by
  unfold stateNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun τ _ => norm_sub_le (v τ) (w τ)

theorem stateNorm_yangNum_le {N : ℕ} (a : ℝ) (s : PermN N) (u : ℂ) (v : StateVec N) :
    stateNorm (yangNum a s u v) ≤ (‖u‖ + |a|) * stateNorm v := by
  unfold yangNum
  have h1 : yangNum a s u v = u • rightAct s v - (Complex.I * (a : ℂ)) • v := rfl
  calc stateNorm (u • rightAct s v - (Complex.I * (a : ℂ)) • v)
      ≤ stateNorm (u • rightAct s v) + stateNorm ((Complex.I * (a : ℂ)) • v) := stateNorm_sub_le _ _
    _ = ‖u‖ * stateNorm (rightAct s v) + ‖Complex.I * (a : ℂ)‖ * stateNorm v := by
        rw [stateNorm_smul, stateNorm_smul]
    _ = (‖u‖ + |a|) * stateNorm v := by
        rw [stateNorm_rightAct, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]; ring

/-- Operator bound for `yangS` whenever `‖yangDen a u‖ ≥ δ > 0`. -/
theorem stateNorm_yangS_le {N : ℕ} (a : ℝ) (s : PermN N) (u : ℂ) (v : StateVec N) :
    stateNorm (yangS a s u v) ≤ (‖yangDen a u‖⁻¹ * (‖u‖ + |a|)) * stateNorm v := by
  unfold yangS
  rw [LinearMap.smul_apply, stateNorm_smul, norm_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (stateNorm_yangNum_le a s u v) (inv_nonneg.mpr (norm_nonneg _))

/-- Uniform bound on `yangS` when `|Im u + a| ≥ δ > 0`:
`‖Y(u) v‖ ≤ (1 + 2|a|/δ) ‖v‖` (uniform in `Re u`!). -/
theorem stateNorm_yangS_le_of_im_sep {N : ℕ} (a : ℝ) (s : PermN N) {u : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : δ ≤ |u.im + a|) (v : StateVec N) :
    stateNorm (yangS a s u v) ≤ (1 + 2 * |a| / δ) * stateNorm v := by
  have hden_ge : δ ≤ ‖yangDen a u‖ := by
    calc δ ≤ |u.im + a| := hsep
      _ = |(yangDen a u).im| := by simp [yangDen]
      _ ≤ ‖yangDen a u‖ := Complex.abs_im_le_norm _
  have hden_pos : 0 < ‖yangDen a u‖ := lt_of_lt_of_le hδ hden_ge
  have hu_le : ‖u‖ ≤ ‖yangDen a u‖ + |a| := by
    have h1 : u = yangDen a u - Complex.I * (a : ℂ) := by unfold yangDen; ring
    calc ‖u‖ = ‖yangDen a u - Complex.I * (a : ℂ)‖ := congrArg norm h1
      _ ≤ ‖yangDen a u‖ + ‖Complex.I * (a : ℂ)‖ := norm_sub_le _ _
      _ = ‖yangDen a u‖ + |a| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hfac : ‖yangDen a u‖⁻¹ * (‖u‖ + |a|) ≤ 1 + 2 * |a| / δ := by
    calc ‖yangDen a u‖⁻¹ * (‖u‖ + |a|)
        ≤ ‖yangDen a u‖⁻¹ * (‖yangDen a u‖ + |a| + |a|) := by
          gcongr
      _ = 1 + 2 * |a| / ‖yangDen a u‖ := by
          field_simp [ne_of_gt hden_pos]; ring
      _ ≤ 1 + 2 * |a| / δ := by
          gcongr
  exact (stateNorm_yangS_le a s u v).trans
    (mul_le_mul_of_nonneg_right hfac (stateNorm_nonneg v))

/-- Uniform bound on `yangShift` when every factor has `|Im(z_j - z_l) + a| ≥ δ > 0`. -/
theorem stateNorm_yangShift_le_of_sep {N : ℕ} (a : ℝ) (π : PermN N) (z : Fin N → ℂ)
    (k m : ℕ) (hkm : k ≤ m) (hm : m < N) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r : ℕ, k ≤ r → (hr : r < m) →
      δ ≤ |(z (π ⟨r + 1, by omega⟩) - z ⟨m, hm⟩).im + a|)
    (v : StateVec N) :
    stateNorm (yangShift a π z k m hkm hm v) ≤ (1 + 2 * |a| / δ) ^ (m - k) * stateNorm v := by
  induction h : m - k generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq; rw [yangShift_self]; simp
  | succ d ih =>
    have hlt : k < m := by omega
    rw [yangShift_step a π z k m hlt hm, Module.End.mul_apply]
    have h1 := stateNorm_yangS_le_of_im_sep a (adjSwap k (by omega)) hδ
      (hsep k le_rfl hlt) (yangShift a π z (k + 1) m hlt hm v)
    have h2 := ih (k + 1) (by omega) (fun r hr1 hr2 => hsep r (by omega) hr2) (by omega)
    have hbase : 0 ≤ 1 + 2 * |a| / δ := by positivity
    calc stateNorm (yangS a (adjSwap k (by omega)) (z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩)
            (yangShift a π z (k + 1) m hlt hm v))
        ≤ (1 + 2 * |a| / δ) * stateNorm (yangShift a π z (k + 1) m hlt hm v) := h1
      _ ≤ (1 + 2 * |a| / δ) * ((1 + 2 * |a| / δ) ^ d * stateNorm v) :=
          mul_le_mul_of_nonneg_left h2 hbase
      _ = (1 + 2 * |a| / δ) ^ (d + 1) * stateNorm v := by rw [pow_succ', mul_assoc]

/-- Uniform operator bound on `yangA a π z` whenever every inversion pair `(j, l) ∈ invPairs π`
satisfies `|(z j - z l).im + a| ≥ δ > 0`: `‖A_π(z) v‖ ≤ (1 + 2|a|/δ)^(N^2) ‖v‖`! -/
theorem stateNorm_yangA_le_of_sep {N : ℕ} (a : ℝ) (π : PermN N) {z : Fin N → ℂ}
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ p ∈ invPairs π, δ ≤ |(z p.1 - z p.2).im + a|)
    (v : StateVec N) :
    stateNorm (yangA a π z v) ≤ (1 + 2 * |a| / δ) ^ (N * N) * stateNorm v := by
  have hbase : 1 ≤ 1 + 2 * |a| / δ := by
    have : 0 ≤ 2 * |a| / δ := by positivity
    linarith
  have haux : ∀ (m : ℕ) (hm : m ≤ N) (σ : PermN N), FixesAbove m σ →
      (∀ p ∈ invPairs σ, δ ≤ |(z p.1 - z p.2).im + a|) →
      stateNorm (yangAAux a z m hm σ v) ≤ (1 + 2 * |a| / δ) ^ (m * m) * stateNorm v := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _
      simp [yangAAux]
    | succ m ih =>
      intro hm σ hσ hsepσ
      have hmN : m < N := by omega
      set k := (σ⁻¹ ⟨m, hmN⟩).val with hk_def
      have hkm : k ≤ m := fixesAbove_inv_le hσ hmN
      let σ' := σ * (shiftUp k m hkm hmN)⁻¹
      have hσ'_fix : FixesAbove m σ' := fixesAbove_quot hσ hmN
      simp only [yangAAux, ← hk_def, hkm, ↓reduceDIte, Module.End.mul_apply]
      have hsep_shift : ∀ r : ℕ, k ≤ r → (hr : r < m) →
          δ ≤ |(z (σ ⟨r + 1, by omega⟩) - z ⟨m, hmN⟩).im + a| := by
        intro r hr1 hr2
        apply hsepσ (σ ⟨r + 1, by omega⟩, ⟨m, hmN⟩)
        simp only [invPairs, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt_m : (σ ⟨r + 1, by omega⟩).val < m := by
          have hle : (σ ⟨r + 1, by omega⟩).val ≤ m := by
            rcases le_or_gt (σ ⟨r + 1, by omega⟩).val m with hle | hgt
            · exact hle
            · have := hσ (σ ⟨r + 1, by omega⟩) (by omega)
              have h1 := σ.injective this
              have : r + 1 = (σ ⟨r + 1, by omega⟩).val := congrArg Fin.val h1.symm
              omega
          have hne : σ ⟨r + 1, by omega⟩ ≠ ⟨m, hmN⟩ := by
            intro heq
            have h1 : (⟨r + 1, by omega⟩ : Fin N) = σ⁻¹ ⟨m, hmN⟩ := by
              rw [← heq, Equiv.Perm.inv_apply_self]
            have : r + 1 = k := congrArg Fin.val h1
            omega
          have : (σ ⟨r + 1, by omega⟩).val ≠ m := fun h => hne (Fin.ext h)
          omega
        refine ⟨hlt_m, ?_⟩
        rw [Equiv.Perm.inv_apply_self]
        exact Fin.lt_def.mpr (by change (σ⁻¹ ⟨m, hmN⟩).val < r + 1; rw [← hk_def]; omega)
      have hsep_quot : ∀ p ∈ invPairs σ', δ ≤ |(z p.1 - z p.2).im + a| := by
        intro p hp
        apply hsepσ p
        simp only [invPairs, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        obtain ⟨h12, hinv⟩ := hp
        have hσ'_inv : ∀ x : Fin N, σ'⁻¹ x = shiftUp k m hkm hmN (σ⁻¹ x) := by
          intro x; simp [σ', mul_inv_rev, Equiv.Perm.mul_apply]
        have hp2_lt : p.2.val < m := by
          rcases lt_or_ge p.2.val m with hlt | hge
          · exact hlt
          · have hfix : σ'⁻¹ p.2 = p.2 := (Equiv.symm_apply_eq _).mpr (hσ'_fix p.2 hge).symm
            rw [hfix] at hinv
            have hp1_lt : (σ'⁻¹ p.1).val < m := by
              rcases lt_or_ge (σ'⁻¹ p.1).val m with hlt1 | hge1
              · exact hlt1
              · have hfix1 : σ' (σ'⁻¹ p.1) = σ'⁻¹ p.1 := hσ'_fix _ hge1
                rw [Equiv.Perm.apply_inv_self] at hfix1
                have : p.1.val = (σ'⁻¹ p.1).val := congrArg Fin.val hfix1
                have : p.1.val < p.2.val := h12
                omega
            have : p.2.val < (σ'⁻¹ p.1).val := hinv
            omega
        have hp1_lt : p.1.val < m := lt_trans h12 hp2_lt
        have hp1_ne_m : σ⁻¹ p.1 ≠ ⟨k, by omega⟩ := by
          intro heq
          have h1 : p.1 = σ ⟨k, by omega⟩ := by rw [← heq, Equiv.Perm.apply_inv_self]
          have h2 : (⟨k, by omega⟩ : Fin N) = σ⁻¹ ⟨m, hmN⟩ := Fin.ext rfl
          rw [h2, Equiv.Perm.apply_inv_self] at h1
          rw [h1] at hp1_lt; exact lt_irrefl _ hp1_lt
        have hp2_ne_m : σ⁻¹ p.2 ≠ ⟨k, by omega⟩ := by
          intro heq
          have h1 : p.2 = σ ⟨k, by omega⟩ := by rw [← heq, Equiv.Perm.apply_inv_self]
          have h2 : (⟨k, by omega⟩ : Fin N) = σ⁻¹ ⟨m, hmN⟩ := Fin.ext rfl
          rw [h2, Equiv.Perm.apply_inv_self] at h1
          rw [h1] at hp2_lt; exact lt_irrefl _ hp2_lt
        have hp1_le_m : (σ⁻¹ p.1).val ≤ m := by
          rcases le_or_gt (σ⁻¹ p.1).val m with hle | hgt
          · exact hle
          · have hfix := hσ (σ⁻¹ p.1) (by omega)
            rw [Equiv.Perm.apply_inv_self] at hfix
            have : p.1.val = (σ⁻¹ p.1).val := congrArg Fin.val hfix
            omega
        have hp2_le_m : (σ⁻¹ p.2).val ≤ m := by
          rcases le_or_gt (σ⁻¹ p.2).val m with hle | hgt
          · exact hle
          · have hfix := hσ (σ⁻¹ p.2) (by omega)
            rw [Equiv.Perm.apply_inv_self] at hfix
            have : p.2.val = (σ⁻¹ p.2).val := congrArg Fin.val hfix
            omega
        have hval : ∀ w : Fin N, w.val ≤ m → w ≠ ⟨k, by omega⟩ →
            (shiftUp k m hkm hmN w).val = if w.val < k then w.val else w.val - 1 := by
          intro w hwm hwk
          by_cases hlt : w.val < k
          · rw [if_pos hlt, shiftUp_apply_lt k m hkm hmN w hlt]
          · rw [if_neg hlt]
            have hgt : k < w.val := by
              have : w.val ≠ k := fun h => hwk (Fin.ext h)
              omega
            rw [shiftUp_apply_between k m hkm hmN w hgt hwm]
        rw [hσ'_inv, hσ'_inv, Fin.lt_def, hval _ hp2_le_m hp2_ne_m, hval _ hp1_le_m hp1_ne_m] at hinv
        have h1ne : (σ⁻¹ p.1).val ≠ k := fun h => hp1_ne_m (Fin.ext h)
        have h2ne : (σ⁻¹ p.2).val ≠ k := fun h => hp2_ne_m (Fin.ext h)
        refine ⟨h12, Fin.lt_def.mpr ?_⟩
        split_ifs at hinv <;> omega
      have h1 := stateNorm_yangShift_le_of_sep a σ z k m hkm hmN hδ hsep_shift
        (yangAAux a z m (by omega) σ' v)
      have h2 := ih (by omega) σ' hσ'_fix hsep_quot
      calc stateNorm (yangShift a σ z k m hkm hmN (yangAAux a z m (by omega) σ' v))
          ≤ (1 + 2 * |a| / δ) ^ (m - k) * stateNorm (yangAAux a z m (by omega) σ' v) := h1
        _ ≤ (1 + 2 * |a| / δ) ^ (m - k) * ((1 + 2 * |a| / δ) ^ (m * m) * stateNorm v) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
        _ = (1 + 2 * |a| / δ) ^ (m - k + m * m) * stateNorm v := by rw [← mul_assoc, ← pow_add]
        _ ≤ (1 + 2 * |a| / δ) ^ ((m + 1) * (m + 1)) * stateNorm v := by
            refine mul_le_mul_of_nonneg_right ?_ (stateNorm_nonneg v)
            have hsub : m - k ≤ m := Nat.sub_le m k
            exact pow_le_pow_right₀ hbase (by nlinarith)
  exact haux N le_rfl π (fun j hj => absurd j.isLt (not_lt_of_ge hj)) hsep

end MaYang.YangBetheKernel
