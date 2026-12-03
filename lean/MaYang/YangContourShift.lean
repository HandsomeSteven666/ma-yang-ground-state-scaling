import MaYang.YangContourBase

/-! BCPS partition contour shift, `Vphys` elimination of clusters of size ≥ 3 and
excess dimers (> `minorityCount σ₀`), dimer re-centering, and the sharp exponential
growth bound `yangHeatVec_growth_bound` for the Bethe–Yang heat flow:
  `stateNorm (yangHeatVec a (2 * T) Ψ x) ≤ C * exp ((a^2 * m / 2 + N * ε^2) * T)`
for all `T ≥ 1` and `‖x‖_∞ ≤ R`. -/

open Set MeasureTheory Filter Complex
open scoped BigOperators Topology

namespace MaYang.YangContourShift

open PhysicalSpin CanonicalBulkMinority YangMatrix YangBetheKernel ContourShift1D YangContourBase

private lemma volume_preserving_piCongrLeft {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι₂ => ℝ) e) volume volume := by
  simpa [MeasureTheory.volume_pi] using
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι₂ => (volume : Measure ℝ)) e

private lemma abs_sub_abs_le_abs_add' (x y : ℝ) : |x| - |y| ≤ |x + y| := by
  have := abs_sub_abs_le_abs_sub x (-y)
  rwa [abs_neg, sub_neg_eq_add] at this

/-! ### Part 1: Polynomial growth bound on `yangPhiPoly` and Gaussian decay absorption -/

theorem stateNorm_yangShiftNum_le {N : ℕ} (a : ℝ) (π : PermN N) {z : Fin N → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hz : ∀ j, ‖z j‖ ≤ M) (k m : ℕ) (hkm : k ≤ m) (hm : m < N) (v : StateVec N) :
    stateNorm (yangShiftNum a π z k m hkm hm v) ≤ (1 + 2 * M + |a|) ^ (m - k) * stateNorm v := by
  induction h : m - k generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq; rw [yangShiftNum]; simp
  | succ d ih =>
    have hlt : k < m := by omega
    have hstep : yangShiftNum a π z k m hkm hm =
        yangNum a (adjSwap k (by omega)) (z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩) *
          yangShiftNum a π z (k + 1) m (by omega) hm := by
      rw [yangShiftNum]; simp [Nat.ne_of_lt hlt]
    rw [hstep, Module.End.mul_apply]
    have h1 := stateNorm_yangNum_le a (adjSwap k (by omega))
      (z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩) (yangShiftNum a π z (k + 1) m (by omega) hm v)
    have hdiff : ‖z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩‖ + |a| ≤ 1 + 2 * M + |a| := by
      have := (norm_sub_le (z (π ⟨k + 1, by omega⟩)) (z ⟨m, hm⟩)).trans
        (add_le_add (hz _) (hz _))
      linarith
    have h2 := ih (k + 1) (by omega) (by omega)
    have hbase : 0 ≤ 1 + 2 * M + |a| := by positivity
    calc stateNorm (yangNum a (adjSwap k (by omega)) (z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩)
            (yangShiftNum a π z (k + 1) m (by omega) hm v))
        ≤ (‖z (π ⟨k + 1, by omega⟩) - z ⟨m, hm⟩‖ + |a|) *
            stateNorm (yangShiftNum a π z (k + 1) m (by omega) hm v) := h1
      _ ≤ (1 + 2 * M + |a|) * ((1 + 2 * M + |a|) ^ d * stateNorm v) :=
          mul_le_mul hdiff h2 (stateNorm_nonneg _) hbase
      _ = (1 + 2 * M + |a|) ^ (d + 1) * stateNorm v := by rw [pow_succ', mul_assoc]

theorem stateNorm_yangANum_le {N : ℕ} (a : ℝ) (π : PermN N) {z : Fin N → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hz : ∀ j, ‖z j‖ ≤ M) (v : StateVec N) :
    stateNorm (yangANum a π z v) ≤ (1 + 2 * M + |a|) ^ (N * N) * stateNorm v := by
  have hbase : 1 ≤ 1 + 2 * M + |a| := by linarith [abs_nonneg a]
  have haux : ∀ (m : ℕ) (hm : m ≤ N) (σ : PermN N),
      stateNorm (yangANumAux a z m hm σ v) ≤ (1 + 2 * M + |a|) ^ (m * m) * stateNorm v := by
    intro m
    induction m with
    | zero => intro _ _; simp [yangANumAux]
    | succ m ih =>
      intro hm σ
      simp only [yangANumAux]
      split_ifs with hkm
      · rw [Module.End.mul_apply]
        let σ' : PermN N := σ * (shiftUp (σ⁻¹ ⟨m, by omega⟩).val m hkm (by omega))⁻¹
        have h1 := stateNorm_yangShiftNum_le a σ hM hz (σ⁻¹ ⟨m, by omega⟩).val m hkm (by omega)
          (yangANumAux a z m (by omega) σ' v)
        have h2 := ih (by omega) σ'
        calc stateNorm (yangShiftNum a σ z (σ⁻¹ ⟨m, by omega⟩).val m hkm (by omega)
              (yangANumAux a z m (by omega) σ' v))
            ≤ (1 + 2 * M + |a|) ^ (m - (σ⁻¹ ⟨m, by omega⟩).val) *
                ((1 + 2 * M + |a|) ^ (m * m) * stateNorm v) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _))
          _ = (1 + 2 * M + |a|) ^ (m - (σ⁻¹ ⟨m, by omega⟩).val + m * m) * stateNorm v := by
              rw [← mul_assoc, ← pow_add]
          _ ≤ (1 + 2 * M + |a|) ^ ((m + 1) * (m + 1)) * stateNorm v := by
              refine mul_le_mul_of_nonneg_right ?_ (stateNorm_nonneg v)
              have hsub : m - (σ⁻¹ ⟨m, by omega⟩).val ≤ m := Nat.sub_le _ _
              exact pow_le_pow_right₀ hbase (by nlinarith)
      · rw [Module.End.one_apply]
        have hpow : 1 ≤ (1 + 2 * M + |a|) ^ ((m + 1) * (m + 1)) := one_le_pow₀ hbase
        nlinarith [stateNorm_nonneg v]
  exact haux N le_rfl π

theorem stateNorm_yangAPoly_le {N : ℕ} (a : ℝ) (π : PermN N) {z : Fin N → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hz : ∀ j, ‖z j‖ ≤ M) (v : StateVec N) :
    stateNorm (yangAPoly a π z v) ≤ (1 + 2 * M + |a|) ^ (2 * N * N) * stateNorm v := by
  have hbase : 1 ≤ 1 + 2 * M + |a| := by linarith [abs_nonneg a]
  unfold yangAPoly
  rw [LinearMap.smul_apply, stateNorm_smul]
  have hprod : ‖∏ p ∈ nonInvPairs π, yangDen a (z p.1 - z p.2)‖ ≤ (1 + 2 * M + |a|) ^ (N * N) := by
    rw [norm_prod]
    calc ∏ p ∈ nonInvPairs π, ‖yangDen a (z p.1 - z p.2)‖
        ≤ ∏ _p ∈ nonInvPairs π, (1 + 2 * M + |a|) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ => ?_
          unfold yangDen
          calc ‖z p.1 - z p.2 + Complex.I * (a : ℂ)‖
              ≤ ‖z p.1 - z p.2‖ + ‖Complex.I * (a : ℂ)‖ := norm_add_le _ _
            _ ≤ (‖z p.1‖ + ‖z p.2‖) + |a| := by
                have h1 := norm_sub_le (z p.1) (z p.2)
                have h2 : ‖Complex.I * (a : ℂ)‖ = |a| := by
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                linarith
            _ ≤ 1 + 2 * M + |a| := by linarith [hz p.1, hz p.2]
      _ = (1 + 2 * M + |a|) ^ (nonInvPairs π).card := by simp
      _ ≤ (1 + 2 * M + |a|) ^ (N * N) := by
          refine pow_le_pow_right₀ hbase ?_
          calc (nonInvPairs π).card ≤ (Finset.univ : Finset (Fin N × Fin N)).card :=
                Finset.card_le_univ _
            _ = N * N := by simp [Fintype.card_prod]
  have hnum := stateNorm_yangANum_le a π hM hz v
  calc ‖∏ p ∈ nonInvPairs π, yangDen a (z p.1 - z p.2)‖ * stateNorm (yangANum a π z v)
      ≤ (1 + 2 * M + |a|) ^ (N * N) * ((1 + 2 * M + |a|) ^ (N * N) * stateNorm v) :=
        mul_le_mul hprod hnum (stateNorm_nonneg _) (pow_nonneg (by linarith) _)
    _ = (1 + 2 * M + |a|) ^ (2 * N * N) * stateNorm v := by
        rw [← mul_assoc, ← pow_add, show N * N + N * N = 2 * N * N by ring]

theorem stateNorm_yangPhiPoly_le {N : ℕ} (a : ℝ) (x : Fin N → ℝ) {z : Fin N → ℂ} {B M : ℝ}
    (_hB : 0 ≤ B) (hM : 0 ≤ M) (him : ∀ j, |(z j).im| ≤ B) (hz : ∀ j, ‖z j‖ ≤ M) (v : StateVec N) :
    stateNorm (yangPhiPoly a x z v) ≤
      (Fintype.card (PermN N) : ℝ) * Real.exp ((∑ r : Fin N, |x r|) * B) *
        (1 + 2 * M + |a|) ^ (2 * N * N) * stateNorm v := by
  unfold yangPhiPoly
  rw [LinearMap.sum_apply]
  have hsum_le : ∀ (s : Finset (PermN N)) (f : PermN N → StateVec N),
      stateNorm (∑ π ∈ s, f π) ≤ ∑ π ∈ s, stateNorm (f π) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [stateNorm]
    | insert π s hπ ih =>
      rw [Finset.sum_insert hπ, Finset.sum_insert hπ]
      exact (stateNorm_add_le _ _).trans (add_le_add_left ih _)
  refine (hsum_le Finset.univ _).trans ?_
  have hterm : ∀ π : PermN N,
      stateNorm ((planeWave x π z • yangAPoly a π z) v) ≤
        Real.exp ((∑ r : Fin N, |x r|) * B) * (1 + 2 * M + |a|) ^ (2 * N * N) * stateNorm v := by
    intro π
    rw [LinearMap.smul_apply, stateNorm_smul]
    have hpw : ‖planeWave x π z‖ ≤ Real.exp ((∑ r : Fin N, |x r|) * B) := by
      unfold planeWave
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (Complex.I * ∑ r : Fin N, z (π r) * (x r : ℂ)).re =
          -∑ r : Fin N, (z (π r)).im * x r := by
        simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, Complex.im_sum, mul_im,
          ofReal_im, mul_zero, ofReal_re, add_zero, zero_add]
      rw [hre, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ => ?_
      calc -((z (π r)).im * x r) ≤ |(z (π r)).im * x r| := neg_le_abs _
        _ = |(z (π r)).im| * |x r| := abs_mul _ _
        _ ≤ B * |x r| := mul_le_mul_of_nonneg_right (him (π r)) (abs_nonneg _)
        _ = |x r| * B := mul_comm _ _
    have hA := stateNorm_yangAPoly_le a π hM hz v
    calc ‖planeWave x π z‖ * stateNorm (yangAPoly a π z v)
        ≤ Real.exp ((∑ r : Fin N, |x r|) * B) * ((1 + 2 * M + |a|) ^ (2 * N * N) * stateNorm v) :=
          mul_le_mul hpw hA (stateNorm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((∑ r : Fin N, |x r|) * B) * (1 + 2 * M + |a|) ^ (2 * N * N) * stateNorm v := by ring
  calc ∑ π : PermN N, stateNorm ((planeWave x π z • yangAPoly a π z) v)
      ≤ ∑ _π : PermN N, (Real.exp ((∑ r : Fin N, |x r|) * B) *
          (1 + 2 * M + |a|) ^ (2 * N * N) * stateNorm v) :=
        Finset.sum_le_sum fun π _ => hterm π
    _ = (Fintype.card (PermN N) : ℝ) * Real.exp ((∑ r : Fin N, |x r|) * B) *
          (1 + 2 * M + |a|) ^ (2 * N * N) * stateNorm v := by
        simp [Finset.sum_const, Finset.card_univ]; ring

/-- Polynomial × Gaussian decay absorption: for every `c > 0` and `D : ℕ`,
`(1 + x^2)^D * exp(-c x^2) ≤ C(c, D) * (1 + x^2)⁻¹`. -/
theorem pow_one_add_sq_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (D : ℕ) (x : ℝ) :
    (1 + x ^ 2) ^ D * Real.exp (-c * x ^ 2) ≤
      (2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / c ^ (D + 1))) * (1 + x ^ 2)⁻¹ := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (c * x ^ 2) := Real.one_le_exp (by positivity)
  have hexp_ge2 : (c * x ^ 2) ^ (D + 1) / ((D + 1).factorial : ℝ) ≤ Real.exp (c * x ^ 2) :=
    Real.pow_div_factorial_le_exp (c * x ^ 2) (by positivity) (D + 1)
  have hxpow : (x ^ 2) ^ (D + 1) ≤ (((D + 1).factorial : ℝ) / c ^ (D + 1)) * Real.exp (c * x ^ 2) := by
    have hfac_pos : (0 : ℝ) < ((D + 1).factorial : ℝ) := by positivity
    have hcpow_pos : (0 : ℝ) < c ^ (D + 1) := by positivity
    rw [mul_pow] at hexp_ge2
    have h1 : c ^ (D + 1) * (x ^ 2) ^ (D + 1) ≤ Real.exp (c * x ^ 2) * ((D + 1).factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp_ge2
    rw [div_mul_eq_mul_div, le_div_iff₀ hcpow_pos]
    linarith
  have hsum_pow : (1 + x ^ 2) ^ (D + 1) ≤ 2 ^ (D + 1) * (1 + (x ^ 2) ^ (D + 1)) := by
    have h1 : 1 + x ^ 2 ≤ 2 * max 1 (x ^ 2) := by
      linarith [le_max_left (1 : ℝ) (x ^ 2), le_max_right (1 : ℝ) (x ^ 2)]
    have h2 : (1 + x ^ 2) ^ (D + 1) ≤ (2 * max 1 (x ^ 2)) ^ (D + 1) :=
      pow_le_pow_left₀ (by positivity) h1 (D + 1)
    rw [mul_pow] at h2
    have h3 : (max 1 (x ^ 2)) ^ (D + 1) ≤ 1 + (x ^ 2) ^ (D + 1) := by
      rcases le_total 1 (x ^ 2) with hle | hge
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hge, one_pow]; linarith [pow_nonneg (sq_nonneg x) (D + 1)]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hprod_le : (1 + x ^ 2) ^ (D + 1) ≤
      (2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / c ^ (D + 1))) * Real.exp (c * x ^ 2) := by
    calc (1 + x ^ 2) ^ (D + 1)
        ≤ 2 ^ (D + 1) * (1 + (x ^ 2) ^ (D + 1)) := hsum_pow
      _ ≤ 2 ^ (D + 1) * (Real.exp (c * x ^ 2) +
            (((D + 1).factorial : ℝ) / c ^ (D + 1)) * Real.exp (c * x ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hexp_ge1 hxpow) (by positivity)
      _ = (2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / c ^ (D + 1))) * Real.exp (c * x ^ 2) := by ring
  have hmul : (1 + x ^ 2) ^ D * Real.exp (-c * x ^ 2) * (1 + x ^ 2) ≤
      2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / c ^ (D + 1)) := by
    have hrew : (1 + x ^ 2) ^ D * Real.exp (-c * x ^ 2) * (1 + x ^ 2) =
        (1 + x ^ 2) ^ (D + 1) * (Real.exp (c * x ^ 2))⁻¹ := by
      rw [pow_succ, neg_mul, Real.exp_neg]; ring
    rw [hrew]
    calc (1 + x ^ 2) ^ (D + 1) * (Real.exp (c * x ^ 2))⁻¹
        ≤ ((2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / c ^ (D + 1))) * Real.exp (c * x ^ 2)) *
            (Real.exp (c * x ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hprod_le (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / c ^ (D + 1)) := by
          rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  exact (le_mul_inv_iff₀ hpos).mpr hmul

/-- Elementary bound turning a linear sum into a product of `(1 + u_q^2)`:
`1 + K + 2 ∑ |u_q| ≤ (1 + K) * 2^d * ∏ (1 + u_q^2)`. -/
theorem one_add_sum_abs_le_prod {d : ℕ} {K : ℝ} (hK : 0 ≤ K) (u : Fin d → ℝ) :
    1 + K + 2 * ∑ q : Fin d, |u q| ≤ (1 + K) * 2 ^ d * ∏ q : Fin d, (1 + u q ^ 2) := by
  have hsum_le_prod : ∀ (s : Finset (Fin d)),
      1 + 2 * ∑ q ∈ s, |u q| ≤ ∏ q ∈ s, (1 + 2 * |u q|) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, Finset.prod_insert hq]
      have h1 : 0 ≤ 2 * |u q| := by positivity
      have h2 : 0 ≤ 2 * ∑ r ∈ s, |u r| :=
        mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      nlinarith
  have hprod_le : ∏ q : Fin d, (1 + 2 * |u q|) ≤ 2 ^ d * ∏ q : Fin d, (1 + u q ^ 2) := by
    calc ∏ q : Fin d, (1 + 2 * |u q|)
        ≤ ∏ q : Fin d, (2 * (1 + u q ^ 2)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun q _ => by
            nlinarith [sq_nonneg (|u q| - 1), sq_abs (u q)]
      _ = 2 ^ d * ∏ q : Fin d, (1 + u q ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := hsum_le_prod Finset.univ
  have h2 : 1 + K + 2 * ∑ q : Fin d, |u q| ≤ (1 + K) * (1 + 2 * ∑ q : Fin d, |u q|) := by
    have hs : 0 ≤ 2 * ∑ q : Fin d, |u q| :=
      mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    nlinarith
  calc 1 + K + 2 * ∑ q : Fin d, |u q|
      ≤ (1 + K) * (1 + 2 * ∑ q : Fin d, |u q|) := h2
    _ ≤ (1 + K) * (2 ^ d * ∏ q : Fin d, (1 + u q ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans hprod_le) (by linarith)
    _ = (1 + K) * 2 ^ d * ∏ q : Fin d, (1 + u q ^ 2) := by ring

/-- Holomorphy of `chamberFT` when shifting any subset `S : Finset (Fin N)` of coordinates
simultaneously by `+ w`: `w ↦ chamberFT Ψ (fun j => if j ∈ S then z j + w else z j) τ`. -/
theorem chamberFT_differentiable_shift_set {N : ℕ} {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (S : Finset (Fin N)) (z : Fin N → ℂ) (τ : PermN N) :
    Differentiable ℂ fun w : ℂ =>
      chamberFT Ψ (fun j => if j ∈ S then z j + w else z j) τ := by
  obtain ⟨R, M, hR_nn, hM_nn, hM_le, hR_supp, _⟩ := chamberFT_bound hcont hcomp
  let box : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N => Icc (-R) R
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  intro w₀
  let zshift : ℂ → Fin N → ℂ := fun w j => if j ∈ S then z j + w else z j
  let F : ℂ → (Fin N → ℝ) → ℂ := fun w y =>
    Complex.exp (-Complex.I * ∑ j : Fin N, zshift w j * (y j : ℂ)) * Ψ y τ
  let F' : ℂ → (Fin N → ℝ) → ℂ := fun w y =>
    (-Complex.I * ∑ j ∈ S, (y j : ℂ)) *
      Complex.exp (-Complex.I * ∑ j : Fin N, zshift w j * (y j : ℂ)) * Ψ y τ
  have hderiv_pt : ∀ (y : Fin N → ℝ) (w : ℂ), HasDerivAt (fun u => F u y) (F' w y) w := by
    intro y w
    have hsum : HasDerivAt (fun u : ℂ => ∑ j : Fin N, zshift u j * (y j : ℂ))
        (∑ j ∈ S, (y j : ℂ)) w := by
      have hdecomp : (fun u : ℂ => ∑ j : Fin N, zshift u j * (y j : ℂ)) =
          fun u => (∑ j : Fin N, z j * (y j : ℂ)) + u * (∑ j ∈ S, (y j : ℂ)) := by
        funext u
        have hS : u * (∑ j ∈ S, (y j : ℂ)) = ∑ j : Fin N, if j ∈ S then u * (y j : ℂ) else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_filter]
          simp [Finset.filter_mem_eq_inter]
        rw [hS, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ S <;> simp [zshift, hj, add_mul]
      rw [hdecomp]
      simpa using ((hasDerivAt_id w).mul_const (∑ j ∈ S, (y j : ℂ))).const_add
        (∑ j : Fin N, z j * (y j : ℂ))
    have hexp := (hsum.const_mul (-Complex.I)).cexp
    simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using hexp.mul_const (Ψ y τ)
  let B_const : ℝ := ((N : ℝ) * R) * M * Real.exp (R * ((N : ℝ) * (‖w₀‖ + 1) + ∑ j : Fin N, |(z j).im|))
  let bound : (Fin N → ℝ) → ℝ := box.indicator fun _ => B_const
  have hvol_fin : volume box < ⊤ := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
  have hbound_int : Integrable bound (volume.restrict (chamber N)) :=
    ((integrableOn_const.mpr (Or.inr hvol_fin)).integrable_indicator hbox_meas).restrict
  have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) (volume.restrict (chamber N)) := fun w => by
    refine (Continuous.mul ?_ (hcont τ)).aestronglyMeasurable
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finset_sum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (chamber N)) := by
    refine ((continuous_const.mul (continuous_finset_sum _ fun j _ =>
        Complex.continuous_ofReal.comp (continuous_apply j))).mul ?_ |>.mul
      (hcont τ)).aestronglyMeasurable
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finset_sum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))
  have hsum_im_bound : ∀ (w : ℂ), ‖w‖ ≤ ‖w₀‖ + 1 → ∀ y ∈ box,
      (-Complex.I * ∑ j : Fin N, zshift w j * (y j : ℂ)).re ≤
        R * ((N : ℝ) * (‖w₀‖ + 1) + ∑ j : Fin N, |(z j).im|) := by
    intro w hw y hy
    have hre : (-Complex.I * ∑ j : Fin N, zshift w j * (y j : ℂ)).re =
        ∑ j : Fin N, (zshift w j).im * y j := by
      simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg,
        Complex.im_sum, mul_im, ofReal_im, mul_zero, ofReal_re, add_zero, zero_add]
    rw [hre]
    have h1 : ∑ j : Fin N, |(zshift w j).im| ≤ (N : ℝ) * (‖w₀‖ + 1) + ∑ j : Fin N, |(z j).im| := by
      calc ∑ j : Fin N, |(zshift w j).im|
          ≤ ∑ j : Fin N, ((‖w₀‖ + 1) + |(z j).im|) := Finset.sum_le_sum fun j _ => by
            by_cases hj : j ∈ S
            · simp only [zshift, if_pos hj, add_im]
              have hwi : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
              linarith [abs_add_le (z j).im w.im]
            · simp only [zshift, if_neg hj]; linarith [norm_nonneg w₀]
        _ = (N : ℝ) * (‖w₀‖ + 1) + ∑ j : Fin N, |(z j).im| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ j : Fin N, (zshift w j).im * y j
        ≤ ∑ j : Fin N, R * |(zshift w j).im| := Finset.sum_le_sum fun j _ => by
          have hyj : |y j| ≤ R := abs_le.mpr (hy j (Set.mem_univ j))
          calc (zshift w j).im * y j ≤ |(zshift w j).im * y j| := le_abs_self _
            _ = |(zshift w j).im| * |y j| := abs_mul _ _
            _ ≤ |(zshift w j).im| * R := mul_le_mul_of_nonneg_left hyj (abs_nonneg _)
            _ = R * |(zshift w j).im| := mul_comm _ _
      _ = R * ∑ j : Fin N, |(zshift w j).im| := (Finset.mul_sum ..).symm
      _ ≤ R * ((N : ℝ) * (‖w₀‖ + 1) + ∑ j : Fin N, |(z j).im|) := mul_le_mul_of_nonneg_left h1 hR_nn
  have hF_int : Integrable (F w₀) (volume.restrict (chamber N)) := by
    let B0 : ℝ := M * Real.exp (R * ((N : ℝ) * (‖w₀‖ + 1) + ∑ j : Fin N, |(z j).im|))
    have hdom : Integrable (box.indicator fun _ => B0) (volume.restrict (chamber N)) :=
      ((integrableOn_const.mpr (Or.inr hvol_fin)).integrable_indicator hbox_meas).restrict
    refine hdom.mono' (hF_meas w₀) (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ box
    · rw [Set.indicator_of_mem hy]
      dsimp only [F]; rw [norm_mul, Complex.norm_exp]
      have hM' : ‖Ψ y τ‖ ≤ M := hM_le y (fun j => abs_le.mpr (hy j (Set.mem_univ j))) τ
      calc Real.exp ((-Complex.I * ∑ j : Fin N, zshift w₀ j * (y j : ℂ)).re) * ‖Ψ y τ‖
          ≤ Real.exp (R * ((N : ℝ) * (‖w₀‖ + 1) + ∑ j : Fin N, |(z j).im|)) * M :=
            mul_le_mul (Real.exp_le_exp.mpr (hsum_im_bound w₀ (by linarith) y hy)) hM'
              (norm_nonneg _) (Real.exp_pos _).le
        _ = B0 := by dsimp [B0]; ring
    · rw [Set.indicator_of_not_mem hy]
      have hψ0 : Ψ y τ = 0 := by
        by_cases h0 : Ψ y τ = 0
        · exact h0
        · exfalso; exact hy fun j _ => abs_le.mp (hR_supp y τ h0 j)
      simp [F, hψ0]
  have hF'_bound : ∀ᵐ y ∂volume.restrict (chamber N), ∀ w ∈ Metric.ball w₀ 1, ‖F' w y‖ ≤ bound y := by
    refine Eventually.of_forall fun y w hw => ?_
    dsimp only [bound]
    by_cases hy : y ∈ box
    · rw [Set.indicator_of_mem hy]
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
      have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖w₀‖ := by linarith
          _ = ‖w₀‖ + 1 := by ring
      have hyS : ‖∑ j ∈ S, (y j : ℂ)‖ ≤ (N : ℝ) * R := by
        calc ‖∑ j ∈ S, (y j : ℂ)‖ ≤ ∑ j ∈ S, ‖(y j : ℂ)‖ := norm_sum_le _ _
          _ = ∑ j ∈ S, |y j| := Finset.sum_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ∑ _j ∈ S, R := Finset.sum_le_sum fun j _ => abs_le.mpr (hy j (Set.mem_univ j))
          _ = (S.card : ℝ) * R := by simp
          _ ≤ (N : ℝ) * R := by
              refine mul_le_mul_of_nonneg_right ?_ hR_nn
              exact_mod_cast (Finset.card_le_univ S).trans (by simp)
      have hM' : ‖Ψ y τ‖ ≤ M := hM_le y (fun j => abs_le.mpr (hy j (Set.mem_univ j))) τ
      calc ‖∑ j ∈ S, (y j : ℂ)‖ * Real.exp ((-Complex.I * ∑ j : Fin N, zshift w j * (y j : ℂ)).re) * ‖Ψ y τ‖
          ≤ ((N : ℝ) * R) * Real.exp (R * ((N : ℝ) * (‖w₀‖ + 1) + ∑ j : Fin N, |(z j).im|)) * M := by
            have h1 := mul_le_mul hyS (Real.exp_le_exp.mpr (hsum_im_bound w hw_le y hy))
              (Real.exp_pos _).le (by positivity)
            exact mul_le_mul h1 hM' (norm_nonneg _) (by positivity)
        _ = B_const := by dsimp [B_const]; ring
    · rw [Set.indicator_of_not_mem hy]
      have hψ0 : Ψ y τ = 0 := by
        by_cases h0 : Ψ y τ = 0
        · exact h0
        · exfalso; exact hy fun j _ => abs_le.mp (hR_supp y τ h0 j)
      simp [F', hψ0]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := 1) zero_lt_one
    (Eventually.of_forall hF_meas) hF_int hF'_meas hF'_bound hbound_int
    (Eventually.of_forall fun y w _ => hderiv_pt y w)).2.differentiableAt

/-! ### Part 2: 1-coordinate Fubini contour shift with simple poles -/

/-- 1D horizontal shift with simple poles written in `pole r - w` form:
`∫ H(u + i y₂) / ∏_{r ∈ S} (pole r - (u + i y₂)) du =
  ∫ H(u + i y₁) / ∏_{r ∈ S} (pole r - (u + i y₁)) du
  + 2πi ∑_{r ∈ S} H(pole r) / ∏_{r' ∈ S.erase r} (pole r' - pole r)`. -/
theorem horizontal_shift_simple_poles_rev {α : Type*} [DecidableEq α]
    {H : ℂ → ℂ} {y₁ y₂ C : ℝ} (hy : y₁ < y₂)
    (S : Finset α) (pole : α → ℂ)
    (hpole_im : ∀ r ∈ S, y₁ < (pole r).im ∧ (pole r).im < y₂)
    (hpole_inj : Set.InjOn pole S)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_strip : {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂} ⊆ U)
    (hH : DifferentiableOn ℂ H U) (hC : 0 ≤ C)
    (hbound : ∀ x y : ℝ, y₁ ≤ y → y ≤ y₂ → ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + x ^ 2)⁻¹) :
    (∫ x : ℝ, H ((x : ℂ) + (y₂ : ℂ) * I) / ∏ r ∈ S, (pole r - ((x : ℂ) + (y₂ : ℂ) * I))) =
      (∫ x : ℝ, H ((x : ℂ) + (y₁ : ℂ) * I) / ∏ r ∈ S, (pole r - ((x : ℂ) + (y₁ : ℂ) * I))) +
        (2 * Real.pi * I) * ∑ r ∈ S, H (pole r) / ∏ r' ∈ S.erase r, (pole r' - pole r) := by
  let P : Finset ℂ := S.image pole
  have hP_im : ∀ p ∈ P, y₁ < p.im ∧ p.im < y₂ := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact hpole_im r hr
  let H' : ℂ → ℂ := fun z => ((-1 : ℂ) ^ S.card) * H z
  have hH' : DifferentiableOn ℂ H' U := (differentiableOn_const _).mul hH
  have hbound' : ∀ x y : ℝ, y₁ ≤ y → y ≤ y₂ → ‖H' ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + x ^ 2)⁻¹ := by
    intro x y hy1 hy2
    dsimp only [H']
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hbound x y hy1 hy2
  have hshift := horizontal_shift_simple_poles hy P hP_im hU_open hU_strip hH' hC hbound'
  have hprod_rev : ∀ w : ℂ,
      ∏ r ∈ S, (pole r - w) = ((-1 : ℂ) ^ S.card) * ∏ p ∈ P, (w - p) := by
    intro w
    rw [Finset.prod_image (fun r₁ hr₁ r₂ hr₂ heq => hpole_inj hr₁ hr₂ heq)]
    calc ∏ r ∈ S, (pole r - w) = ∏ r ∈ S, ((-1 : ℂ) * (w - pole r)) :=
          Finset.prod_congr rfl fun r _ => by ring
      _ = ((-1 : ℂ) ^ S.card) * ∏ r ∈ S, (w - pole r) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hdiv_eq : ∀ w : ℂ,
      H w / ∏ r ∈ S, (pole r - w) = H' w / ∏ p ∈ P, (w - p) := by
    intro w
    dsimp only [H']
    rw [hprod_rev w]
    have hinv : ((-1 : ℂ) ^ S.card) * ((-1 : ℂ) ^ S.card) = 1 := by
      rw [← mul_pow]; norm_num
    have hinv_eq : ((-1 : ℂ) ^ S.card)⁻¹ = (-1 : ℂ) ^ S.card :=
      inv_eq_of_mul_eq_one_right hinv
    rw [div_mul_eq_div_div, div_eq_mul_inv (H w), hinv_eq, mul_comm (H w), mul_div_assoc]
  simp_rw [hdiv_eq]
  rw [hshift, sub_eq_add_neg, ← neg_mul]
  congr 1
  rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq => hpole_inj hr₁ hr₂ heq)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have her : P.erase (pole r) = (S.erase r).image pole := by
    ext q; simp only [P, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, ⟨r', hr', rfl⟩⟩
      exact ⟨r', ⟨fun h => hne (by rw [h]), hr'⟩, rfl⟩
    · rintro ⟨r', ⟨hne, hr'⟩, rfl⟩
      exact ⟨fun h => hne (hpole_inj hr' hr h), ⟨r', hr', rfl⟩⟩
  rw [her, Finset.prod_image (fun r₁ hr₁ r₂ hr₂ heq =>
    hpole_inj (Finset.mem_of_mem_erase hr₁) (Finset.mem_of_mem_erase hr₂) heq)]
  have hprod_er : ∏ r' ∈ S.erase r, (pole r - pole r') =
      ((-1 : ℂ) ^ (S.erase r).card) * ∏ r' ∈ S.erase r, (pole r' - pole r) := by
    calc ∏ r' ∈ S.erase r, (pole r - pole r')
        = ∏ r' ∈ S.erase r, ((-1 : ℂ) * (pole r' - pole r)) :=
          Finset.prod_congr rfl fun _ _ => by ring
      _ = ((-1 : ℂ) ^ (S.erase r).card) * ∏ r' ∈ S.erase r, (pole r' - pole r) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hprod_er]
  have hcard : S.card = (S.erase r).card + 1 := (Finset.card_erase_add_one hr).symm
  dsimp only [H']
  rw [hcard, pow_succ]
  have hne : ((-1 : ℂ) ^ (S.erase r).card) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_assoc ((-1 : ℂ) ^ (S.erase r).card), mul_div_mul_left _ _ hne]
  ring

/-- `m + 1`-dimensional Fubini wrapper for `horizontal_shift_simple_poles_rev` along coordinate `j`. -/
theorem integral_shift_coord_poles {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin (m + 1))
    {y₁ y₂ : ℝ} (hy : y₁ < y₂) (S : Finset α)
    (pole : (Fin m → ℝ) → α → ℂ)
    (hpole_im : ∀ k_rest, ∀ r ∈ S, y₁ < (pole k_rest r).im ∧ (pole k_rest r).im < y₂)
    (hpole_inj : ∀ k_rest, Set.InjOn (pole k_rest) S)
    {H : (Fin m → ℝ) → ℂ → ℂ} {U : (Fin m → ℝ) → Set ℂ}
    (hU_open : ∀ k_rest, IsOpen (U k_rest))
    (hU_strip : ∀ k_rest, {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂} ⊆ U k_rest)
    (hH_diff : ∀ k_rest, DifferentiableOn ℂ (H k_rest) (U k_rest))
    {G : (Fin m → ℝ) → ℝ} (hG_nn : ∀ k_rest, 0 ≤ G k_rest)
    (hbound : ∀ k_rest (u y : ℝ), y₁ ≤ y → y ≤ y₂ →
      ‖H k_rest ((u : ℂ) + (y : ℂ) * I)‖ ≤ G k_rest * (1 + u ^ 2)⁻¹)
    (hint1 : Integrable (fun k : Fin (m + 1) → ℝ =>
      H (j.removeNth k) ((k j : ℂ) + (y₁ : ℂ) * I) /
        ∏ r ∈ S, (pole (j.removeNth k) r - ((k j : ℂ) + (y₁ : ℂ) * I))) volume)
    (hint2 : Integrable (fun k : Fin (m + 1) → ℝ =>
      H (j.removeNth k) ((k j : ℂ) + (y₂ : ℂ) * I) /
        ∏ r ∈ S, (pole (j.removeNth k) r - ((k j : ℂ) + (y₂ : ℂ) * I))) volume)
    (hint_res : ∀ r ∈ S, Integrable (fun k_rest : Fin m → ℝ =>
      H k_rest (pole k_rest r) / ∏ r' ∈ S.erase r, (pole k_rest r' - pole k_rest r)) volume) :
    (∫ k : Fin (m + 1) → ℝ,
      H (j.removeNth k) ((k j : ℂ) + (y₂ : ℂ) * I) /
        ∏ r ∈ S, (pole (j.removeNth k) r - ((k j : ℂ) + (y₂ : ℂ) * I))) =
      (∫ k : Fin (m + 1) → ℝ,
        H (j.removeNth k) ((k j : ℂ) + (y₁ : ℂ) * I) /
          ∏ r ∈ S, (pole (j.removeNth k) r - ((k j : ℂ) + (y₁ : ℂ) * I))) +
        (2 * Real.pi * I) * ∑ r ∈ S,
          ∫ k_rest : Fin m → ℝ,
            H k_rest (pole k_rest r) / ∏ r' ∈ S.erase r, (pole k_rest r' - pole k_rest r) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm e
  have hrew : ∀ y : ℝ,
      Integrable (fun k : Fin (m + 1) → ℝ =>
        H (j.removeNth k) ((k j : ℂ) + (y : ℂ) * I) /
          ∏ r ∈ S, (pole (j.removeNth k) r - ((k j : ℂ) + (y : ℂ) * I))) volume →
      (∫ k : Fin (m + 1) → ℝ,
        H (j.removeNth k) ((k j : ℂ) + (y : ℂ) * I) /
          ∏ r ∈ S, (pole (j.removeNth k) r - ((k j : ℂ) + (y : ℂ) * I))) =
        ∫ k_rest : Fin m → ℝ, ∫ u : ℝ,
          H k_rest ((u : ℂ) + (y : ℂ) * I) /
            ∏ r ∈ S, (pole k_rest r - ((u : ℂ) + (y : ℂ) * I)) := by
    intro y hint
    rw [← hmp_symm.integral_comp' (g := fun k : Fin (m + 1) → ℝ =>
      H (j.removeNth k) ((k j : ℂ) + (y : ℂ) * I) /
        ∏ r ∈ S, (pole (j.removeNth k) r - ((k j : ℂ) + (y : ℂ) * I)))]
    have hcomp_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        H (j.removeNth (e.symm p)) (((e.symm p) j : ℂ) + (y : ℂ) * I) /
          ∏ r ∈ S, (pole (j.removeNth (e.symm p)) r - (((e.symm p) j : ℂ) + (y : ℂ) * I)))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hcomp_int]
    refine integral_congr_ae (Eventually.of_forall fun k_rest => ?_)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have h1 : j.removeNth (e.symm (u, k_rest)) = k_rest := by
      funext r
      simp [e, Fin.removeNth, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Fin.insertNth_apply_succAbove]
    have h2 : (e.symm (u, k_rest)) j = u := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Fin.insertNth_apply_same]
    simp only [h1, h2]
  have hint_slice1 : Integrable (fun k_rest : Fin m → ℝ =>
      ∫ u : ℝ, H k_rest ((u : ℂ) + (y₁ : ℂ) * I) /
        ∏ r ∈ S, (pole k_rest r - ((u : ℂ) + (y₁ : ℂ) * I))) volume := by
    have hcomp_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        H (j.removeNth (e.symm p)) (((e.symm p) j : ℂ) + (y₁ : ℂ) * I) /
          ∏ r ∈ S, (pole (j.removeNth (e.symm p)) r - (((e.symm p) j : ℂ) + (y₁ : ℂ) * I)))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint1
    have h1 := hcomp_int.integral_prod_right
    refine h1.congr (Eventually.of_forall fun k_rest => ?_)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have ha : j.removeNth (e.symm (u, k_rest)) = k_rest := by
      funext r
      simp [e, Fin.removeNth, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Fin.insertNth_apply_succAbove]
    have hb : (e.symm (u, k_rest)) j = u := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Fin.insertNth_apply_same]
    simp only [ha, hb]
  rw [hrew y₂ hint2, hrew y₁ hint1]
  have hpt : ∀ k_rest : Fin m → ℝ,
      (∫ u : ℝ, H k_rest ((u : ℂ) + (y₂ : ℂ) * I) /
          ∏ r ∈ S, (pole k_rest r - ((u : ℂ) + (y₂ : ℂ) * I))) =
        (∫ u : ℝ, H k_rest ((u : ℂ) + (y₁ : ℂ) * I) /
            ∏ r ∈ S, (pole k_rest r - ((u : ℂ) + (y₁ : ℂ) * I))) +
          (2 * Real.pi * I) * ∑ r ∈ S,
            H k_rest (pole k_rest r) / ∏ r' ∈ S.erase r, (pole k_rest r' - pole k_rest r) :=
    fun k_rest => horizontal_shift_simple_poles_rev hy S (pole k_rest) (hpole_im k_rest)
      (hpole_inj k_rest) (hU_open k_rest) (hU_strip k_rest) (hH_diff k_rest)
      (hG_nn k_rest) (hbound k_rest)
  simp_rw [hpt]
  have hint_sum : Integrable (fun k_rest : Fin m → ℝ =>
      (2 * Real.pi * I) * ∑ r ∈ S,
        H k_rest (pole k_rest r) / ∏ r' ∈ S.erase r, (pole k_rest r' - pole k_rest r)) volume :=
    (integrable_finset_sum S hint_res).const_mul _
  rw [integral_add hint_slice1 hint_sum, integral_const_mul, integral_finset_sum S hint_res]

/-! ### Part 3: Block partitions, coordinates, `restDen`, and `partIntegral` -/

/-- The `ε`-separated height ladder `epsStep N ε j = ε * (j + 1) / (N + 1) ∈ (0, ε)`. -/
noncomputable def epsStep (N : ℕ) (ε : ℝ) (j : Fin N) : ℝ :=
  ε * ((j.val : ℝ) + 1) / ((N : ℝ) + 1)

theorem epsStep_pos {N : ℕ} {ε : ℝ} (hε : 0 < ε) (j : Fin N) : 0 < epsStep N ε j := by
  unfold epsStep; positivity

theorem epsStep_lt {N : ℕ} {ε : ℝ} (hε : 0 < ε) (j : Fin N) : epsStep N ε j < ε := by
  unfold epsStep
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
  have h1 : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
  nlinarith

theorem epsStep_gap {N : ℕ} {ε : ℝ} (hε : 0 < ε) {j l : Fin N} (hjl : j < l) :
    ε / ((N : ℝ) + 1) ≤ epsStep N ε l - epsStep N ε j := by
  unfold epsStep
  have h1 : (j.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hjl
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [← sub_div, div_le_div_iff_of_pos_right hden]
  nlinarith

theorem epsStep_abs_sub_ge {N : ℕ} {ε : ℝ} (hε : 0 < ε) {j l : Fin N} (hjl : j ≠ l) :
    ε / ((N : ℝ) + 1) ≤ |epsStep N ε j - epsStep N ε l| := by
  rcases lt_or_gt_of_ne hjl with hlt | hgt
  · rw [abs_sub_comm]
    exact (epsStep_gap hε hlt).trans (le_abs_self _)
  · exact (epsStep_gap hε hgt).trans (le_abs_self _)

theorem epsStep_abs_sub_lt {N : ℕ} {ε : ℝ} (hε : 0 < ε) (j l : Fin N) :
    |epsStep N ε j - epsStep N ε l| < ε := by
  rw [abs_lt]
  have h1 := epsStep_pos hε j
  have h2 := epsStep_lt hε j
  have h3 := epsStep_pos hε l
  have h4 := epsStep_lt hε l
  constructor <;> linarith

/-- A partition of `Fin N` into nonempty strictly increasing blocks, ordered by their
minimum elements (`heads_sorted`). -/
structure BlockPart (N : ℕ) where
  blocks : List (List (Fin N))
  nonempty : ∀ B ∈ blocks, B ≠ []
  sorted : ∀ B ∈ blocks, B.Pairwise (· < ·)
  flat_nodup : blocks.flatten.Nodup
  flat_len : blocks.flatten.length = N
  heads_sorted : ∀ (q₁ q₂ : Fin blocks.length), q₁ < q₂ →
    blocks[q₁][0]'(List.length_pos_of_ne_nil (nonempty _ (List.getElem_mem q₁.isLt))) <
    blocks[q₂][0]'(List.length_pos_of_ne_nil (nonempty _ (List.getElem_mem q₂.isLt)))

namespace BlockPart

/-- The minimum element (head) of block `q`. -/
def head {N : ℕ} (P : BlockPart N) (q : Fin P.blocks.length) : Fin N :=
  P.blocks[q][0]'(List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q.isLt)))

theorem head_le_getElem {N : ℕ} (P : BlockPart N) (q : Fin P.blocks.length)
    (s : ℕ) (hs : s < P.blocks[q].length) :
    P.head q ≤ P.blocks[q][s] := by
  cases s with
  | zero => exact le_rfl
  | succ s' =>
    have hpw := P.sorted _ (List.getElem_mem q.isLt)
    exact ((List.pairwise_iff_getElem.mp hpw) 0 (s' + 1)
      (List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q.isLt))) hs (Nat.succ_pos _)).le

theorem head_injective {N : ℕ} (P : BlockPart N) : Function.Injective P.head := by
  intro q₁ q₂ heq
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (P.heads_sorted q₁ q₂ hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (P.heads_sorted q₂ q₁ hgt))

theorem mem_flatten {N : ℕ} (P : BlockPart N) (j : Fin N) : j ∈ P.blocks.flatten := by
  have hcard : P.blocks.flatten.toFinset.card = N := by
    rw [List.toFinset_card_of_nodup P.flat_nodup, P.flat_len]
  have huniv : P.blocks.flatten.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ j)

theorem exists_pos {N : ℕ} (P : BlockPart N) (j : Fin N) :
    ∃ q : Fin P.blocks.length, ∃ s : Fin P.blocks[q].length, P.blocks[q][s] = j := by
  obtain ⟨B, hBP, hjB⟩ := List.mem_flatten.mp (P.mem_flatten j)
  obtain ⟨q_nat, hq_lt, rfl⟩ := List.getElem_of_mem hBP
  obtain ⟨s_nat, hs_lt, hjs⟩ := List.getElem_of_mem hjB
  exact ⟨⟨q_nat, hq_lt⟩, ⟨s_nat, hs_lt⟩, hjs⟩

/-- Unique `(block index, intra-block position)` of `j : Fin N` in `P`. -/
noncomputable def locate {N : ℕ} (P : BlockPart N) (j : Fin N) :
    Σ q : Fin P.blocks.length, Fin P.blocks[q].length :=
  let q := Classical.choose (P.exists_pos j)
  let s := Classical.choose (Classical.choose_spec (P.exists_pos j))
  ⟨q, s⟩

theorem getElem_locate {N : ℕ} (P : BlockPart N) (j : Fin N) :
    P.blocks[(P.locate j).1][(P.locate j).2] = j :=
  Classical.choose_spec (Classical.choose_spec (P.exists_pos j))

theorem pos_unique {N : ℕ} (P : BlockPart N)
    {q₁ q₂ : Fin P.blocks.length} {s₁ : Fin P.blocks[q₁].length} {s₂ : Fin P.blocks[q₂].length}
    (heq : P.blocks[q₁][s₁] = P.blocks[q₂][s₂]) :
    q₁ = q₂ ∧ s₁.val = s₂.val := by
  -- Express both positions inside `P.blocks.flatten` and use `P.flat_nodup`!
  let offset : ℕ → ℕ := fun q => ((P.blocks.take q).map List.length).sum
  have hoff_step : ∀ q : Fin P.blocks.length, offset (q.val + 1) = offset q.val + P.blocks[q].length :=
    fun q => by
      simp only [offset, List.take_succ_eq_append_getElem q.isLt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]; rfl
  have hoff_le : ∀ q : Fin P.blocks.length, offset q.val + P.blocks[q].length ≤ P.blocks.flatten.length := by
    intro q
    have hsub : P.blocks.take (q.val + 1) <+: P.blocks := List.take_prefix _ _
    obtain ⟨t, ht⟩ := hsub
    have hsum := congrArg (fun L => (L.map List.length).sum) ht
    simp only [List.map_append, List.sum_append] at hsum
    have h1 : offset (q.val + 1) ≤ P.blocks.flatten.length := by
      rw [List.length_flatten]; dsimp only [offset]; omega
    have h2 := hoff_step q
    omega
  have hflat : ∀ (q : Fin P.blocks.length) (s : Fin P.blocks[q].length),
      P.blocks.flatten[offset q.val + s.val]'(by have := hoff_le q; omega) = P.blocks[q][s] := by
    intro q s
    have hsplit : P.blocks = P.blocks.take q.val ++ (P.blocks[q] :: P.blocks.drop (q.val + 1)) := by
      have h1 := (List.take_append_drop q.val P.blocks).symm
      rw [List.drop_eq_getElem_cons q.isLt] at h1
      exact h1
    have hflat_eq : P.blocks.flatten =
        (P.blocks.take q.val).flatten ++ (P.blocks[q] ++ (P.blocks.drop (q.val + 1)).flatten) := by
      conv_lhs => rw [hsplit]
      rw [List.flatten_append, List.flatten_cons]
    have hlen : (P.blocks.take q.val).flatten.length = offset q.val := by
      simp [offset, List.length_flatten]
    have hget : P.blocks.flatten[offset q.val + s.val]'(by have := hoff_le q; omega) =
        ((P.blocks.take q.val).flatten ++
          (P.blocks[q] ++ (P.blocks.drop (q.val + 1)).flatten))[offset q.val + s.val]'(by
            rw [← hflat_eq]; have := hoff_le q; omega) := by
      congr 1
    rw [hget, List.getElem_append_right (by rw [hlen]; omega),
      List.getElem_append_left (by rw [hlen]; have := s.isLt; omega)]
    simp [hlen]; rfl
  have h1 := hflat q₁ s₁
  have h2 := hflat q₂ s₂
  have heq' : P.blocks.flatten[offset q₁.val + s₁.val]'(by have := hoff_le q₁; omega) =
      P.blocks.flatten[offset q₂.val + s₂.val]'(by have := hoff_le q₂; omega) := by
    rw [h1, h2, heq]
  have hidx := (List.nodup_iff_injective_getElem.mp P.flat_nodup)
    (show (fun i : Fin P.blocks.flatten.length => P.blocks.flatten[i]) ⟨offset q₁.val + s₁.val, by have := hoff_le q₁; omega⟩ =
          (fun i : Fin P.blocks.flatten.length => P.blocks.flatten[i]) ⟨offset q₂.val + s₂.val, by have := hoff_le q₂; omega⟩ from heq')
  have hval : offset q₁.val + s₁.val = offset q₂.val + s₂.val :=
    congrArg (fun k : Fin P.blocks.flatten.length => k.val) hidx
  have hinter : ∀ (a b : Fin P.blocks.length), a < b → offset a.val + P.blocks[a].length ≤ offset b.val := by
    intro a b hab
    rw [← hoff_step a]
    have htake : P.blocks.take (a.val + 1) = (P.blocks.take b.val).take (a.val + 1) := by
      rw [List.take_take, min_eq_left (by omega : a.val + 1 ≤ b.val)]
    obtain ⟨t, ht⟩ : P.blocks.take (a.val + 1) <+: P.blocks.take b.val := by
      rw [htake]; exact List.take_prefix _ _
    have := congrArg (fun L => (L.map List.length).sum) ht
    simp only [List.map_append, List.sum_append] at this
    dsimp only [offset]; omega
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · have := hinter q₁ q₂ hlt; omega
    · rfl
    · have := hinter q₂ q₁ hgt; omega
  subst hq
  exact ⟨rfl, by omega⟩

theorem mem_locate_block {N : ℕ} (P : BlockPart N) (u : Fin N) :
    u ∈ P.blocks[(P.locate u).1] := by
  have h : P.blocks[(P.locate u).1][(P.locate u).2] ∈ P.blocks[(P.locate u).1] :=
    List.getElem_mem (P.locate u).2.isLt
  rwa [P.getElem_locate u] at h

theorem eq_of_locate_eq {N : ℕ} (P : BlockPart N) {u v : Fin N}
    (hq : (P.locate u).1 = (P.locate v).1) (hs : (P.locate u).2.val = (P.locate v).2.val) :
    u = v := by
  have hu := P.getElem_locate u
  have hv := P.getElem_locate v
  generalize h1 : P.locate u = a at hu hq hs
  generalize h2 : P.locate v = b at hv hq hs
  rcases a with ⟨qa, sa⟩
  rcases b with ⟨qb, sb⟩
  dsimp only at hu hv hq hs
  subst hq
  have hse : sa = sb := Fin.ext hs
  subst hse
  exact hu.symm.trans hv

theorem lt_of_same_block_pos_lt {N : ℕ} (P : BlockPart N) {u v : Fin N}
    (hq : (P.locate u).1 = (P.locate v).1) (hlt : (P.locate u).2.val < (P.locate v).2.val) :
    u < v := by
  have hu := P.getElem_locate u
  have hv := P.getElem_locate v
  generalize h1 : P.locate u = a at hu hq hlt
  generalize h2 : P.locate v = b at hv hq hlt
  rcases a with ⟨qa, sa⟩
  rcases b with ⟨qb, sb⟩
  dsimp only at hu hv hq hlt
  subst hq
  rw [← hu, ← hv]
  exact (List.pairwise_iff_getElem.mp (P.sorted _ (List.getElem_mem qa.isLt)))
    sa.val sb.val sa.isLt sb.isLt hlt

theorem locate_getElem {N : ℕ} (P : BlockPart N) (q : Fin P.blocks.length)
    (s : ℕ) (hs : s < P.blocks[q].length) :
    (P.locate (P.blocks[q][s]'hs)).1 = q ∧ (P.locate (P.blocks[q][s]'hs)).2.val = s := by
  exact P.pos_unique (s₂ := ⟨s, hs⟩) (P.getElem_locate (P.blocks[q][s]'hs))

theorem block_length_le {N : ℕ} (P : BlockPart N) (q : Fin P.blocks.length) :
    P.blocks[q].length ≤ N := by
  have hmem : P.blocks[q].length ∈ P.blocks.map List.length :=
    List.mem_map.mpr ⟨P.blocks[q], List.getElem_mem q.isLt, rfl⟩
  calc P.blocks[q].length ≤ (P.blocks.map List.length).sum := List.le_sum_of_mem hmem
    _ = P.blocks.flatten.length := List.length_flatten.symm
    _ = N := P.flat_len

/-- Momentum vector `partPt a P h u : Fin N → ℂ` associated to block base heights `h` and
real block centers `u`. -/
noncomputable def partPt {N : ℕ} (a : ℝ) (P : BlockPart N)
    (h : Fin P.blocks.length → ℝ) (u : Fin P.blocks.length → ℝ) : Fin N → ℂ :=
  fun j => (u (P.locate j).1 : ℂ) +
    ((h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) : ℂ) * Complex.I

theorem partPt_getElem {N : ℕ} (a : ℝ) (P : BlockPart N)
    (h : Fin P.blocks.length → ℝ) (u : Fin P.blocks.length → ℝ)
    (q : Fin P.blocks.length) (s : ℕ) (hs : s < P.blocks[q].length) :
    P.partPt a h u (P.blocks[q][s]'hs) = (u q : ℂ) + ((h q + a * (s : ℝ)) : ℂ) * Complex.I := by
  unfold partPt
  obtain ⟨hq, hs'⟩ := P.locate_getElem q s hs
  rw [hs', hq]

theorem partPt_re {N : ℕ} (a : ℝ) (P : BlockPart N)
    (h : Fin P.blocks.length → ℝ) (u : Fin P.blocks.length → ℝ) (j : Fin N) :
    (P.partPt a h u j).re = u (P.locate j).1 := by
  simp [partPt]

theorem partPt_im {N : ℕ} (a : ℝ) (P : BlockPart N)
    (h : Fin P.blocks.length → ℝ) (u : Fin P.blocks.length → ℝ) (j : Fin N) :
    (P.partPt a h u j).im = h (P.locate j).1 + a * ((P.locate j).2.val : ℝ) := by
  simp [partPt]

/-- Intra-block adjacent edges `(B[s], B[s+1])` inside `upperPairs N`. -/
noncomputable def intraEdges {N : ℕ} (P : BlockPart N) : Finset (Fin N × Fin N) := by
  classical
  exact (upperPairs N).filter fun p =>
    (P.locate p.1).1 = (P.locate p.2).1 ∧ (P.locate p.1).2.val + 1 = (P.locate p.2).2.val

/-- Remaining Yang denominator product on `upperPairs N \ intraEdges P`. -/
noncomputable def restDen {N : ℕ} (a : ℝ) (P : BlockPart N) (z : Fin N → ℂ) : ℂ :=
  ∏ p ∈ upperPairs N \ P.intraEdges, yangDen a (z p.1 - z p.2)

/-- Partition integral over `u : Fin P.blocks.length → ℝ`. -/
noncomputable def partIntegral {N : ℕ} (a t : ℝ) (P : BlockPart N)
    (h : Fin P.blocks.length → ℝ) (Ψ : (Fin N → ℝ) → StateVec N)
    (x : Fin N → ℝ) (τ : PermN N) : ℂ :=
  ∫ u : Fin P.blocks.length → ℝ,
    gaussFactor t (P.partPt a h u) *
      yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ /
      P.restDen a (P.partPt a h u)

/-- Initial all-singleton partition `[[0], [1], ..., [N-1]]`. -/
def singletonPart (N : ℕ) : BlockPart N where
  blocks := (List.finRange N).map fun j => [j]
  nonempty := by
    intro B hB
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB
    simp
  sorted := by
    intro B hB
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB
    simp
  flat_nodup := by
    have hfl : ((List.finRange N).map fun j => [j]).flatten = List.finRange N := by
      induction (List.finRange N) with
      | nil => simp
      | cons a l ih => simp [ih]
    rw [hfl]
    exact List.nodup_finRange N
  flat_len := by
    have hfl : ((List.finRange N).map fun j => [j]).flatten = List.finRange N := by
      induction (List.finRange N) with
      | nil => simp
      | cons a l ih => simp [ih]
    rw [hfl, List.length_finRange]
  heads_sorted := by
    intro q₁ q₂ hlt
    have h1 : ∀ q : Fin ((List.finRange N).map fun j => [j]).length,
        ((List.finRange N).map fun j => [j])[q][0]'(by simp) = ⟨q.val, by simpa using q.isLt⟩ := fun q => by
      simp [List.getElem_map, List.getElem_finRange]
    rw [h1 q₁, h1 q₂]
    exact Fin.mk_lt_mk.mpr hlt

/-- Stage-`k` validity: every block either has all elements `< k`, or is a singleton `[j]` with `k ≤ j`. -/
def StageValid {N : ℕ} (k : ℕ) (P : BlockPart N) : Prop :=
  ∀ q : Fin P.blocks.length,
    (∀ j ∈ P.blocks[q], j.val < k) ∨ (∃ j : Fin N, k ≤ j.val ∧ P.blocks[q] = [j])

/-- Stage-`k` contour heights: done blocks (`head < k`) sit at `epsStep N ε (head q)`;
pending singletons (`head ≥ k`) sit at `2 a * head q + epsStep N ε (head q)`. -/
noncomputable def stageHeight {N : ℕ} (a ε : ℝ) (k : ℕ) (P : BlockPart N)
    (q : Fin P.blocks.length) : ℝ :=
  if (P.head q).val < k then epsStep N ε (P.head q)
  else 2 * a * ((P.head q).val : ℝ) + epsStep N ε (P.head q)

theorem singletonPart_stageValid (N : ℕ) : StageValid 0 (singletonPart N) := by
  intro q
  right
  refine ⟨⟨q.val, by simpa [singletonPart] using q.isLt⟩, Nat.zero_le _, ?_⟩
  change ((List.finRange N).map fun j => [j])[q.val]'(q.isLt) = _
  rw [List.getElem_map, List.getElem_finRange]
  simp

theorem intraEdges_singletonPart (N : ℕ) : (singletonPart N).intraEdges = ∅ := by
  classical
  ext p
  simp only [intraEdges, Finset.mem_filter, Finset.not_mem_empty, iff_false, not_and]
  intro _ _
  have h1 : (singletonPart N).blocks[((singletonPart N).locate p.2).1].length = 1 := by
    simp [singletonPart]
  have hlt := ((singletonPart N).locate p.2).2.isLt
  omega

/-- Starting identity: `yangHeatVec a t Ψ x τ = ((2π)^N)⁻¹ * partIntegral` on `singletonPart N`. -/
theorem yangHeatVec_eq_singletonPart {N : ℕ} {a t ε : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hε : 0 < ε) (_hεa : 8 * ε < a)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (τ : PermN N) :
    yangHeatVec a t Ψ x τ =
      ((2 * Real.pi : ℂ) ^ N)⁻¹ *
        (singletonPart N).partIntegral a t (stageHeight a ε 0 (singletonPart N)) Ψ x τ := by
  let c_eps : Fin N → ℝ := fun j => 2 * a * (j.val : ℝ) + epsStep N ε j
  have hc_sep : ∀ j l : Fin N, j < l → c_eps j - c_eps l < -a := by
    intro j l hjl
    have hd : (j.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hjl
    have hg : 0 < epsStep N ε l - epsStep N ε j := lt_of_lt_of_le (by positivity) (epsStep_gap hε hjl)
    dsimp only [c_eps]; nlinarith
  have hc0_sep : ∀ j l : Fin N, j < l → 2 * a * (j.val : ℝ) - 2 * a * (l.val : ℝ) < -a := by
    intro j l hjl
    have hd : (j.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hjl
    have : 2 * a * (j.val : ℝ) - 2 * a * (l.val : ℝ) = -2 * a * ((l.val : ℝ) - (j.val : ℝ)) := by ring
    nlinarith
  have hvec : yangHeatVec a t Ψ x = yangHeatVecOn a t c_eps Ψ x :=
    yangHeatVecOn_indep ha ht hcont hcomp x hc0_sep hc_sep
  rw [hvec]
  unfold yangHeatVecOn
  rw [Finset.sum_apply]
  unfold yangHeatTerm
  rw [← Finset.mul_sum]
  congr 1
  -- Show each `π`-term is integrable on `c_eps` so we can pull `∑ π` inside `∫ k`!
  obtain ⟨R, M, hR_nn, hM_nn, hM_le, hR_supp, hFT_bound⟩ := chamberFT_bound hcont hcomp
  let B : ℝ := 2 * a * (N : ℝ) + ε
  have hB_nn : 0 ≤ B := by positivity
  have hc_le_B : ∀ r : Fin N, |c_eps r| ≤ B := fun r => by
    have h1 : 0 ≤ c_eps r := by
      dsimp only [c_eps]; linarith [epsStep_pos hε r, mul_nonneg (mul_nonneg two_pos.le ha.le) (Nat.cast_nonneg r.val)]
    rw [abs_of_nonneg h1]
    have hr : (r.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast r.isLt.le
    dsimp only [c_eps, B]
    nlinarith [epsStep_lt hε r]
  have hint_term : ∀ π : PermN N, Integrable (fun k : Fin N → ℝ =>
      planeWave x π (contourPt c_eps k) * gaussFactor t (contourPt c_eps k) *
        yangA a π (contourPt c_eps k) (chamberFT Ψ (contourPt c_eps k)) τ) volume := by
    intro π
    have hsep_π : ∀ k : Fin N → ℝ, ∀ p ∈ invPairs π,
        a ≤ |((contourPt c_eps k) p.1 - (contourPt c_eps k) p.2).im + a| := by
      intro k p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hd : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hlt
      have hg : 0 < epsStep N ε p.2 - epsStep N ε p.1 :=
        lt_of_lt_of_le (by positivity) (epsStep_gap hε hlt)
      have him : ((contourPt c_eps k) p.1 - (contourPt c_eps k) p.2).im = c_eps p.1 - c_eps p.2 := by
        simp [contourPt]
      rw [him]
      have hneg : c_eps p.1 - c_eps p.2 + a ≤ -a := by dsimp only [c_eps]; nlinarith
      rw [abs_of_neg (by linarith)]; linarith
    have hcont_k : Continuous (fun k : Fin N → ℝ =>
        planeWave x π (contourPt c_eps k) * gaussFactor t (contourPt c_eps k) *
          yangA a π (contourPt c_eps k) (chamberFT Ψ (contourPt c_eps k)) τ) := by
      have hpt : Continuous (contourPt c_eps) :=
        continuous_pi fun r => (Complex.continuous_ofReal.comp (continuous_apply r)).add continuous_const
      refine (Continuous.mul ?_ ?_).mul ?_
      · unfold planeWave
        exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun r _ => ((continuous_apply (π r)).comp hpt).mul continuous_const))
      · unfold gaussFactor
        exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun r _ => ((continuous_apply r).comp hpt).pow 2))
      · have hexp : ∀ k, yangA a π (contourPt c_eps k) (chamberFT Ψ (contourPt c_eps k)) τ =
            (permYangDen a π (contourPt c_eps k))⁻¹ *
              ∑ σ : PermN N, chamberFT Ψ (contourPt c_eps k) σ *
                yangANum a π (contourPt c_eps k) (Pi.single σ 1) τ := by
          intro k
          rw [yangA_eq_inv_smul_num, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
          congr 1
          let v := chamberFT Ψ (contourPt c_eps k)
          have hv : v = ∑ σ : PermN N, v σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
            funext ρ; simp [Finset.sum_apply, Pi.single_apply]
          change yangANum a π (contourPt c_eps k) v τ = _
          rw [hv, map_sum]; simp [Finset.sum_apply, v]
        simp_rw [hexp]
        refine Continuous.mul ?_ (continuous_finset_sum _ fun σ _ => Continuous.mul ?_ ?_)
        · refine Continuous.inv₀ (by
            unfold permYangDen
            exact continuous_finset_prod _ fun p _ =>
              (((continuous_apply p.1).comp hpt).sub ((continuous_apply p.2).comp hpt)).add continuous_const)
            fun k => by
              unfold permYangDen; rw [Finset.prod_ne_zero_iff]
              intro p hp h0
              have him := congrArg Complex.im h0
              simp only [yangDen, add_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re,
                ofReal_im, add_zero, zero_add, zero_im] at him
              have hs := hsep_π k p hp
              rw [him, abs_zero] at hs; linarith
        · refine continuous_of_dominated (bound := (Set.univ.pi fun _ : Fin N => Icc (-R) R).indicator
              fun _ => M * Real.exp (R * (N : ℝ) * B)) ?_ ?_ ?_ ?_
          · intro k
            exact (Continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
              (continuous_finset_sum _ fun r _ => continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_apply r))))) (hcont σ)).aestronglyMeasurable
          · intro k; refine Eventually.of_forall fun y0 => ?_
            by_cases hy0 : y0 ∈ Set.univ.pi fun _ : Fin N => Icc (-R) R
            · rw [Set.indicator_of_mem hy0, norm_mul, Complex.norm_exp]
              have hre : (-Complex.I * ∑ r : Fin N, contourPt c_eps k r * (y0 r : ℂ)).re =
                  ∑ r : Fin N, c_eps r * y0 r := by
                simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
                  neg_neg, Complex.im_sum, mul_im, add_im, ofReal_im, mul_zero, ofReal_re,
                  mul_one, add_zero, zero_add, contourPt]
              rw [hre]
              have hsum : ∑ r : Fin N, c_eps r * y0 r ≤ R * (N : ℝ) * B := by
                calc ∑ r : Fin N, c_eps r * y0 r ≤ ∑ _r : Fin N, R * B :=
                      Finset.sum_le_sum fun r _ => by
                        have hr1 : |y0 r| ≤ R := abs_le.mpr (hy0 r (Set.mem_univ r))
                        calc c_eps r * y0 r ≤ |c_eps r * y0 r| := le_abs_self _
                          _ = |c_eps r| * |y0 r| := abs_mul _ _
                          _ ≤ B * R := mul_le_mul (hc_le_B r) hr1 (abs_nonneg _) hB_nn
                          _ = R * B := mul_comm _ _
                  _ = R * (N : ℝ) * B := by simp; ring
              have hM' : ‖Ψ y0 σ‖ ≤ M := hM_le y0 (fun r => abs_le.mpr (hy0 r (Set.mem_univ r))) σ
              calc Real.exp (∑ r : Fin N, c_eps r * y0 r) * ‖Ψ y0 σ‖
                  ≤ Real.exp (R * (N : ℝ) * B) * M :=
                    mul_le_mul (Real.exp_le_exp.mpr hsum) hM' (norm_nonneg _) (Real.exp_pos _).le
                _ = M * Real.exp (R * (N : ℝ) * B) := mul_comm _ _
            · rw [Set.indicator_of_not_mem hy0]
              have hψ0 : Ψ y0 σ = 0 := by
                by_cases h0 : Ψ y0 σ = 0; · exact h0
                · exfalso; exact hy0 fun r _ => abs_le.mp (hR_supp y0 σ h0 r)
              simp [hψ0]
          · have hvol_fin : volume (Set.univ.pi fun _ : Fin N => Icc (-R) R) < ⊤ := by
              rw [MeasureTheory.volume_pi, Measure.pi_pi]
              exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
            exact ((integrableOn_const.mpr (Or.inr hvol_fin)).integrable_indicator
              (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).restrict
          · refine Eventually.of_forall fun y0 => Continuous.mul (Complex.continuous_exp.comp
              (continuous_const.mul (continuous_finset_sum _ fun r _ =>
                ((continuous_apply r).comp hpt).mul continuous_const))) continuous_const
        · exact (yangANum_differentiable a π (Pi.single σ 1) τ).continuous.comp hpt
    let C_tot : ℝ := Real.exp ((∑ r : Fin N, |x r|) * B) * Real.exp ((t / 2) * (N : ℝ) * B ^ 2) *
      (max 1 ((t / 2)⁻¹)) ^ N * (1 + 2 * |a| / a) ^ (N * N) *
      ((Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M * Real.exp (R * (N : ℝ) * B))
    have hint_dom : Integrable (fun k : Fin N → ℝ => C_tot * ∏ r : Fin N, (1 + k r ^ 2)⁻¹) volume :=
      (Integrable.fintype_prod (f := fun _ : Fin N => fun u : ℝ => (1 + u ^ 2)⁻¹)
        fun _ => ContourShift1D.integrable_inv_one_add_sq).const_mul C_tot
    refine hint_dom.mono' hcont_k.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    rw [norm_mul, norm_mul]
    have hpw : ‖planeWave x π (contourPt c_eps k)‖ ≤ Real.exp ((∑ r : Fin N, |x r|) * B) := by
      unfold planeWave; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre : (Complex.I * ∑ r : Fin N, contourPt c_eps k (π r) * (x r : ℂ)).re =
          -∑ r : Fin N, c_eps (π r) * x r := by
        simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, Complex.im_sum, mul_im,
          add_im, ofReal_im, mul_zero, ofReal_re, mul_one, add_zero, zero_add, contourPt]
      rw [hre, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ => ?_
      calc -(c_eps (π r) * x r) ≤ |c_eps (π r) * x r| := neg_le_abs _
        _ = |c_eps (π r)| * |x r| := abs_mul _ _
        _ ≤ B * |x r| := mul_le_mul_of_nonneg_right (hc_le_B (π r)) (abs_nonneg _)
        _ = |x r| * B := mul_comm _ _
    have hg : ‖gaussFactor t (contourPt c_eps k)‖ ≤
        Real.exp ((t / 2) * (N : ℝ) * B ^ 2) * (max 1 ((t / 2)⁻¹)) ^ N *
          ∏ r : Fin N, (1 + k r ^ 2)⁻¹ := by
      rw [gaussFactor_norm]
      have hre_split : -(t / 2) * ∑ r : Fin N, ((contourPt c_eps k r).re ^ 2 - (contourPt c_eps k r).im ^ 2) ≤
          (t / 2) * (N : ℝ) * B ^ 2 + ∑ r : Fin N, (-(t / 2) * (k r) ^ 2) := by
        have him2 : ∑ r : Fin N, (c_eps r) ^ 2 ≤ (N : ℝ) * B ^ 2 := by
          calc ∑ r : Fin N, (c_eps r) ^ 2 ≤ ∑ _r : Fin N, B ^ 2 :=
                Finset.sum_le_sum fun r _ => by rw [← sq_abs (c_eps r)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_le_B r) 2
            _ = (N : ℝ) * B ^ 2 := by simp
        simp only [contourPt, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero,
          add_zero, add_im, mul_im, mul_one, zero_add]
        rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left him2 (by positivity : 0 ≤ t / 2)
        linarith
      calc Real.exp _ ≤ Real.exp ((t / 2) * (N : ℝ) * B ^ 2 + ∑ r : Fin N, (-(t / 2) * (k r) ^ 2)) :=
            Real.exp_le_exp.mpr hre_split
        _ = Real.exp ((t / 2) * (N : ℝ) * B ^ 2) * ∏ r : Fin N, Real.exp (-(t / 2) * (k r) ^ 2) := by
            rw [Real.exp_add, Real.exp_sum]
        _ ≤ Real.exp ((t / 2) * (N : ℝ) * B ^ 2) * ∏ r : Fin N, (max 1 ((t / 2)⁻¹) * (1 + k r ^ 2)⁻¹) := by
            gcongr with r _; exact exp_neg_sq_le_inv_one_add_sq (half_pos ht) (k r)
        _ = Real.exp ((t / 2) * (N : ℝ) * B ^ 2) * (max 1 ((t / 2)⁻¹)) ^ N * ∏ r : Fin N, (1 + k r ^ 2)⁻¹ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    have hA : ‖yangA a π (contourPt c_eps k) (chamberFT Ψ (contourPt c_eps k)) τ‖ ≤
        (1 + 2 * |a| / a) ^ (N * N) *
          ((Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M * Real.exp (R * (N : ℝ) * B)) := by
      refine ((norm_apply_le_stateNorm _ τ).trans
        (stateNorm_yangA_le_of_sep a π ha (hsep_π k) _)).trans ?_
      refine mul_le_mul_of_nonneg_left ((hFT_bound _).trans ?_) (by positivity)
      have hs : ∑ r : Fin N, |(contourPt c_eps k r).im| ≤ (N : ℝ) * B := by
        calc ∑ r : Fin N, |(contourPt c_eps k r).im| = ∑ r : Fin N, |c_eps r| := by
              refine Finset.sum_congr rfl fun r _ => by simp [contourPt]
          _ ≤ ∑ _r : Fin N, B := Finset.sum_le_sum fun r _ => hc_le_B r
          _ = (N : ℝ) * B := by simp
      rw [mul_assoc R (N : ℝ) B]; gcongr
    have h1 := mul_le_mul hpw hg (norm_nonneg _) (Real.exp_pos _).le
    have h2 := mul_le_mul h1 hA (norm_nonneg _) (by positivity)
    calc ‖planeWave x π (contourPt c_eps k)‖ * ‖gaussFactor t (contourPt c_eps k)‖ *
          ‖yangA a π (contourPt c_eps k) (chamberFT Ψ (contourPt c_eps k)) τ‖
        ≤ _ := h2
      _ = C_tot * ∏ r : Fin N, (1 + k r ^ 2)⁻¹ := by dsimp only [C_tot]; ring
  rw [← integral_finset_sum Finset.univ (fun π _ => hint_term π)]
  -- Reindex `Fin (singletonPart N).blocks.length` ↔ `Fin N`!
  let eLen : Fin N ≃ Fin (singletonPart N).blocks.length :=
    finCongr (by simp [singletonPart])
  let ePi : (Fin N → ℝ) ≃ᵐ (Fin (singletonPart N).blocks.length → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eLen
  have hmp : MeasurePreserving ePi volume volume :=
    volume_preserving_piCongrLeft eLen
  unfold partIntegral
  rw [← hmp.integral_comp' (g := fun u =>
    gaussFactor t ((singletonPart N).partPt a (stageHeight a ε 0 (singletonPart N)) u) *
      yangPhiPoly a x ((singletonPart N).partPt a (stageHeight a ε 0 (singletonPart N)) u)
        (chamberFT Ψ ((singletonPart N).partPt a (stageHeight a ε 0 (singletonPart N)) u)) τ /
      (singletonPart N).restDen a ((singletonPart N).partPt a (stageHeight a ε 0 (singletonPart N)) u))]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  have hpt_eq : (singletonPart N).partPt a (stageHeight a ε 0 (singletonPart N)) (ePi k) =
      contourPt c_eps k := by
    funext j
    have hget : (singletonPart N).blocks[eLen j][0]'(by simp [singletonPart]) = j := by
      simp [singletonPart, eLen]
    conv_lhs => rw [← hget]
    rw [partPt_getElem]
    have hhead : (singletonPart N).head (eLen j) = j := by simp [head, singletonPart, eLen]
    have hstag : stageHeight a ε 0 (singletonPart N) (eLen j) = c_eps j := by
      simp [stageHeight, hhead, c_eps]
    have hek : ePi k (eLen j) = k j := by
      simp [ePi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft']
    rw [hstag, hek]
    simp [contourPt]
  rw [hpt_eq]
  have hrest_eq : (singletonPart N).restDen a (contourPt c_eps k) =
      fullYangDen a (contourPt c_eps k) := by
    unfold restDen fullYangDen
    rw [intraEdges_singletonPart, Finset.sdiff_empty]
  rw [hrest_eq]
  have hden_ne : fullYangDen a (contourPt c_eps k) ≠ 0 := by
    unfold fullYangDen; rw [Finset.prod_ne_zero_iff]
    intro p hp h0
    have him := congrArg Complex.im h0
    simp only [yangDen, contourPt, add_im, sub_im, ofReal_im, mul_im, ofReal_re, I_im,
      mul_one, I_re, mul_zero, add_zero, zero_add, zero_im] at him
    have hlt := (Finset.mem_filter.mp hp).2
    linarith [hc_sep p.1 p.2 hlt]
  have hphi := fullYangDen_smul_yangPhi a x hden_ne
  have hsum_eq : ∑ π : PermN N,
      planeWave x π (contourPt c_eps k) * gaussFactor t (contourPt c_eps k) *
        yangA a π (contourPt c_eps k) (chamberFT Ψ (contourPt c_eps k)) τ =
      gaussFactor t (contourPt c_eps k) *
        yangPhi a x (contourPt c_eps k) (chamberFT Ψ (contourPt c_eps k)) τ := by
    unfold yangPhi
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => by ring
  rw [hsum_eq]
  have hphi_pt : fullYangDen a (contourPt c_eps k) *
      yangPhi a x (contourPt c_eps k) (chamberFT Ψ (contourPt c_eps k)) τ =
      yangPhiPoly a x (contourPt c_eps k) (chamberFT Ψ (contourPt c_eps k)) τ := by
    have := congrFun (congrArg (fun T => T (chamberFT Ψ (contourPt c_eps k))) hphi) τ
    simpa [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] using this
  rw [← hphi_pt]
  field_simp [hden_ne]; ring

/-! ### Part 4: General integrability & pole-free contour bound for `partIntegral` -/

/-- If every remaining denominator factor `yangDen a (z p.1 - z p.2)` (`p ∈ upperPairs N \ intraEdges P`)
has `|Im| ≥ δ > 0`, then the integrand of `partIntegral` is continuous and integrable on `Fin P.blocks.length → ℝ`,
and bounded by a clean product of `(1 + u_q^2)⁻¹`. -/
theorem partIntegral_integrable_and_bound {N : ℕ} {a t δ B : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (hB : 0 ≤ B)
    (P : BlockPart N) (h : Fin P.blocks.length → ℝ)
    (h_im_le : ∀ j : Fin N, |h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)| ≤ B)
    (h_sep : ∀ p ∈ upperPairs N \ P.intraEdges,
      δ ≤ |(h (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
            (h (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a|)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (τ : PermN N) :
    Integrable (fun u : Fin P.blocks.length → ℝ =>
      gaussFactor t (P.partPt a h u) *
        yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ /
        P.restDen a (P.partPt a h u)) volume ∧
    ∀ (c_gauss : ℝ), 0 < c_gauss → c_gauss ≤ t / 2 →
      ∃ C_pref ≥ 0,
        (∀ u : Fin P.blocks.length → ℝ,
          ‖gaussFactor t (P.partPt a h u) *
            yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ /
            P.restDen a (P.partPt a h u)‖ ≤
            C_pref * Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
              ∏ q : Fin P.blocks.length, (1 + u q ^ 2)⁻¹) := by
  obtain ⟨R, M, hR_nn, hM_nn, hM_le, hR_supp, hFT_bound⟩ := chamberFT_bound hcont hcomp
  let d := P.blocks.length
  let D := 2 * N * N
  have hpt_cont : Continuous (P.partPt a h) :=
    continuous_pi fun j => (Complex.continuous_ofReal.comp (continuous_apply (P.locate j).1)).add continuous_const
  have hden_ge : ∀ u : Fin d → ℝ, δ ^ (N * N) ≤ ‖P.restDen a (P.partPt a h u)‖ ∨
      (∃ Cden > 0, ∀ u' : Fin d → ℝ, Cden ≤ ‖P.restDen a (P.partPt a h u')‖) := by
    intro _
    right
    refine ⟨(min 1 δ) ^ (N * N), by positivity, fun u' => ?_⟩
    unfold restDen
    rw [norm_prod]
    have hmin_le1 : min 1 δ ≤ 1 := min_le_left _ _
    have hmin_pos : 0 < min 1 δ := lt_min zero_lt_one hδ
    have hcard : (upperPairs N \ P.intraEdges).card ≤ N * N :=
      (Finset.card_le_univ _).trans (by simp [Fintype.card_prod])
    calc (min 1 δ) ^ (N * N) ≤ (min 1 δ) ^ (upperPairs N \ P.intraEdges).card :=
          pow_le_pow_of_le_one hmin_pos.le hmin_le1 hcard
      _ = ∏ _p ∈ upperPairs N \ P.intraEdges, min 1 δ := by simp
      _ ≤ ∏ p ∈ upperPairs N \ P.intraEdges, ‖yangDen a (P.partPt a h u' p.1 - P.partPt a h u' p.2)‖ := by
          refine Finset.prod_le_prod (fun _ _ => hmin_pos.le) fun p hp => ?_
          have him : (yangDen a (P.partPt a h u' p.1 - P.partPt a h u' p.2)).im =
              (h (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
              (h (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a := by
            simp [yangDen, partPt]
          calc min 1 δ ≤ δ := min_le_right _ _
            _ ≤ |(yangDen a (P.partPt a h u' p.1 - P.partPt a h u' p.2)).im| := by rw [him]; exact h_sep p hp
            _ ≤ ‖yangDen a (P.partPt a h u' p.1 - P.partPt a h u' p.2)‖ := Complex.abs_im_le_norm _
  have hCden_ge : ∀ u : Fin d → ℝ, (min 1 δ) ^ (N * N) ≤ ‖P.restDen a (P.partPt a h u)‖ := by
    intro u
    unfold restDen
    rw [norm_prod]
    have hmin_le1 : min 1 δ ≤ 1 := min_le_left _ _
    have hmin_pos : 0 < min 1 δ := lt_min zero_lt_one hδ
    have hcard : (upperPairs N \ P.intraEdges).card ≤ N * N :=
      (Finset.card_le_univ _).trans (by simp [Fintype.card_prod])
    calc (min 1 δ) ^ (N * N) ≤ (min 1 δ) ^ (upperPairs N \ P.intraEdges).card :=
          pow_le_pow_of_le_one hmin_pos.le hmin_le1 hcard
      _ = ∏ _p ∈ upperPairs N \ P.intraEdges, min 1 δ := by simp
      _ ≤ ∏ p ∈ upperPairs N \ P.intraEdges, ‖yangDen a (P.partPt a h u p.1 - P.partPt a h u p.2)‖ := by
          refine Finset.prod_le_prod (fun _ _ => hmin_pos.le) fun p hp => ?_
          have him : (yangDen a (P.partPt a h u p.1 - P.partPt a h u p.2)).im =
              (h (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
              (h (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a := by
            simp [yangDen, partPt]
          calc min 1 δ ≤ δ := min_le_right _ _
            _ ≤ |(yangDen a (P.partPt a h u p.1 - P.partPt a h u p.2)).im| := by rw [him]; exact h_sep p hp
            _ ≤ ‖yangDen a (P.partPt a h u p.1 - P.partPt a h u p.2)‖ := Complex.abs_im_le_norm _
  have hden_ne : ∀ u : Fin d → ℝ, P.restDen a (P.partPt a h u) ≠ 0 := fun u h0 => by
    have h1 := hCden_ge u
    rw [h0, norm_zero] at h1
    have hpos : 0 < (min 1 δ) ^ (N * N) := pow_pos (lt_min zero_lt_one hδ) _
    linarith
  have hbound_fn : ∀ (c_gauss : ℝ), 0 < c_gauss → c_gauss ≤ t / 2 →
      ∃ C_pref ≥ 0, ∀ u : Fin d → ℝ,
        ‖gaussFactor t (P.partPt a h u) *
          yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ /
          P.restDen a (P.partPt a h u)‖ ≤
          C_pref * Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
            ∏ q : Fin d, (1 + u q ^ 2)⁻¹ := by
    intro c_gauss hc_pos hc_le
    let C_FT : ℝ := (Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M * Real.exp (R * (N : ℝ) * B)
    let C_pw : ℝ := (Fintype.card (PermN N) : ℝ) * Real.exp ((∑ r : Fin N, |x r|) * B)
    let C_poly : ℝ := ((1 + (2 * B + |a|)) * 2 ^ d) ^ D
    let C_abs : ℝ := (2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / c_gauss ^ (D + 1))) ^ d
    let C_den : ℝ := ((min 1 δ) ^ (N * N))⁻¹
    let C_pref : ℝ := C_den * C_pw * C_FT * C_poly * C_abs
    have hC_nn : 0 ≤ C_pref := by
      dsimp only [C_pref, C_den, C_pw, C_FT, C_poly, C_abs]
      have hmin_pos : 0 < min 1 δ := lt_min zero_lt_one hδ
      positivity
    refine ⟨C_pref, hC_nn, fun u => ?_⟩
    rw [norm_div, norm_mul]
    have hden_inv : (‖P.restDen a (P.partPt a h u)‖)⁻¹ ≤ C_den :=
      inv_anti₀ (pow_pos (lt_min zero_lt_one hδ) _) (hCden_ge u)
    have hFT_u : stateNorm (chamberFT Ψ (P.partPt a h u)) ≤ C_FT := by
      refine (hFT_bound _).trans ?_
      dsimp only [C_FT]
      have hs : ∑ r : Fin N, |(P.partPt a h u r).im| ≤ (N : ℝ) * B := by
        calc ∑ r : Fin N, |(P.partPt a h u r).im| ≤ ∑ _r : Fin N, B :=
              Finset.sum_le_sum fun r _ => by rw [partPt_im]; exact h_im_le r
          _ = (N : ℝ) * B := by simp
      rw [mul_assoc R (N : ℝ) B]; gcongr
    let M_u : ℝ := B + ∑ q : Fin d, |u q|
    have hM_u_nn : 0 ≤ M_u := add_nonneg hB (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hz_u : ∀ j : Fin N, ‖P.partPt a h u j‖ ≤ M_u := fun j => by
      have h1 : ‖P.partPt a h u j‖ ≤ |(P.partPt a h u j).re| + |(P.partPt a h u j).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      rw [partPt_re, partPt_im] at h1
      have h2 : |u (P.locate j).1| ≤ ∑ q : Fin d, |u q| :=
        Finset.single_le_sum (fun q _ => abs_nonneg (u q)) (Finset.mem_univ _)
      dsimp only [M_u]
      linarith [h_im_le j]
    have hphi_u : ‖yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ‖ ≤
        C_pw * C_FT * C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D := by
      have h1 := (norm_apply_le_stateNorm (yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u))) τ).trans
        (stateNorm_yangPhiPoly_le a x hB hM_u_nn (fun j => by rw [partPt_im]; exact h_im_le j) hz_u
          (chamberFT Ψ (P.partPt a h u)))
      have h2 : 1 + 2 * M_u + |a| ≤ (1 + (2 * B + |a|)) * 2 ^ d * ∏ q : Fin d, (1 + u q ^ 2) := by
        have hrew : 1 + 2 * M_u + |a| = 1 + (2 * B + |a|) + 2 * ∑ q : Fin d, |u q| := by
          dsimp only [M_u]; ring
        rw [hrew]
        exact one_add_sum_abs_le_prod (by positivity) u
      have h3 : (1 + 2 * M_u + |a|) ^ D ≤ C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D := by
        calc (1 + 2 * M_u + |a|) ^ D
            ≤ ((1 + (2 * B + |a|)) * 2 ^ d * ∏ q : Fin d, (1 + u q ^ 2)) ^ D :=
              pow_le_pow_left₀ (by positivity) h2 D
          _ = C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D := by
              rw [mul_pow, Finset.prod_pow]
      calc ‖yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ‖
          ≤ C_pw * (1 + 2 * M_u + |a|) ^ D * stateNorm (chamberFT Ψ (P.partPt a h u)) := h1
        _ ≤ C_pw * (C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D) * C_FT := by
            have hpw_nn : 0 ≤ C_pw := by positivity
            have ha1 := mul_le_mul_of_nonneg_left h3 hpw_nn
            exact mul_le_mul ha1 hFT_u (stateNorm_nonneg _) (mul_nonneg hpw_nn (by positivity))
        _ = C_pw * C_FT * C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D := by ring
    have hg_u : ‖gaussFactor t (P.partPt a h u)‖ ≤
        Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
          ∏ q : Fin d, Real.exp (-c_gauss * u q ^ 2) := by
      rw [gaussFactor_norm]
      have hre_ge : ∑ q : Fin d, u q ^ 2 ≤ ∑ j : Fin N, (P.partPt a h u j).re ^ 2 := by
        -- Each block `q` has at least its head `P.head q` with `re = u q`!
        calc ∑ q : Fin d, u q ^ 2
            = ∑ q : Fin d, (P.partPt a h u (P.head q)).re ^ 2 := by
              refine Finset.sum_congr rfl fun q _ => ?_
              have hq_loc := P.locate_getElem q 0 (List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q.isLt)))
              rw [partPt_re]; dsimp only [head]; rw [hq_loc.1]
          _ = ∑ j ∈ Finset.univ.image P.head, (P.partPt a h u j).re ^ 2 := by
              rw [Finset.sum_image (fun q₁ _ q₂ _ h => P.head_injective h)]
          _ ≤ ∑ j : Fin N, (P.partPt a h u j).re ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hexp_le : -(t / 2) * ∑ j : Fin N, ((P.partPt a h u j).re ^ 2 - (P.partPt a h u j).im ^ 2) ≤
          (t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 +
            ∑ q : Fin d, (-c_gauss * u q ^ 2) := by
        have him_eq : ∑ j : Fin N, (P.partPt a h u j).im ^ 2 =
            ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [partPt_im]
        rw [Finset.sum_sub_distrib, mul_sub, him_eq, ← Finset.mul_sum]
        have h1 : c_gauss * ∑ q : Fin d, u q ^ 2 ≤ (t / 2) * ∑ j : Fin N, (P.partPt a h u j).re ^ 2 :=
          mul_le_mul hc_le hre_ge (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        linarith
      calc Real.exp _ ≤ Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 +
            ∑ q : Fin d, (-c_gauss * u q ^ 2)) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
            ∏ q : Fin d, Real.exp (-c_gauss * u q ^ 2) := by rw [Real.exp_add, Real.exp_sum]
    have habs_prod : (∏ q : Fin d, Real.exp (-c_gauss * u q ^ 2)) * (∏ q : Fin d, (1 + u q ^ 2) ^ D) ≤
        C_abs * ∏ q : Fin d, (1 + u q ^ 2)⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      calc ∏ q : Fin d, (Real.exp (-c_gauss * u q ^ 2) * (1 + u q ^ 2) ^ D)
          ≤ ∏ q : Fin d, ((2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / c_gauss ^ (D + 1))) *
              (1 + u q ^ 2)⁻¹) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun q _ => by
              rw [mul_comm]; exact pow_one_add_sq_mul_exp_neg_le hc_pos D (u q)
        _ = C_abs * ∏ q : Fin d, (1 + u q ^ 2)⁻¹ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnum_le : ‖gaussFactor t (P.partPt a h u)‖ *
        ‖yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ‖ ≤
        (C_pw * C_FT * C_poly * C_abs) *
          Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
          ∏ q : Fin d, (1 + u q ^ 2)⁻¹ := by
      calc ‖gaussFactor t (P.partPt a h u)‖ *
            ‖yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ‖
          ≤ (Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
              ∏ q : Fin d, Real.exp (-c_gauss * u q ^ 2)) *
            (C_pw * C_FT * C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D) :=
            mul_le_mul hg_u hphi_u (norm_nonneg _) (by positivity)
        _ = (C_pw * C_FT * C_poly) *
              Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
              ((∏ q : Fin d, Real.exp (-c_gauss * u q ^ 2)) * (∏ q : Fin d, (1 + u q ^ 2) ^ D)) := by ring
        _ ≤ (C_pw * C_FT * C_poly) *
              Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
              (C_abs * ∏ q : Fin d, (1 + u q ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left habs_prod (by dsimp [C_pw, C_FT, C_poly]; positivity)
        _ = (C_pw * C_FT * C_poly * C_abs) *
              Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
              ∏ q : Fin d, (1 + u q ^ 2)⁻¹ := by ring
    rw [div_eq_mul_inv]
    calc ‖gaussFactor t (P.partPt a h u)‖ *
          ‖yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ‖ *
          ‖P.restDen a (P.partPt a h u)‖⁻¹
        ≤ ((C_pw * C_FT * C_poly * C_abs) *
            Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
            ∏ q : Fin d, (1 + u q ^ 2)⁻¹) * C_den :=
          mul_le_mul hnum_le hden_inv (inv_nonneg.mpr (norm_nonneg _))
            (by dsimp [C_pw, C_FT, C_poly, C_abs]; positivity)
      _ = C_pref * Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2) *
            ∏ q : Fin d, (1 + u q ^ 2)⁻¹ := by dsimp only [C_pref]; ring
  refine ⟨?_, hbound_fn⟩
  obtain ⟨C_pref, _, hdom⟩ := hbound_fn (t / 2) (half_pos ht) le_rfl
  have hcont_fn : Continuous (fun u : Fin d → ℝ =>
      gaussFactor t (P.partPt a h u) *
        yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ /
        P.restDen a (P.partPt a h u)) := by
    refine Continuous.div (Continuous.mul ?_ ?_) ?_ hden_ne
    · unfold gaussFactor
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finset_sum _ fun j _ => ((continuous_apply j).comp hpt_cont).pow 2))
    · have hexp : ∀ u, yangPhiPoly a x (P.partPt a h u) (chamberFT Ψ (P.partPt a h u)) τ =
          ∑ σ : PermN N, chamberFT Ψ (P.partPt a h u) σ *
            yangPhiPoly a x (P.partPt a h u) (Pi.single σ 1) τ := by
        intro u
        let v := chamberFT Ψ (P.partPt a h u)
        have hv : v = ∑ σ : PermN N, v σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
          funext ρ; simp [Finset.sum_apply, Pi.single_apply]
        change yangPhiPoly a x (P.partPt a h u) v τ = _
        rw [hv, map_sum]; simp [Finset.sum_apply, v]
      simp_rw [hexp]
      refine continuous_finset_sum _ fun σ _ => Continuous.mul ?_ ?_
      · refine continuous_of_dominated (bound := (Set.univ.pi fun _ : Fin N => Icc (-R) R).indicator
            fun _ => M * Real.exp (R * (N : ℝ) * B)) ?_ ?_ ?_ ?_
        · intro u
          exact (Continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
            (continuous_finset_sum _ fun r _ => continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_apply r))))) (hcont σ)).aestronglyMeasurable
        · intro u; refine Eventually.of_forall fun y0 => ?_
          by_cases hy0 : y0 ∈ Set.univ.pi fun _ : Fin N => Icc (-R) R
          · rw [Set.indicator_of_mem hy0, norm_mul, Complex.norm_exp]
            have hre : (-Complex.I * ∑ r : Fin N, P.partPt a h u r * (y0 r : ℂ)).re =
                ∑ r : Fin N, (P.partPt a h u r).im * y0 r := by
              simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
                neg_neg, Complex.im_sum, mul_im, ofReal_im, mul_zero, ofReal_re, add_zero, zero_add]
            rw [hre]
            have hsum : ∑ r : Fin N, (P.partPt a h u r).im * y0 r ≤ R * (N : ℝ) * B := by
              calc ∑ r : Fin N, (P.partPt a h u r).im * y0 r ≤ ∑ _r : Fin N, R * B :=
                    Finset.sum_le_sum fun r _ => by
                      have hr1 : |y0 r| ≤ R := abs_le.mpr (hy0 r (Set.mem_univ r))
                      have hr2 : |(P.partPt a h u r).im| ≤ B := by rw [partPt_im]; exact h_im_le r
                      calc (P.partPt a h u r).im * y0 r ≤ |(P.partPt a h u r).im * y0 r| := le_abs_self _
                        _ = |(P.partPt a h u r).im| * |y0 r| := abs_mul _ _
                        _ ≤ B * R := mul_le_mul hr2 hr1 (abs_nonneg _) hB
                        _ = R * B := mul_comm _ _
                _ = R * (N : ℝ) * B := by simp; ring
            have hM' : ‖Ψ y0 σ‖ ≤ M := hM_le y0 (fun r => abs_le.mpr (hy0 r (Set.mem_univ r))) σ
            calc Real.exp (∑ r : Fin N, (P.partPt a h u r).im * y0 r) * ‖Ψ y0 σ‖
                ≤ Real.exp (R * (N : ℝ) * B) * M :=
                  mul_le_mul (Real.exp_le_exp.mpr hsum) hM' (norm_nonneg _) (Real.exp_pos _).le
              _ = M * Real.exp (R * (N : ℝ) * B) := mul_comm _ _
          · rw [Set.indicator_of_not_mem hy0]
            have hψ0 : Ψ y0 σ = 0 := by
              by_cases h0 : Ψ y0 σ = 0; · exact h0
              · exfalso; exact hy0 fun r _ => abs_le.mp (hR_supp y0 σ h0 r)
            simp [hψ0]
        · have hvol_fin : volume (Set.univ.pi fun _ : Fin N => Icc (-R) R) < ⊤ := by
            rw [MeasureTheory.volume_pi, Measure.pi_pi]
            exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
          exact ((integrableOn_const.mpr (Or.inr hvol_fin)).integrable_indicator
            (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).restrict
        · refine Eventually.of_forall fun y0 => Continuous.mul (Complex.continuous_exp.comp
            (continuous_const.mul (continuous_finset_sum _ fun r _ =>
              ((continuous_apply r).comp hpt_cont).mul continuous_const))) continuous_const
      · exact (yangPhiPoly_differentiable a x (Pi.single σ 1) τ).continuous.comp hpt_cont
    · unfold restDen
      exact continuous_finset_prod _ fun p _ =>
        (((continuous_apply p.1).comp hpt_cont).sub ((continuous_apply p.2).comp hpt_cont)).add continuous_const
  have hint_prod : Integrable (fun u : Fin d → ℝ =>
      (C_pref * Real.exp ((t / 2) * ∑ j : Fin N, (h (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2)) *
        ∏ q : Fin d, (1 + u q ^ 2)⁻¹) volume :=
    (Integrable.fintype_prod (f := fun _ : Fin d => fun u : ℝ => (1 + u ^ 2)⁻¹)
      fun _ => ContourShift1D.integrable_inv_one_add_sq).const_mul _
  exact hint_prod.mono' hcont_fn.aestronglyMeasurable (Eventually.of_forall hdom)

/-! ### Part 5: Stage-`k` merge operation and BCPS contour shift induction -/

private lemma mem_of_mem_set {α : Type*} {L : List α} {i : ℕ} {a x : α}
    (hx : x ∈ L.set i a) : x ∈ L ∨ x = a := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
  rw [List.length_set] at hr
  by_cases hri : i = r
  · right; subst hri; simp [List.getElem_set_self]
  · left; rw [List.getElem_set_ne hri]; exact List.getElem_mem hr

/-- Given a `StageValid k P` partition with `k < N`, the unique block index `q_k` containing `[k]`,
plus merging `[k]` onto the end of a done block `q₀ < q_k`. -/
noncomputable def mergeSingleton {N k : ℕ} (P : BlockPart N) (hvalid : StageValid k P) (hk : k < N)
    (q₀ : Fin P.blocks.length)
    (hq₀ : ∀ j ∈ P.blocks[q₀], j.val < k) : BlockPart N := by
  let kf : Fin N := ⟨k, hk⟩
  let qk : Fin P.blocks.length := (P.locate kf).1
  have hqk_eq : P.blocks[qk] = [kf] := by
    rcases hvalid qk with hlt | ⟨j, _, hj⟩
    · exfalso
      have hmem : kf ∈ P.blocks[qk] := by
        have := P.getElem_locate kf
        rw [← this]; exact List.getElem_mem _
      exact lt_irrefl k (hlt kf hmem)
    · have hmem : kf ∈ P.blocks[qk] := by
        have := P.getElem_locate kf
        rw [← this]; exact List.getElem_mem _
      rw [hj, List.mem_singleton] at hmem
      rwa [← hmem] at hj
  have hq₀_lt_qk : q₀ < qk := by
    have h1 : (P.head q₀).val < k := hq₀ (P.head q₀) (List.getElem_mem _)
    have h2 : (P.head qk).val = k := by
      have : P.head qk = kf := by
        dsimp only [head]; simp [hqk_eq]
      rw [this]
    rcases lt_trichotomy q₀ qk with hlt | rfl | hgt
    · exact hlt
    · omega
    · have h3 : (P.head qk).val < (P.head q₀).val := P.heads_sorted qk q₀ hgt
      omega
  -- Construct new block list: replace `q₀` by `P.blocks[q₀] ++ [kf]` and delete `qk`!
  let newBlocks : List (List (Fin N)) :=
    (P.blocks.set q₀.val (P.blocks[q₀] ++ [kf])).eraseIdx qk.val
  have hset_len : (P.blocks.set q₀.val (P.blocks[q₀] ++ [kf])).length = P.blocks.length :=
    List.length_set ..
  have hlen_new : newBlocks.length = P.blocks.length - 1 := by
    dsimp only [newBlocks]
    rw [List.length_eraseIdx_of_lt (by omega : qk.val < (P.blocks.set q₀.val (P.blocks[q₀] ++ [kf])).length),
      hset_len]
  -- Helper: flatten of `newBlocks` is a permutation of `P.blocks.flatten`!
  have hperm_flat : newBlocks.flatten.Perm P.blocks.flatten := by
    have hq0_lt : q₀.val < P.blocks.length := q₀.isLt
    have hqk_lt : qk.val < P.blocks.length := qk.isLt
    have hq0_lt_qk_val : q₀.val < qk.val := hq₀_lt_qk
    let A := P.blocks.take q₀.val
    let B₀ := P.blocks[q₀]
    let C := (P.blocks.drop (q₀.val + 1)).take (qk.val - q₀.val - 1)
    let D := P.blocks.drop (qk.val + 1)
    have hP_decomp : P.blocks = A ++ (B₀ :: (C ++ ([kf] :: D))) := by
      have h1 : P.blocks = A ++ (B₀ :: P.blocks.drop (q₀.val + 1)) := by
        have := (List.take_append_drop q₀.val P.blocks).symm
        rwa [List.drop_eq_getElem_cons hq0_lt] at this
      have h2 : P.blocks.drop (q₀.val + 1) = C ++ ([kf] :: D) := by
        have hidx : qk.val - q₀.val - 1 < (P.blocks.drop (q₀.val + 1)).length := by
          rw [List.length_drop]; omega
        have h3 := (List.take_append_drop (qk.val - q₀.val - 1) (P.blocks.drop (q₀.val + 1))).symm
        rw [List.drop_eq_getElem_cons hidx, List.drop_drop, List.getElem_drop] at h3
        have hget_qk : P.blocks[q₀.val + 1 + (qk.val - q₀.val - 1)]'(by omega) = [kf] := by
          have heq : q₀.val + 1 + (qk.val - q₀.val - 1) = qk.val := by omega
          simpa [heq] using hqk_eq
        have hdrop_eq : P.blocks.drop (q₀.val + 1 + (qk.val - q₀.val - 1 + 1)) = D := by
          dsimp only [D]; congr 1; omega
        rw [hget_qk, hdrop_eq] at h3
        exact h3
      rw [h1, h2]
    have hnew_decomp : newBlocks = A ++ ((B₀ ++ [kf]) :: (C ++ D)) := by
      have hA_len : A.length = q₀.val := List.length_take_of_le (by omega)
      have hC_len : C.length = qk.val - q₀.val - 1 := by
        dsimp only [C]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
      have hsub_eq : (P.blocks.set q₀.val (B₀ ++ [kf])).eraseIdx qk.val =
          ((A ++ (B₀ :: (C ++ ([kf] :: D)))).set q₀.val (B₀ ++ [kf])).eraseIdx qk.val :=
        congrArg (fun L => (L.set q₀.val (B₀ ++ [kf])).eraseIdx qk.val) hP_decomp
      change (P.blocks.set q₀.val (B₀ ++ [kf])).eraseIdx qk.val = _
      rw [hsub_eq]
      have hset : (A ++ (B₀ :: (C ++ ([kf] :: D)))).set q₀.val (B₀ ++ [kf]) =
          A ++ ((B₀ ++ [kf]) :: (C ++ ([kf] :: D))) := by
        rw [List.set_append, if_neg (by omega), hA_len, Nat.sub_self, List.set_cons_zero]
      rw [hset]
      have her : (A ++ ((B₀ ++ [kf]) :: (C ++ ([kf] :: D)))).eraseIdx qk.val =
          A ++ ((B₀ ++ [kf]) :: (C ++ D)) := by
        rw [List.eraseIdx_append_of_length_le (by omega), hA_len]
        have hsub : qk.val - q₀.val = (qk.val - q₀.val - 1) + 1 := by omega
        rw [hsub, List.eraseIdx_cons_succ, List.eraseIdx_append_of_length_le (by omega),
          hC_len, Nat.sub_self, List.eraseIdx_cons_zero]
      exact her
    rw [hnew_decomp, hP_decomp]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
    refine List.Perm.append_left A.flatten ?_
    refine List.Perm.append_left B₀ ?_
    have hswap : ([kf] ++ (C.flatten ++ D.flatten)).Perm (C.flatten ++ ([kf] ++ D.flatten)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right D.flatten (List.perm_append_comm (l₁ := [kf]) (l₂ := C.flatten))
    simpa [List.append_assoc] using hswap
  refine
    { blocks := newBlocks
      nonempty := ?_
      sorted := ?_
      flat_nodup := hperm_flat.nodup_iff.mpr P.flat_nodup
      flat_len := by rw [hperm_flat.length_eq, P.flat_len]
      heads_sorted := ?_ }
  · intro B hB
    have hmem_set : B ∈ P.blocks.set q₀.val (P.blocks[q₀] ++ [kf]) :=
      List.mem_of_mem_eraseIdx hB
    rcases mem_of_mem_set hmem_set with hmem | rfl
    · exact P.nonempty _ hmem
    · simp
  · intro B hB
    have hmem_set : B ∈ P.blocks.set q₀.val (P.blocks[q₀] ++ [kf]) :=
      List.mem_of_mem_eraseIdx hB
    rcases mem_of_mem_set hmem_set with hmem | rfl
    · exact P.sorted _ hmem
    · rw [List.pairwise_append]
      refine ⟨P.sorted _ (List.getElem_mem q₀.isLt), List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      exact Fin.lt_def.mpr (hq₀ a ha)
  · intro r₁ r₂ hlt
    have hget : ∀ r : Fin newBlocks.length,
        let orig : Fin P.blocks.length := ⟨if r.val < qk.val then r.val else r.val + 1, by split_ifs <;> omega⟩
        newBlocks[r][0]'(by
          have hmem : newBlocks[r] ∈ newBlocks := List.getElem_mem r.isLt
          have hmem_set : newBlocks[r] ∈ P.blocks.set q₀.val (P.blocks[q₀] ++ [kf]) :=
            List.mem_of_mem_eraseIdx hmem
          rcases mem_of_mem_set hmem_set with hmem' | heq
          · exact List.length_pos_of_ne_nil (P.nonempty _ hmem')
          · rw [heq]; simp) = P.head orig := by
      intro r
      have hnb : newBlocks[r] = if r.val < qk.val then
          (P.blocks.set q₀.val (P.blocks[q₀] ++ [kf]))[r.val]'(by omega)
        else (P.blocks.set q₀.val (P.blocks[q₀] ++ [kf]))[r.val + 1]'(by omega) := by
        dsimp only [newBlocks]; exact List.getElem_eraseIdx ..
      split_ifs at hnb with hr
      · by_cases hr0 : r.val = q₀.val
        · have hset_self : (P.blocks.set q₀.val (P.blocks[q₀] ++ [kf]))[r.val]'(by omega) =
              P.blocks[q₀] ++ [kf] := by
            have h1 := List.getElem_set_self (l := P.blocks) (i := q₀.val) (a := P.blocks[q₀] ++ [kf])
              (by rw [List.length_set]; exact q₀.isLt)
            simp only [hr0, h1]
          have hnb' : newBlocks[r] = P.blocks[q₀] ++ [kf] := hnb.trans hset_self
          have hne0 : 0 < P.blocks[q₀].length :=
            List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q₀.isLt))
          have h0 : newBlocks[r][0]'(by rw [hnb']; simp) = P.blocks[q₀][0]'hne0 := by
            simp only [hnb', List.getElem_append_left hne0]
          have horig : (⟨if r.val < qk.val then r.val else r.val + 1, by
              by_cases hlt' : r.val < qk.val
              · rw [if_pos hlt']; omega
              · rw [if_neg hlt']; omega⟩ : Fin P.blocks.length) = q₀ :=
            Fin.ext (by dsimp only; rw [if_pos hr]; exact hr0)
          rw [h0]; change P.head q₀ = P.head _; rw [horig]
        · have hnb' : newBlocks[r] = P.blocks[r.val]'(by omega) := by
            rw [hnb, List.getElem_set_ne (Ne.symm hr0)]
          have h0 : newBlocks[r][0]'(by rw [hnb']; exact List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem (by omega)))) =
              P.blocks[r.val][0]'(List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem (by omega)))) := by
            simp only [hnb']
          rw [h0]; dsimp only [head]; simp only [Fin.getElem_fin, hr, ↓reduceIte]
      · have hne0 : q₀.val ≠ r.val + 1 := by omega
        have hnb' : newBlocks[r] = P.blocks[r.val + 1]'(by omega) := by
          rw [hnb, List.getElem_set_ne hne0]
        have h0 : newBlocks[r][0]'(by rw [hnb']; exact List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem (by omega)))) =
            P.blocks[r.val + 1][0]'(List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem (by omega)))) := by
          simp only [hnb']
        rw [h0]; dsimp only [head]; simp only [Fin.getElem_fin, hr, ↓reduceIte]
    rw [hget r₁, hget r₂]
    refine P.heads_sorted _ _ ?_
    rw [Fin.lt_def]
    dsimp only
    have hlt' : r₁.val < r₂.val := hlt
    split_ifs <;> omega

theorem mergeSingleton_length {N k : ℕ} (P : BlockPart N) (hvalid : StageValid k P) (hk : k < N)
    (q₀ : Fin P.blocks.length) (hq₀ : ∀ j ∈ P.blocks[q₀], j.val < k) :
    (mergeSingleton P hvalid hk q₀ hq₀).blocks.length + 1 = P.blocks.length := by
  have hpos : 0 < P.blocks.length := by have := q₀.isLt; omega
  dsimp only [mergeSingleton]
  rw [List.length_eraseIdx_of_lt (by rw [List.length_set]; exact (P.locate ⟨k, hk⟩).1.isLt),
    List.length_set]
  omega

theorem mergeSingleton_stageValid {N k : ℕ} (P : BlockPart N) (hvalid : StageValid k P) (hk : k < N)
    (q₀ : Fin P.blocks.length) (hq₀ : ∀ j ∈ P.blocks[q₀], j.val < k) :
    StageValid (k + 1) (mergeSingleton P hvalid hk q₀ hq₀) := by
  let kf : Fin N := ⟨k, hk⟩
  let qk : Fin P.blocks.length := (P.locate kf).1
  intro r
  have hlen_ms := mergeSingleton_length P hvalid hk q₀ hq₀
  -- Track the original index `orig` in `P.blocks` (never equal to `qk`)!
  let orig : Fin P.blocks.length :=
    ⟨if r.val < qk.val then r.val else r.val + 1, by split_ifs <;> omega⟩
  have hget : (mergeSingleton P hvalid hk q₀ hq₀).blocks[r] =
      if orig.val = q₀.val then P.blocks[q₀] ++ [kf] else P.blocks[orig] := by
    have h1 : (mergeSingleton P hvalid hk q₀ hq₀).blocks[r] =
        if r.val < qk.val then
          (P.blocks.set q₀.val (P.blocks[q₀] ++ [kf]))[r.val]'(by rw [List.length_set]; omega)
        else
          (P.blocks.set q₀.val (P.blocks[q₀] ++ [kf]))[r.val + 1]'(by rw [List.length_set]; omega) := by
      dsimp only [mergeSingleton]; exact List.getElem_eraseIdx ..
    rw [h1]
    dsimp only [orig]
    split_ifs with h1' h2' h3'
    · have h1 := List.getElem_set_self (l := P.blocks) (i := q₀.val) (a := P.blocks[q₀] ++ [kf])
        (by rw [List.length_set]; exact q₀.isLt)
      simp only [h2', h1]
    · simp only [Fin.getElem_fin, List.getElem_set_ne (Ne.symm h2')]
    · have h1 := List.getElem_set_self (l := P.blocks) (i := q₀.val) (a := P.blocks[q₀] ++ [kf])
        (by rw [List.length_set]; exact q₀.isLt)
      simp only [h3', h1]
    · simp only [Fin.getElem_fin, List.getElem_set_ne (Ne.symm h3')]
  rw [hget]
  split_ifs with heq
  · left
    intro j hj
    rw [List.mem_append, List.mem_singleton] at hj
    rcases hj with hj | rfl
    · exact Nat.lt_succ_of_lt (hq₀ j hj)
    · dsimp [kf]; omega
  · have horig_ne : orig ≠ qk := by
      intro h; have := congrArg Fin.val h; dsimp [orig] at this; split_ifs at this <;> omega
    rcases hvalid orig with hlt | ⟨j, hjk, hj_eq⟩
    · left; intro u hu; exact Nat.lt_succ_of_lt (hlt u hu)
    · right
      refine ⟨j, ?_, hj_eq⟩
      by_cases hjk_eq : j.val = k
      · exfalso
        have hjf : j = kf := Fin.ext hjk_eq
        rw [hjf] at hj_eq
        have hloc := P.locate_getElem orig 0 (by rw [hj_eq]; simp)
        have hget0 : P.blocks[orig][0]'(by rw [hj_eq]; simp) = kf := by simp [hj_eq]
        rw [hget0] at hloc
        exact horig_ne hloc.1.symm
      · omega

theorem stageValid_succ_same {N k : ℕ} {P : BlockPart N} (hvalid : StageValid k P) :
    StageValid (k + 1) P := by
  intro q
  rcases hvalid q with hlt | ⟨j, hjk, hj⟩
  · left; intro u hu; exact Nat.lt_succ_of_lt (hlt u hu)
  · by_cases hjk_eq : j.val = k
    · left; intro u hu; rw [hj, List.mem_singleton] at hu; rw [hu, hjk_eq]; omega
    · right; exact ⟨j, by omega, hj⟩

/-- Key separation lemma for `StageValid k P`: whenever `w` has `Im w ∈ [epsStep k, 2 a k + epsStep k]`
(for `k ≥ 1`) and `P` is at stage `k` with `[k]` at block `qk`, EVERY factor `yangDen a (z_p1 - z_p2)`
in `upperPairs N \ intraEdges P` OTHER than the `k` pole edges `(j, k)` (`j < k`) has
`|Im| ≥ ε / (N + 1) > 0` uniformly across the strip! -/
theorem stage_nonpole_im_sep {N k : ℕ} {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεa : 8 * ε < a)
    (hk : k < N) (P : BlockPart N) (hvalid : StageValid k P)
    (y : ℝ) (hy1 : epsStep N ε ⟨k, hk⟩ ≤ y) (hy2 : y ≤ 2 * a * (k : ℝ) + epsStep N ε ⟨k, hk⟩) :
    let qk := (P.locate ⟨k, hk⟩).1
    let h' := Function.update (stageHeight a ε k P) qk y
    ∀ p ∈ upperPairs N \ P.intraEdges, p.2 ≠ ⟨k, hk⟩ →
      ε / ((N : ℝ) + 1) ≤
        |(h' (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
          (h' (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a| := by
  intro qk h' p hp hp2_ne
  have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have hp_not_intra : p ∉ P.intraEdges := (Finset.mem_sdiff.mp hp).2
  have hqk_eq : P.blocks[qk] = [⟨k, hk⟩] := by
    rcases hvalid qk with hlt | ⟨j, _, hj⟩
    · exfalso
      have hmem : (⟨k, hk⟩ : Fin N) ∈ P.blocks[qk] := P.mem_locate_block ⟨k, hk⟩
      exact lt_irrefl k (hlt _ hmem)
    · have hmem : (⟨k, hk⟩ : Fin N) ∈ P.blocks[qk] := P.mem_locate_block ⟨k, hk⟩
      rw [hj, List.mem_singleton] at hmem; rwa [← hmem] at hj
  have hloc_iff_qk : ∀ u : Fin N, (P.locate u).1 = qk ↔ u = ⟨k, hk⟩ := by
    intro u
    constructor
    · intro hq
      have hmem : u ∈ P.blocks[qk] := by rw [← hq]; exact P.mem_locate_block u
      rwa [hqk_eq, List.mem_singleton] at hmem
    · rintro rfl; rfl
  have hblk_info : ∀ u : Fin N,
      (u.val < k → (P.head (P.locate u).1).val < k ∧
        h' (P.locate u).1 = epsStep N ε (P.head (P.locate u).1) ∧
        (P.locate u).2.val < k) ∧
      (k < u.val → P.head (P.locate u).1 = u ∧ (P.locate u).2.val = 0 ∧
        h' (P.locate u).1 = 2 * a * (u.val : ℝ) + epsStep N ε u) := by
    intro u
    constructor
    · intro hu_lt
      have hne_qk : (P.locate u).1 ≠ qk := fun h => by
        have := (hloc_iff_qk u).mp h; rw [this] at hu_lt; exact lt_irrefl _ hu_lt
      have hdone : ∀ v ∈ P.blocks[(P.locate u).1], v.val < k := by
        rcases hvalid (P.locate u).1 with h1 | ⟨j, hjk, hj⟩
        · exact h1
        · exfalso
          have hmem : u ∈ P.blocks[(P.locate u).1] := P.mem_locate_block u
          rw [hj, List.mem_singleton] at hmem; rw [hmem] at hu_lt; omega
      have hhead_lt : (P.head (P.locate u).1).val < k := hdone _ (List.getElem_mem _)
      have hh' : h' (P.locate u).1 = epsStep N ε (P.head (P.locate u).1) := by
        dsimp only [h']; rw [Function.update_of_ne hne_qk, stageHeight, if_pos hhead_lt]
      have hs_lt : (P.locate u).2.val < k := by
        -- Strictly increasing `List (Fin N)` of elements `< k` has length `≤ k`!
        have hlen_le : P.blocks[(P.locate u).1].length ≤ k := by
          have hnd : P.blocks[(P.locate u).1].Nodup :=
            (P.sorted _ (List.getElem_mem _)).imp ne_of_lt
          have hsub : P.blocks[(P.locate u).1].map Fin.val ⊆ (List.range k) := by
            intro x hx
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
            exact List.mem_range.mpr (hdone v hv)
          have hnd2 : (P.blocks[(P.locate u).1].map Fin.val).Nodup :=
            hnd.map (fun _ _ h => Fin.ext h)
          calc P.blocks[(P.locate u).1].length = (P.blocks[(P.locate u).1].map Fin.val).length := by simp
            _ = (P.blocks[(P.locate u).1].map Fin.val).toFinset.card :=
                (List.toFinset_card_of_nodup hnd2).symm
            _ ≤ (List.range k).toFinset.card :=
                Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
            _ = k := by rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
        omega
      exact ⟨hhead_lt, hh', hs_lt⟩
    · intro hu_gt
      have hne_qk : (P.locate u).1 ≠ qk := fun h => by
        have := (hloc_iff_qk u).mp h; rw [this] at hu_gt; exact lt_irrefl _ hu_gt
      have hsing : P.blocks[(P.locate u).1] = [u] := by
        rcases hvalid (P.locate u).1 with h1 | ⟨j, _, hj⟩
        · exfalso
          have hmem : u ∈ P.blocks[(P.locate u).1] := P.mem_locate_block u
          have := h1 u hmem; omega
        · have hmem : u ∈ P.blocks[(P.locate u).1] := P.mem_locate_block u
          rw [hj, List.mem_singleton] at hmem; rwa [← hmem] at hj
      have hhd : P.head (P.locate u).1 = u := by dsimp only [head]; simp [hsing]
      have hs0 : (P.locate u).2.val = 0 := by
        have hlen1 : P.blocks[(P.locate u).1].length = 1 := by rw [hsing]; rfl
        have := (P.locate u).2.isLt; omega
      have hh' : h' (P.locate u).1 = 2 * a * (u.val : ℝ) + epsStep N ε u := by
        dsimp only [h']; rw [Function.update_of_ne hne_qk, stageHeight, hhd, if_neg (by omega)]
      exact ⟨hhd, hs0, hh'⟩
  -- Case split on `p.1.val` and `p.2.val` relative to `k`!
  have hp2_ne_val : p.2.val ≠ k := fun hv => hp2_ne (Fin.ext hv)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hδ_le_a : ε / ((N : ℝ) + 1) ≤ a := by
    have h1 : ε / ((N : ℝ) + 1) ≤ ε := div_le_self hε.le (by linarith)
    linarith
  by_cases hp2_lt : p.2.val < k
  · -- Both `p.1 < p.2 < k` are in done blocks!
    have hp1_lt : p.1.val < k := lt_trans hp_lt hp2_lt
    obtain ⟨_, hh1, _⟩ := (hblk_info p.1).1 hp1_lt
    obtain ⟨_, hh2, _⟩ := (hblk_info p.2).1 hp2_lt
    rw [hh1, hh2]
    by_cases hsame : (P.locate p.1).1 = (P.locate p.2).1
    · -- Same block! Since `p ∉ intraEdges` and `p.1 < p.2`, `s2 ≥ s1 + 2`!
      have hs_lt : (P.locate p.1).2.val < (P.locate p.2).2.val := by
        rcases lt_or_ge (P.locate p.1).2.val (P.locate p.2).2.val with hlt | hge
        · exact hlt
        · exfalso
          by_cases heq : (P.locate p.1).2.val = (P.locate p.2).2.val
          · exact ne_of_lt hp_lt (P.eq_of_locate_eq hsame heq)
          · exact lt_asymm hp_lt (P.lt_of_same_block_pos_lt hsame.symm (by omega))
      have hne_succ : (P.locate p.1).2.val + 1 ≠ (P.locate p.2).2.val := fun heq =>
        hp_not_intra (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hsame, heq⟩)
      have hs_ge2 : ((P.locate p.1).2.val : ℝ) + 2 ≤ ((P.locate p.2).2.val : ℝ) := by
        exact_mod_cast (by omega : (P.locate p.1).2.val + 2 ≤ (P.locate p.2).2.val)
      have hhd_eq : P.head (P.locate p.1).1 = P.head (P.locate p.2).1 := congrArg P.head hsame
      rw [hhd_eq]
      have hneg : (epsStep N ε (P.head (P.locate p.2).1) + a * ((P.locate p.1).2.val : ℝ)) -
          (epsStep N ε (P.head (P.locate p.2).1) + a * ((P.locate p.2).2.val : ℝ)) + a ≤ -a := by nlinarith
      rw [abs_of_neg (by linarith)]; linarith
    · -- Different blocks! `epsStep` gap is `∈ [ε/(N+1), ε)` while `a * int` is a multiple of `a > 8ε`!
      have hhd_ne : P.head (P.locate p.1).1 ≠ P.head (P.locate p.2).1 :=
        fun h => hsame (P.head_injective h)
      have hgap := epsStep_abs_sub_ge hε hhd_ne
      have hlt_eps := epsStep_abs_sub_lt hε (P.head (P.locate p.1).1) (P.head (P.locate p.2).1)
      let d_int : ℤ := ((P.locate p.1).2.val : ℤ) - ((P.locate p.2).2.val : ℤ) + 1
      have hrew : (epsStep N ε (P.head (P.locate p.1).1) + a * ((P.locate p.1).2.val : ℝ)) -
          (epsStep N ε (P.head (P.locate p.2).1) + a * ((P.locate p.2).2.val : ℝ)) + a =
          (epsStep N ε (P.head (P.locate p.1).1) - epsStep N ε (P.head (P.locate p.2).1)) +
            a * (d_int : ℝ) := by
        dsimp only [d_int]; push_cast; ring
      rw [hrew]
      by_cases hd0 : d_int = 0
      · simp [hd0, hgap]
      · have hd1 : (1 : ℝ) ≤ |(d_int : ℝ)| := by
          have : (1 : ℤ) ≤ |d_int| := Int.one_le_abs hd0
          exact_mod_cast this
        have ha_big : a ≤ |a * (d_int : ℝ)| := by
          rw [abs_mul, abs_of_pos ha]; nlinarith
        have htri := abs_sub_abs_le_abs_add' (a * (d_int : ℝ))
          (epsStep N ε (P.head (P.locate p.1).1) - epsStep N ε (P.head (P.locate p.2).1))
        rw [add_comm] at htri
        have hδ_le_eps : ε / ((N : ℝ) + 1) ≤ ε := div_le_self hε.le (by linarith)
        linarith
  · -- `k < p.2.val`: `p.2` is a pending singleton `[p.2]` with `Im = 2 a * p.2 + epsStep p.2`!
    have hp2_gt : k < p.2.val := by omega
    obtain ⟨_, hs2, hh2⟩ := (hblk_info p.2).2 hp2_gt
    rw [hh2, hs2]
    have hp2_ge : (k : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hp2_gt
    by_cases hp1_lt : p.1.val < k
    · obtain ⟨_, hh1, hs1⟩ := (hblk_info p.1).1 hp1_lt
      rw [hh1]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hs1_le : ((P.locate p.1).2.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hs1
      have hneg : (epsStep N ε (P.head (P.locate p.1).1) + a * ((P.locate p.1).2.val : ℝ)) -
          (2 * a * (p.2.val : ℝ) + epsStep N ε p.2) + a ≤ -a := by
        have h1 := epsStep_lt hε (P.head (P.locate p.1).1)
        have h2 := epsStep_pos hε p.2
        nlinarith
      rw [abs_of_neg (by linarith)]; linarith
    · by_cases hp1_eq : p.1.val = k
      · have hp1_kf : p.1 = ⟨k, hk⟩ := Fin.ext hp1_eq
        have hloc1 : (P.locate p.1).1 = qk := by rw [hp1_kf]
        have hs1 : (P.locate p.1).2.val = 0 := by
          have hlen1 : P.blocks[(P.locate p.1).1].length = 1 := by rw [hloc1, hqk_eq]; rfl
          have := (P.locate p.1).2.isLt; omega
        rw [hs1, hloc1]
        have hupd : h' qk = y := by dsimp only [h']; rw [Function.update_self]
        rw [hupd]
        have hneg : (y + a * (0 : ℕ)) - (2 * a * (p.2.val : ℝ) + epsStep N ε p.2 + a * (0 : ℕ)) + a ≤ -a / 2 := by
          simp only [Nat.cast_zero, mul_zero, add_zero]
          have h1 := epsStep_lt hε ⟨k, hk⟩
          have h2 := epsStep_pos hε p.2
          nlinarith
        have hδ_le_half : ε / ((N : ℝ) + 1) ≤ a / 2 := by
          have := div_le_self hε.le (by linarith : (1 : ℝ) ≤ (N : ℝ) + 1)
          linarith
        rw [abs_of_neg (lt_of_le_of_lt hneg (by linarith only [ha]))]
        exact hδ_le_half.trans (by have := neg_le_neg hneg; simpa [neg_div] using this)
      · have hp1_gt : k < p.1.val := by omega
        obtain ⟨_, hs1, hh1⟩ := (hblk_info p.1).2 hp1_gt
        rw [hh1, hs1]
        have hd : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hp_lt
        have hg : 0 < epsStep N ε p.2 - epsStep N ε p.1 :=
          lt_of_lt_of_le (by positivity) (epsStep_gap hε hp_lt)
        have hneg : (2 * a * (p.1.val : ℝ) + epsStep N ε p.1 + a * (0 : ℕ)) -
            (2 * a * (p.2.val : ℝ) + epsStep N ε p.2 + a * (0 : ℕ)) + a ≤ -a := by
          simp only [Nat.cast_zero, mul_zero, add_zero]; nlinarith
        rw [abs_of_neg (by linarith)]; linarith

/-- Deterministic BCPS children of a `StageValid k P` partition at stage `k < N`
(purely combinatorial: completely independent of `t`, `x`, `τ`, `Ψ`, `a`, `ε`). -/
noncomputable def stageChildren {N k : ℕ} (hk : k < N) (P : BlockPart N)
    (hvalid : StageValid k P) : List (ℂ × BlockPart N) :=
  if k = 0 then [(1, P)]
  else
    let doneBlocks : Finset (Fin P.blocks.length) :=
      Finset.univ.filter fun q => ∀ j ∈ P.blocks[q], j.val < k
    (1, P) :: (doneBlocks.attach.toList.map fun ⟨q₀, hq₀⟩ =>
      (2 * Real.pi * I, mergeSingleton P hvalid hk q₀ (Finset.mem_filter.mp hq₀).2))

theorem stageChildren_valid {N k : ℕ} (hk : k < N) (P : BlockPart N)
    (hvalid : StageValid k P) :
    ∀ item ∈ stageChildren hk P hvalid, StageValid (k + 1) item.2 := by
  intro item hitem
  unfold stageChildren at hitem
  split_ifs at hitem with hk0
  · rw [List.mem_singleton.mp hitem]; exact stageValid_succ_same hvalid
  · rw [List.mem_cons] at hitem
    rcases hitem with rfl | hmem
    · exact stageValid_succ_same hvalid
    · obtain ⟨⟨q₀, hq₀⟩, _, rfl⟩ := List.mem_map.mp hmem
      exact mergeSingleton_stageValid P hvalid hk q₀ (Finset.mem_filter.mp hq₀).2

set_option maxHeartbeats 800000 in
/-- One BCPS stage step (`k → k + 1`): shifts the singleton `[k]` down from `2 a k + epsStep k`
to `epsStep k`, picking up residues ONLY at the last element of each done block `q₀` (`head q₀ < k`)! -/
theorem stage_step {N k : ℕ} {a t ε : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hε : 0 < ε) (hεa : 8 * ε < a) (hk : k < N)
    (P : BlockPart N) (hvalid : StageValid k P)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (τ : PermN N) :
    P.partIntegral a t (stageHeight a ε k P) Ψ x τ =
      ((stageChildren hk P hvalid).map fun item => item.1 *
        item.2.partIntegral a t (stageHeight a ε (k + 1) item.2) Ψ x τ).sum := by
  by_cases hk0 : k = 0
  · subst hk0
    have hh_eq : stageHeight a ε 0 P = stageHeight a ε 1 P := by
      funext q
      unfold stageHeight
      by_cases hq0 : (P.head q).val = 0
      · simp [hq0]
      · have h1 : ¬ (P.head q).val < 0 := Nat.not_lt_zero _
        have h2 : ¬ (P.head q).val < 1 := by omega
        simp [h1, h2]
    simp [stageChildren, hh_eq]
  -- Now `k ≥ 1`, so `y₁ = epsStep k < 2 a k + epsStep k = y₂` strictly!
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  let kf : Fin N := ⟨k, hk⟩
  let qk : Fin P.blocks.length := (P.locate kf).1
  have hqk_eq : P.blocks[qk] = [kf] := by
    rcases hvalid qk with hlt | ⟨j, _, hj⟩
    · exfalso
      have hmem : kf ∈ P.blocks[qk] := P.mem_locate_block kf
      exact lt_irrefl k (hlt _ hmem)
    · have hmem : kf ∈ P.blocks[qk] := P.mem_locate_block kf
      rw [hj, List.mem_singleton] at hmem; rwa [← hmem] at hj
  have hloc_iff_qk : ∀ u : Fin N, (P.locate u).1 = qk ↔ u = kf := by
    intro u; constructor
    · intro hq
      have hmem : u ∈ P.blocks[qk] := by rw [← hq]; exact P.mem_locate_block u
      rwa [hqk_eq, List.mem_singleton] at hmem
    · rintro rfl; rfl
  have hd_pos : 0 < P.blocks.length := Nat.pos_of_ne_zero (fun h => by have := qk.isLt; omega)
  let m : ℕ := P.blocks.length - 1
  have hm_eq : m + 1 = P.blocks.length := Nat.sub_add_cancel hd_pos
  let eDim : Fin (m + 1) ≃ Fin P.blocks.length := finCongr hm_eq
  let qk' : Fin (m + 1) := eDim.symm qk
  let y₁ : ℝ := epsStep N ε kf
  let y₂ : ℝ := 2 * a * (k : ℝ) + epsStep N ε kf
  have hy_lt : y₁ < y₂ := by
    dsimp only [y₁, y₂]
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    nlinarith
  have hhead_qk : P.head qk = kf := by dsimp only [head]; simp [hqk_eq]
  have hh_k_qk : stageHeight a ε k P qk = y₂ := by
    simp [stageHeight, hhead_qk, y₂, kf]
  have hh_k1_eq : stageHeight a ε (k + 1) P = Function.update (stageHeight a ε k P) qk y₁ := by
    funext q
    by_cases hq : q = qk
    · subst hq; simp [stageHeight, hhead_qk, y₁, kf]
    · rw [Function.update_of_ne hq]
      unfold stageHeight
      have hne_val : (P.head q).val ≠ k := by
        intro hv
        have hhd_eq : P.head q = kf := Fin.ext hv
        exact hq (P.head_injective (hhd_eq.trans hhead_qk.symm))
      have hiff : (P.head q).val < k + 1 ↔ (P.head q).val < k := by omega
      simp only [hiff]
  have hh_k_eq : stageHeight a ε k P = Function.update (stageHeight a ε k P) qk y₂ := by
    funext q; by_cases hq : q = qk
    · subst hq; simp [hh_k_qk]
    · rw [Function.update_of_ne hq]
  -- Define the `k` pole indices `S = Finset.univ.filter (fun j : Fin N => j.val < k)`!
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val < k
  -- Helper: given `k_rest : Fin m → ℝ` and `w : ℂ`, reconstruct the full complex vector `z(k_rest, w)`
  let embedU : (Fin m → ℝ) → ℝ → Fin P.blocks.length → ℝ := fun k_rest u q =>
    (qk'.insertNth (α := fun _ => ℝ) u k_rest) (eDim.symm q)
  have hembed_qk : ∀ k_rest u, embedU k_rest u qk = u := fun k_rest u => by
    simp [embedU, qk', Fin.insertNth_apply_same]
  have hembed_ne : ∀ k_rest u₁ u₂ q, q ≠ qk → embedU k_rest u₁ q = embedU k_rest u₂ q := by
    intro k_rest u₁ u₂ q hq
    have hne : eDim.symm q ≠ qk' := fun h => hq (eDim.symm.injective h)
    obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne
    simp [embedU, ← hr', Fin.insertNth_apply_succAbove]
  let zOf : (Fin m → ℝ) → ℂ → Fin N → ℂ := fun k_rest w j =>
    if j = kf then w else P.partPt a (stageHeight a ε k P) (embedU k_rest 0) j
  have hzOf_eq_partPt : ∀ (u : Fin (m + 1) → ℝ) (y : ℝ),
      zOf (qk'.removeNth u) ((u qk' : ℂ) + (y : ℂ) * I) =
        P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => u (eDim.symm q)) := by
    intro u y
    funext j
    dsimp only [zOf]
    by_cases hj : j = kf
    · subst hj
      rw [if_pos rfl]
      have hloc_kf : (P.locate kf).1 = qk := rfl
      have hs_kf : (P.locate kf).2.val = 0 := by
        have hlen1 : P.blocks[(P.locate kf).1].length = 1 := by rw [hloc_kf, hqk_eq]; rfl
        have := (P.locate kf).2.isLt; omega
      have hupd_kf : Function.update (stageHeight a ε k P) qk y (P.locate kf).1 = y := by
        rw [hloc_kf, Function.update_self]
      simp [partPt, hs_kf, hupd_kf, hloc_kf, qk']
    · rw [if_neg hj]
      have hne_qk : (P.locate j).1 ≠ qk := fun h => hj ((hloc_iff_qk j).mp h)
      simp only [partPt, Function.update_of_ne hne_qk]
      have hne' : eDim.symm (P.locate j).1 ≠ qk' := fun h => hne_qk (eDim.symm.injective h)
      obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne'
      simp [embedU, ← hr', Fin.insertNth_apply_succAbove, Fin.removeNth]
  -- Poles: `pole k_rest j = zOf k_rest 0 j + I * a` for `j ∈ S`!
  let pole : (Fin m → ℝ) → Fin N → ℂ := fun k_rest j => zOf k_rest 0 j + Complex.I * (a : ℂ)
  -- Separate `upperPairs N \ P.intraEdges` into `poleEdges = S.image (·, kf)` and `otherEdges`!
  let poleEdges : Finset (Fin N × Fin N) := S.image fun j => (j, kf)
  let otherEdges : Finset (Fin N × Fin N) := (upperPairs N \ P.intraEdges) \ poleEdges
  have hpole_sub : poleEdges ⊆ upperPairs N \ P.intraEdges := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hj_lt : j.val < k := (Finset.mem_filter.mp hj).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hj_lt⟩, ?_⟩
    simp only [intraEdges, Finset.mem_filter, not_and]
    intro _ hq _
    have : (P.locate j).1 = qk := hq
    have hjk := (hloc_iff_qk j).mp this
    rw [hjk] at hj_lt; exact lt_irrefl _ hj_lt
  have hrest_split : ∀ k_rest w,
      P.restDen a (zOf k_rest w) =
        (∏ p ∈ otherEdges, yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)) *
          ∏ j ∈ S, (pole k_rest j - w) := by
    intro k_rest w
    unfold restDen
    rw [← Finset.prod_sdiff hpole_sub]
    congr 1
    rw [Finset.prod_image (fun j₁ _ j₂ _ h => congrArg Prod.fst h)]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_ne : j ≠ kf := fun h => by
      have := (Finset.mem_filter.mp hj).2; rw [h] at this; exact lt_irrefl _ this
    simp only [yangDen, pole, zOf, if_pos rfl, if_neg hj_ne]
    ring
  -- Check pole imaginary parts lie strictly in `(y₁, y₂)` and are separated by `≥ ε / (N + 1)`!
  have hj_done : ∀ j ∈ S,
      (P.head (P.locate j).1).val < k ∧
      stageHeight a ε k P (P.locate j).1 = epsStep N ε (P.head (P.locate j).1) ∧
      (P.locate j).2.val < k ∧ j ≠ kf := by
    intro j hj
    have hj_lt : j.val < k := (Finset.mem_filter.mp hj).2
    have hdone : ∀ v ∈ P.blocks[(P.locate j).1], v.val < k := by
      rcases hvalid (P.locate j).1 with h1 | ⟨u, huk, hu⟩
      · exact h1
      · exfalso
        have hmem : j ∈ P.blocks[(P.locate j).1] := P.mem_locate_block j
        rw [hu, List.mem_singleton] at hmem; rw [hmem] at hj_lt; omega
    have hhd_lt : (P.head (P.locate j).1).val < k := hdone _ (List.getElem_mem _)
    have hs_lt : (P.locate j).2.val < k := by
      have hlen_le : P.blocks[(P.locate j).1].length ≤ k := by
        have hnd0 : P.blocks[(P.locate j).1].Nodup :=
          (P.sorted P.blocks[(P.locate j).1] (List.getElem_mem (P.locate j).1.isLt)).imp ne_of_lt
        have hnd : (P.blocks[(P.locate j).1].map Fin.val).Nodup :=
          hnd0.map (fun _ _ h => Fin.ext h)
        calc P.blocks[(P.locate j).1].length = (P.blocks[(P.locate j).1].map Fin.val).toFinset.card :=
              by rw [List.toFinset_card_of_nodup hnd, List.length_map]
          _ ≤ (List.range k).toFinset.card :=
              Finset.card_le_card fun x hx => List.mem_toFinset.mpr (List.mem_range.mpr (by
                obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact hdone v hv))
          _ = k := by rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      have hlt_len := (P.locate j).2.isLt
      omega
    exact ⟨hhd_lt, by simp [stageHeight, hhd_lt], hs_lt, fun h => by rw [h] at hj_lt; exact lt_irrefl _ hj_lt⟩
  have hpole_im_eq : ∀ k_rest, ∀ j ∈ S,
      (pole k_rest j).im = epsStep N ε (P.head (P.locate j).1) + a * (((P.locate j).2.val : ℝ) + 1) := by
    intro k_rest j hj
    obtain ⟨_, hsh, _, hne⟩ := hj_done j hj
    simp only [pole, zOf, if_neg hne, add_im, partPt_im, hsh, mul_im, I_re, zero_mul, I_im,
      one_mul, ofReal_re, ofReal_im, zero_add]
    ring
  have hpole_im : ∀ k_rest, ∀ j ∈ S, y₁ < (pole k_rest j).im ∧ (pole k_rest j).im < y₂ := by
    intro k_rest j hj
    rw [hpole_im_eq k_rest j hj]
    obtain ⟨hhd_lt, _, hs_lt, _⟩ := hj_done j hj
    have h1 : epsStep N ε kf < a := (epsStep_lt hε kf).trans (by linarith)
    have h2 : epsStep N ε (P.head (P.locate j).1) < epsStep N ε kf := by
      have := epsStep_gap hε (Fin.lt_def.mpr hhd_lt : P.head (P.locate j).1 < kf)
      linarith [show 0 < ε / ((N : ℝ) + 1) by positivity]
    have h3 : ((P.locate j).2.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hs_lt
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    dsimp only [y₁, y₂]
    constructor
    · nlinarith [epsStep_pos hε (P.head (P.locate j).1), (Nat.cast_nonneg (P.locate j).2.val : (0 : ℝ) ≤ _)]
    · nlinarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpole_sep : ∀ k_rest, ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ →
      ε / ((N : ℝ) + 1) ≤ |(pole k_rest j₁ - pole k_rest j₂).im| := by
    intro k_rest j₁ hj₁ j₂ hj₂ hne
    rw [sub_im, hpole_im_eq k_rest j₁ hj₁, hpole_im_eq k_rest j₂ hj₂]
    by_cases hsame : (P.locate j₁).1 = (P.locate j₂).1
    · have hs_ne : (P.locate j₁).2.val ≠ (P.locate j₂).2.val := fun hs =>
        hne (P.eq_of_locate_eq hsame hs)
      have hhd_eq : P.head (P.locate j₁).1 = P.head (P.locate j₂).1 := congrArg P.head hsame
      rw [hhd_eq]
      have hd : (1 : ℝ) ≤ |((P.locate j₁).2.val : ℝ) - ((P.locate j₂).2.val : ℝ)| := by
        have : (1 : ℤ) ≤ |((P.locate j₁).2.val : ℤ) - ((P.locate j₂).2.val : ℤ)| :=
          Int.one_le_abs (by omega)
        exact_mod_cast this
      have hrew : (epsStep N ε (P.head (P.locate j₂).1) + a * (((P.locate j₁).2.val : ℝ) + 1)) -
          (epsStep N ε (P.head (P.locate j₂).1) + a * (((P.locate j₂).2.val : ℝ) + 1)) =
          a * (((P.locate j₁).2.val : ℝ) - ((P.locate j₂).2.val : ℝ)) := by ring
      rw [hrew, abs_mul, abs_of_pos ha]
      have hδ_le_a : ε / ((N : ℝ) + 1) ≤ a :=
        (div_le_self hε.le (by linarith)).trans (by linarith)
      nlinarith
    · have hhd_ne : P.head (P.locate j₁).1 ≠ P.head (P.locate j₂).1 :=
        fun h => hsame (P.head_injective h)
      have hgap := epsStep_abs_sub_ge hε hhd_ne
      have hlt_eps := epsStep_abs_sub_lt hε (P.head (P.locate j₁).1) (P.head (P.locate j₂).1)
      let d_int : ℤ := ((P.locate j₁).2.val : ℤ) - ((P.locate j₂).2.val : ℤ)
      have hrew : (epsStep N ε (P.head (P.locate j₁).1) + a * (((P.locate j₁).2.val : ℝ) + 1)) -
          (epsStep N ε (P.head (P.locate j₂).1) + a * (((P.locate j₂).2.val : ℝ) + 1)) =
          (epsStep N ε (P.head (P.locate j₁).1) - epsStep N ε (P.head (P.locate j₂).1)) +
            a * (d_int : ℝ) := by
        dsimp only [d_int]; push_cast; ring
      rw [hrew]
      by_cases hd0 : d_int = 0
      · simp [hd0, hgap]
      · have hd1 : (1 : ℝ) ≤ |(d_int : ℝ)| := by
          have : (1 : ℤ) ≤ |d_int| := Int.one_le_abs hd0; exact_mod_cast this
        have ha_big : a ≤ |a * (d_int : ℝ)| := by rw [abs_mul, abs_of_pos ha]; nlinarith
        have htri := abs_sub_abs_le_abs_add' (a * (d_int : ℝ))
          (epsStep N ε (P.head (P.locate j₁).1) - epsStep N ε (P.head (P.locate j₂).1))
        rw [add_comm] at htri
        have hδ_le_eps : ε / ((N : ℝ) + 1) ≤ ε := div_le_self hε.le (by linarith)
        linarith
  have hpole_inj : ∀ k_rest, Set.InjOn (pole k_rest) S := by
    intro k_rest j₁ hj₁ j₂ hj₂ heq
    exact Classical.byContradiction fun hne => by
      have hsep := hpole_sep k_rest j₁ (Finset.mem_coe.mp hj₁) j₂ (Finset.mem_coe.mp hj₂) hne
      rw [heq, sub_self, zero_im, abs_zero] at hsep
      linarith [show 0 < ε / ((N : ℝ) + 1) by positivity]
  -- Define `H k_rest w` (holomorphic on strip `{y₁ - δ/2 < Im w < y₂ + δ/2}`)!
  let δ : ℝ := ε / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let U0 : Set ℂ := {w : ℂ | y₁ - δ / 2 < w.im ∧ w.im < y₂ + δ / 2}
  have hU0_open : IsOpen U0 :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hU0_strip : {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂} ⊆ U0 := fun w hw =>
    ⟨sub_lt_iff_lt_add.mpr (lt_add_of_le_of_pos hw.1 (half_pos hδ_pos)),
     lt_add_of_le_of_pos hw.2 (half_pos hδ_pos)⟩
  let H : (Fin m → ℝ) → ℂ → ℂ := fun k_rest w =>
    gaussFactor t (zOf k_rest w) *
      yangPhiPoly a x (zOf k_rest w) (chamberFT Ψ (zOf k_rest w)) τ /
      ∏ p ∈ otherEdges, yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)
  have hother_sep : ∀ k_rest, ∀ w ∈ U0, ∀ p ∈ otherEdges,
      δ / 2 ≤ |(yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)).im| := by
    intro k_rest w hw p hp
    have hp_sdiff : p ∈ upperPairs N \ P.intraEdges := (Finset.mem_sdiff.mp hp).1
    have hp_not_pole : p ∉ poleEdges := (Finset.mem_sdiff.mp hp).2
    have hp2_ne : p.2 ≠ kf := fun h2 => by
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_sdiff).1).2
      rw [h2] at hp_lt
      exact hp_not_pole (Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_lt⟩,
        Prod.ext rfl h2.symm⟩)
    let yc : ℝ := max y₁ (min y₂ w.im)
    have hyc1 : y₁ ≤ yc := le_max_left _ _
    have hyc2 : yc ≤ y₂ := max_le hy_lt.le (min_le_left _ _)
    have hdist : |w.im - yc| ≤ δ / 2 := by
      dsimp only [yc]; rw [abs_le]
      have hw1 : y₁ - δ / 2 < w.im := hw.1
      have hw2 : w.im < y₂ + δ / 2 := hw.2
      rcases le_total w.im y₂ with hle | hge
      · rw [min_eq_right hle]
        rcases le_total y₁ w.im with hle1 | hge1
        · rw [max_eq_right hle1, sub_self]
          exact ⟨neg_nonpos.mpr (half_pos hδ_pos).le, (half_pos hδ_pos).le⟩
        · rw [max_eq_left hge1]
          exact ⟨(sub_lt_sub_right hw1 y₁).le.trans_eq' (by ring),
            (sub_nonpos.mpr hge1).trans (half_pos hδ_pos).le⟩
      · rw [min_eq_left hge, max_eq_right hy_lt.le]
        exact ⟨(neg_nonpos.mpr (half_pos hδ_pos).le).trans (sub_nonneg.mpr hge),
          (sub_lt_iff_lt_add'.mpr hw2).le⟩
    have hsep_c := stage_nonpole_im_sep ha hε hεa hk P hvalid yc hyc1 hyc2 p hp_sdiff hp2_ne
    have him_w : (yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)).im =
        (Function.update (stageHeight a ε k P) qk w.im (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
        (Function.update (stageHeight a ε k P) qk w.im (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a := by
      have hz_im : ∀ u : Fin N, (zOf k_rest w u).im =
          Function.update (stageHeight a ε k P) qk w.im (P.locate u).1 + a * ((P.locate u).2.val : ℝ) := by
        intro u; dsimp only [zOf]
        by_cases hu : u = kf
        · subst hu
          have hloc_kf : (P.locate kf).1 = qk := rfl
          have hs_kf : (P.locate kf).2.val = 0 := by
            have hlen1 : P.blocks[(P.locate kf).1].length = 1 := by rw [hloc_kf, hqk_eq]; rfl
            have := (P.locate kf).2.isLt; omega
          have hupd_kf : Function.update (stageHeight a ε k P) qk w.im (P.locate kf).1 = w.im := by
            rw [hloc_kf, Function.update_self]
          simp [hs_kf, hupd_kf]
        · rw [if_neg hu, partPt_im, Function.update_of_ne (fun h => hu ((hloc_iff_qk u).mp h))]
      simp only [yangDen, add_im, sub_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re,
        ofReal_im, add_zero, zero_add, hz_im]
    rw [him_w]
    by_cases hp1 : p.1 = kf
    · have hloc1 : (P.locate p.1).1 = qk := by rw [hp1]
      have hloc2 : (P.locate p.2).1 ≠ qk := fun h => hp2_ne ((hloc_iff_qk p.2).mp h)
      have hupd1_w : Function.update (stageHeight a ε k P) qk w.im (P.locate p.1).1 = w.im := by
        rw [hloc1, Function.update_self]
      have hupd1_c : Function.update (stageHeight a ε k P) qk yc (P.locate p.1).1 = yc := by
        rw [hloc1, Function.update_self]
      have hdiff_eq : ((Function.update (stageHeight a ε k P) qk w.im (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
          (Function.update (stageHeight a ε k P) qk w.im (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a) -
        ((Function.update (stageHeight a ε k P) qk yc (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
          (Function.update (stageHeight a ε k P) qk yc (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a) =
        w.im - yc := by
        rw [hupd1_w, hupd1_c, Function.update_of_ne hloc2, Function.update_of_ne hloc2]; ring
      have htri := abs_sub_abs_le_abs_sub
        ((Function.update (stageHeight a ε k P) qk yc (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
          (Function.update (stageHeight a ε k P) qk yc (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a)
        ((Function.update (stageHeight a ε k P) qk w.im (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
          (Function.update (stageHeight a ε k P) qk w.im (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a)
      rw [abs_sub_comm, hdiff_eq] at htri
      linarith
    · have hloc1 : (P.locate p.1).1 ≠ qk := fun h => hp1 ((hloc_iff_qk p.1).mp h)
      have hloc2 : (P.locate p.2).1 ≠ qk := fun h => hp2_ne ((hloc_iff_qk p.2).mp h)
      rw [Function.update_of_ne hloc1, Function.update_of_ne hloc2] at hsep_c ⊢
      linarith
  -- Holomorphy of `H k_rest` on `U0`!
  have hH_diff : ∀ k_rest, DifferentiableOn ℂ (H k_rest) U0 := by
    intro k_rest
    have hz_diff : Differentiable ℂ (zOf k_rest) := by
      rw [differentiable_pi]
      intro j
      dsimp only [zOf]
      by_cases hj : j = kf
      · simp [hj, differentiable_id]
      · simp [hj, differentiable_const]
    refine DifferentiableOn.div (Differentiable.differentiableOn (Differentiable.mul ?_ ?_)) ?_ ?_
    · unfold gaussFactor
      refine Differentiable.cexp (Differentiable.const_mul ?_ _)
      exact Differentiable.sum fun j _ => ((differentiable_pi.mp hz_diff) j).pow 2
    · have hexp : ∀ w, yangPhiPoly a x (zOf k_rest w) (chamberFT Ψ (zOf k_rest w)) τ =
          ∑ σ : PermN N, chamberFT Ψ (zOf k_rest w) σ *
            yangPhiPoly a x (zOf k_rest w) (Pi.single σ 1) τ := by
        intro w
        let v := chamberFT Ψ (zOf k_rest w)
        have hv : v = ∑ σ : PermN N, v σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
          funext ρ; simp [Finset.sum_apply, Pi.single_apply]
        change yangPhiPoly a x (zOf k_rest w) v τ = _
        rw [hv, map_sum]; simp [Finset.sum_apply, v]
      simp_rw [hexp]
      refine Differentiable.sum fun σ _ => Differentiable.mul ?_ ?_
      · have hupd_eq : (fun w : ℂ => zOf k_rest w) =
            fun w => Function.update (P.partPt a (stageHeight a ε k P) (embedU k_rest 0)) kf w := by
          funext w j; by_cases hj : j = kf
          · subst hj; simp [zOf, Function.update_self]
          · simp [zOf, hj, Function.update_of_ne hj]
        have hcomp_eq : (fun w : ℂ => chamberFT Ψ (zOf k_rest w) σ) =
            fun w => chamberFT Ψ (Function.update (P.partPt a (stageHeight a ε k P) (embedU k_rest 0)) kf w) σ := by
          funext w; rw [congrFun hupd_eq w]
        rw [hcomp_eq]
        exact chamberFT_differentiable_coord hcont hcomp _ kf σ
      · exact (yangPhiPoly_differentiable a x (Pi.single σ 1) τ).comp hz_diff
    · refine Differentiable.differentiableOn ?_
      induction otherEdges using Finset.induction_on with
      | empty => simp [differentiable_const]
      | insert p s hp ih =>
        simp_rw [Finset.prod_insert hp]
        exact ((((differentiable_pi.mp hz_diff) p.1).sub
          ((differentiable_pi.mp hz_diff) p.2)).add (differentiable_const _)).mul ih
    · intro w hw
      rw [Finset.prod_ne_zero_iff]
      intro p hp h0
      have hs := hother_sep k_rest w hw p hp
      rw [h0, zero_im, abs_zero] at hs
      linarith
  -- Uniform strip bound `‖H k_rest (u + i y)‖ ≤ G k_rest * (1 + u^2)⁻¹`!
  obtain ⟨R, M, hR_nn, hM_nn, _, _, hFT_bound⟩ := chamberFT_bound hcont hcomp
  let B : ℝ := 3 * a * (N : ℝ) + ε
  have hB_nn : 0 ≤ B := by positivity
  have him_strip_le : ∀ (y : ℝ), y₁ ≤ y → y ≤ y₂ → ∀ j : Fin N,
      |Function.update (stageHeight a ε k P) qk y (P.locate j).1 + a * ((P.locate j).2.val : ℝ)| ≤ B := by
    intro y hy1 hy2 j
    by_cases hj : j = kf
    · subst hj
      have hloc_kf : (P.locate kf).1 = qk := rfl
      have hs_kf : (P.locate kf).2.val = 0 := by
        have hlen1 : P.blocks[(P.locate kf).1].length = 1 := by rw [hloc_kf, hqk_eq]; rfl
        have := (P.locate kf).2.isLt; omega
      rw [hs_kf, hloc_kf, Function.update_self]
      have hy_pos : 0 ≤ y := le_trans (epsStep_pos hε kf).le hy1
      simp only [Nat.cast_zero, mul_zero, add_zero, abs_of_nonneg hy_pos]
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.le
      have hy2' : y ≤ 2 * a * (k : ℝ) + epsStep N ε kf := hy2
      dsimp only [B]
      nlinarith [epsStep_lt hε kf]
    · have hne_qk : (P.locate j).1 ≠ qk := fun h => hj ((hloc_iff_qk j).mp h)
      rw [Function.update_of_ne hne_qk]
      have hsh_nn : 0 ≤ stageHeight a ε k P (P.locate j).1 := by
        unfold stageHeight; split_ifs
        · exact (epsStep_pos hε _).le
        · linarith [epsStep_pos hε (P.head (P.locate j).1),
            mul_nonneg (mul_nonneg two_pos.le ha.le) (Nat.cast_nonneg (P.head (P.locate j).1).val)]
      have hsh_le : stageHeight a ε k P (P.locate j).1 ≤ 2 * a * (N : ℝ) + ε := by
        unfold stageHeight; split_ifs
        · linarith [epsStep_lt hε (P.head (P.locate j).1),
            mul_nonneg (mul_nonneg two_pos.le ha.le) (Nat.cast_nonneg N)]
        · have h1 : ((P.head (P.locate j).1).val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (P.head _).isLt.le
          nlinarith [epsStep_lt hε (P.head (P.locate j).1)]
      have hs_le : ((P.locate j).2.val : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast ((P.locate j).2.isLt.le.trans (P.block_length_le _))
      have hval_nn : 0 ≤ stageHeight a ε k P (P.locate j).1 + a * ((P.locate j).2.val : ℝ) :=
        add_nonneg hsh_nn (mul_nonneg ha.le (Nat.cast_nonneg _))
      rw [abs_of_nonneg hval_nn]
      dsimp only [B]; nlinarith
  let D := 2 * N * N
  let C_FT : ℝ := (Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M * Real.exp (R * (N : ℝ) * B)
  let C_pw : ℝ := (Fintype.card (PermN N) : ℝ) * Real.exp ((∑ r : Fin N, |x r|) * B)
  let C_poly : ℝ := ((1 + (2 * B + |a|)) * 2 ^ (m + 1)) ^ D
  let C_abs : ℝ := (2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / (t / 2) ^ (D + 1))) ^ (m + 1)
  let C_den : ℝ := ((min 1 (δ / 2)) ^ (N * N))⁻¹
  let C_g : ℝ := Real.exp ((t / 2) * (N : ℝ) * B ^ 2)
  let C_strip : ℝ := C_den * C_g * C_pw * C_FT * C_poly * C_abs
  have hC_strip_nn : 0 ≤ C_strip := by
    dsimp only [C_strip, C_den, C_g, C_pw, C_FT, C_poly, C_abs]
    have : 0 < min 1 (δ / 2) := lt_min zero_lt_one (half_pos hδ_pos)
    positivity
  let G : (Fin m → ℝ) → ℝ := fun k_rest => C_strip * ∏ r : Fin m, (1 + k_rest r ^ 2)⁻¹
  have hG_nn : ∀ k_rest, 0 ≤ G k_rest := fun k_rest =>
    mul_nonneg hC_strip_nn (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (by positivity))
  have hbound_H : ∀ k_rest (u y : ℝ), y₁ ≤ y → y ≤ y₂ →
      ‖H k_rest ((u : ℂ) + (y : ℂ) * I)‖ ≤ G k_rest * (1 + u ^ 2)⁻¹ := by
    intro k_rest u y hy1 hy2
    let w : ℂ := (u : ℂ) + (y : ℂ) * I
    let uFull : Fin (m + 1) → ℝ := qk'.insertNth u k_rest
    have hz_eq : zOf k_rest w = P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)) := by
      have h1 := hzOf_eq_partPt uFull y
      have hrm : qk'.removeNth uFull = k_rest := by
        funext r; simp [uFull, Fin.removeNth, Fin.insertNth_apply_succAbove]
      have hself : uFull qk' = u := by simp [uFull, Fin.insertNth_apply_same]
      rwa [hrm, hself] at h1
    dsimp only [H]
    rw [norm_div, norm_mul]
    have hden_ge : (min 1 (δ / 2)) ^ (N * N) ≤
        ‖∏ p ∈ otherEdges, yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)‖ := by
      rw [norm_prod]
      have hmin_pos : 0 < min 1 (δ / 2) := lt_min zero_lt_one (half_pos hδ_pos)
      have hcard : otherEdges.card ≤ N * N := (Finset.card_le_univ _).trans (by simp [Fintype.card_prod])
      calc (min 1 (δ / 2)) ^ (N * N) ≤ (min 1 (δ / 2)) ^ otherEdges.card :=
            pow_le_pow_of_le_one hmin_pos.le (min_le_left _ _) hcard
        _ = ∏ _p ∈ otherEdges, min 1 (δ / 2) := by simp
        _ ≤ ∏ p ∈ otherEdges, ‖yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)‖ :=
            Finset.prod_le_prod (fun _ _ => hmin_pos.le) fun p hp =>
              (min_le_right _ _).trans ((hother_sep k_rest w (hU0_strip (by simp [w, hy1, hy2])) p hp).trans
                (Complex.abs_im_le_norm _))
    have hden_inv : (‖∏ p ∈ otherEdges, yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)‖)⁻¹ ≤ C_den :=
      inv_anti₀ (pow_pos (lt_min zero_lt_one (half_pos hδ_pos)) _) hden_ge
    rw [hz_eq]
    have him_j : ∀ j : Fin N, |(P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)) j).im| ≤ B :=
      fun j => by rw [partPt_im]; exact him_strip_le y hy1 hy2 j
    have hFT_u : stateNorm (chamberFT Ψ (P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)))) ≤ C_FT := by
      refine (hFT_bound _).trans ?_
      dsimp only [C_FT]
      have hs : ∑ r : Fin N, |(P.partPt a (Function.update (stageHeight a ε k P) qk y)
            (fun q => uFull (eDim.symm q)) r).im| ≤ (N : ℝ) * B := by
        calc ∑ r : Fin N, |(P.partPt a (Function.update (stageHeight a ε k P) qk y)
              (fun q => uFull (eDim.symm q)) r).im| ≤ ∑ _r : Fin N, B := Finset.sum_le_sum fun r _ => him_j r
          _ = (N : ℝ) * B := by simp
      rw [mul_assoc R (N : ℝ) B]; gcongr
    let M_u : ℝ := B + ∑ q : Fin (m + 1), |uFull q|
    have hM_u_nn : 0 ≤ M_u := add_nonneg hB_nn (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hz_u : ∀ j : Fin N, ‖P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)) j‖ ≤ M_u := fun j => by
      have h1 := Complex.norm_le_abs_re_add_abs_im (P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)) j)
      rw [partPt_re] at h1
      have h2 : |uFull (eDim.symm (P.locate j).1)| ≤ ∑ q : Fin (m + 1), |uFull q| :=
        Finset.single_le_sum (f := fun q : Fin (m + 1) => |uFull q|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ (eDim.symm (P.locate j).1))
      dsimp only [M_u]
      linarith [him_j j]
    have hphi_u : ‖yangPhiPoly a x (P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)))
        (chamberFT Ψ (P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)))) τ‖ ≤
        C_pw * C_FT * C_poly * ∏ q : Fin (m + 1), (1 + uFull q ^ 2) ^ D := by
      let z_u := P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q))
      have h1 := (norm_apply_le_stateNorm (yangPhiPoly a x z_u (chamberFT Ψ z_u)) τ).trans
        (stateNorm_yangPhiPoly_le a x hB_nn hM_u_nn him_j hz_u (chamberFT Ψ z_u))
      have h2 : 1 + 2 * M_u + |a| ≤ (1 + (2 * B + |a|)) * 2 ^ (m + 1) * ∏ q : Fin (m + 1), (1 + uFull q ^ 2) := by
        have hrew : 1 + 2 * M_u + |a| = 1 + (2 * B + |a|) + 2 * ∑ q : Fin (m + 1), |uFull q| := by
          dsimp only [M_u]; ring
        rw [hrew]; exact one_add_sum_abs_le_prod (by positivity) uFull
      have h3 : (1 + 2 * M_u + |a|) ^ D ≤ C_poly * ∏ q : Fin (m + 1), (1 + uFull q ^ 2) ^ D := by
        calc (1 + 2 * M_u + |a|) ^ D
            ≤ ((1 + (2 * B + |a|)) * 2 ^ (m + 1) * ∏ q : Fin (m + 1), (1 + uFull q ^ 2)) ^ D :=
              pow_le_pow_left₀ (by positivity) h2 D
          _ = C_poly * ∏ q : Fin (m + 1), (1 + uFull q ^ 2) ^ D := by rw [mul_pow, Finset.prod_pow]
      calc _ ≤ C_pw * (1 + 2 * M_u + |a|) ^ D * stateNorm _ := h1
        _ ≤ C_pw * (C_poly * ∏ q : Fin (m + 1), (1 + uFull q ^ 2) ^ D) * C_FT :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 (by dsimp [C_pw]; positivity)) hFT_u
              (stateNorm_nonneg _) (by dsimp [C_pw, C_poly]; positivity)
        _ = C_pw * C_FT * C_poly * ∏ q : Fin (m + 1), (1 + uFull q ^ 2) ^ D := by ring
    have hg_u : ‖gaussFactor t (P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)))‖ ≤
        C_g * ∏ q : Fin (m + 1), Real.exp (-(t / 2) * uFull q ^ 2) := by
      rw [gaussFactor_norm]
      have hre_ge : ∑ q : Fin (m + 1), uFull q ^ 2 ≤
          ∑ j : Fin N, (P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)) j).re ^ 2 := by
        calc ∑ q : Fin (m + 1), uFull q ^ 2
            = ∑ q : Fin P.blocks.length, (uFull (eDim.symm q)) ^ 2 :=
              Fintype.sum_equiv eDim _ _ (fun q => by simp)
          _ = ∑ q : Fin P.blocks.length, (P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)) (P.head q)).re ^ 2 := by
              refine Finset.sum_congr rfl fun q _ => ?_
              have hql := P.locate_getElem q 0 (List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q.isLt)))
              rw [partPt_re]; dsimp only [head]; rw [hql.1]
          _ = ∑ j ∈ Finset.univ.image P.head, _ := by
              rw [Finset.sum_image (fun q₁ _ q₂ _ h => P.head_injective h)]
          _ ≤ ∑ j : Fin N, _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have him2 : ∑ j : Fin N, (P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)) j).im ^ 2 ≤
          (N : ℝ) * B ^ 2 := by
        calc ∑ j : Fin N, (P.partPt a _ _ j).im ^ 2 ≤ ∑ _j : Fin N, B ^ 2 :=
              Finset.sum_le_sum fun j _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (him_j j) 2
          _ = (N : ℝ) * B ^ 2 := by simp
      have hexp_le : -(t / 2) * ∑ j : Fin N,
            ((P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)) j).re ^ 2 -
              (P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q)) j).im ^ 2) ≤
          (t / 2) * (N : ℝ) * B ^ 2 + ∑ q : Fin (m + 1), (-(t / 2) * uFull q ^ 2) := by
        rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_left hre_ge (by positivity : 0 ≤ t / 2)
        have h2 := mul_le_mul_of_nonneg_left him2 (by positivity : 0 ≤ t / 2)
        linarith
      calc Real.exp _ ≤ Real.exp ((t / 2) * (N : ℝ) * B ^ 2 + ∑ q : Fin (m + 1), (-(t / 2) * uFull q ^ 2)) :=
            Real.exp_le_exp.mpr hexp_le
        _ = C_g * ∏ q : Fin (m + 1), Real.exp (-(t / 2) * uFull q ^ 2) := by rw [Real.exp_add, Real.exp_sum]
    have habs : (∏ q : Fin (m + 1), Real.exp (-(t / 2) * uFull q ^ 2)) *
        (∏ q : Fin (m + 1), (1 + uFull q ^ 2) ^ D) ≤ C_abs * ∏ q : Fin (m + 1), (1 + uFull q ^ 2)⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      calc ∏ q : Fin (m + 1), (Real.exp (-(t / 2) * uFull q ^ 2) * (1 + uFull q ^ 2) ^ D)
          ≤ ∏ q : Fin (m + 1), ((2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / (t / 2) ^ (D + 1))) *
              (1 + uFull q ^ 2)⁻¹) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun q _ => by
              rw [mul_comm]; exact pow_one_add_sq_mul_exp_neg_le (half_pos ht) D (uFull q)
        _ = C_abs * ∏ q : Fin (m + 1), (1 + uFull q ^ 2)⁻¹ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_split : ∏ q : Fin (m + 1), (1 + uFull q ^ 2)⁻¹ =
        (∏ r : Fin m, (1 + k_rest r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
      rw [Fin.prod_univ_succAbove _ qk', mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => by simp [uFull, Fin.insertNth_apply_succAbove]
      · simp [uFull, Fin.insertNth_apply_same]
    rw [div_eq_mul_inv]
    let z_u := P.partPt a (Function.update (stageHeight a ε k P) qk y) (fun q => uFull (eDim.symm q))
    have hnum_le : ‖gaussFactor t z_u‖ * ‖yangPhiPoly a x z_u (chamberFT Ψ z_u) τ‖ ≤
        (C_g * C_pw * C_FT * C_poly * C_abs) * (∏ r : Fin m, (1 + k_rest r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
      calc ‖gaussFactor t z_u‖ * ‖yangPhiPoly a x z_u (chamberFT Ψ z_u) τ‖
          ≤ (C_g * ∏ q : Fin (m + 1), Real.exp (-(t / 2) * uFull q ^ 2)) *
            (C_pw * C_FT * C_poly * ∏ q : Fin (m + 1), (1 + uFull q ^ 2) ^ D) :=
            mul_le_mul hg_u hphi_u (norm_nonneg _) (by positivity)
        _ = (C_g * C_pw * C_FT * C_poly) *
            ((∏ q : Fin (m + 1), Real.exp (-(t / 2) * uFull q ^ 2)) *
              (∏ q : Fin (m + 1), (1 + uFull q ^ 2) ^ D)) := by ring
        _ ≤ (C_g * C_pw * C_FT * C_poly) * (C_abs * ∏ q : Fin (m + 1), (1 + uFull q ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left habs (by dsimp [C_g, C_pw, C_FT, C_poly]; positivity)
        _ = (C_g * C_pw * C_FT * C_poly * C_abs) * (∏ r : Fin m, (1 + k_rest r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
            rw [hprod_split]; ring
    rw [hz_eq] at hden_inv
    calc ‖gaussFactor t z_u‖ * ‖yangPhiPoly a x z_u (chamberFT Ψ z_u) τ‖ *
          ‖∏ p ∈ otherEdges, yangDen a (z_u p.1 - z_u p.2)‖⁻¹
        ≤ ((C_g * C_pw * C_FT * C_poly * C_abs) * (∏ r : Fin m, (1 + k_rest r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹) * C_den :=
          mul_le_mul hnum_le hden_inv (inv_nonneg.mpr (norm_nonneg _))
            (by dsimp [C_g, C_pw, C_FT, C_poly, C_abs]; positivity)
      _ = G k_rest * (1 + u ^ 2)⁻¹ := by dsimp only [G, C_strip]; ring
  -- Integrability of both boundary lines `y₁, y₂` (via `partIntegral_integrable_and_bound`)!
  have hsep_line : ∀ y : ℝ, y = y₁ ∨ y = y₂ →
      ∀ p ∈ upperPairs N \ P.intraEdges,
        δ ≤ |(Function.update (stageHeight a ε k P) qk y (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
              (Function.update (stageHeight a ε k P) qk y (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a| := by
    intro y hy_eq p hp
    by_cases hp2 : p.2 = kf
    · have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      rw [hp2] at hp_lt
      have hp1_S : p.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_lt⟩
      obtain ⟨hhd_lt, hsh1, hs1_lt, hne1⟩ := hj_done p.1 hp1_S
      have hloc1_ne : (P.locate p.1).1 ≠ qk := fun h => hne1 ((hloc_iff_qk p.1).mp h)
      have hloc2 : (P.locate p.2).1 = qk := by rw [hp2]
      have hs2 : (P.locate p.2).2.val = 0 := by
        have hlen1 : P.blocks[(P.locate p.2).1].length = 1 := by rw [hloc2, hqk_eq]; rfl
        have := (P.locate p.2).2.isLt; omega
      rw [hs2, hloc2, Function.update_self, Function.update_of_ne hloc1_ne, hsh1]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have h1 : epsStep N ε (P.head (P.locate p.1).1) + a * ((P.locate p.1).2.val : ℝ) - y + a =
          (epsStep N ε (P.head (P.locate p.1).1) + a * (((P.locate p.1).2.val : ℝ) + 1)) - y := by ring
      rw [h1]
      have hδ_le_half : δ ≤ a / 2 :=
        (div_le_self hε.le (by linarith)).trans (by linarith)
      rcases hy_eq with rfl | rfl
      · have hpos : a / 2 ≤ epsStep N ε (P.head (P.locate p.1).1) + a * (((P.locate p.1).2.val : ℝ) + 1) - y₁ := by
          dsimp only [y₁]
          have := epsStep_lt hε kf
          have := epsStep_pos hε (P.head (P.locate p.1).1)
          nlinarith [(Nat.cast_nonneg (P.locate p.1).2.val : (0 : ℝ) ≤ _)]
        rw [abs_of_pos (by linarith)]; linarith
      · have hneg : epsStep N ε (P.head (P.locate p.1).1) + a * (((P.locate p.1).2.val : ℝ) + 1) - y₂ ≤ -a / 2 := by
          dsimp only [y₂]
          have h3 : ((P.locate p.1).2.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hs1_lt
          have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          have := epsStep_lt hε (P.head (P.locate p.1).1)
          have := epsStep_pos hε kf
          nlinarith
        rw [abs_of_neg (lt_of_le_of_lt hneg (by linarith only [ha]))]
        exact hδ_le_half.trans (by have := neg_le_neg hneg; simpa [neg_div] using this)
    · rcases hy_eq with rfl | rfl
      · exact stage_nonpole_im_sep ha hε hεa hk P hvalid y₁ le_rfl hy_lt.le p hp hp2
      · exact stage_nonpole_im_sep ha hε hεa hk P hvalid y₂ hy_lt.le le_rfl p hp hp2
  let ePi : (Fin (m + 1) → ℝ) ≃ᵐ (Fin P.blocks.length → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eDim
  have hmp_ePi : MeasurePreserving ePi volume volume :=
    volume_preserving_piCongrLeft eDim
  have hePi_apply : ∀ (u : Fin (m + 1) → ℝ) (q : Fin P.blocks.length), ePi u q = u (eDim.symm q) := by
    intro u q
    conv_lhs => rw [← eDim.apply_symm_apply q]
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) eDim u (eDim.symm q)
  have hint_line : ∀ y : ℝ, y = y₁ ∨ y = y₂ →
      Integrable (fun u : Fin (m + 1) → ℝ =>
        H (qk'.removeNth u) ((u qk' : ℂ) + (y : ℂ) * I) /
          ∏ j ∈ S, (pole (qk'.removeNth u) j - ((u qk' : ℂ) + (y : ℂ) * I))) volume := by
    intro y hy_eq
    have hy12 : y₁ ≤ y ∧ y ≤ y₂ := by rcases hy_eq with rfl | rfl <;> exact ⟨by linarith [hy_lt], by linarith [hy_lt]⟩
    have hintP := (partIntegral_integrable_and_bound ht hδ_pos hB_nn P
      (Function.update (stageHeight a ε k P) qk y) (him_strip_le y hy12.1 hy12.2)
      (hsep_line y hy_eq) hcont hcomp x τ).1
    have hintM := (hmp_ePi.integrable_comp_emb ePi.measurableEmbedding).mpr hintP
    refine hintM.congr (Eventually.of_forall fun u => ?_)
    have h1 := hzOf_eq_partPt u y
    have h2 : (fun q => u (eDim.symm q)) = ePi u := funext fun q => (hePi_apply u q).symm
    rw [h2] at h1
    dsimp only [Function.comp_apply, H]
    rw [div_div, ← hrest_split, h1]
  -- Integrability of each residue term `j ∈ S`!
  have hint_res : ∀ j ∈ S, Integrable (fun k_rest : Fin m → ℝ =>
      H k_rest (pole k_rest j) / ∏ j' ∈ S.erase j, (pole k_rest j' - pole k_rest j)) volume := by
    intro j hj
    have hdom_j : ∀ k_rest : Fin m → ℝ,
        ‖H k_rest (pole k_rest j) / ∏ j' ∈ S.erase j, (pole k_rest j' - pole k_rest j)‖ ≤
          ((min 1 δ) ^ N)⁻¹ * G k_rest := by
      intro k_rest
      rw [norm_div]
      have hH_le : ‖H k_rest (pole k_rest j)‖ ≤ G k_rest := by
        have hre_im : pole k_rest j = ((pole k_rest j).re : ℂ) + ((pole k_rest j).im : ℂ) * I :=
          (Complex.re_add_im _).symm
        rw [hre_im]
        have him := hpole_im k_rest j hj
        have h1 := hbound_H k_rest (pole k_rest j).re (pole k_rest j).im him.1.le him.2.le
        have hinv1 : (1 + (pole k_rest j).re ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [sq_nonneg (pole k_rest j).re])
        exact h1.trans (mul_le_of_le_one_right (hG_nn k_rest) hinv1)
      have hden_ge : (min 1 δ) ^ N ≤ ‖∏ j' ∈ S.erase j, (pole k_rest j' - pole k_rest j)‖ := by
        rw [norm_prod]
        have hmin_pos : 0 < min 1 δ := lt_min zero_lt_one hδ_pos
        have hcard : (S.erase j).card ≤ N := (Finset.card_le_univ _).trans (by simp)
        calc (min 1 δ) ^ N ≤ (min 1 δ) ^ (S.erase j).card :=
              pow_le_pow_of_le_one hmin_pos.le (min_le_left _ _) hcard
          _ = ∏ _j' ∈ S.erase j, min 1 δ := by simp
          _ ≤ ∏ j' ∈ S.erase j, ‖pole k_rest j' - pole k_rest j‖ :=
              Finset.prod_le_prod (fun _ _ => hmin_pos.le) fun j' hj' =>
                (min_le_right _ _).trans ((hpole_sep k_rest j' (Finset.mem_of_mem_erase hj') j hj
                  (Finset.ne_of_mem_erase hj')).trans (Complex.abs_im_le_norm _))
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul (inv_anti₀ (pow_pos (lt_min zero_lt_one hδ_pos) _) hden_ge) hH_le
        (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg (lt_min zero_lt_one hδ_pos).le _))
    have hcont_res : Continuous (fun k_rest : Fin m → ℝ =>
        H k_rest (pole k_rest j) / ∏ j' ∈ S.erase j, (pole k_rest j' - pole k_rest j)) := by
      have hpole_c : ∀ r ∈ S, Continuous fun k_rest : Fin m → ℝ => pole k_rest r := fun r hr => by
        obtain ⟨_, _, _, hne⟩ := hj_done r hr
        have hloc_ne : (P.locate r).1 ≠ qk := fun h => hne ((hloc_iff_qk r).mp h)
        have hne' : eDim.symm (P.locate r).1 ≠ qk' := fun h => hloc_ne (eDim.symm.injective h)
        obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne'
        have heq : (fun k_rest : Fin m → ℝ => pole k_rest r) =
            fun k_rest => (k_rest r' : ℂ) +
              ((stageHeight a ε k P (P.locate r).1 + a * ((P.locate r).2.val : ℝ)) : ℂ) * I +
              Complex.I * (a : ℂ) := by
          funext k_rest
          simp [pole, zOf, if_neg hne, partPt, embedU, ← hr', Fin.insertNth_apply_succAbove]
        rw [heq]
        exact ((Complex.continuous_ofReal.comp (continuous_apply r')).add continuous_const).add continuous_const
      have hz_c : Continuous fun k_rest : Fin m → ℝ => zOf k_rest (pole k_rest j) := by
        refine continuous_pi fun u => ?_
        dsimp only [zOf]
        by_cases hu : u = kf
        · simp only [if_pos hu]; exact hpole_c j hj
        · simp only [if_neg hu]
          have hloc_ne : (P.locate u).1 ≠ qk := fun h => hu ((hloc_iff_qk u).mp h)
          have hne' : eDim.symm (P.locate u).1 ≠ qk' := fun h => hloc_ne (eDim.symm.injective h)
          obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne'
          have heq : (fun k_rest : Fin m → ℝ => P.partPt a (stageHeight a ε k P) (embedU k_rest 0) u) =
              fun k_rest => (k_rest r' : ℂ) +
                ((stageHeight a ε k P (P.locate u).1 + a * ((P.locate u).2.val : ℝ)) : ℂ) * I := by
            funext k_rest; simp [partPt, embedU, ← hr', Fin.insertNth_apply_succAbove]
          rw [heq]
          exact (Complex.continuous_ofReal.comp (continuous_apply r')).add continuous_const
      refine Continuous.div (Continuous.div (Continuous.mul ?_ ?_) ?_ ?_) ?_ ?_
      · unfold gaussFactor
        exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun u _ => ((continuous_apply u).comp hz_c).pow 2))
      · have hexp : ∀ k_rest, yangPhiPoly a x (zOf k_rest (pole k_rest j))
            (chamberFT Ψ (zOf k_rest (pole k_rest j))) τ =
            ∑ σ : PermN N, chamberFT Ψ (zOf k_rest (pole k_rest j)) σ *
              yangPhiPoly a x (zOf k_rest (pole k_rest j)) (Pi.single σ 1) τ := by
          intro k_rest
          let v := chamberFT Ψ (zOf k_rest (pole k_rest j))
          have hv : v = ∑ σ : PermN N, v σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
            funext ρ; simp [Finset.sum_apply, Pi.single_apply]
          change yangPhiPoly a x _ v τ = _
          rw [hv, map_sum]; simp [Finset.sum_apply, v]
        simp_rw [hexp]
        refine continuous_finset_sum _ fun σ _ => Continuous.mul ?_ ?_
        · obtain ⟨R', M', _, _, hM_le', hR_supp', _⟩ := chamberFT_bound hcont hcomp
          refine continuous_of_dominated (bound := (Set.univ.pi fun _ : Fin N => Icc (-R') R').indicator
              fun _ => M' * Real.exp (R' * (N : ℝ) * B)) ?_ ?_ ?_ ?_
          · intro k_rest
            exact (Continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
              (continuous_finset_sum _ fun r _ => continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_apply r))))) (hcont σ)).aestronglyMeasurable
          · intro k_rest; refine Eventually.of_forall fun y0 => ?_
            by_cases hy0 : y0 ∈ Set.univ.pi fun _ : Fin N => Icc (-R') R'
            · rw [Set.indicator_of_mem hy0, norm_mul, Complex.norm_exp]
              have hre : (-Complex.I * ∑ r : Fin N, zOf k_rest (pole k_rest j) r * (y0 r : ℂ)).re =
                  ∑ r : Fin N, (zOf k_rest (pole k_rest j) r).im * y0 r := by
                simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
                  neg_neg, Complex.im_sum, mul_im, ofReal_im, mul_zero, ofReal_re, add_zero, zero_add]
              rw [hre]
              have him_le' : ∀ r : Fin N, |(zOf k_rest (pole k_rest j) r).im| ≤ B := fun r => by
                have himj := hpole_im k_rest j hj
                have hz_rew := hzOf_eq_partPt (qk'.insertNth (α := fun _ => ℝ) (pole k_rest j).re k_rest) (pole k_rest j).im
                have hrm : qk'.removeNth (qk'.insertNth (α := fun _ => ℝ) (pole k_rest j).re k_rest) = k_rest := by
                  funext s; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]
                have hself : qk'.insertNth (α := fun _ => ℝ) (pole k_rest j).re k_rest qk' = (pole k_rest j).re := by
                  simp [Fin.insertNth_apply_same]
                rw [hrm, hself, Complex.re_add_im] at hz_rew
                rw [hz_rew, partPt_im]
                exact him_strip_le (pole k_rest j).im himj.1.le himj.2.le r
              have hsum : ∑ r : Fin N, (zOf k_rest (pole k_rest j) r).im * y0 r ≤ R' * (N : ℝ) * B := by
                calc ∑ r : Fin N, _ ≤ ∑ _r : Fin N, R' * B := Finset.sum_le_sum fun r _ => by
                      have hr1 : |y0 r| ≤ R' := abs_le.mpr (hy0 r (Set.mem_univ r))
                      calc _ ≤ |(zOf k_rest (pole k_rest j) r).im * y0 r| := le_abs_self _
                        _ = |(zOf k_rest (pole k_rest j) r).im| * |y0 r| := abs_mul _ _
                        _ ≤ B * R' := mul_le_mul (him_le' r) hr1 (abs_nonneg _) hB_nn
                        _ = R' * B := mul_comm _ _
                  _ = R' * (N : ℝ) * B := by simp; ring
              have hM' : ‖Ψ y0 σ‖ ≤ M' := hM_le' y0 (fun r => abs_le.mpr (hy0 r (Set.mem_univ r))) σ
              calc Real.exp _ * ‖Ψ y0 σ‖ ≤ Real.exp (R' * (N : ℝ) * B) * M' :=
                    mul_le_mul (Real.exp_le_exp.mpr hsum) hM' (norm_nonneg _) (Real.exp_pos _).le
                _ = M' * Real.exp (R' * (N : ℝ) * B) := mul_comm _ _
            · rw [Set.indicator_of_not_mem hy0]
              have hψ0 : Ψ y0 σ = 0 := by
                by_cases h0 : Ψ y0 σ = 0; · exact h0
                · exfalso; exact hy0 fun r _ => abs_le.mp (hR_supp' y0 σ h0 r)
              simp [hψ0]
          · have hvol_fin : volume (Set.univ.pi fun _ : Fin N => Icc (-R') R') < ⊤ := by
              rw [MeasureTheory.volume_pi, Measure.pi_pi]
              exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
            exact ((integrableOn_const.mpr (Or.inr hvol_fin)).integrable_indicator
              (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).restrict
          · refine Eventually.of_forall fun y0 => Continuous.mul (Complex.continuous_exp.comp
              (continuous_const.mul (continuous_finset_sum _ fun r _ =>
                ((continuous_apply r).comp hz_c).mul continuous_const))) continuous_const
        · exact (yangPhiPoly_differentiable a x (Pi.single σ 1) τ).continuous.comp hz_c
      · exact continuous_finset_prod _ fun p _ =>
          (((continuous_apply p.1).comp hz_c).sub ((continuous_apply p.2).comp hz_c)).add continuous_const
      · intro k_rest
        rw [Finset.prod_ne_zero_iff]
        intro p hp h0
        have him := hpole_im k_rest j hj
        have hs := hother_sep k_rest (pole k_rest j) (hU0_strip ⟨him.1.le, him.2.le⟩) p hp
        rw [h0, zero_im, abs_zero] at hs; linarith
      · exact continuous_finset_prod _ fun j' hj' =>
          (hpole_c j' (Finset.mem_of_mem_erase hj')).sub (hpole_c j hj)
      · intro k_rest
        rw [Finset.prod_ne_zero_iff]
        intro j' hj' h0
        have hs := hpole_sep k_rest j' (Finset.mem_of_mem_erase hj') j hj (Finset.ne_of_mem_erase hj')
        rw [h0, zero_im, abs_zero] at hs; linarith
    have hint_G : Integrable (fun k_rest : Fin m → ℝ => ((min 1 δ) ^ N)⁻¹ * G k_rest) volume :=
      ((Integrable.fintype_prod (f := fun _ : Fin m => fun u : ℝ => (1 + u ^ 2)⁻¹)
        fun _ => ContourShift1D.integrable_inv_one_add_sq).const_mul C_strip).const_mul _
    exact hint_G.mono' hcont_res.aestronglyMeasurable (Eventually.of_forall hdom_j)
  -- Apply `integral_shift_coord_poles`!
  have hshift := integral_shift_coord_poles qk' hy_lt S pole hpole_im hpole_inj
    (fun _ => hU0_open) (fun _ => hU0_strip) hH_diff hG_nn hbound_H
    (hint_line y₁ (Or.inl rfl)) (hint_line y₂ (Or.inr rfl)) hint_res
  -- Rewrite LHS and first RHS term back to `partIntegral` on `P`!
  have hpart_rew : ∀ y : ℝ,
      P.partIntegral a t (Function.update (stageHeight a ε k P) qk y) Ψ x τ =
        ∫ u : Fin (m + 1) → ℝ,
          H (qk'.removeNth u) ((u qk' : ℂ) + (y : ℂ) * I) /
            ∏ j ∈ S, (pole (qk'.removeNth u) j - ((u qk' : ℂ) + (y : ℂ) * I)) := by
    intro y
    unfold partIntegral
    rw [← hmp_ePi.integral_comp' (g := fun u : Fin P.blocks.length → ℝ =>
      gaussFactor t (P.partPt a (Function.update (stageHeight a ε k P) qk y) u) *
        yangPhiPoly a x (P.partPt a (Function.update (stageHeight a ε k P) qk y) u)
          (chamberFT Ψ (P.partPt a (Function.update (stageHeight a ε k P) qk y) u)) τ /
        P.restDen a (P.partPt a (Function.update (stageHeight a ε k P) qk y) u))]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have h1 := hzOf_eq_partPt u y
    have h2 : (fun q => u (eDim.symm q)) = ePi u := funext fun q => (hePi_apply u q).symm
    rw [h2] at h1
    dsimp only [H]
    rw [div_div, ← hrest_split, h1]
  -- Now evaluate every residue term `j ∈ S`:
  -- (a) If `j` is NOT the last element of its block `P.blocks[(P.locate j).1]`, then `z_kf = z_{next(j)}`
  --     so `yangPhiPoly = 0` by `yangPhiPoly_eq_zero_of_eq`, hence the integral is `0`!
  -- (b) If `j` IS the last element of its done block `q₀ = (P.locate j).1`, then the residue integral
  --     equals `partIntegral` on `mergeSingleton P hvalid hk q₀ hq₀`!
  let doneBlocks : Finset (Fin P.blocks.length) :=
    Finset.univ.filter fun q => ∀ j ∈ P.blocks[q], j.val < k
  have hres_zero_nonlast : ∀ j ∈ S,
      (P.locate j).2.val + 1 < P.blocks[(P.locate j).1].length →
      (∫ k_rest : Fin m → ℝ,
        H k_rest (pole k_rest j) / ∏ j' ∈ S.erase j, (pole k_rest j' - pole k_rest j)) = 0 := by
    intro j hj hnotlast
    refine integral_eq_zero_of_ae (Eventually.of_forall fun k_rest => ?_)
    let q₀ := (P.locate j).1
    let s₁ : Fin P.blocks[q₀].length := ⟨(P.locate j).2.val + 1, hnotlast⟩
    let j_next : Fin N := P.blocks[q₀][s₁]
    have hnext_ne_kf : j_next ≠ kf := by
      have hdone : ∀ v ∈ P.blocks[q₀], v.val < k := by
        rcases hvalid q₀ with h1 | ⟨u, huk, hu⟩
        · exact h1
        · exfalso
          have hmem : j ∈ P.blocks[q₀] := by rw [← P.getElem_locate j]; exact List.getElem_mem _
          have hj_lt := (Finset.mem_filter.mp hj).2
          rw [hu, List.mem_singleton] at hmem; rw [hmem] at hj_lt; omega
      have := hdone j_next (List.getElem_mem s₁.isLt)
      intro heq; rw [heq] at this; exact lt_irrefl _ this
    have hz_eq : zOf k_rest (pole k_rest j) kf = zOf k_rest (pole k_rest j) j_next := by
      obtain ⟨_, _, _, hj_ne⟩ := hj_done j hj
      simp only [zOf, if_pos rfl, if_neg hnext_ne_kf, pole, if_neg hj_ne]
      have h1 := P.partPt_getElem a (stageHeight a ε k P) (embedU k_rest 0) q₀ s₁.val s₁.isLt
      have h2 : P.partPt a (stageHeight a ε k P) (embedU k_rest 0) j =
          (embedU k_rest 0 q₀ : ℂ) +
            ((stageHeight a ε k P q₀ + a * ((P.locate j).2.val : ℝ)) : ℂ) * Complex.I := rfl
      change P.partPt a (stageHeight a ε k P) (embedU k_rest 0) j + Complex.I * (a : ℂ) =
        P.partPt a (stageHeight a ε k P) (embedU k_rest 0) (P.blocks[q₀][s₁.val]'s₁.isLt)
      rw [h1, h2]
      dsimp only [s₁]
      push_cast; ring
    have hphi0 := yangPhiPoly_eq_zero_of_eq (ne_of_gt ha) x hnext_ne_kf.symm hz_eq
    dsimp only [H]
    rw [hphi0]
    simp
  have hres_eq_merge : ∀ (q₀ : Fin P.blocks.length) (hq₀ : ∀ j ∈ P.blocks[q₀], j.val < k),
      let j_last : Fin N := P.blocks[q₀][P.blocks[q₀].length - 1]'(by
        have hpos : 0 < P.blocks[q₀].length :=
          List.length_pos_of_ne_nil (P.nonempty P.blocks[q₀] (List.getElem_mem q₀.isLt))
        omega)
      (∫ k_rest : Fin m → ℝ,
        H k_rest (pole k_rest j_last) / ∏ j' ∈ S.erase j_last, (pole k_rest j' - pole k_rest j_last)) =
      (mergeSingleton P hvalid hk q₀ hq₀).partIntegral a t
        (stageHeight a ε (k + 1) (mergeSingleton P hvalid hk q₀ hq₀)) Ψ x τ := by
    intro q₀ hq₀ j_last
    let P' := mergeSingleton P hvalid hk q₀ hq₀
    have hlen' : P'.blocks.length = m := by
      have h1 : P'.blocks.length + 1 = P.blocks.length := mergeSingleton_length P hvalid hk q₀ hq₀
      omega
    let e' : Fin m ≃ Fin P'.blocks.length := finCongr hlen'.symm
    let ePi' : (Fin m → ℝ) ≃ᵐ (Fin P'.blocks.length → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) e'
    have hmp' : MeasurePreserving ePi' volume volume :=
      volume_preserving_piCongrLeft e'
    unfold partIntegral
    rw [← hmp'.integral_comp' (g := fun u : Fin P'.blocks.length → ℝ =>
      gaussFactor t (P'.partPt a (stageHeight a ε (k + 1) P') u) *
        yangPhiPoly a x (P'.partPt a (stageHeight a ε (k + 1) P') u)
          (chamberFT Ψ (P'.partPt a (stageHeight a ε (k + 1) P') u)) τ /
        P'.restDen a (P'.partPt a (stageHeight a ε (k + 1) P') u))]
    refine integral_congr_ae (Eventually.of_forall fun k_rest => ?_)
    have hj_last_S : j_last ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀ j_last (List.getElem_mem _)⟩
    have hj_last_loc : (P.locate j_last).1 = q₀ ∧ (P.locate j_last).2.val = P.blocks[q₀].length - 1 :=
      P.locate_getElem q₀ (P.blocks[q₀].length - 1) (by
        have hpos : 0 < P.blocks[q₀].length :=
          List.length_pos_of_ne_nil (P.nonempty P.blocks[q₀] (List.getElem_mem q₀.isLt))
        omega)
    have hq₀_lt_qk : q₀ < qk := by
      have h1 : (P.head q₀).val < k := hq₀ _ (List.getElem_mem _)
      rcases lt_trichotomy q₀ qk with hlt | rfl | hgt
      · exact hlt
      · rw [hhead_qk] at h1; exact absurd h1 (lt_irrefl _)
      · have h2 : (P.head qk).val < (P.head q₀).val := P.heads_sorted qk q₀ hgt
        rw [hhead_qk] at h2; dsimp [kf] at h2; omega
    -- Relate `P'.blocks[r]` to `P.blocks[orig r]`!
    have hP'_block : ∀ r : Fin P'.blocks.length,
        let orig : Fin P.blocks.length := ⟨if r.val < qk.val then r.val else r.val + 1, by
          have := r.isLt; have := qk.isLt; split_ifs <;> omega⟩
        P'.blocks[r] = if orig = q₀ then P.blocks[q₀] ++ [kf] else P.blocks[orig] := by
      intro r
      dsimp only
      have h1 : P'.blocks[r] = if r.val < qk.val then
          (P.blocks.set q₀.val (P.blocks[q₀] ++ [kf]))[r.val]'(by rw [List.length_set]; have := r.isLt; omega)
        else (P.blocks.set q₀.val (P.blocks[q₀] ++ [kf]))[r.val + 1]'(by rw [List.length_set]; have := r.isLt; omega) := by
        dsimp only [P', mergeSingleton]; exact List.getElem_eraseIdx ..
      rw [h1]
      by_cases h1' : r.val < qk.val
      · rw [if_pos h1']
        by_cases h2' : (⟨if r.val < qk.val then r.val else r.val + 1, by
            have := r.isLt; have := qk.isLt; split_ifs <;> omega⟩ : Fin P.blocks.length) = q₀
        · rw [if_pos h2']
          have heq : r.val = q₀.val := by have := congrArg Fin.val h2'; simpa [h1'] using this
          have hself := List.getElem_set_self (l := P.blocks) (i := q₀.val) (a := P.blocks[q₀] ++ [kf])
            (by rw [List.length_set]; exact q₀.isLt)
          simp only [heq, hself]
        · rw [if_neg h2']
          have hne : q₀.val ≠ r.val := fun hv => h2' (Fin.ext (by simp [h1', hv]))
          simp only [Fin.getElem_fin, List.getElem_set_ne hne, h1', ↓reduceIte]
      · rw [if_neg h1']
        have hnot : ¬ (⟨if r.val < qk.val then r.val else r.val + 1, by
            have := r.isLt; have := qk.isLt; split_ifs <;> omega⟩ : Fin P.blocks.length) = q₀ := by
          intro h3'
          have := congrArg Fin.val h3'
          simp only [if_neg h1'] at this
          have : q₀.val < qk.val := hq₀_lt_qk
          omega
        rw [if_neg hnot]
        have hne : q₀.val ≠ r.val + 1 := fun hv => hnot (Fin.ext (by simp [h1', hv]))
        simp only [Fin.getElem_fin, List.getElem_set_ne hne, h1', ↓reduceIte]
    -- Relate `P'.locate u` to `P.locate u`!
    have hP'_loc_kf : (P'.locate kf).1 = ⟨q₀.val, by have : q₀.val < qk.val := hq₀_lt_qk; have := qk.isLt; omega⟩ ∧
        (P'.locate kf).2.val = P.blocks[q₀].length := by
      let r₀ : Fin P'.blocks.length := ⟨q₀.val, by have : q₀.val < qk.val := hq₀_lt_qk; have := qk.isLt; omega⟩
      have hblk := hP'_block r₀
      dsimp only at hblk
      have hcond : (⟨if r₀.val < qk.val then r₀.val else r₀.val + 1, by
          have := r₀.isLt; have := qk.isLt; split_ifs <;> omega⟩ : Fin P.blocks.length) = q₀ :=
        Fin.ext (by dsimp [r₀]; rw [if_pos (Fin.lt_def.mp hq₀_lt_qk)])
      rw [if_pos hcond] at hblk
      have hlen_r0 : P'.blocks[r₀].length = P.blocks[q₀].length + 1 := by rw [hblk]; simp
      have hget : P'.blocks[r₀][P.blocks[q₀].length]'(by omega) = kf := by
        simp [hblk]
      have hloc := P'.locate_getElem r₀ P.blocks[q₀].length (by omega)
      rwa [hget] at hloc
    have hP'_loc_ne : ∀ (u : Fin N) (hu : u ≠ kf),
        let q := (P.locate u).1
        (P'.locate u).1 = ⟨if q.val < qk.val then q.val else q.val - 1, by
          have hq_ne : q ≠ qk := fun h => hu ((hloc_iff_qk u).mp h)
          have hq_val_ne : q.val ≠ qk.val := fun hv => hq_ne (Fin.ext hv)
          have := q.isLt; have := qk.isLt
          split_ifs <;> omega⟩ ∧
        (P'.locate u).2.val = (P.locate u).2.val := by
      intro u hu
      let q := (P.locate u).1
      have hq_ne : q ≠ qk := fun h => hu ((hloc_iff_qk u).mp h)
      have hq_val_ne : q.val ≠ qk.val := fun hv => hq_ne (Fin.ext hv)
      let r : Fin P'.blocks.length := ⟨if q.val < qk.val then q.val else q.val - 1, by
        have := q.isLt; have := qk.isLt; split_ifs <;> omega⟩
      have horig : (⟨if r.val < qk.val then r.val else r.val + 1, by
          have := r.isLt; have := qk.isLt; split_ifs <;> omega⟩ : Fin P.blocks.length) = q := by
        apply Fin.ext; dsimp only [r]; split_ifs <;> omega
      have hblk := hP'_block r
      dsimp only at hblk
      rw [horig] at hblk
      have hs_lt : (P.locate u).2.val < P'.blocks[r].length := by
        rw [hblk]; split_ifs with hq0
        · rw [List.length_append]
          have h1 : (P.locate u).2.val < P.blocks[q].length := (P.locate u).2.isLt
          rw [hq0] at h1; omega
        · exact (P.locate u).2.isLt
      have hget : P'.blocks[r][(P.locate u).2.val]'hs_lt = u := by
        have h1 : P'.blocks[r][(P.locate u).2.val]'hs_lt = P.blocks[q][(P.locate u).2.val]'(P.locate u).2.isLt := by
          split_ifs at hblk with hq0
          · subst hq0; simp only [hblk]; exact List.getElem_append_left (P.locate u).2.isLt
          · simp only [hblk]
        exact h1.trans (P.getElem_locate u)
      have hloc := P'.locate_getElem r (P.locate u).2.val hs_lt
      rwa [hget] at hloc
    -- Show `P'.head r = P.head (orig r)` and hence `stageHeight a ε (k + 1) P' r = stageHeight a ε k P (orig r)`!
    have hP'_head : ∀ r : Fin P'.blocks.length,
        P'.head r = P.head ⟨if r.val < qk.val then r.val else r.val + 1, by
          have := r.isLt; have := qk.isLt; split_ifs <;> omega⟩ := by
      intro r
      let orig : Fin P.blocks.length := ⟨if r.val < qk.val then r.val else r.val + 1, by
        have := r.isLt; have := qk.isLt; split_ifs <;> omega⟩
      have hblk : P'.blocks[r] = if orig = q₀ then P.blocks[q₀] ++ [kf] else P.blocks[orig] := hP'_block r
      dsimp only [head]
      by_cases hq0 : orig = q₀
      · rw [if_pos hq0] at hblk
        have hne0 : 0 < P.blocks[q₀].length :=
          List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q₀.isLt))
        simp only [hblk, List.getElem_append_left hne0]
        change P.head q₀ = P.head orig; rw [hq0]
      · rw [if_neg hq0] at hblk
        simp only [hblk]; rfl
    have hP'_height : ∀ r : Fin P'.blocks.length,
        stageHeight a ε (k + 1) P' r =
          stageHeight a ε k P ⟨if r.val < qk.val then r.val else r.val + 1, by
            have := r.isLt; have := qk.isLt; split_ifs <;> omega⟩ := by
      intro r
      unfold stageHeight
      rw [hP'_head r]
      let orig : Fin P.blocks.length := ⟨if r.val < qk.val then r.val else r.val + 1, by
        have := r.isLt; have := qk.isLt; split_ifs <;> omega⟩
      have horig_ne : orig ≠ qk := by
        intro h; have := congrArg Fin.val h; dsimp [orig] at this; split_ifs at this <;> omega
      have hne_k : (P.head orig).val ≠ k := by
        intro hv; exact horig_ne (P.head_injective ((Fin.ext hv).trans hhead_qk.symm))
      have hiff : (P.head orig).val < k + 1 ↔ (P.head orig).val < k := by omega
      change (if (P.head orig).val < k + 1 then epsStep N ε (P.head orig)
          else 2 * a * ((P.head orig).val : ℝ) + epsStep N ε (P.head orig)) =
        (if (P.head orig).val < k then epsStep N ε (P.head orig)
          else 2 * a * ((P.head orig).val : ℝ) + epsStep N ε (P.head orig))
      simp only [hiff]
    -- Show `zOf k_rest (pole k_rest j_last) = P'.partPt a (stageHeight a ε (k + 1) P') (ePi' k_rest)`!
    have hz_eq_P' : zOf k_rest (pole k_rest j_last) =
        P'.partPt a (stageHeight a ε (k + 1) P') (ePi' k_rest) := by
      funext u
      have hePi'_val : ∀ r : Fin P'.blocks.length, ePi' k_rest r = k_rest (e'.symm r) := fun r => by
        conv_lhs => rw [← e'.apply_symm_apply r]
        exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e' k_rest (e'.symm r)
      have hembed_val : ∀ (q : Fin P.blocks.length) (hq : q ≠ qk),
          embedU k_rest 0 q = k_rest ⟨if q.val < qk.val then q.val else q.val - 1, by
            have : q.val ≠ qk.val := fun hv => hq (Fin.ext hv)
            have := q.isLt; have := qk.isLt; have := hm_eq
            split_ifs <;> omega⟩ := by
        intro q hq
        let idx : Fin m := ⟨if q.val < qk.val then q.val else q.val - 1, by
          have : q.val ≠ qk.val := fun hv => hq (Fin.ext hv)
          have := q.isLt; have := qk.isLt; have := hm_eq; split_ifs <;> omega⟩
        have hsucc : qk'.succAbove idx = eDim.symm q := by
          apply Fin.ext
          have h1 : (qk'.succAbove idx).val = if idx.val < qk'.val then idx.val else idx.val + 1 := by
            by_cases hlt : idx.castSucc < qk'
            · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, if_pos (by simpa [Fin.lt_def] using hlt)]; rfl
            · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt), if_neg (by simpa [Fin.lt_def] using hlt)]; rfl
          rw [h1]
          have hqk'_v : qk'.val = qk.val := rfl
          have hq'_v : (eDim.symm q).val = q.val := rfl
          rw [hqk'_v, hq'_v]
          dsimp only [idx]
          have : q.val ≠ qk.val := fun hv => hq (Fin.ext hv)
          split_ifs <;> omega
        simp only [embedU, ← hsucc, Fin.insertNth_apply_succAbove]; rfl
      by_cases hu : u = kf
      · subst hu
        obtain ⟨_, _, _, hj_ne⟩ := hj_done j_last hj_last_S
        simp only [zOf, if_pos rfl, pole, if_neg hj_ne, partPt, hP'_loc_kf.2, hP'_loc_kf.1,
          hj_last_loc.2, hj_last_loc.1, hePi'_val]
        have hq0_ne : q₀ ≠ qk := ne_of_lt hq₀_lt_qk
        rw [hembed_val q₀ hq0_ne, hP'_height]
        have hlen_pos : 1 ≤ P.blocks[q₀].length :=
          List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q₀.isLt))
        have hidx_eq : e'.symm ⟨q₀.val, by have : q₀.val < qk.val := hq₀_lt_qk; have := qk.isLt; omega⟩ =
            ⟨if q₀.val < qk.val then q₀.val else q₀.val - 1, by
              have : q₀.val < qk.val := hq₀_lt_qk; have := qk.isLt; split_ifs <;> omega⟩ := by
          apply Fin.ext; simp [e', if_pos hq₀_lt_qk]
        have horig_eq : (⟨if q₀.val < qk.val then q₀.val else q₀.val + 1, by
            have := q₀.isLt; have := qk.isLt; split_ifs <;> omega⟩ : Fin P.blocks.length) = q₀ :=
          Fin.ext (by simp [if_pos hq₀_lt_qk])
        rw [hidx_eq, horig_eq]
        have hsub_cast : ((P.blocks[q₀].length - 1 : ℕ) : ℝ) + 1 = (P.blocks[q₀].length : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hlen_pos
        push_cast [← hsub_cast]; ring
      · obtain ⟨hloc1, hloc2⟩ := hP'_loc_ne u hu
        simp only [zOf, if_neg hu, partPt, hloc2, hloc1, hePi'_val]
        have hq_ne : (P.locate u).1 ≠ qk := fun h => hu ((hloc_iff_qk u).mp h)
        rw [hembed_val (P.locate u).1 hq_ne, hP'_height]
        have hidx_eq : e'.symm ⟨if (P.locate u).1.val < qk.val then (P.locate u).1.val else (P.locate u).1.val - 1, by
              have : (P.locate u).1.val ≠ qk.val := fun hv => hq_ne (Fin.ext hv)
              have := (P.locate u).1.isLt; have := qk.isLt; split_ifs <;> omega⟩ =
            ⟨if (P.locate u).1.val < qk.val then (P.locate u).1.val else (P.locate u).1.val - 1, by
              have : (P.locate u).1.val ≠ qk.val := fun hv => hq_ne (Fin.ext hv)
              have := (P.locate u).1.isLt; have := qk.isLt; split_ifs <;> omega⟩ := by
          apply Fin.ext; simp [e']
        have horig_eq : (⟨if (if (P.locate u).1.val < qk.val then (P.locate u).1.val else (P.locate u).1.val - 1) < qk.val
              then (if (P.locate u).1.val < qk.val then (P.locate u).1.val else (P.locate u).1.val - 1)
              else (if (P.locate u).1.val < qk.val then (P.locate u).1.val else (P.locate u).1.val - 1) + 1, by
              have : (P.locate u).1.val ≠ qk.val := fun hv => hq_ne (Fin.ext hv)
              have := (P.locate u).1.isLt; have := qk.isLt; split_ifs <;> omega⟩ :
            Fin P.blocks.length) = (P.locate u).1 := by
          apply Fin.ext
          dsimp only
          have : (P.locate u).1.val ≠ qk.val := fun hv => hq_ne (Fin.ext hv)
          by_cases hlt : (P.locate u).1.val < qk.val
          · simp only [hlt, ↓reduceIte]
          · simp only [hlt, ↓reduceIte]
            have hge : ¬ ((P.locate u).1.val - 1 < qk.val) := by omega
            rw [if_neg hge]; omega
        rw [hidx_eq, horig_eq]
    -- Show `P'.intraEdges = insert (j_last, kf) P.intraEdges` and hence denominator matches!
    have hintra_eq : P'.intraEdges = insert (j_last, kf) P.intraEdges := by
      classical
      ext ⟨u, v⟩
      simp only [intraEdges, Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨huv_up, hq_eq, hs_eq⟩
        have huv_lt : u < v := (Finset.mem_filter.mp huv_up).2
        by_cases hv : v = kf
        · subst hv
          left
          refine ⟨?_, rfl⟩
          have hu_ne : u ≠ kf := ne_of_lt huv_lt
          obtain ⟨hu1, hu2⟩ := hP'_loc_ne u hu_ne
          rw [hu2, hP'_loc_kf.2] at hs_eq
          rw [hu1, hP'_loc_kf.1] at hq_eq
          have hq_val : (P.locate u).1 = q₀ := by
            have hv' := congrArg Fin.val hq_eq
            dsimp at hv'
            have : q₀.val < qk.val := hq₀_lt_qk
            have hne_u : (P.locate u).1.val ≠ qk.val := fun h => hu_ne ((hloc_iff_qk u).mp (Fin.ext h))
            apply Fin.ext; split_ifs at hv' <;> omega
          have hs_val : (P.locate u).2.val = P.blocks[q₀].length - 1 := by omega
          exact P.eq_of_locate_eq (hq_val.trans hj_last_loc.1.symm) (hs_val.trans hj_last_loc.2.symm)
        · right
          have hu_ne : u ≠ kf := by
            intro hu_eq; subst hu_eq
            obtain ⟨hv1, hv2⟩ := hP'_loc_ne v hv
            rw [hP'_loc_kf.2, hv2] at hs_eq
            rw [hP'_loc_kf.1, hv1] at hq_eq
            have hq_val : (P.locate v).1 = q₀ := by
              have hv' := congrArg Fin.val hq_eq
              dsimp at hv'
              have : q₀.val < qk.val := hq₀_lt_qk
              have hne_v : (P.locate v).1.val ≠ qk.val := fun h => hv ((hloc_iff_qk v).mp (Fin.ext h))
              apply Fin.ext; split_ifs at hv' <;> omega
            have hlen_v : P.blocks[(P.locate v).1].length = P.blocks[q₀].length :=
              congrArg (fun q => P.blocks[q].length) hq_val
            have hv_lt : (P.locate v).2.val < P.blocks[q₀].length := by
              have := (P.locate v).2.isLt; omega
            omega
          obtain ⟨hu1, hu2⟩ := hP'_loc_ne u hu_ne
          obtain ⟨hv1, hv2⟩ := hP'_loc_ne v hv
          rw [hu2, hv2] at hs_eq
          rw [hu1, hv1] at hq_eq
          refine ⟨huv_up, ?_, hs_eq⟩
          have hv' := congrArg Fin.val hq_eq
          dsimp at hv'
          have hne_u : (P.locate u).1.val ≠ qk.val := fun h => hu_ne ((hloc_iff_qk u).mp (Fin.ext h))
          have hne_v : (P.locate v).1.val ≠ qk.val := fun h => hv ((hloc_iff_qk v).mp (Fin.ext h))
          apply Fin.ext; split_ifs at hv' <;> omega
      · rintro (⟨rfl, rfl⟩ | ⟨huv_up, hq_eq, hs_eq⟩)
        · have hj_lt : j_last < kf := Fin.lt_def.mpr (hq₀ j_last (List.getElem_mem _))
          have hj_ne : j_last ≠ kf := ne_of_lt hj_lt
          obtain ⟨h1, h2⟩ := hP'_loc_ne j_last hj_ne
          have hlen_pos : 1 ≤ P.blocks[q₀].length :=
            List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q₀.isLt))
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩, ?_, ?_⟩
          · rw [h1, hP'_loc_kf.1]
            apply Fin.ext; dsimp only
            rw [hj_last_loc.1, if_pos (Fin.lt_def.mp hq₀_lt_qk)]
          · rw [h2, hP'_loc_kf.2, hj_last_loc.2]; omega
        · have hu_ne : u ≠ kf := fun h => by
            subst h
            have hloc1 : (P.locate kf).1 = qk := rfl
            rw [hloc1] at hq_eq
            have hv_kf := (hloc_iff_qk v).mp hq_eq.symm
            rw [hv_kf] at huv_up
            exact lt_irrefl _ (Finset.mem_filter.mp huv_up).2
          have hv_ne : v ≠ kf := fun h => by
            subst h
            have hloc2 : (P.locate kf).1 = qk := rfl
            rw [hloc2] at hq_eq
            have hu_kf := (hloc_iff_qk u).mp hq_eq
            rw [hu_kf] at huv_up
            exact lt_irrefl _ (Finset.mem_filter.mp huv_up).2
          obtain ⟨hu1, hu2⟩ := hP'_loc_ne u hu_ne
          obtain ⟨hv1, hv2⟩ := hP'_loc_ne v hv_ne
          refine ⟨huv_up, ?_, by rw [hu2, hv2, hs_eq]⟩
          rw [hu1, hv1]
          apply Fin.ext; dsimp only; rw [hq_eq]
    have hden_eq : (∏ p ∈ otherEdges, yangDen a (zOf k_rest (pole k_rest j_last) p.1 -
          zOf k_rest (pole k_rest j_last) p.2)) *
        (∏ j' ∈ S.erase j_last, (pole k_rest j' - pole k_rest j_last)) =
        P'.restDen a (zOf k_rest (pole k_rest j_last)) := by
      unfold restDen
      have hset_eq : upperPairs N \ P'.intraEdges = otherEdges ∪ (S.erase j_last).image (fun j' => (j', kf)) := by
        ext p
        simp only [otherEdges, poleEdges, hintra_eq, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_union, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨hp_up, hnot⟩
          push_neg at hnot
          by_cases hp_in : ∃ j' ∈ S, (j', kf) = p
          · right
            obtain ⟨j', hj', rfl⟩ := hp_in
            exact ⟨j', ⟨fun h => hnot.1 (by rw [h]), hj'⟩, rfl⟩
          · left; exact ⟨⟨hp_up, hnot.2⟩, hp_in⟩
        · rintro (⟨⟨hp_up, hnot⟩, hnotp⟩ | ⟨j', ⟨hne, hj'⟩, rfl⟩)
          · refine ⟨hp_up, ?_⟩
            rintro (rfl | hmem)
            · exact hnotp ⟨j_last, hj_last_S, rfl⟩
            · exact hnot hmem
          · have hlt : j' < kf := Fin.lt_def.mpr (Finset.mem_filter.mp hj').2
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
            rintro (heq | hmem)
            · exact hne (congrArg Prod.fst heq)
            · have hloc_eq := (Finset.mem_filter.mp hmem).2.1
              have : (P.locate j').1 = qk := hloc_eq
              have := (hloc_iff_qk j').mp this
              exact ne_of_lt hlt this
      have hdisj : Disjoint otherEdges ((S.erase j_last).image (fun j' => (j', kf))) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hp2
        rw [Finset.mem_erase] at hj'
        exact (Finset.mem_sdiff.mp hp1).2 (Finset.mem_image.mpr ⟨j', hj'.2, heq⟩)
      rw [hset_eq, Finset.prod_union hdisj]
      congr 1
      rw [Finset.prod_image (fun j₁ _ j₂ _ h => congrArg Prod.fst h)]
      refine Finset.prod_congr rfl fun j' hj' => ?_
      obtain ⟨_, _, _, hj'_ne⟩ := hj_done j' (Finset.mem_of_mem_erase hj')
      simp only [yangDen, pole, zOf, if_pos rfl, if_neg hj'_ne]
      ring
    dsimp only [H]
    rw [div_div, hden_eq, hz_eq_P']
  -- Combine everything: sum over `S` collapses to `doneBlocks` via `q₀ ↦ lastElem q₀`!
  let lastElem : ∀ q₀ : Fin P.blocks.length, Fin N := fun q₀ =>
    P.blocks[q₀][P.blocks[q₀].length - 1]'(by
      have hpos : 0 < P.blocks[q₀].length :=
        List.length_pos_of_ne_nil (P.nonempty P.blocks[q₀] (List.getElem_mem q₀.isLt))
      omega)
  let lastSet : Finset (Fin N) := doneBlocks.image lastElem
  have hlast_sub : lastSet ⊆ S := by
    intro j hj
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq₀).2 _ (List.getElem_mem _)⟩
  have hsum_collapse :
      (∑ j ∈ S, ∫ k_rest : Fin m → ℝ,
        H k_rest (pole k_rest j) / ∏ j' ∈ S.erase j, (pole k_rest j' - pole k_rest j)) =
      ∑ q₀ ∈ doneBlocks, ∫ k_rest : Fin m → ℝ,
        H k_rest (pole k_rest (lastElem q₀)) /
          ∏ j' ∈ S.erase (lastElem q₀), (pole k_rest j' - pole k_rest (lastElem q₀)) := by
    have h1 : ∑ j ∈ S, (∫ k_rest : Fin m → ℝ,
          H k_rest (pole k_rest j) / ∏ j' ∈ S.erase j, (pole k_rest j' - pole k_rest j)) =
        ∑ j ∈ lastSet, ∫ k_rest : Fin m → ℝ,
          H k_rest (pole k_rest j) / ∏ j' ∈ S.erase j, (pole k_rest j' - pole k_rest j) := by
      symm
      refine Finset.sum_subset hlast_sub fun j hj hnot => ?_
      refine hres_zero_nonlast j hj (Classical.byContradiction fun hge => ?_)
      have hlast_eq : (P.locate j).2.val = P.blocks[(P.locate j).1].length - 1 := by
        have hlt := (P.locate j).2.isLt; omega
      have hq_done : (P.locate j).1 ∈ doneBlocks := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hvalid (P.locate j).1 with h1 | ⟨u, huk, hu⟩
        · exact h1
        · exfalso
          have hmem : j ∈ P.blocks[(P.locate j).1] := P.mem_locate_block j
          have hj_lt := (Finset.mem_filter.mp hj).2
          rw [hu, List.mem_singleton] at hmem; rw [hmem] at hj_lt; omega
      apply hnot
      refine Finset.mem_image.mpr ⟨(P.locate j).1, hq_done, ?_⟩
      have hpos : 0 < P.blocks[(P.locate j).1].length :=
        List.length_pos_of_ne_nil (P.nonempty P.blocks[(P.locate j).1] (List.getElem_mem (P.locate j).1.isLt))
      have hloc_last := P.locate_getElem (P.locate j).1 (P.blocks[(P.locate j).1].length - 1) (by omega)
      exact P.eq_of_locate_eq hloc_last.1 (hloc_last.2.trans hlast_eq.symm)
    rw [h1]
    refine Finset.sum_image fun q₁ _ q₂ _ heq => ?_
    have hpos1 : 0 < P.blocks[q₁].length :=
      List.length_pos_of_ne_nil (P.nonempty P.blocks[q₁] (List.getElem_mem q₁.isLt))
    have hpos2 : 0 < P.blocks[q₂].length :=
      List.length_pos_of_ne_nil (P.nonempty P.blocks[q₂] (List.getElem_mem q₂.isLt))
    exact (P.pos_unique (q₁ := q₁) (q₂ := q₂)
      (s₁ := ⟨P.blocks[q₁].length - 1, by omega⟩) (s₂ := ⟨P.blocks[q₂].length - 1, by omega⟩) heq).1
  -- Match `stageChildren hk P hvalid`!
  have hchildren_eq : stageChildren hk P hvalid =
      (1, P) :: (doneBlocks.attach.toList.map fun ⟨q₀, hq₀⟩ =>
        (2 * Real.pi * I, mergeSingleton P hvalid hk q₀ (Finset.mem_filter.mp hq₀).2)) := by
    unfold stageChildren; simp [hk0, doneBlocks]
  rw [hchildren_eq]
  simp only [List.map_cons, List.sum_cons, one_mul]
  rw [hh_k_eq, hh_k1_eq, hpart_rew y₂, hpart_rew y₁, hshift, hsum_collapse]
  congr 1
  rw [Finset.mul_sum]
  have hsum_list : ((doneBlocks.attach.toList.map fun ⟨q₀, hq₀⟩ =>
      (2 * Real.pi * I, mergeSingleton P hvalid hk q₀ (Finset.mem_filter.mp hq₀).2)).map fun item =>
      item.1 * item.2.partIntegral a t (stageHeight a ε (k + 1) item.2) Ψ x τ).sum =
      ∑ q₀ ∈ doneBlocks.attach, (2 * Real.pi * I) *
        (mergeSingleton P hvalid hk q₀.1 (Finset.mem_filter.mp q₀.2).2).partIntegral a t
          (stageHeight a ε (k + 1) _) Ψ x τ := by
    rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum_list]
  rw [← Finset.sum_attach doneBlocks]
  refine Finset.sum_congr rfl fun ⟨q₀, hq₀⟩ _ => ?_
  rw [hres_eq_merge q₀ (Finset.mem_filter.mp hq₀).2]

/-- Full BCPS expansion after all `N` stages with a `t, x, τ`-independent combinatorial term list! -/
theorem yangHeatVec_bcps_expansion {N : ℕ} {a ε : ℝ} (ha : 0 < a)
    (hε : 0 < ε) (hεa : 8 * ε < a)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) :
    ∃ terms : List (ℂ × BlockPart N),
      ∀ (t : ℝ), 0 < t → ∀ (x : Fin N → ℝ) (τ : PermN N),
        yangHeatVec a t Ψ x τ =
          (terms.map fun item => item.1 *
            item.2.partIntegral a t (stageHeight a ε N item.2) Ψ x τ).sum := by
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ terms : List (ℂ × BlockPart N),
        (∀ item ∈ terms, StageValid k item.2) ∧
        ∀ (t : ℝ), 0 < t → ∀ (x : Fin N → ℝ) (τ : PermN N),
          yangHeatVec a t Ψ x τ =
            (terms.map fun item => item.1 *
              item.2.partIntegral a t (stageHeight a ε k item.2) Ψ x τ).sum := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[(((2 * Real.pi : ℂ) ^ N)⁻¹, singletonPart N)], ?_, ?_⟩
      · intro item hitem; rw [List.mem_singleton.mp hitem]; exact singletonPart_stageValid N
      · intro t ht x τ
        simp [yangHeatVec_eq_singletonPart ha ht hε hεa hcont hcomp x τ]
    | succ k ih =>
      intro hkN
      obtain ⟨terms, hvalid, heq⟩ := ih (by omega)
      let newTerms : List (ℂ × BlockPart N) :=
        (terms.attach.map fun item =>
          (stageChildren (by omega : k < N) item.1.2 (hvalid item.1 item.2)).map fun s =>
            (item.1.1 * s.1, s.2)).flatten
      refine ⟨newTerms, ?_, ?_⟩
      · intro s hs
        obtain ⟨L, hL, hsL⟩ := List.mem_flatten.mp hs
        obtain ⟨item, _, rfl⟩ := List.mem_map.mp hL
        obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hsL
        exact stageChildren_valid (by omega) item.1.2 (hvalid item.1 item.2) s0 hs0
      · intro t ht x τ
        rw [heq t ht x τ]
        dsimp only [newTerms]
        rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
        have hconv : ∀ (L : List (ℂ × BlockPart N)) (f : ℂ × BlockPart N → ℂ),
            (L.map f).sum = (L.attach.map fun item => f item.1).sum := by
          intro L f; induction L with
          | nil => simp
          | cons hd tl ih => simp [ih]
        rw [hconv terms (fun item => item.1 *
          item.2.partIntegral a t (stageHeight a ε k item.2) Ψ x τ)]
        congr 1
        refine List.map_congr_left fun item _ => ?_
        dsimp only [Function.comp_apply]
        have hmul_sum : ∀ (c : ℂ) (L : List ℂ), c * L.sum = (L.map (c * ·)).sum := by
          intro c L; induction L with
          | nil => simp
          | cons a tl ih => simp [mul_add, ih]
        rw [stage_step ha ht hε hεa (by omega) item.1.2 (hvalid item.1 item.2) hcont hcomp x τ,
          hmul_sum, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun s _ => ?_
        dsimp only [Function.comp_apply]; ring
  obtain ⟨terms, _, heq⟩ := hind N le_rfl
  exact ⟨terms, heq⟩

/-! ### Part 6: `Vphys` vanishing + Dimer re-centering + Final exponential growth bound -/

/-- Any block partition with a block of length `≥ 3` or more than `minorityCount σ₀` dimers
has identically zero `partIntegral` at stage `N` when `Ψ` takes values in `Vphys σ₀`! -/
theorem partIntegral_eq_zero_of_kill {N : ℕ} {σ₀ : Configuration N} {a t ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hεa : 8 * ε < a)
    (P : BlockPart N)
    (hkill : (∃ B ∈ P.blocks, 3 ≤ B.length) ∨
      minorityCount σ₀ < (P.blocks.filter fun B => B.length = 2).length)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (_hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (_hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (hphys : ∀ y, Ψ y ∈ Vphys σ₀)
    (x : Fin N → ℝ) (τ : PermN N) :
    P.partIntegral a t (stageHeight a ε N P) Ψ x τ = 0 := by
  unfold partIntegral
  refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
  let z := P.partPt a (stageHeight a ε N P) u
  have hsh : ∀ q : Fin P.blocks.length, stageHeight a ε N P q = epsStep N ε (P.head q) :=
    fun q => by simp [stageHeight, (P.head q).isLt]
  have hintra : ∀ B ∈ P.blocks, ∀ (i : ℕ) (hi : i + 1 < B.length),
      yangDen a (z B[i] - z B[i + 1]) = 0 := by
    intro B hB i hi
    obtain ⟨q_nat, hq_lt, rfl⟩ := List.getElem_of_mem hB
    let q : Fin P.blocks.length := ⟨q_nat, hq_lt⟩
    have hi1 : i < P.blocks[q].length := by change i < P.blocks[q_nat].length; omega
    have hi2 : i + 1 < P.blocks[q].length := hi
    have h1 := P.partPt_getElem a (stageHeight a ε N P) u q i hi1
    have h2 := P.partPt_getElem a (stageHeight a ε N P) u q (i + 1) hi2
    change yangDen a (P.partPt a (stageHeight a ε N P) u (P.blocks[q][i]'hi1) -
      P.partPt a (stageHeight a ε N P) u (P.blocks[q][i + 1]'hi2)) = 0
    rw [h1, h2]
    unfold yangDen; push_cast; ring
  have hinter : ∀ (q₁ q₂ : Fin P.blocks.length), q₁ ≠ q₂ →
      ∀ b₁ ∈ P.blocks[q₁], ∀ b₂ ∈ P.blocks[q₂], yangDen a (z b₁ - z b₂) ≠ 0 := by
    intro q₁ q₂ hqne b₁ hb₁ b₂ hb₂ h0
    obtain ⟨s₁, hs₁, rfl⟩ := List.getElem_of_mem hb₁
    obtain ⟨s₂, hs₂, rfl⟩ := List.getElem_of_mem hb₂
    have h1 := P.partPt_getElem a (stageHeight a ε N P) u q₁ s₁ hs₁
    have h2 := P.partPt_getElem a (stageHeight a ε N P) u q₂ s₂ hs₂
    have him := congrArg Complex.im h0
    change (yangDen a (P.partPt a (stageHeight a ε N P) u (P.blocks[q₁][s₁]'hs₁) -
      P.partPt a (stageHeight a ε N P) u (P.blocks[q₂][s₂]'hs₂))).im = 0 at him
    rw [h1, h2, hsh q₁, hsh q₂] at him
    simp only [yangDen, add_im, sub_im, mul_im, add_re, mul_re, ofReal_re, ofReal_im,
      natCast_re, natCast_im, I_re, I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero,
      zero_add, sub_zero] at him
    have hhd_ne : P.head q₁ ≠ P.head q₂ := fun h => hqne (P.head_injective h)
    have hgap := epsStep_abs_sub_ge hε hhd_ne
    have hlt_eps := epsStep_abs_sub_lt hε (P.head q₁) (P.head q₂)
    let d_int : ℤ := (s₁ : ℤ) - (s₂ : ℤ) + 1
    have him' : (epsStep N ε (P.head q₁) - epsStep N ε (P.head q₂)) + a * (d_int : ℝ) = 0 := by
      dsimp only [d_int]; push_cast; linarith [him]
    have hpos : 0 < ε / ((N : ℝ) + 1) := by positivity
    by_cases hd0 : d_int = 0
    · simp only [hd0, Int.cast_zero, mul_zero, add_zero] at him'
      rw [him', abs_zero] at hgap; linarith
    · have hd1 : (1 : ℝ) ≤ |(d_int : ℝ)| := by
        have : (1 : ℤ) ≤ |d_int| := Int.one_le_abs hd0; exact_mod_cast this
      have ha_big : a ≤ |a * (d_int : ℝ)| := by rw [abs_mul, abs_of_pos ha]; nlinarith
      have htri := abs_sub_abs_le_abs_add' (a * (d_int : ℝ))
        (epsStep N ε (P.head q₁) - epsStep N ε (P.head q₂))
      rw [add_comm, him', abs_zero] at htri
      linarith
  have hvan := yangPhiPoly_Vphys_vanish_of_block_partition a x P.blocks P.nonempty P.sorted
    P.flat_nodup P.flat_len hintra hinter hkill (chamberFT_mem_Vphys hphys z)
  change gaussFactor t z * yangPhiPoly a x z (chamberFT Ψ z) τ / P.restDen a z = 0
  rw [hvan]; simp

/-- Re-centered dimer heights after shifting the first `m` blocks:
dimers with `q < m` sit at `-(a/2) + epsStep (head q)`; all other blocks sit at `epsStep (head q)`. -/
noncomputable def dimerHeight {N : ℕ} (a ε : ℝ) (P : BlockPart N) (m : ℕ)
    (q : Fin P.blocks.length) : ℝ :=
  if P.blocks[q].length = 2 ∧ q.val < m then -(a / 2) + epsStep N ε (P.head q)
  else epsStep N ε (P.head q)

set_option maxHeartbeats 800000 in
/-- Separation lemma for dimer re-centering (both during step `m` and on the final contour `m = P.blocks.length`):
when all blocks of `P` have length `≤ 2`, shifting dimer `m = [j₁, j₂]` across `y ∈ [-a/2 + epsStep j₁, epsStep j₁]`
never hits any pole EXCEPT singletons `[l]` (`l < j₁`) via `(l, j₂)`! -/
theorem dimer_nonpole_im_sep {N : ℕ} {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεa : 8 * ε < a)
    (P : BlockPart N) (hlen2 : ∀ B ∈ P.blocks, B.length ≤ 2)
    (m : ℕ) (hm : m < P.blocks.length) (hdim_m : P.blocks[m].length = 2)
    (y : ℝ)
    (hy1 : -(a / 2) + epsStep N ε (P.head ⟨m, hm⟩) ≤ y)
    (hy2 : y ≤ epsStep N ε (P.head ⟨m, hm⟩)) :
    let qm : Fin P.blocks.length := ⟨m, hm⟩
    let j₂ : Fin N := P.blocks[qm][1]'(by rw [show P.blocks[qm].length = 2 from hdim_m]; omega)
    let h' := Function.update (dimerHeight a ε P m) qm y
    ∀ p ∈ upperPairs N \ P.intraEdges,
      ¬ (p.2 = j₂ ∧ (P.locate p.1).1 < qm ∧ P.blocks[(P.locate p.1).1].length = 1) →
      ε / ((N : ℝ) + 1) ≤
        |(h' (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
          (h' (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a| := by
  intro qm j₂ h' p hp hnot_pole
  have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have hp_not_intra : p ∉ P.intraEdges := (Finset.mem_sdiff.mp hp).2
  let q₁ := (P.locate p.1).1
  let s₁ := (P.locate p.1).2.val
  let q₂ := (P.locate p.2).1
  let s₂ := (P.locate p.2).2.val
  have hs1_le1 : s₁ ≤ 1 := by
    have h1 : s₁ < P.blocks[q₁].length := (P.locate p.1).2.isLt
    have h2 : P.blocks[q₁].length ≤ 2 := hlen2 P.blocks[q₁] (List.getElem_mem q₁.isLt)
    omega
  have hs2_le1 : s₂ ≤ 1 := by
    have h1 : s₂ < P.blocks[q₂].length := (P.locate p.2).2.isLt
    have h2 : P.blocks[q₂].length ≤ 2 := hlen2 P.blocks[q₂] (List.getElem_mem q₂.isLt)
    omega
  -- `q₁ ≠ q₂` because every block has length `≤ 2` and `p ∉ P.intraEdges`!
  have hq_ne : q₁ ≠ q₂ := by
    intro hsame
    have hlt_s : s₁ < s₂ := by
      rcases lt_or_ge s₁ s₂ with hlt | hge
      · exact hlt
      · exfalso
        by_cases heq : s₁ = s₂
        · exact ne_of_lt hp_lt (P.eq_of_locate_eq hsame heq)
        · exact lt_asymm hp_lt (P.lt_of_same_block_pos_lt hsame.symm (by omega))
    have hs_eq : s₁ + 1 = s₂ := by omega
    exact hp_not_intra (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hsame, hs_eq⟩)
  have hhd_ne : P.head q₁ ≠ P.head q₂ := fun h => hq_ne (P.head_injective h)
  have hgap := epsStep_abs_sub_ge hε hhd_ne
  have hlt_eps := epsStep_abs_sub_lt hε (P.head q₁) (P.head q₂)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hδ_le_eps : ε / ((N : ℝ) + 1) ≤ ε := div_le_self hε.le (by linarith)
  have hδ_pos : 0 < ε / ((N : ℝ) + 1) := by positivity
  -- Helper: any multiple `c * a + (epsStep₁ - epsStep₂)` with `|c| ≥ 1/2` has `|·| ≥ a/2 - ε > ε ≥ δ`!
  have hhalf_a : ∀ (x c : ℝ), |x| < ε → (1 / 2 : ℝ) ≤ |c| → ε / ((N : ℝ) + 1) ≤ |x + c * a| := by
    intro x c hx hc
    have hca : a / 2 ≤ |c * a| := by rw [abs_mul, abs_of_pos ha]; nlinarith
    have htri := abs_sub_abs_le_abs_add' (c * a) x
    rw [add_comm] at htri
    linarith
  change ε / ((N : ℝ) + 1) ≤ |(h' q₁ + a * (s₁ : ℝ)) - (h' q₂ + a * (s₂ : ℝ)) + a|
  -- Case split on whether `q₁ = qm`, `q₂ = qm`, or neither!
  by_cases h1m : q₁ = qm
  · -- `q₁ = qm`, `q₂ ≠ qm`!
    have h2m : q₂ ≠ qm := h1m ▸ hq_ne.symm
    have hh1 : h' q₁ = y := by dsimp only [h']; rw [h1m, Function.update_self]
    have hh2 : h' q₂ = dimerHeight a ε P m q₂ := by dsimp only [h']; rw [Function.update_of_ne h2m]
    rw [hh1, hh2]
    unfold dimerHeight
    split_ifs with hdim2
    · -- `q₂ < qm` is an ALREADY shifted dimer (`Im h₂ = -a/2 + epsStep (head q₂)`), so `head q₂ < head q₁`!
      have hq2_lt_q1 : q₂ < q₁ := by rw [h1m]; exact Fin.lt_def.mpr hdim2.2
      have hhd_lt : P.head q₂ < P.head q₁ := P.heads_sorted q₂ q₁ hq2_lt_q1
      have hgap_pos : ε / ((N : ℝ) + 1) ≤ epsStep N ε (P.head q₁) - epsStep N ε (P.head q₂) :=
        epsStep_gap hε hhd_lt
      have hy1' : -(a / 2) + epsStep N ε (P.head q₁) ≤ y := by rwa [h1m]
      have hy2' : y ≤ epsStep N ε (P.head q₁) := by rwa [h1m]
      -- `s₁, s₂ ∈ {0, 1}`: `(y + a*s₁) - (-a/2 + epsStep q₂ + a*s₂) + a = (y + a/2 - epsStep q₂) + a*(s₁ - s₂ + 1)`
      -- Since `y + a/2 - epsStep q₂ ≥ epsStep q₁ - epsStep q₂ ≥ δ > 0`, and `s₁ - s₂ + 1 ≥ 0` ALWAYS!!
      have hbase_ge : ε / ((N : ℝ) + 1) ≤ y + a / 2 - epsStep N ε (P.head q₂) := by linarith
      have hs_ge0 : (0 : ℝ) ≤ ((s₁ : ℝ) - (s₂ : ℝ) + 1) := by
        have h1 : s₁ = 0 ∨ s₁ = 1 := by omega
        have h2 : s₂ = 0 ∨ s₂ = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
      have hpos : ε / ((N : ℝ) + 1) ≤
          (y + a * (s₁ : ℝ)) - (-(a / 2) + epsStep N ε (P.head q₂) + a * (s₂ : ℝ)) + a := by nlinarith
      rw [abs_of_pos (by linarith)]; exact hpos
    · -- `q₂` is NOT an already-shifted dimer (`h₂ = epsStep (head q₂)`):
      -- Either `q₂ > qm` (head q₁ < head q₂, `s₂ ∈ {0, 1}`), OR `q₂ < qm` is a SINGLETON (`s₂ = 0`, `head q₂ < head q₁`)!
      have hy1' : -(a / 2) + epsStep N ε (P.head q₁) ≤ y := by rwa [h1m]
      have hy2' : y ≤ epsStep N ε (P.head q₁) := by rwa [h1m]
      by_cases hq2_gt : q₁ < q₂
      · -- `head q₁ < head q₂` (`epsStep q₁ - epsStep q₂ ≤ -δ`)!
        have hhd_lt : P.head q₁ < P.head q₂ := P.heads_sorted q₁ q₂ hq2_gt
        have hgap_neg : epsStep N ε (P.head q₁) - epsStep N ε (P.head q₂) ≤ -(ε / ((N : ℝ) + 1)) := by
          linarith [epsStep_gap hε hhd_lt]
        have hs_cases : (s₁ = 0 ∧ s₂ = 0) ∨ (s₁ = 0 ∧ s₂ = 1) ∨ (s₁ = 1 ∧ s₂ = 0) ∨ (s₁ = 1 ∧ s₂ = 1) := by omega
        rcases hs_cases with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
        · -- `(y) - (epsStep q₂) + a ≥ a/2 + epsStep q₁ - epsStep q₂ > a/2 - ε > δ`!
          rw [hs1, hs2]; simp only [Nat.cast_zero, mul_zero, add_zero]
          have hpos : a / 2 - ε ≤ y - epsStep N ε (P.head q₂) + a := by
            have := epsStep_pos hε (P.head q₁); have := epsStep_lt hε (P.head q₂); linarith
          rw [abs_of_pos (by linarith)]; linarith
        · -- `y - epsStep q₂ ≤ epsStep q₁ - epsStep q₂ ≤ -δ`!
          rw [hs1, hs2]; simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]
          have hneg : y - (epsStep N ε (P.head q₂) + a) + a ≤ -(ε / ((N : ℝ) + 1)) := by linarith
          rw [abs_of_neg (by linarith)]; linarith
        · -- `y + 2a - epsStep q₂ ≥ 3a/2 - ε > δ`!
          rw [hs1, hs2]; simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]
          have hpos : a / 2 - ε ≤ (y + a) - epsStep N ε (P.head q₂) + a := by
            have := epsStep_pos hε (P.head q₁); have := epsStep_lt hε (P.head q₂); linarith
          rw [abs_of_pos (by linarith)]; linarith
        · -- `y + a - epsStep q₂ ≥ a/2 - ε > δ`!
          rw [hs1, hs2]; simp only [Nat.cast_one, mul_one]
          have hpos : a / 2 - ε ≤ (y + a) - (epsStep N ε (P.head q₂) + a) + a := by
            have := epsStep_pos hε (P.head q₁); have := epsStep_lt hε (P.head q₂); linarith
          rw [abs_of_pos (by linarith)]; linarith
      · -- `q₂ < q₁ = qm` and NOT a dimer → `q₂` is a singleton, so `P.blocks[q₂] = [head q₂]` and `p.2 = head q₂ < head q₁ ≤ p.1`, CONTRADICTING `p.1 < p.2`!
        exfalso
        have hq2_lt : q₂ < q₁ := lt_of_le_of_ne (not_lt.mp hq2_gt) hq_ne.symm
        have hlen1 : P.blocks[q₂].length = 1 := by
          have h1 : 1 ≤ P.blocks[q₂].length :=
            List.length_pos_of_ne_nil (P.nonempty P.blocks[q₂] (List.getElem_mem q₂.isLt))
          have h2 : P.blocks[q₂].length ≤ 2 := hlen2 P.blocks[q₂] (List.getElem_mem q₂.isLt)
          have hne2 : P.blocks[q₂].length ≠ 2 := fun h => hdim2 ⟨h, show q₂.val < m by
            have : q₂ < qm := by rwa [← h1m]
            exact this⟩
          omega
        have hs2_0 : s₂ = 0 := by
          have : s₂ < P.blocks[q₂].length := (P.locate p.2).2.isLt; omega
        have hloc_hd := P.locate_getElem q₂ 0 (by omega)
        have hp2_hd : p.2 = P.head q₂ := P.eq_of_locate_eq hloc_hd.1.symm (hs2_0.trans hloc_hd.2.symm)
        have hhd_le : P.head q₁ ≤ p.1 := by
          rw [← P.getElem_locate p.1]; exact P.head_le_getElem q₁ s₁ (P.locate p.1).2.isLt
        have hhd_lt : P.head q₂ < P.head q₁ := P.heads_sorted q₂ q₁ hq2_lt
        rw [hp2_hd] at hp_lt
        exact lt_irrefl _ (lt_of_le_of_lt hhd_le (lt_trans hp_lt hhd_lt))
  · by_cases h2m : q₂ = qm
    · -- `q₂ = qm`, `q₁ ≠ qm`!
      have hh1 : h' q₁ = dimerHeight a ε P m q₁ := by dsimp only [h']; rw [Function.update_of_ne h1m]
      have hh2 : h' q₂ = y := by dsimp only [h']; rw [h2m, Function.update_self]
      rw [hh1, hh2]
      have hy1' : -(a / 2) + epsStep N ε (P.head q₂) ≤ y := by rwa [h2m]
      have hy2' : y ≤ epsStep N ε (P.head q₂) := by rwa [h2m]
      unfold dimerHeight
      split_ifs with hdim1
      · -- `q₁ < qm = q₂` is an ALREADY shifted dimer (`h₁ = -a/2 + epsStep q₁`), `head q₁ < head q₂`!
        have hq1_lt : q₁ < q₂ := by rw [h2m]; exact Fin.lt_def.mpr hdim1.2
        have hgap_neg : epsStep N ε (P.head q₁) - epsStep N ε (P.head q₂) ≤ -(ε / ((N : ℝ) + 1)) := by
          have hgap' : ε / ((N : ℝ) + 1) ≤ epsStep N ε (P.head q₂) - epsStep N ε (P.head q₁) :=
            epsStep_gap hε (P.heads_sorted q₁ q₂ hq1_lt)
          linarith only [hgap']
        have hs_cases : (s₁ = 0 ∧ s₂ = 0) ∨ (s₁ = 0 ∧ s₂ = 1) ∨ (s₁ = 1 ∧ s₂ = 0) ∨ (s₁ = 1 ∧ s₂ = 1) := by omega
        rcases hs_cases with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
        · -- `(-a/2 + epsStep q₁) - y + a ≥ a/2 + epsStep q₁ - epsStep q₂ > a/2 - ε > δ`!
          rw [hs1, hs2]; simp only [Nat.cast_zero, mul_zero, add_zero]
          have hpos : a / 2 - ε ≤ (-(a / 2) + epsStep N ε (P.head q₁)) - y + a := by
            have := epsStep_pos hε (P.head q₁); have := epsStep_lt hε (P.head q₂); linarith
          rw [abs_of_pos (by linarith)]; linarith
        · -- `(-a/2 + epsStep q₁) - (y + a) + a = -a/2 + epsStep q₁ - y ≤ epsStep q₁ - epsStep q₂ ≤ -δ`!
          rw [hs1, hs2]; simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]
          have hneg : (-(a / 2) + epsStep N ε (P.head q₁)) - (y + a) + a ≤ -(ε / ((N : ℝ) + 1)) := by linarith
          rw [abs_of_neg (by linarith)]; linarith
        · -- `(+a/2 + epsStep q₁) - y + a ≥ 3a/2 - ε > δ`!
          rw [hs1, hs2]; simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]
          have hpos : a / 2 - ε ≤ (-(a / 2) + epsStep N ε (P.head q₁) + a) - y + a := by
            have := epsStep_pos hε (P.head q₁); have := epsStep_lt hε (P.head q₂); linarith
          rw [abs_of_pos (by linarith)]; linarith
        · -- `(+a/2 + epsStep q₁) - (y + a) + a = a/2 + epsStep q₁ - y ≥ a/2 - ε > δ`!
          rw [hs1, hs2]; simp only [Nat.cast_one, mul_one]
          have hpos : a / 2 - ε ≤ (-(a / 2) + epsStep N ε (P.head q₁) + a) - (y + a) + a := by
            have := epsStep_pos hε (P.head q₁); have := epsStep_lt hε (P.head q₂); linarith
          rw [abs_of_pos (by linarith)]; linarith
      · -- `q₁` is NOT an already-shifted dimer (`h₁ = epsStep (head q₁)`):
        by_cases hq1_lt : q₁ < q₂
        · -- `q₁ < qm` and NOT a dimer → `q₁` is a SINGLETON (`s₁ = 0`, `len = 1`)!
          have hlen1 : P.blocks[q₁].length = 1 := by
            have h1 : 1 ≤ P.blocks[q₁].length :=
              List.length_pos_of_ne_nil (P.nonempty P.blocks[q₁] (List.getElem_mem q₁.isLt))
            have h2 : P.blocks[q₁].length ≤ 2 := hlen2 P.blocks[q₁] (List.getElem_mem q₁.isLt)
            have hne2 : P.blocks[q₁].length ≠ 2 := fun h => hdim1 ⟨h, show q₁.val < m by
              have : q₁ < qm := by rwa [← h2m]
              exact this⟩
            omega
          have hs1_0 : s₁ = 0 := by
            have : s₁ < P.blocks[q₁].length := (P.locate p.1).2.isLt; omega
          -- And `s₂` CANNOT be `1` because `hnot_pole` excludes `(p.2 = j₂ ∧ q₁ < qm ∧ len q₁ = 1)`!
          have hs2_0 : s₂ = 0 := Classical.byContradiction fun hne0 => by
            have hs2_1 : s₂ = 1 := by omega
            have hloc_j2 := P.locate_getElem qm 1 (by rw [show P.blocks[qm].length = 2 from hdim_m]; omega)
            have hp2_j2 : p.2 = j₂ :=
              P.eq_of_locate_eq (h2m.trans hloc_j2.1.symm) (hs2_1.trans hloc_j2.2.symm)
            have hq1_lt_qm : q₁ < qm := by rwa [← h2m]
            exact hnot_pole ⟨hp2_j2, hq1_lt_qm, hlen1⟩
          rw [hs1_0, hs2_0]; simp only [Nat.cast_zero, mul_zero, add_zero]
          have hpos : a - ε ≤ epsStep N ε (P.head q₁) - y + a := by
            have h1 := epsStep_pos hε (P.head q₁)
            have h2 := epsStep_lt hε (P.head q₂)
            linarith only [h1, h2, hy2']
          have hpos0 : 0 < a - ε := by linarith only [hεa, hε]
          rw [abs_of_pos (lt_of_lt_of_le hpos0 hpos)]
          exact hδ_le_eps.trans (le_trans (by linarith only [hεa, hε] : ε ≤ a - ε) hpos)
        · -- `q₂ < q₁` (`head q₂ < head q₁`, `epsStep q₁ - epsStep q₂ ≥ δ`)!
          have hq2_lt : q₂ < q₁ := lt_of_le_of_ne (not_lt.mp hq1_lt) hq_ne.symm
          have hgap_pos : ε / ((N : ℝ) + 1) ≤ epsStep N ε (P.head q₁) - epsStep N ε (P.head q₂) :=
            epsStep_gap hε (P.heads_sorted q₂ q₁ hq2_lt)
          -- `(epsStep q₁ - y) + a*(s₁ - s₂ + 1) ≥ δ + a * (s₁ - s₂ + 1) ≥ δ` because `s₁ - s₂ + 1 ≥ 0` ALWAYS!
          have hs_ge0 : (0 : ℝ) ≤ ((s₁ : ℝ) - (s₂ : ℝ) + 1) := by
            have h1 : s₁ = 0 ∨ s₁ = 1 := by omega
            have h2 : s₂ = 0 ∨ s₂ = 1 := by omega
            have h1r : (s₁ : ℝ) = 0 ∨ (s₁ : ℝ) = 1 := by
              rcases h1 with h1 | h1 <;> [left; right] <;> exact_mod_cast h1
            have h2r : (s₂ : ℝ) = 0 ∨ (s₂ : ℝ) = 1 := by
              rcases h2 with h2 | h2 <;> [left; right] <;> exact_mod_cast h2
            rcases h1r with h1r | h1r <;> rcases h2r with h2r | h2r <;> linarith only [h1r, h2r]
          have hpos : ε / ((N : ℝ) + 1) ≤
              (epsStep N ε (P.head q₁) + a * (s₁ : ℝ)) - (y + a * (s₂ : ℝ)) + a := by
            have ha_term : 0 ≤ a * ((s₁ : ℝ) - (s₂ : ℝ) + 1) := mul_nonneg ha.le hs_ge0
            linarith only [hgap_pos, hy2', ha_term]
          rw [abs_of_pos (lt_of_lt_of_le hδ_pos hpos)]; exact hpos
    · -- Neither `q₁ = qm` nor `q₂ = qm`!
      have hh1 : h' q₁ = dimerHeight a ε P m q₁ := by dsimp only [h']; rw [Function.update_of_ne h1m]
      have hh2 : h' q₂ = dimerHeight a ε P m q₂ := by dsimp only [h']; rw [Function.update_of_ne h2m]
      rw [hh1, hh2]
      unfold dimerHeight
      -- Write `(h₁ + a*s₁) - (h₂ + a*s₂) + a = (epsStep q₁ - epsStep q₂) + c * a` where `2 * c ∈ ℤ`!
      let c1 : ℤ := if P.blocks[q₁].length = 2 ∧ q₁.val < m then -1 else 0
      let c2 : ℤ := if P.blocks[q₂].length = 2 ∧ q₂.val < m then -1 else 0
      let num : ℤ := c1 - c2 + 2 * (s₁ : ℤ) - 2 * (s₂ : ℤ) + 2
      have hrew : ((if P.blocks[q₁].length = 2 ∧ q₁.val < m then -(a / 2) + epsStep N ε (P.head q₁)
              else epsStep N ε (P.head q₁)) + a * (s₁ : ℝ)) -
            ((if P.blocks[q₂].length = 2 ∧ q₂.val < m then -(a / 2) + epsStep N ε (P.head q₂)
              else epsStep N ε (P.head q₂)) + a * (s₂ : ℝ)) + a =
            (epsStep N ε (P.head q₁) - epsStep N ε (P.head q₂)) + ((num : ℝ) / 2) * a := by
        dsimp only [num, c1, c2]
        by_cases h1 : P.blocks[q₁].length = 2 ∧ q₁.val < m
        · by_cases h2 : P.blocks[q₂].length = 2 ∧ q₂.val < m
          · rw [if_pos h1, if_pos h1, if_pos h2, if_pos h2]; push_cast; ring
          · rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2]; push_cast; ring
        · by_cases h2 : P.blocks[q₂].length = 2 ∧ q₂.val < m
          · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]; push_cast; ring
          · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]; push_cast; ring
      rw [hrew]
      by_cases hnum0 : num = 0
      · simp [hnum0, hgap]
      · have h1 : (1 / 2 : ℝ) ≤ |(num : ℝ) / 2| := by
          have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum0
          have h1' : (1 : ℝ) ≤ |(num : ℝ)| := by exact_mod_cast this
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        exact hhalf_a _ _ hlt_eps h1

/-- Final contour separation (`m = P.blocks.length`): every pair in `upperPairs N \ P.intraEdges`
has `|Im| ≥ ε / (N + 1)`! -/
theorem dimer_final_im_sep {N : ℕ} {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεa : 8 * ε < a)
    (P : BlockPart N) (hlen2 : ∀ B ∈ P.blocks, B.length ≤ 2) :
    ∀ p ∈ upperPairs N \ P.intraEdges,
      ε / ((N : ℝ) + 1) ≤
        |(dimerHeight a ε P P.blocks.length (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
          (dimerHeight a ε P P.blocks.length (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a| := by
  intro p hp
  have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have hp_not_intra : p ∉ P.intraEdges := (Finset.mem_sdiff.mp hp).2
  let q₁ := (P.locate p.1).1
  let s₁ := (P.locate p.1).2.val
  let q₂ := (P.locate p.2).1
  let s₂ := (P.locate p.2).2.val
  have hs1_le1 : s₁ ≤ 1 := by
    have h1 : s₁ < P.blocks[q₁].length := (P.locate p.1).2.isLt
    have h2 : P.blocks[q₁].length ≤ 2 := hlen2 P.blocks[q₁] (List.getElem_mem q₁.isLt)
    omega
  have hs2_le1 : s₂ ≤ 1 := by
    have h1 : s₂ < P.blocks[q₂].length := (P.locate p.2).2.isLt
    have h2 : P.blocks[q₂].length ≤ 2 := hlen2 P.blocks[q₂] (List.getElem_mem q₂.isLt)
    omega
  have hq_ne : q₁ ≠ q₂ := by
    intro hsame
    have hlt_s : s₁ < s₂ := by
      rcases lt_or_ge s₁ s₂ with hlt | hge
      · exact hlt
      · exfalso
        by_cases heq : s₁ = s₂
        · exact ne_of_lt hp_lt (P.eq_of_locate_eq hsame heq)
        · exact lt_asymm hp_lt (P.lt_of_same_block_pos_lt hsame.symm (by omega))
    exact hp_not_intra (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hsame, by omega⟩)
  have hhd_ne : P.head q₁ ≠ P.head q₂ := fun h => hq_ne (P.head_injective h)
  have hgap := epsStep_abs_sub_ge hε hhd_ne
  have hlt_eps := epsStep_abs_sub_lt hε (P.head q₁) (P.head q₂)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hδ_le_eps : ε / ((N : ℝ) + 1) ≤ ε := div_le_self hε.le (by linarith)
  change ε / ((N : ℝ) + 1) ≤
    |(dimerHeight a ε P P.blocks.length q₁ + a * (s₁ : ℝ)) -
      (dimerHeight a ε P P.blocks.length q₂ + a * (s₂ : ℝ)) + a|
  unfold dimerHeight
  let c1 : ℤ := if P.blocks[q₁].length = 2 ∧ q₁.val < P.blocks.length then -1 else 0
  let c2 : ℤ := if P.blocks[q₂].length = 2 ∧ q₂.val < P.blocks.length then -1 else 0
  let num : ℤ := c1 - c2 + 2 * (s₁ : ℤ) - 2 * (s₂ : ℤ) + 2
  have hrew : ((if P.blocks[q₁].length = 2 ∧ q₁.val < P.blocks.length then -(a / 2) + epsStep N ε (P.head q₁)
          else epsStep N ε (P.head q₁)) + a * (s₁ : ℝ)) -
        ((if P.blocks[q₂].length = 2 ∧ q₂.val < P.blocks.length then -(a / 2) + epsStep N ε (P.head q₂)
          else epsStep N ε (P.head q₂)) + a * (s₂ : ℝ)) + a =
        (epsStep N ε (P.head q₁) - epsStep N ε (P.head q₂)) + ((num : ℝ) / 2) * a := by
    dsimp only [num, c1, c2]; split_ifs <;> push_cast <;> ring
  rw [hrew]
  by_cases hnum0 : num = 0
  · simp [hnum0, hgap]
  · have h1 : (1 / 2 : ℝ) ≤ |(num : ℝ) / 2| := by
      have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum0
      have h1' : (1 : ℝ) ≤ |(num : ℝ)| := by exact_mod_cast this
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hca : a / 2 ≤ |((num : ℝ) / 2) * a| := by rw [abs_mul, abs_of_pos ha]; nlinarith
    have htri := abs_sub_abs_le_abs_add' (((num : ℝ) / 2) * a)
      (epsStep N ε (P.head q₁) - epsStep N ε (P.head q₂))
    rw [add_comm] at htri
    linarith

set_option maxHeartbeats 800000 in
/-- One dimer re-centering step (`m → m + 1`): leaves `partIntegral` unchanged because the ONLY
poles entering the strip come from earlier singletons `[l]` (`l < j₁`), where `z_{j₁} = z_l` kills
`yangPhiPoly` identically! -/
theorem dimer_recenter_step {N : ℕ} {a t ε : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hε : 0 < ε) (hεa : 8 * ε < a)
    (P : BlockPart N) (hlen2 : ∀ B ∈ P.blocks, B.length ≤ 2)
    (m : ℕ) (hm : m < P.blocks.length)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (τ : PermN N) :
    P.partIntegral a t (dimerHeight a ε P m) Ψ x τ =
      P.partIntegral a t (dimerHeight a ε P (m + 1)) Ψ x τ := by
  let qm : Fin P.blocks.length := ⟨m, hm⟩
  by_cases hdim_m : P.blocks[m].length = 2
  swap
  · -- Block `m` has length `≠ 2`, so `dimerHeight (m + 1) = dimerHeight m`!
    have heq : dimerHeight a ε P m = dimerHeight a ε P (m + 1) := by
      funext q; unfold dimerHeight
      by_cases hq : q.val = m
      · have hne : P.blocks[q].length ≠ 2 := by
          have : q = qm := Fin.ext hq; subst this; exact hdim_m
        simp only [hne, false_and, ↓reduceIte]
      · have hiff : q.val < m ↔ q.val < m + 1 := by omega
        simp only [hiff]
    rw [heq]
  -- Block `m` is a dimer `P.blocks[qm] = [j₁, j₂]`!
  let j₁ : Fin N := P.head qm
  let j₂ : Fin N := P.blocks[qm][1]'(by rw [show P.blocks[qm].length = 2 from hdim_m]; omega)
  have hj1_loc : (P.locate j₁).1 = qm ∧ (P.locate j₁).2.val = 0 :=
    P.locate_getElem qm 0 (by rw [show P.blocks[qm].length = 2 from hdim_m]; omega)
  have hj2_loc : (P.locate j₂).1 = qm ∧ (P.locate j₂).2.val = 1 :=
    P.locate_getElem qm 1 (by rw [show P.blocks[qm].length = 2 from hdim_m]; omega)
  have hj1_lt_j2 : j₁ < j₂ :=
    (List.pairwise_iff_getElem.mp (P.sorted _ (List.getElem_mem hm))) 0 1
      (by rw [hdim_m]; omega) (by rw [hdim_m]; omega) zero_lt_one
  have hloc_iff_qm : ∀ u : Fin N, (P.locate u).1 = qm ↔ u = j₁ ∨ u = j₂ := by
    intro u; constructor
    · intro hq
      have hlen2_u : P.blocks[(P.locate u).1].length = 2 := by rw [hq]; exact hdim_m
      have hs : (P.locate u).2.val < 2 := by have := (P.locate u).2.isLt; omega
      have hcases : (P.locate u).2.val = 0 ∨ (P.locate u).2.val = 1 := by omega
      rcases hcases with h0 | h1
      · left; exact P.eq_of_locate_eq (hq.trans hj1_loc.1.symm) (h0.trans hj1_loc.2.symm)
      · right; exact P.eq_of_locate_eq (hq.trans hj2_loc.1.symm) (h1.trans hj2_loc.2.symm)
    · rintro (rfl | rfl); exact hj1_loc.1; exact hj2_loc.1
  let d' : ℕ := P.blocks.length - 1
  have hd'_eq : d' + 1 = P.blocks.length := Nat.sub_add_cancel (by omega)
  let eDim : Fin (d' + 1) ≃ Fin P.blocks.length := finCongr hd'_eq
  let qm' : Fin (d' + 1) := eDim.symm qm
  let y₁ : ℝ := -(a / 2) + epsStep N ε j₁
  let y₂ : ℝ := epsStep N ε j₁
  have hy_lt : y₁ < y₂ := by dsimp only [y₁, y₂]; linarith
  have hh_m_eq : dimerHeight a ε P m = Function.update (dimerHeight a ε P m) qm y₂ := by
    funext q; by_cases hq : q = qm
    · subst hq; simp [dimerHeight, y₂, j₁, qm]
    · rw [Function.update_of_ne hq]
  have hh_m1_eq : dimerHeight a ε P (m + 1) = Function.update (dimerHeight a ε P m) qm y₁ := by
    funext q; by_cases hq : q = qm
    · subst hq; simp [dimerHeight, hdim_m, y₁, j₁, qm]
    · rw [Function.update_of_ne hq]; unfold dimerHeight
      have hne : q.val ≠ m := fun hv => hq (Fin.ext hv)
      have hiff : q.val < m + 1 ↔ q.val < m := by omega
      simp only [hiff]
  -- Pole index set: earlier singleton blocks `S = {q' : Fin P.blocks.length | q' < qm ∧ P.blocks[q'].length = 1}`!
  let S : Finset (Fin P.blocks.length) :=
    Finset.univ.filter fun q' => q' < qm ∧ P.blocks[q'].length = 1
  let embedU : (Fin d' → ℝ) → ℝ → Fin P.blocks.length → ℝ := fun k_rest u q =>
    (qm'.insertNth (α := fun _ => ℝ) u k_rest) (eDim.symm q)
  let zOf : (Fin d' → ℝ) → ℂ → Fin N → ℂ := fun k_rest w u =>
    if u = j₁ then w
    else if u = j₂ then w + Complex.I * (a : ℂ)
    else P.partPt a (dimerHeight a ε P m) (embedU k_rest 0) u
  have hzOf_eq_partPt : ∀ (u : Fin (d' + 1) → ℝ) (y : ℝ),
      zOf (qm'.removeNth u) ((u qm' : ℂ) + (y : ℂ) * I) =
        P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => u (eDim.symm q)) := by
    intro u y; funext v; dsimp only [zOf]
    by_cases hv1 : v = j₁
    · subst hv1; rw [if_pos rfl]
      have hupd : Function.update (dimerHeight a ε P m) qm y (P.locate j₁).1 = y := by
        rw [hj1_loc.1, Function.update_self]
      simp [partPt, hj1_loc.2, hupd, hj1_loc.1, qm']
    · by_cases hv2 : v = j₂
      · subst hv2; rw [if_neg hv1, if_pos rfl]
        have hupd : Function.update (dimerHeight a ε P m) qm y (P.locate j₂).1 = y := by
          rw [hj2_loc.1, Function.update_self]
        simp only [partPt, hj2_loc.2, hupd, hj2_loc.1, qm', Equiv.symm_apply_apply,
          Nat.cast_one, mul_one]
        push_cast; ring
      · rw [if_neg hv1, if_neg hv2]
        have hne_qm : (P.locate v).1 ≠ qm := fun h => by
          rcases (hloc_iff_qm v).mp h with rfl | rfl; exact hv1 rfl; exact hv2 rfl
        simp only [partPt, Function.update_of_ne hne_qm]
        have hne' : eDim.symm (P.locate v).1 ≠ qm' := fun h => hne_qm (eDim.symm.injective h)
        obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne'
        simp [embedU, ← hr', Fin.insertNth_apply_succAbove, Fin.removeNth]
  let pole : (Fin d' → ℝ) → Fin P.blocks.length → ℂ := fun k_rest q' =>
    P.partPt a (dimerHeight a ε P m) (embedU k_rest 0) (P.head q')
  let poleEdges : Finset (Fin N × Fin N) := S.image fun q' => (P.head q', j₂)
  let otherEdges : Finset (Fin N × Fin N) := (upperPairs N \ P.intraEdges) \ poleEdges
  have hpole_sub : poleEdges ⊆ upperPairs N \ P.intraEdges := by
    intro p hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hp
    have hq'_lt : q' < qm := (Finset.mem_filter.mp hq').2.1
    have hhd_lt : P.head q' < j₂ := lt_trans (P.heads_sorted q' qm hq'_lt) hj1_lt_j2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhd_lt⟩, ?_⟩
    simp only [intraEdges, Finset.mem_filter, not_and]
    intro _ hq_eq _
    have h1 := (P.locate_getElem q' 0 (List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q'.isLt)))).1
    dsimp only [head] at hq_eq
    rw [h1, hj2_loc.1] at hq_eq
    exact ne_of_lt hq'_lt hq_eq
  have hrest_split : ∀ k_rest w,
      P.restDen a (zOf k_rest w) =
        (∏ p ∈ otherEdges, yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)) *
          ∏ q' ∈ S, (pole k_rest q' - w) := by
    intro k_rest w; unfold restDen
    rw [← Finset.prod_sdiff hpole_sub]
    congr 1
    rw [Finset.prod_image (fun q₁ _ q₂ _ h => P.head_injective (congrArg Prod.fst h))]
    refine Finset.prod_congr rfl fun q' hq' => ?_
    have hq'_lt : q' < qm := (Finset.mem_filter.mp hq').2.1
    have hne1 : P.head q' ≠ j₁ := ne_of_lt (P.heads_sorted q' qm hq'_lt)
    have hne2 : P.head q' ≠ j₂ := ne_of_lt (lt_trans (P.heads_sorted q' qm hq'_lt) hj1_lt_j2)
    have hj2_ne_j1 : j₂ ≠ j₁ := ne_of_gt hj1_lt_j2
    have hz1 : zOf k_rest w (P.head q') = pole k_rest q' := by simp [zOf, pole, hne1, hne2]
    have hz2 : zOf k_rest w j₂ = w + Complex.I * (a : ℂ) := by simp [zOf, hj2_ne_j1]
    rw [hz1, hz2]; unfold yangDen; ring
  have hpole_im_eq : ∀ k_rest, ∀ q' ∈ S, (pole k_rest q').im = epsStep N ε (P.head q') := by
    intro k_rest q' hq'
    have hlen1 : P.blocks[q'].length = 1 := (Finset.mem_filter.mp hq').2.2
    have hloc := P.locate_getElem q' 0 (by rw [hlen1]; omega)
    change (P.partPt a (dimerHeight a ε P m) (embedU k_rest 0) (P.blocks[q'][0]'(by rw [hlen1]; omega))).im =
      epsStep N ε (P.head q')
    rw [partPt_im, hloc.2, hloc.1]
    simp only [dimerHeight, hlen1, OfNat.one_ne_ofNat, false_and, ↓reduceIte, Nat.cast_zero,
      mul_zero, add_zero]
  have hpole_im : ∀ k_rest, ∀ q' ∈ S, y₁ < (pole k_rest q').im ∧ (pole k_rest q').im < y₂ := by
    intro k_rest q' hq'
    rw [hpole_im_eq k_rest q' hq']
    have hq'_lt : q' < qm := (Finset.mem_filter.mp hq').2.1
    have hhd_lt : P.head q' < j₁ := P.heads_sorted q' qm hq'_lt
    have hgap := epsStep_gap hε hhd_lt
    have hδ_pos : 0 < ε / ((N : ℝ) + 1) := by positivity
    dsimp only [y₁, y₂]
    constructor
    · linarith [epsStep_pos hε (P.head q'), epsStep_lt hε j₁]
    · linarith
  have hpole_sep : ∀ k_rest, ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
      ε / ((N : ℝ) + 1) ≤ |(pole k_rest q₁ - pole k_rest q₂).im| := by
    intro k_rest q₁ hq₁ q₂ hq₂ hne
    rw [sub_im, hpole_im_eq k_rest q₁ hq₁, hpole_im_eq k_rest q₂ hq₂]
    exact epsStep_abs_sub_ge hε (fun h => hne (P.head_injective h))
  have hpole_inj : ∀ k_rest, Set.InjOn (pole k_rest) S := by
    intro k_rest q₁ hq₁ q₂ hq₂ heq
    exact Classical.byContradiction fun hne => by
      have hs := hpole_sep k_rest q₁ (Finset.mem_coe.mp hq₁) q₂ (Finset.mem_coe.mp hq₂) hne
      rw [heq, sub_self, zero_im, abs_zero] at hs
      linarith [show 0 < ε / ((N : ℝ) + 1) by positivity]
  let δ : ℝ := ε / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let U0 : Set ℂ := {w : ℂ | y₁ - δ / 2 < w.im ∧ w.im < y₂ + δ / 2}
  have hU0_open : IsOpen U0 :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hU0_strip : {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂} ⊆ U0 := fun w hw =>
    ⟨sub_lt_iff_lt_add.mpr (lt_add_of_le_of_pos hw.1 (half_pos hδ_pos)),
     lt_add_of_le_of_pos hw.2 (half_pos hδ_pos)⟩
  let H : (Fin d' → ℝ) → ℂ → ℂ := fun k_rest w =>
    gaussFactor t (zOf k_rest w) *
      yangPhiPoly a x (zOf k_rest w) (chamberFT Ψ (zOf k_rest w)) τ /
      ∏ p ∈ otherEdges, yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)
  have hother_sep : ∀ k_rest, ∀ w ∈ U0, ∀ p ∈ otherEdges,
      δ / 2 ≤ |(yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)).im| := by
    intro k_rest w hw p hp
    have hp_sdiff : p ∈ upperPairs N \ P.intraEdges := (Finset.mem_sdiff.mp hp).1
    have hp_not_pole : p ∉ poleEdges := (Finset.mem_sdiff.mp hp).2
    have hnot_p : ¬ (p.2 = j₂ ∧ (P.locate p.1).1 < qm ∧ P.blocks[(P.locate p.1).1].length = 1) := by
      rintro ⟨h2, hlt, hlen1⟩
      have hs0 : (P.locate p.1).2.val = 0 := by have := (P.locate p.1).2.isLt; omega
      have hloc_hd := P.locate_getElem (P.locate p.1).1 0 (by omega)
      have hp1_hd : p.1 = P.head (P.locate p.1).1 :=
        P.eq_of_locate_eq hloc_hd.1.symm (hs0.trans hloc_hd.2.symm)
      exact hp_not_pole (Finset.mem_image.mpr ⟨(P.locate p.1).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hlen1⟩, Prod.ext hp1_hd.symm h2.symm⟩)
    let yc : ℝ := max y₁ (min y₂ w.im)
    have hyc1 : y₁ ≤ yc := le_max_left _ _
    have hyc2 : yc ≤ y₂ := max_le hy_lt.le (min_le_left _ _)
    have hdist : |w.im - yc| ≤ δ / 2 := by
      dsimp only [yc]; rw [abs_le]
      have hw1 : y₁ - δ / 2 < w.im := hw.1
      have hw2 : w.im < y₂ + δ / 2 := hw.2
      rcases le_total w.im y₂ with hle | hge
      · rw [min_eq_right hle]
        rcases le_total y₁ w.im with hle1 | hge1
        · rw [max_eq_right hle1, sub_self]
          exact ⟨neg_nonpos.mpr (half_pos hδ_pos).le, (half_pos hδ_pos).le⟩
        · rw [max_eq_left hge1]
          exact ⟨(sub_lt_sub_right hw1 y₁).le.trans_eq' (by ring),
            (sub_nonpos.mpr hge1).trans (half_pos hδ_pos).le⟩
      · rw [min_eq_left hge, max_eq_right hy_lt.le]
        exact ⟨(neg_nonpos.mpr (half_pos hδ_pos).le).trans (sub_nonneg.mpr hge),
          (sub_lt_iff_lt_add'.mpr hw2).le⟩
    have hsep_c := dimer_nonpole_im_sep ha hε hεa P hlen2 m hm hdim_m yc hyc1 hyc2 p hp_sdiff hnot_p
    have hz_im : ∀ u : Fin N, (zOf k_rest w u).im =
        Function.update (dimerHeight a ε P m) qm w.im (P.locate u).1 + a * ((P.locate u).2.val : ℝ) := by
      intro u; dsimp only [zOf]
      by_cases hu1 : u = j₁
      · subst hu1
        have hupd : Function.update (dimerHeight a ε P m) qm w.im (P.locate j₁).1 = w.im := by
          rw [hj1_loc.1, Function.update_self]
        simp [hj1_loc.2, hupd]
      · by_cases hu2 : u = j₂
        · subst hu2; rw [if_neg hu1, if_pos rfl]
          have hupd : Function.update (dimerHeight a ε P m) qm w.im (P.locate j₂).1 = w.im := by
            rw [hj2_loc.1, Function.update_self]
          simp only [hj2_loc.2, hupd, Nat.cast_one, mul_one,
            add_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, add_zero, zero_add]
        · rw [if_neg hu1, if_neg hu2, partPt_im]
          have hne_qm : (P.locate u).1 ≠ qm := fun h => by
            rcases (hloc_iff_qm u).mp h with rfl | rfl; exact hu1 rfl; exact hu2 rfl
          rw [Function.update_of_ne hne_qm]
    have him_w : (yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)).im =
        (Function.update (dimerHeight a ε P m) qm w.im (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
        (Function.update (dimerHeight a ε P m) qm w.im (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a := by
      simp only [yangDen, add_im, sub_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re,
        ofReal_im, add_zero, zero_add, hz_im]
    rw [him_w]
    -- Because `(P.locate p.1).1 ≠ (P.locate p.2).1`, at most ONE of them equals `qm`, so the difference is `0` or `±(w.im - yc)`!
    by_cases h1 : (P.locate p.1).1 = qm
    · have hupd1_w : Function.update (dimerHeight a ε P m) qm w.im (P.locate p.1).1 = w.im := by
        rw [h1, Function.update_self]
      have hupd1_c : Function.update (dimerHeight a ε P m) qm yc (P.locate p.1).1 = yc := by
        rw [h1, Function.update_self]
      by_cases h2 : (P.locate p.2).1 = qm
      · have hupd2_w : Function.update (dimerHeight a ε P m) qm w.im (P.locate p.2).1 = w.im := by
          rw [h2, Function.update_self]
        have hupd2_c : Function.update (dimerHeight a ε P m) qm yc (P.locate p.2).1 = yc := by
          rw [h2, Function.update_self]
        rw [hupd1_w, hupd2_w]
        rw [hupd1_c, hupd2_c] at hsep_c
        convert hsep_c.trans' (by linarith : δ / 2 ≤ δ) using 2; ring
      · have hdiff_eq : ((Function.update (dimerHeight a ε P m) qm w.im (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
            (Function.update (dimerHeight a ε P m) qm w.im (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a) -
          ((Function.update (dimerHeight a ε P m) qm yc (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
            (Function.update (dimerHeight a ε P m) qm yc (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a) =
          w.im - yc := by
          rw [hupd1_w, hupd1_c, Function.update_of_ne h2, Function.update_of_ne h2]; ring
        have htri := abs_sub_abs_le_abs_sub
          ((Function.update (dimerHeight a ε P m) qm yc (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
            (Function.update (dimerHeight a ε P m) qm yc (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a)
          ((Function.update (dimerHeight a ε P m) qm w.im (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
            (Function.update (dimerHeight a ε P m) qm w.im (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a)
        rw [abs_sub_comm, hdiff_eq] at htri; linarith
    · by_cases h2 : (P.locate p.2).1 = qm
      · have hupd2_w : Function.update (dimerHeight a ε P m) qm w.im (P.locate p.2).1 = w.im := by
          rw [h2, Function.update_self]
        have hupd2_c : Function.update (dimerHeight a ε P m) qm yc (P.locate p.2).1 = yc := by
          rw [h2, Function.update_self]
        have hdiff_eq : ((Function.update (dimerHeight a ε P m) qm w.im (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
            (Function.update (dimerHeight a ε P m) qm w.im (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a) -
          ((Function.update (dimerHeight a ε P m) qm yc (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
            (Function.update (dimerHeight a ε P m) qm yc (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a) =
          -(w.im - yc) := by
          rw [hupd2_w, hupd2_c, Function.update_of_ne h1, Function.update_of_ne h1]; ring
        have htri := abs_sub_abs_le_abs_sub
          ((Function.update (dimerHeight a ε P m) qm yc (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
            (Function.update (dimerHeight a ε P m) qm yc (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a)
          ((Function.update (dimerHeight a ε P m) qm w.im (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
            (Function.update (dimerHeight a ε P m) qm w.im (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a)
        rw [abs_sub_comm, hdiff_eq, abs_neg] at htri; linarith
      · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hsep_c ⊢; linarith
  -- Holomorphy of `H k_rest` on `U0` (using `chamberFT_differentiable_shift_set {j₁, j₂}`)!
  have hH_diff : ∀ k_rest, DifferentiableOn ℂ (H k_rest) U0 := by
    intro k_rest
    have hz_diff : Differentiable ℂ (zOf k_rest) := by
      rw [differentiable_pi]; intro u; dsimp only [zOf]
      by_cases h1 : u = j₁
      · simp [h1, differentiable_id]
      · by_cases h2 : u = j₂
        · simp only [if_neg h1, if_pos h2]
          exact differentiable_id.add (differentiable_const _)
        · simp [h1, h2, differentiable_const]
    refine DifferentiableOn.div (Differentiable.differentiableOn (Differentiable.mul ?_ ?_)) ?_ ?_
    · unfold gaussFactor
      refine Differentiable.cexp (Differentiable.const_mul ?_ _)
      exact Differentiable.sum fun u _ => ((differentiable_pi.mp hz_diff) u).pow 2
    · have hexp : ∀ w, yangPhiPoly a x (zOf k_rest w) (chamberFT Ψ (zOf k_rest w)) τ =
          ∑ σ : PermN N, chamberFT Ψ (zOf k_rest w) σ *
            yangPhiPoly a x (zOf k_rest w) (Pi.single σ 1) τ := by
        intro w
        let v := chamberFT Ψ (zOf k_rest w)
        have hv : v = ∑ σ : PermN N, v σ • (Pi.single σ (1 : ℂ) : StateVec N) := by
          funext ρ; simp [Finset.sum_apply, Pi.single_apply]
        change yangPhiPoly a x _ v τ = _
        rw [hv, map_sum]; simp [Finset.sum_apply, v]
      simp_rw [hexp]
      refine Differentiable.sum fun σ _ => Differentiable.mul ?_ ?_
      · let z0 : Fin N → ℂ := fun u =>
          if u = j₁ then 0 else if u = j₂ then Complex.I * (a : ℂ)
          else P.partPt a (dimerHeight a ε P m) (embedU k_rest 0) u
        have hshift_eq : (fun w : ℂ => zOf k_rest w) =
            fun w u => if u ∈ ({j₁, j₂} : Finset (Fin N)) then z0 u + w else z0 u := by
          funext w u
          simp only [Finset.mem_insert, Finset.mem_singleton, zOf, z0]
          by_cases h1 : u = j₁
          · simp [h1]
          · by_cases h2 : u = j₂
            · have h21 : j₂ ≠ j₁ := ne_of_gt hj1_lt_j2
              simp only [h2, h21, ↓reduceIte, or_true]; ring
            · simp [h1, h2]
        have hcomp_eq : (fun w : ℂ => chamberFT Ψ (zOf k_rest w) σ) =
            fun w => chamberFT Ψ (fun u => if u ∈ ({j₁, j₂} : Finset (Fin N)) then z0 u + w else z0 u) σ := by
          funext w; rw [congrFun hshift_eq w]
        rw [hcomp_eq]
        exact chamberFT_differentiable_shift_set hcont hcomp {j₁, j₂} z0 σ
      · exact (yangPhiPoly_differentiable a x (Pi.single σ 1) τ).comp hz_diff
    · refine Differentiable.differentiableOn ?_
      induction otherEdges using Finset.induction_on with
      | empty => simp [differentiable_const]
      | insert p s hp ih =>
        simp_rw [Finset.prod_insert hp]
        exact ((((differentiable_pi.mp hz_diff) p.1).sub
          ((differentiable_pi.mp hz_diff) p.2)).add (differentiable_const _)).mul ih
    · intro w hw; rw [Finset.prod_ne_zero_iff]; intro p hp h0
      have hs := hother_sep k_rest w hw p hp
      rw [h0, zero_im, abs_zero] at hs; linarith
  -- Strip bound + integrability!
  obtain ⟨R, M, hR_nn, hM_nn, _, _, hFT_bound⟩ := chamberFT_bound hcont hcomp
  let B : ℝ := 2 * a + ε
  have hB_nn : 0 ≤ B := by positivity
  have him_strip_le : ∀ (y : ℝ), y₁ ≤ y → y ≤ y₂ → ∀ u : Fin N,
      |Function.update (dimerHeight a ε P m) qm y (P.locate u).1 + a * ((P.locate u).2.val : ℝ)| ≤ B := by
    intro y hy1 hy2 u
    have hs_le1 : ((P.locate u).2.val : ℝ) ≤ 1 := by
      have := (P.locate u).2.isLt; have := hlen2 P.blocks[(P.locate u).1] (List.getElem_mem (P.locate u).1.isLt)
      exact_mod_cast (by omega : (P.locate u).2.val ≤ 1)
    have hs_nn : 0 ≤ ((P.locate u).2.val : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    by_cases hqm : (P.locate u).1 = qm
    · have hupd_u : Function.update (dimerHeight a ε P m) qm y (P.locate u).1 = y := by
        rw [hqm, Function.update_self]
      rw [hupd_u]
      dsimp only [y₁, y₂, B] at hy1 hy2 ⊢
      have := epsStep_pos hε j₁; have := epsStep_lt hε j₁
      constructor <;> nlinarith
    · rw [Function.update_of_ne hqm]; unfold dimerHeight
      have := epsStep_pos hε (P.head (P.locate u).1); have := epsStep_lt hε (P.head (P.locate u).1)
      dsimp only [B]; split_ifs <;> constructor <;> nlinarith
  let D := 2 * N * N
  let C_FT : ℝ := (Fintype.card (PermN N) : ℝ) * (2 * R) ^ N * M * Real.exp (R * (N : ℝ) * B)
  let C_pw : ℝ := (Fintype.card (PermN N) : ℝ) * Real.exp ((∑ r : Fin N, |x r|) * B)
  let C_poly : ℝ := ((1 + (2 * B + |a|)) * 2 ^ (d' + 1)) ^ D
  let C_abs : ℝ := (2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / (t / 2) ^ (D + 1))) ^ (d' + 1)
  let C_den : ℝ := ((min 1 (δ / 2)) ^ (N * N))⁻¹
  let C_g : ℝ := Real.exp ((t / 2) * (N : ℝ) * B ^ 2)
  let C_strip : ℝ := C_den * C_g * C_pw * C_FT * C_poly * C_abs
  have hC_strip_nn : 0 ≤ C_strip := by
    dsimp only [C_strip, C_den, C_g, C_pw, C_FT, C_poly, C_abs]
    have : 0 < min 1 (δ / 2) := lt_min zero_lt_one (half_pos hδ_pos); positivity
  let G : (Fin d' → ℝ) → ℝ := fun k_rest => C_strip * ∏ r : Fin d', (1 + k_rest r ^ 2)⁻¹
  have hG_nn : ∀ k_rest, 0 ≤ G k_rest := fun k_rest =>
    mul_nonneg hC_strip_nn (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (by positivity))
  have hbound_H : ∀ k_rest (u y : ℝ), y₁ ≤ y → y ≤ y₂ →
      ‖H k_rest ((u : ℂ) + (y : ℂ) * I)‖ ≤ G k_rest * (1 + u ^ 2)⁻¹ := by
    intro k_rest u y hy1 hy2
    let w : ℂ := (u : ℂ) + (y : ℂ) * I
    let uFull : Fin (d' + 1) → ℝ := qm'.insertNth u k_rest
    have hz_eq : zOf k_rest w = P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)) := by
      have h1 := hzOf_eq_partPt uFull y
      have hrm : qm'.removeNth uFull = k_rest := by funext r; simp [uFull, Fin.removeNth, Fin.insertNth_apply_succAbove]
      have hself : uFull qm' = u := by simp [uFull, Fin.insertNth_apply_same]
      rwa [hrm, hself] at h1
    dsimp only [H]; rw [norm_div, norm_mul]
    have hden_ge : (min 1 (δ / 2)) ^ (N * N) ≤
        ‖∏ p ∈ otherEdges, yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)‖ := by
      rw [norm_prod]
      have hmin_pos : 0 < min 1 (δ / 2) := lt_min zero_lt_one (half_pos hδ_pos)
      have hcard : otherEdges.card ≤ N * N := (Finset.card_le_univ _).trans (by simp [Fintype.card_prod])
      calc (min 1 (δ / 2)) ^ (N * N) ≤ (min 1 (δ / 2)) ^ otherEdges.card :=
            pow_le_pow_of_le_one hmin_pos.le (min_le_left _ _) hcard
        _ = ∏ _p ∈ otherEdges, min 1 (δ / 2) := by simp
        _ ≤ ∏ p ∈ otherEdges, ‖yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)‖ :=
            Finset.prod_le_prod (fun _ _ => hmin_pos.le) fun p hp =>
              (min_le_right _ _).trans ((hother_sep k_rest w (hU0_strip (by simp [w, hy1, hy2])) p hp).trans
                (Complex.abs_im_le_norm _))
    have hden_inv : (‖∏ p ∈ otherEdges, yangDen a (zOf k_rest w p.1 - zOf k_rest w p.2)‖)⁻¹ ≤ C_den :=
      inv_anti₀ (pow_pos (lt_min zero_lt_one (half_pos hδ_pos)) _) hden_ge
    rw [hz_eq]
    have him_j : ∀ j : Fin N, |(P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)) j).im| ≤ B :=
      fun j => by rw [partPt_im]; exact him_strip_le y hy1 hy2 j
    have hFT_u : stateNorm (chamberFT Ψ (P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)))) ≤ C_FT := by
      refine (hFT_bound _).trans ?_; dsimp only [C_FT]
      have hs : ∑ r : Fin N, |(P.partPt a (Function.update (dimerHeight a ε P m) qm y)
            (fun q => uFull (eDim.symm q)) r).im| ≤ (N : ℝ) * B := by
        calc ∑ r : Fin N, |(P.partPt a (Function.update (dimerHeight a ε P m) qm y)
              (fun q => uFull (eDim.symm q)) r).im| ≤ ∑ _r : Fin N, B := Finset.sum_le_sum fun r _ => him_j r
          _ = (N : ℝ) * B := by simp
      rw [mul_assoc R (N : ℝ) B]; gcongr
    let M_u : ℝ := B + ∑ q : Fin (d' + 1), |uFull q|
    have hM_u_nn : 0 ≤ M_u := add_nonneg hB_nn (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hz_u : ∀ j : Fin N, ‖P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)) j‖ ≤ M_u := fun j => by
      have h1 := Complex.norm_le_abs_re_add_abs_im (P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)) j)
      rw [partPt_re] at h1
      have h2 : |uFull (eDim.symm (P.locate j).1)| ≤ ∑ q : Fin (d' + 1), |uFull q| :=
        Finset.single_le_sum (f := fun q : Fin (d' + 1) => |uFull q|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ (eDim.symm (P.locate j).1))
      dsimp only [M_u]
      linarith [him_j j]
    have hphi_u : ‖yangPhiPoly a x (P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)))
        (chamberFT Ψ (P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)))) τ‖ ≤
        C_pw * C_FT * C_poly * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2) ^ D := by
      let z_u := P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q))
      have h1 := (norm_apply_le_stateNorm (yangPhiPoly a x z_u (chamberFT Ψ z_u)) τ).trans
        (stateNorm_yangPhiPoly_le a x hB_nn hM_u_nn him_j hz_u (chamberFT Ψ z_u))
      have h2 : 1 + 2 * M_u + |a| ≤ (1 + (2 * B + |a|)) * 2 ^ (d' + 1) * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2) := by
        rw [show 1 + 2 * M_u + |a| = 1 + (2 * B + |a|) + 2 * ∑ q : Fin (d' + 1), |uFull q| by dsimp [M_u]; ring]
        exact one_add_sum_abs_le_prod (by positivity) uFull
      have h3 : (1 + 2 * M_u + |a|) ^ D ≤ C_poly * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2) ^ D := by
        calc (1 + 2 * M_u + |a|) ^ D ≤ ((1 + (2 * B + |a|)) * 2 ^ (d' + 1) * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2)) ^ D :=
              pow_le_pow_left₀ (by positivity) h2 D
          _ = C_poly * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2) ^ D := by rw [mul_pow, Finset.prod_pow]
      calc _ ≤ C_pw * (1 + 2 * M_u + |a|) ^ D * stateNorm _ := h1
        _ ≤ C_pw * (C_poly * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2) ^ D) * C_FT :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 (by dsimp [C_pw]; positivity)) hFT_u
              (stateNorm_nonneg _) (by dsimp [C_pw, C_poly]; positivity)
        _ = C_pw * C_FT * C_poly * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2) ^ D := by ring
    have hg_u : ‖gaussFactor t (P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)))‖ ≤
        C_g * ∏ q : Fin (d' + 1), Real.exp (-(t / 2) * uFull q ^ 2) := by
      rw [gaussFactor_norm]
      have hre_ge : ∑ q : Fin (d' + 1), uFull q ^ 2 ≤
          ∑ j : Fin N, (P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)) j).re ^ 2 := by
        calc ∑ q : Fin (d' + 1), uFull q ^ 2 = ∑ q : Fin P.blocks.length, (uFull (eDim.symm q)) ^ 2 :=
              Fintype.sum_equiv eDim _ _ (fun q => by simp)
          _ = ∑ q : Fin P.blocks.length, (P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)) (P.head q)).re ^ 2 :=
              Finset.sum_congr rfl fun q _ => by
                have hql := P.locate_getElem q 0 (List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q.isLt)))
                rw [partPt_re]; dsimp only [head]; rw [hql.1]
          _ = ∑ j ∈ Finset.univ.image P.head, _ := by rw [Finset.sum_image (fun _ _ _ _ h => P.head_injective h)]
          _ ≤ ∑ j : Fin N, _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have him2 : ∑ j : Fin N, (P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)) j).im ^ 2 ≤
          (N : ℝ) * B ^ 2 := by
        calc ∑ j : Fin N, (P.partPt a _ _ j).im ^ 2 ≤ ∑ _j : Fin N, B ^ 2 :=
              Finset.sum_le_sum fun j _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (him_j j) 2
          _ = (N : ℝ) * B ^ 2 := by simp
      have hexp_le : -(t / 2) * ∑ j : Fin N,
            ((P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)) j).re ^ 2 -
              (P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q)) j).im ^ 2) ≤
          (t / 2) * (N : ℝ) * B ^ 2 + ∑ q : Fin (d' + 1), (-(t / 2) * uFull q ^ 2) := by
        rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_left hre_ge (by positivity : 0 ≤ t / 2)
        have h2 := mul_le_mul_of_nonneg_left him2 (by positivity : 0 ≤ t / 2)
        linarith
      calc Real.exp _ ≤ Real.exp ((t / 2) * (N : ℝ) * B ^ 2 + ∑ q : Fin (d' + 1), (-(t / 2) * uFull q ^ 2)) :=
            Real.exp_le_exp.mpr hexp_le
        _ = C_g * ∏ q : Fin (d' + 1), Real.exp (-(t / 2) * uFull q ^ 2) := by rw [Real.exp_add, Real.exp_sum]
    have habs : (∏ q : Fin (d' + 1), Real.exp (-(t / 2) * uFull q ^ 2)) *
        (∏ q : Fin (d' + 1), (1 + uFull q ^ 2) ^ D) ≤ C_abs * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2)⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      calc ∏ q : Fin (d' + 1), (Real.exp (-(t / 2) * uFull q ^ 2) * (1 + uFull q ^ 2) ^ D)
          ≤ ∏ q : Fin (d' + 1), ((2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / (t / 2) ^ (D + 1))) *
              (1 + uFull q ^ 2)⁻¹) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun q _ => by
              rw [mul_comm]; exact pow_one_add_sq_mul_exp_neg_le (half_pos ht) D (uFull q)
        _ = C_abs * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2)⁻¹ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_split : ∏ q : Fin (d' + 1), (1 + uFull q ^ 2)⁻¹ =
        (∏ r : Fin d', (1 + k_rest r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
      rw [Fin.prod_univ_succAbove _ qm', mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => by simp [uFull, Fin.insertNth_apply_succAbove]
      · simp [uFull, Fin.insertNth_apply_same]
    rw [div_eq_mul_inv]
    let z_u := P.partPt a (Function.update (dimerHeight a ε P m) qm y) (fun q => uFull (eDim.symm q))
    have hnum_le : ‖gaussFactor t z_u‖ * ‖yangPhiPoly a x z_u (chamberFT Ψ z_u) τ‖ ≤
        (C_g * C_pw * C_FT * C_poly * C_abs) * (∏ r : Fin d', (1 + k_rest r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
      calc ‖gaussFactor t z_u‖ * ‖yangPhiPoly a x z_u (chamberFT Ψ z_u) τ‖
          ≤ (C_g * ∏ q : Fin (d' + 1), Real.exp (-(t / 2) * uFull q ^ 2)) *
            (C_pw * C_FT * C_poly * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2) ^ D) :=
            mul_le_mul hg_u hphi_u (norm_nonneg _) (by positivity)
        _ = (C_g * C_pw * C_FT * C_poly) *
            ((∏ q : Fin (d' + 1), Real.exp (-(t / 2) * uFull q ^ 2)) *
              (∏ q : Fin (d' + 1), (1 + uFull q ^ 2) ^ D)) := by ring
        _ ≤ (C_g * C_pw * C_FT * C_poly) * (C_abs * ∏ q : Fin (d' + 1), (1 + uFull q ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left habs (by dsimp [C_g, C_pw, C_FT, C_poly]; positivity)
        _ = (C_g * C_pw * C_FT * C_poly * C_abs) * (∏ r : Fin d', (1 + k_rest r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹ := by
            rw [hprod_split]; ring
    rw [hz_eq] at hden_inv
    calc ‖gaussFactor t z_u‖ * ‖yangPhiPoly a x z_u (chamberFT Ψ z_u) τ‖ *
          ‖∏ p ∈ otherEdges, yangDen a (z_u p.1 - z_u p.2)‖⁻¹
        ≤ ((C_g * C_pw * C_FT * C_poly * C_abs) * (∏ r : Fin d', (1 + k_rest r ^ 2)⁻¹) * (1 + u ^ 2)⁻¹) * C_den :=
          mul_le_mul hnum_le hden_inv (inv_nonneg.mpr (norm_nonneg _))
            (by dsimp [C_g, C_pw, C_FT, C_poly, C_abs]; positivity)
      _ = G k_rest * (1 + u ^ 2)⁻¹ := by dsimp only [G, C_strip]; ring
  -- Every residue at `q' ∈ S` vanishes IDENTICALLY because `zOf k_rest (pole k_rest q') j₁ = zOf k_rest (pole k_rest q') (P.head q')`!
  have hres_zero_pt : ∀ q' ∈ S, ∀ k_rest : Fin d' → ℝ,
      H k_rest (pole k_rest q') / ∏ q'' ∈ S.erase q', (pole k_rest q'' - pole k_rest q') = 0 := by
    intro q' hq' k_rest
    have hq'_lt : q' < qm := (Finset.mem_filter.mp hq').2.1
    have hne1 : P.head q' ≠ j₁ := ne_of_lt (P.heads_sorted q' qm hq'_lt)
    have hne2 : P.head q' ≠ j₂ := ne_of_lt (lt_trans (P.heads_sorted q' qm hq'_lt) hj1_lt_j2)
    have hz_eq : zOf k_rest (pole k_rest q') j₁ = zOf k_rest (pole k_rest q') (P.head q') := by
      simp [zOf, pole, hne1, hne2]
    have hphi0 := yangPhiPoly_eq_zero_of_eq (ne_of_gt ha) x hne1.symm hz_eq
    dsimp only [H]; rw [hphi0]; simp
  have hint_res : ∀ q' ∈ S, Integrable (fun k_rest : Fin d' → ℝ =>
      H k_rest (pole k_rest q') / ∏ q'' ∈ S.erase q', (pole k_rest q'' - pole k_rest q')) volume := by
    intro q' hq'
    have h0 : (fun k_rest : Fin d' → ℝ =>
        H k_rest (pole k_rest q') / ∏ q'' ∈ S.erase q', (pole k_rest q'' - pole k_rest q')) = 0 :=
      funext (hres_zero_pt q' hq')
    rw [h0]; exact integrable_zero _ _ _
  -- Integrability on lines `y₁, y₂`!
  have hsep_line : ∀ y : ℝ, y = y₁ ∨ y = y₂ →
      ∀ p ∈ upperPairs N \ P.intraEdges,
        δ ≤ |(Function.update (dimerHeight a ε P m) qm y (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
              (Function.update (dimerHeight a ε P m) qm y (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a| := by
    intro y hy_eq p hp
    by_cases hpol : p.2 = j₂ ∧ (P.locate p.1).1 < qm ∧ P.blocks[(P.locate p.1).1].length = 1
    · obtain ⟨hp2, hq1_lt, hlen1⟩ := hpol
      have hs1_0 : (P.locate p.1).2.val = 0 := by have := (P.locate p.1).2.isLt; omega
      have hloc1_ne : (P.locate p.1).1 ≠ qm := ne_of_lt hq1_lt
      have hloc2 : (P.locate p.2).1 = qm := by rw [hp2]; exact hj2_loc.1
      have hs2_1 : (P.locate p.2).2.val = 1 := by rw [hp2]; exact hj2_loc.2
      rw [hs2_1, hs1_0, hloc2, Function.update_self, Function.update_of_ne hloc1_ne]
      simp only [dimerHeight, hlen1, OfNat.one_ne_ofNat, false_and, ↓reduceIte, Nat.cast_zero,
        Nat.cast_one, mul_zero, mul_one, add_zero]
      have hrew : epsStep N ε (P.head (P.locate p.1).1) - (y + a) + a =
          epsStep N ε (P.head (P.locate p.1).1) - y := by ring
      rw [hrew]
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rcases hy_eq with rfl | rfl
      · have hpos : a / 2 - ε ≤ epsStep N ε (P.head (P.locate p.1).1) - y₁ := by
          dsimp only [y₁]; linarith [epsStep_pos hε (P.head (P.locate p.1).1), epsStep_lt hε j₁]
        have hδ_le_eps : δ ≤ ε := div_le_self hε.le (by linarith)
        have hpos0 : 0 < a / 2 - ε := by linarith only [hεa, hε]
        rw [abs_of_pos (lt_of_lt_of_le hpos0 hpos)]
        exact hδ_le_eps.trans (le_trans (by linarith only [hεa, hε] : ε ≤ a / 2 - ε) hpos)
      · have hgap : δ ≤ epsStep N ε (P.head qm) - epsStep N ε (P.head (P.locate p.1).1) :=
          epsStep_gap hε (P.heads_sorted (P.locate p.1).1 qm hq1_lt)
        have hy2_eq : y₂ = epsStep N ε (P.head qm) := rfl
        rw [hy2_eq, abs_of_neg (by linarith only [hgap, hδ_pos])]; linarith only [hgap]
    · rcases hy_eq with rfl | rfl
      · exact dimer_nonpole_im_sep ha hε hεa P hlen2 m hm hdim_m y₁ le_rfl hy_lt.le p hp hpol
      · exact dimer_nonpole_im_sep ha hε hεa P hlen2 m hm hdim_m y₂ hy_lt.le le_rfl p hp hpol
  let ePi : (Fin (d' + 1) → ℝ) ≃ᵐ (Fin P.blocks.length → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eDim
  have hmp_ePi : MeasurePreserving ePi volume volume :=
    volume_preserving_piCongrLeft eDim
  have hePi_apply : ∀ (u : Fin (d' + 1) → ℝ) (q : Fin P.blocks.length), ePi u q = u (eDim.symm q) := by
    intro u q
    conv_lhs => rw [← eDim.apply_symm_apply q]
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) eDim u (eDim.symm q)
  have hint_line : ∀ y : ℝ, y = y₁ ∨ y = y₂ →
      Integrable (fun u : Fin (d' + 1) → ℝ =>
        H (qm'.removeNth u) ((u qm' : ℂ) + (y : ℂ) * I) /
          ∏ q' ∈ S, (pole (qm'.removeNth u) q' - ((u qm' : ℂ) + (y : ℂ) * I))) volume := by
    intro y hy_eq
    have hy12 : y₁ ≤ y ∧ y ≤ y₂ := by rcases hy_eq with rfl | rfl <;> exact ⟨by linarith [hy_lt], by linarith [hy_lt]⟩
    have hintP := (partIntegral_integrable_and_bound ht hδ_pos hB_nn P
      (Function.update (dimerHeight a ε P m) qm y) (him_strip_le y hy12.1 hy12.2)
      (hsep_line y hy_eq) hcont hcomp x τ).1
    have hintM := (hmp_ePi.integrable_comp_emb ePi.measurableEmbedding).mpr hintP
    refine hintM.congr (Eventually.of_forall fun u => ?_)
    have h1 := hzOf_eq_partPt u y
    have h2 : (fun q => u (eDim.symm q)) = ePi u := funext fun q => (hePi_apply u q).symm
    rw [h2] at h1
    dsimp only [Function.comp_apply, H]; rw [div_div, ← hrest_split, h1]
  have hshift := integral_shift_coord_poles qm' hy_lt S pole hpole_im hpole_inj
    (fun _ => hU0_open) (fun _ => hU0_strip) hH_diff hG_nn hbound_H
    (hint_line y₁ (Or.inl rfl)) (hint_line y₂ (Or.inr rfl)) hint_res
  have hpart_rew : ∀ y : ℝ,
      P.partIntegral a t (Function.update (dimerHeight a ε P m) qm y) Ψ x τ =
        ∫ u : Fin (d' + 1) → ℝ,
          H (qm'.removeNth u) ((u qm' : ℂ) + (y : ℂ) * I) /
            ∏ q' ∈ S, (pole (qm'.removeNth u) q' - ((u qm' : ℂ) + (y : ℂ) * I)) := by
    intro y; unfold partIntegral
    rw [← hmp_ePi.integral_comp' (g := fun u : Fin P.blocks.length → ℝ =>
      gaussFactor t (P.partPt a (Function.update (dimerHeight a ε P m) qm y) u) *
        yangPhiPoly a x (P.partPt a (Function.update (dimerHeight a ε P m) qm y) u)
          (chamberFT Ψ (P.partPt a (Function.update (dimerHeight a ε P m) qm y) u)) τ /
        P.restDen a (P.partPt a (Function.update (dimerHeight a ε P m) qm y) u))]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have h1 := hzOf_eq_partPt u y
    have h2 : (fun q => u (eDim.symm q)) = ePi u := funext fun q => (hePi_apply u q).symm
    rw [h2] at h1
    dsimp only [H]; rw [div_div, ← hrest_split, h1]
  rw [hh_m_eq, hh_m1_eq, hpart_rew y₂, hpart_rew y₁, hshift]
  have hsum0 : (∑ q' ∈ S, ∫ k_rest : Fin d' → ℝ,
      H k_rest (pole k_rest q') / ∏ q'' ∈ S.erase q', (pole k_rest q'' - pole k_rest q')) = 0 :=
    Finset.sum_eq_zero fun q' hq' => by simp_rw [hres_zero_pt q' hq']; simp
  rw [hsum0, mul_zero, add_zero]

/-- Full dimer re-centering on a surviving partition (`∀ B ∈ P.blocks, B.length ≤ 2`). -/
theorem partIntegral_dimer_recenter {N : ℕ} {a t ε : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hε : 0 < ε) (hεa : 8 * ε < a)
    (P : BlockPart N) (hlen2 : ∀ B ∈ P.blocks, B.length ≤ 2)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (x : Fin N → ℝ) (τ : PermN N) :
    P.partIntegral a t (stageHeight a ε N P) Ψ x τ =
      P.partIntegral a t (dimerHeight a ε P P.blocks.length) Ψ x τ := by
  have h0 : stageHeight a ε N P = dimerHeight a ε P 0 := by
    funext q; simp [stageHeight, dimerHeight, (P.head q).isLt]
  rw [h0]
  have hind : ∀ m : ℕ, m ≤ P.blocks.length →
      P.partIntegral a t (dimerHeight a ε P 0) Ψ x τ =
        P.partIntegral a t (dimerHeight a ε P m) Ψ x τ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [ih (by omega)]
      exact dimer_recenter_step ha ht hε hεa P hlen2 m (by omega) hcont hcomp x τ
  exact hind P.blocks.length le_rfl

/-- Exact sum of squared imaginary parts on the re-centered dimer contour:
`∑_{j : Fin N} (Im z_j)^2 ≤ (a^2 / 2) * (#dimers) + N * ε^2`. -/
theorem sum_im_sq_dimerHeight_le {N : ℕ} {a ε : ℝ} (hε : 0 < ε)
    (P : BlockPart N) (hlen2 : ∀ B ∈ P.blocks, B.length ≤ 2) :
    ∑ j : Fin N, (dimerHeight a ε P P.blocks.length (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 ≤
      (a ^ 2 / 2) * ((P.blocks.filter fun B => B.length = 2).length : ℝ) + (N : ℝ) * ε ^ 2 := by
  -- Group the sum over `j : Fin N` by block `q : Fin P.blocks.length`!
  have hgroup : ∀ q : Fin P.blocks.length,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => (P.locate j).1 = q),
        (dimerHeight a ε P P.blocks.length (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 ≤
      (if P.blocks[q].length = 2 then a ^ 2 / 2 else 0) + (P.blocks[q].length : ℝ) * ε ^ 2 := by
    intro q
    have hlen_pos : 1 ≤ P.blocks[q].length :=
      List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q.isLt))
    have hlen_le : P.blocks[q].length ≤ 2 := hlen2 _ (List.getElem_mem q.isLt)
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin N => (P.locate j).1 = q),
          (dimerHeight a ε P P.blocks.length (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 =
        ∑ s : Fin P.blocks[q].length,
          (dimerHeight a ε P P.blocks.length q + a * (s.val : ℝ)) ^ 2 := by
      symm
      refine Finset.sum_bij (fun s _ => P.blocks[q][s]) ?_ ?_ ?_ ?_
      · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.locate_getElem q s.val s.isLt).1⟩
      · intro s₁ _ s₂ _ heq; exact Fin.ext (P.pos_unique heq).2
      · intro j hj
        have hq' : (P.locate j).1 = q := (Finset.mem_filter.mp hj).2
        refine ⟨⟨(P.locate j).2.val, hq' ▸ (P.locate j).2.isLt⟩, Finset.mem_univ _, ?_⟩
        have := P.getElem_locate j; simpa [hq'] using this
      · intro s _
        have h12 := P.locate_getElem q s.val s.isLt
        change (dimerHeight a ε P P.blocks.length q + a * (s.val : ℝ)) ^ 2 =
          (dimerHeight a ε P P.blocks.length (P.locate (P.blocks[q][s.val]'s.isLt)).1 +
            a * ((P.locate (P.blocks[q][s.val]'s.isLt)).2.val : ℝ)) ^ 2
        rw [h12.2, h12.1]
    rw [hbij]
    have heps_sq : (epsStep N ε (P.head q)) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (epsStep_pos hε _).le (epsStep_lt hε _).le 2
    by_cases h2 : P.blocks[q].length = 2
    · rw [if_pos h2]
      have hsum2 : ∑ s : Fin P.blocks[q].length,
            (dimerHeight a ε P P.blocks.length q + a * (s.val : ℝ)) ^ 2 =
          (dimerHeight a ε P P.blocks.length q) ^ 2 +
            (dimerHeight a ε P P.blocks.length q + a) ^ 2 := by
        rw [Fintype.sum_equiv (finCongr h2) _ (fun s : Fin 2 =>
          (dimerHeight a ε P P.blocks.length q + a * (s.val : ℝ)) ^ 2)
          (fun s => by simp only [finCongr_apply, Fin.coe_cast])]
        simp [Fin.sum_univ_two]
      rw [hsum2, h2]
      simp only [dimerHeight, h2, q.isLt, and_self, ↓reduceIte, Nat.cast_ofNat]
      nlinarith
    · have h1 : P.blocks[q].length = 1 := by omega
      rw [if_neg h2]
      have hsum1 : ∑ s : Fin P.blocks[q].length,
            (dimerHeight a ε P P.blocks.length q + a * (s.val : ℝ)) ^ 2 =
          (dimerHeight a ε P P.blocks.length q) ^ 2 := by
        rw [Fintype.sum_equiv (finCongr h1) _ (fun s : Fin 1 =>
          (dimerHeight a ε P P.blocks.length q + a * (s.val : ℝ)) ^ 2)
          (fun s => by simp only [finCongr_apply, Fin.coe_cast])]
        simp [Fin.sum_univ_one]
      rw [hsum1, h1]
      simp only [dimerHeight, h1, OfNat.one_ne_ofNat, false_and, ↓reduceIte, zero_add,
        Nat.cast_one, one_mul]
      exact heps_sq
  have hpart_sum : ∑ j : Fin N,
        (dimerHeight a ε P P.blocks.length (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 =
      ∑ q : Fin P.blocks.length,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => (P.locate j).1 = q),
          (dimerHeight a ε P P.blocks.length (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin N => (P.locate j).1)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart_sum]
  calc ∑ q : Fin P.blocks.length, _
      ≤ ∑ q : Fin P.blocks.length,
          ((if P.blocks[q].length = 2 then a ^ 2 / 2 else 0) + (P.blocks[q].length : ℝ) * ε ^ 2) :=
        Finset.sum_le_sum fun q _ => hgroup q
    _ = (∑ q : Fin P.blocks.length, if P.blocks[q].length = 2 then a ^ 2 / 2 else 0) +
          (∑ q : Fin P.blocks.length, (P.blocks[q].length : ℝ)) * ε ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (a ^ 2 / 2) * ((P.blocks.filter fun B => B.length = 2).length : ℝ) + (N : ℝ) * ε ^ 2 := by
        congr 1
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          have hcard : (Finset.univ.filter fun q : Fin P.blocks.length => P.blocks[q].length = 2).card =
              (P.blocks.filter fun B => B.length = 2).length := by
            have h1 : (List.finRange P.blocks.length).map (fun q => P.blocks[q]) = P.blocks :=
              List.ext_getElem (by simp) (fun _ _ _ => by simp)
            have h2 : ((List.finRange P.blocks.length).filter fun q => P.blocks[q].length = 2).length =
                (P.blocks.filter fun B => B.length = 2).length := by
              calc ((List.finRange P.blocks.length).filter fun q => P.blocks[q].length = 2).length
                  = (((List.finRange P.blocks.length).filter fun q => P.blocks[q].length = 2).map
                      fun q => P.blocks[q]).length := by simp [List.length_map]
                _ = (((List.finRange P.blocks.length).map fun q => P.blocks[q]).filter
                      fun B => B.length = 2).length := by rw [List.filter_map]; rfl
                _ = (P.blocks.filter fun B => B.length = 2).length := by rw [h1]
            rw [← h2, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
            congr 1; ext q; simp [List.mem_finRange]
          exact_mod_cast hcard
        · congr 1
          have hlen_sum : ∑ q : Fin P.blocks.length, P.blocks[q].length = N := by
            have h1 : (List.finRange P.blocks.length).map (fun q => P.blocks[q].length) =
                P.blocks.map List.length :=
              List.ext_getElem (by simp) (fun _ _ _ => by simp)
            have h2 : (Finset.univ : Finset (Fin P.blocks.length)).toList.Perm (List.finRange P.blocks.length) := by
              rw [List.perm_iff_count]
              intro q
              rw [List.count_eq_of_nodup (Finset.nodup_toList _),
                List.count_eq_of_nodup (List.nodup_finRange _)]
              simp [List.mem_finRange]
            have hsum_tl : ∑ q : Fin P.blocks.length, P.blocks[q].length =
                ((Finset.univ : Finset (Fin P.blocks.length)).toList.map fun q => P.blocks[q].length).sum := by
              rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
            calc ∑ q : Fin P.blocks.length, P.blocks[q].length
                = ((Finset.univ : Finset (Fin P.blocks.length)).toList.map (fun q => P.blocks[q].length)).sum :=
                  hsum_tl
              _ = ((List.finRange P.blocks.length).map (fun q => P.blocks[q].length)).sum :=
                  (h2.map _).sum_eq
              _ = (P.blocks.map List.length).sum := by rw [h1]
              _ = P.blocks.flatten.length := List.length_flatten.symm
              _ = N := P.flat_len
          exact_mod_cast hlen_sum

end BlockPart

/-! ### Headline Theorem: Sharp Exponential Growth Bound for `yangHeatVec` -/

/-- For any `a > 0`, `0 < ε` with `8 * ε < a`, compactly supported continuous `Ψ` taking values
in `Vphys σ₀`, and spatial radius `R`, there exists `C ≥ 0` independent of `T ≥ 1` and `x`
(`‖x‖_∞ ≤ R`) such that:
  `stateNorm (yangHeatVec a (2 * T) Ψ x) ≤ C * exp ((a^2 * minorityCount σ₀ / 2 + N * ε^2) * T)`. -/
theorem yangHeatVec_growth_bound {N : ℕ} {σ₀ : Configuration N} {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hεa : 8 * ε < a)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ)
    (hphys : ∀ y, Ψ y ∈ Vphys σ₀)
    (R : ℝ) :
    ∃ C ≥ 0, ∀ (T : ℝ), 1 ≤ T → ∀ (x : Fin N → ℝ), (∀ j, |x j| ≤ R) →
      stateNorm (yangHeatVec a (2 * T) Ψ x) ≤
        C * Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) := by
  obtain ⟨terms, hterms_eq⟩ := BlockPart.yangHeatVec_bcps_expansion ha hε hεa hcont hcomp
  obtain ⟨RΨ, MΨ, hRΨ_nn, hMΨ_nn, _, _, hFT_bound⟩ := chamberFT_bound hcont hcomp
  let R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right _ _
  let B : ℝ := 2 * a + ε
  have hB_nn : 0 ≤ B := by positivity
  let δ : ℝ := ε / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let D : ℕ := 2 * N * N
  -- Uniform bound on `‖P.partIntegral a (2 * T) (stageHeight a ε N P) Ψ x τ‖` for ANY `P : BlockPart N`!
  have hpart_bound : ∀ P : BlockPart N, ∃ C_P ≥ 0,
      ∀ (T : ℝ), 1 ≤ T → ∀ (x : Fin N → ℝ), (∀ j, |x j| ≤ R) → ∀ (τ : PermN N),
        ‖P.partIntegral a (2 * T) (BlockPart.stageHeight a ε N P) Ψ x τ‖ ≤
          C_P * Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) := by
    intro P
    by_cases hkill : (∃ B ∈ P.blocks, 3 ≤ B.length) ∨
        minorityCount σ₀ < (P.blocks.filter fun B => B.length = 2).length
    · refine ⟨0, le_rfl, fun T _ x _ τ => ?_⟩
      rw [BlockPart.partIntegral_eq_zero_of_kill ha hε hεa P hkill hcont hcomp hphys x τ,
        norm_zero, zero_mul]
    · push_neg at hkill
      have hlen2 : ∀ B ∈ P.blocks, B.length ≤ 2 := fun B hB => by
        have := hkill.1 B hB; omega
      have hdim_le : (P.blocks.filter fun B => B.length = 2).length ≤ minorityCount σ₀ := hkill.2
      let d := P.blocks.length
      let hfin := BlockPart.dimerHeight a ε P d
      let C_FT : ℝ := (Fintype.card (PermN N) : ℝ) * (2 * RΨ) ^ N * MΨ * Real.exp (RΨ * (N : ℝ) * B)
      let C_pw : ℝ := (Fintype.card (PermN N) : ℝ) * Real.exp (((N : ℝ) * R') * B)
      let C_poly : ℝ := ((1 + (2 * B + |a|)) * 2 ^ d) ^ D
      let C_abs : ℝ := (2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / (1 : ℝ) ^ (D + 1))) ^ d
      let C_den : ℝ := ((min 1 δ) ^ (N * N))⁻¹
      let C_P : ℝ := C_den * C_pw * C_FT * C_poly * C_abs * Real.pi ^ d
      have hC_P_nn : 0 ≤ C_P := by
        dsimp only [C_P, C_den, C_pw, C_FT, C_poly, C_abs]
        have : 0 < min 1 δ := lt_min zero_lt_one hδ_pos
        positivity
      refine ⟨C_P, hC_P_nn, fun T hT x hx τ => ?_⟩
      have ht_pos : 0 < 2 * T := by linarith
      rw [BlockPart.partIntegral_dimer_recenter ha ht_pos hε hεa P hlen2 hcont hcomp x τ]
      have him_le : ∀ j : Fin N, |hfin (P.locate j).1 + a * ((P.locate j).2.val : ℝ)| ≤ B := by
        intro j
        have hs_le1 : ((P.locate j).2.val : ℝ) ≤ 1 := by
          have := (P.locate j).2.isLt; have := hlen2 P.blocks[(P.locate j).1] (List.getElem_mem (P.locate j).1.isLt)
          exact_mod_cast (by omega : (P.locate j).2.val ≤ 1)
        have hs_nn : 0 ≤ ((P.locate j).2.val : ℝ) := Nat.cast_nonneg _
        have h1 := epsStep_pos hε (P.head (P.locate j).1)
        have h2 := epsStep_lt hε (P.head (P.locate j).1)
        dsimp only [hfin, BlockPart.dimerHeight, B]
        rw [abs_le]; split_ifs <;> constructor <;> nlinarith
      have hsep := BlockPart.dimer_final_im_sep ha hε hεa P hlen2
      -- Bound integrand pointwise with `c_gauss = 1 ≤ (2 * T) / 2 = T`!
      have hCden_ge : ∀ u : Fin d → ℝ, (min 1 δ) ^ (N * N) ≤ ‖P.restDen a (P.partPt a hfin u)‖ := by
        intro u; unfold BlockPart.restDen; rw [norm_prod]
        have hmin_pos : 0 < min 1 δ := lt_min zero_lt_one hδ_pos
        have hcard : (upperPairs N \ P.intraEdges).card ≤ N * N :=
          (Finset.card_le_univ _).trans (by simp [Fintype.card_prod])
        calc (min 1 δ) ^ (N * N) ≤ (min 1 δ) ^ (upperPairs N \ P.intraEdges).card :=
              pow_le_pow_of_le_one hmin_pos.le (min_le_left _ _) hcard
          _ = ∏ _p ∈ upperPairs N \ P.intraEdges, min 1 δ := by simp
          _ ≤ ∏ p ∈ upperPairs N \ P.intraEdges, ‖yangDen a (P.partPt a hfin u p.1 - P.partPt a hfin u p.2)‖ := by
              refine Finset.prod_le_prod (fun _ _ => hmin_pos.le) fun p hp => ?_
              have him : (yangDen a (P.partPt a hfin u p.1 - P.partPt a hfin u p.2)).im =
                  (hfin (P.locate p.1).1 + a * ((P.locate p.1).2.val : ℝ)) -
                  (hfin (P.locate p.2).1 + a * ((P.locate p.2).2.val : ℝ)) + a := by
                simp [yangDen, BlockPart.partPt]
              exact (min_le_right _ _).trans ((by rw [him]; exact hsep p hp : δ ≤ _).trans
                (Complex.abs_im_le_norm _))
      have him_sum_le : ∑ j : Fin N, (hfin (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 ≤
          (a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2 := by
        have h1 := BlockPart.sum_im_sq_dimerHeight_le (a := a) hε P hlen2
        have h2 : ((P.blocks.filter fun B => B.length = 2).length : ℝ) ≤ (minorityCount σ₀ : ℝ) := by
          exact_mod_cast hdim_le
        have h3 : (a ^ 2 / 2) * ((P.blocks.filter fun B => B.length = 2).length : ℝ) ≤
            (a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 := by nlinarith [sq_nonneg a]
        linarith
      have hdom : ∀ u : Fin d → ℝ,
          ‖gaussFactor (2 * T) (P.partPt a hfin u) *
            yangPhiPoly a x (P.partPt a hfin u) (chamberFT Ψ (P.partPt a hfin u)) τ /
            P.restDen a (P.partPt a hfin u)‖ ≤
          (C_den * C_pw * C_FT * C_poly * C_abs *
            Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T)) *
            ∏ q : Fin d, (1 + u q ^ 2)⁻¹ := by
        intro u
        rw [norm_div, norm_mul, div_eq_mul_inv]
        have hden_inv : ‖P.restDen a (P.partPt a hfin u)‖⁻¹ ≤ C_den :=
          inv_anti₀ (pow_pos (lt_min zero_lt_one hδ_pos) _) (hCden_ge u)
        have hFT_u : stateNorm (chamberFT Ψ (P.partPt a hfin u)) ≤ C_FT := by
          refine (hFT_bound _).trans ?_; dsimp only [C_FT]
          have hs : ∑ r : Fin N, |(P.partPt a hfin u r).im| ≤ (N : ℝ) * B := by
            calc ∑ r : Fin N, _ ≤ ∑ _r : Fin N, B := Finset.sum_le_sum fun r _ => by rw [BlockPart.partPt_im]; exact him_le r
              _ = (N : ℝ) * B := by simp
          rw [mul_assoc RΨ (N : ℝ) B]; gcongr
        let M_u : ℝ := B + ∑ q : Fin d, |u q|
        have hM_u_nn : 0 ≤ M_u := add_nonneg hB_nn (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        have hz_u : ∀ j : Fin N, ‖P.partPt a hfin u j‖ ≤ M_u := fun j => by
          have h1 := Complex.norm_le_abs_re_add_abs_im (P.partPt a hfin u j)
          rw [BlockPart.partPt_re, BlockPart.partPt_im] at h1
          have h2 : |u (P.locate j).1| ≤ ∑ q : Fin d, |u q| :=
            Finset.single_le_sum (f := fun q : Fin d => |u q|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ (P.locate j).1)
          dsimp only [M_u]
          linarith [him_le j]
        have hx_sum : ∑ r : Fin N, |x r| ≤ (N : ℝ) * R' := by
          calc ∑ r : Fin N, |x r| ≤ ∑ _r : Fin N, R' :=
                Finset.sum_le_sum fun r _ => (hx r).trans (le_max_left R 0)
            _ = (N : ℝ) * R' := by simp
        have hphi_u : ‖yangPhiPoly a x (P.partPt a hfin u) (chamberFT Ψ (P.partPt a hfin u)) τ‖ ≤
            C_pw * C_FT * C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D := by
          have h1 := (norm_apply_le_stateNorm (yangPhiPoly a x (P.partPt a hfin u) (chamberFT Ψ (P.partPt a hfin u))) τ).trans
            (stateNorm_yangPhiPoly_le a x hB_nn hM_u_nn (fun j => by rw [BlockPart.partPt_im]; exact him_le j) hz_u
              (chamberFT Ψ (P.partPt a hfin u)))
          have hpw_le : (Fintype.card (PermN N) : ℝ) * Real.exp ((∑ r : Fin N, |x r|) * B) ≤ C_pw := by
            dsimp only [C_pw]; gcongr
          have h2 : 1 + 2 * M_u + |a| ≤ (1 + (2 * B + |a|)) * 2 ^ d * ∏ q : Fin d, (1 + u q ^ 2) := by
            rw [show 1 + 2 * M_u + |a| = 1 + (2 * B + |a|) + 2 * ∑ q : Fin d, |u q| by dsimp [M_u]; ring]
            exact one_add_sum_abs_le_prod (by positivity) u
          have h3 : (1 + 2 * M_u + |a|) ^ D ≤ C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D := by
            calc (1 + 2 * M_u + |a|) ^ D ≤ ((1 + (2 * B + |a|)) * 2 ^ d * ∏ q : Fin d, (1 + u q ^ 2)) ^ D :=
                  pow_le_pow_left₀ (by positivity) h2 D
              _ = C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D := by rw [mul_pow, Finset.prod_pow]
          calc _ ≤ ((Fintype.card (PermN N) : ℝ) * Real.exp ((∑ r : Fin N, |x r|) * B)) *
                  (1 + 2 * M_u + |a|) ^ D * stateNorm _ := h1
            _ ≤ C_pw * (C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D) * C_FT :=
                mul_le_mul (mul_le_mul hpw_le h3 (by positivity) (by dsimp [C_pw]; positivity))
                  hFT_u (stateNorm_nonneg _) (by dsimp [C_pw, C_poly]; positivity)
            _ = C_pw * C_FT * C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D := by ring
        have hg_u : ‖gaussFactor (2 * T) (P.partPt a hfin u)‖ ≤
            Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) *
              ∏ q : Fin d, Real.exp (-(1 : ℝ) * u q ^ 2) := by
          rw [gaussFactor_norm]
          have hre_ge : ∑ q : Fin d, u q ^ 2 ≤ ∑ j : Fin N, (P.partPt a hfin u j).re ^ 2 := by
            calc ∑ q : Fin d, u q ^ 2 = ∑ q : Fin d, (P.partPt a hfin u (P.head q)).re ^ 2 :=
                  Finset.sum_congr rfl fun q _ => by
                    have hql := P.locate_getElem q 0 (List.length_pos_of_ne_nil (P.nonempty _ (List.getElem_mem q.isLt)))
                    rw [BlockPart.partPt_re]; dsimp only [BlockPart.head]; rw [hql.1]
              _ = ∑ j ∈ Finset.univ.image P.head, _ := by rw [Finset.sum_image (fun _ _ _ _ h => P.head_injective h)]
              _ ≤ ∑ j : Fin N, _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          have him_eq : ∑ j : Fin N, (P.partPt a hfin u j).im ^ 2 =
              ∑ j : Fin N, (hfin (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 :=
            Finset.sum_congr rfl fun j _ => by rw [BlockPart.partPt_im]
          have hexp_le : -((2 * T) / 2) * ∑ j : Fin N, ((P.partPt a hfin u j).re ^ 2 - (P.partPt a hfin u j).im ^ 2) ≤
              (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) +
                ∑ q : Fin d, (-(1 : ℝ) * u q ^ 2) := by
            rw [show (2 * T) / 2 = T by ring, Finset.sum_sub_distrib, mul_sub, him_eq, ← Finset.mul_sum]
            have h1 : (1 : ℝ) * ∑ q : Fin d, u q ^ 2 ≤ T * ∑ j : Fin N, (P.partPt a hfin u j).re ^ 2 :=
              mul_le_mul hT hre_ge (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
            have h2 : T * ∑ j : Fin N, (hfin (P.locate j).1 + a * ((P.locate j).2.val : ℝ)) ^ 2 ≤
                T * ((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) :=
              mul_le_mul_of_nonneg_left him_sum_le (by linarith)
            linarith
          calc Real.exp _ ≤ Real.exp _ := Real.exp_le_exp.mpr hexp_le
            _ = _ := by rw [Real.exp_add, Real.exp_sum]
        have habs : (∏ q : Fin d, Real.exp (-(1 : ℝ) * u q ^ 2)) * (∏ q : Fin d, (1 + u q ^ 2) ^ D) ≤
            C_abs * ∏ q : Fin d, (1 + u q ^ 2)⁻¹ := by
          rw [← Finset.prod_mul_distrib]
          calc ∏ q : Fin d, (Real.exp (-(1 : ℝ) * u q ^ 2) * (1 + u q ^ 2) ^ D)
              ≤ ∏ q : Fin d, ((2 ^ (D + 1) * (1 + ((D + 1).factorial : ℝ) / (1 : ℝ) ^ (D + 1))) *
                  (1 + u q ^ 2)⁻¹) :=
                Finset.prod_le_prod (fun _ _ => by positivity) fun q _ => by
                  rw [mul_comm]; exact pow_one_add_sq_mul_exp_neg_le zero_lt_one D (u q)
            _ = C_abs * ∏ q : Fin d, (1 + u q ^ 2)⁻¹ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hnum_le : ‖gaussFactor (2 * T) (P.partPt a hfin u)‖ *
            ‖yangPhiPoly a x (P.partPt a hfin u) (chamberFT Ψ (P.partPt a hfin u)) τ‖ ≤
            (C_pw * C_FT * C_poly * C_abs *
              Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T)) *
              ∏ q : Fin d, (1 + u q ^ 2)⁻¹ := by
          calc _ ≤ (Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) *
                ∏ q : Fin d, Real.exp (-(1 : ℝ) * u q ^ 2)) *
              (C_pw * C_FT * C_poly * ∏ q : Fin d, (1 + u q ^ 2) ^ D) :=
              mul_le_mul hg_u hphi_u (norm_nonneg _) (by positivity)
            _ = (C_pw * C_FT * C_poly * Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T)) *
                ((∏ q : Fin d, Real.exp (-(1 : ℝ) * u q ^ 2)) * (∏ q : Fin d, (1 + u q ^ 2) ^ D)) := by ring
            _ ≤ (C_pw * C_FT * C_poly * Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T)) *
                (C_abs * ∏ q : Fin d, (1 + u q ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left habs (by dsimp [C_pw, C_FT, C_poly]; positivity)
            _ = _ := by ring
        calc _ ≤ ((C_pw * C_FT * C_poly * C_abs *
                Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T)) *
                ∏ q : Fin d, (1 + u q ^ 2)⁻¹) * C_den :=
              mul_le_mul hnum_le hden_inv (inv_nonneg.mpr (norm_nonneg _))
                (by dsimp [C_pw, C_FT, C_poly, C_abs]; positivity)
          _ = _ := by ring
      -- Integrate the domination bound over `Fin d → ℝ` (`∫ ∏ (1 + u_q^2)⁻¹ = π^d`)!
      have hint_prod : Integrable (fun u : Fin d → ℝ => ∏ q : Fin d, (1 + u q ^ 2)⁻¹) volume :=
        Integrable.fintype_prod (f := fun _ : Fin d => fun v : ℝ => (1 + v ^ 2)⁻¹)
          fun _ => ContourShift1D.integrable_inv_one_add_sq
      have hprod_int : (∫ u : Fin d → ℝ, ∏ q : Fin d, (1 + u q ^ 2)⁻¹) = Real.pi ^ d := by
        rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun _ : Fin d => fun v : ℝ => (1 + v ^ 2)⁻¹)]
        simp [ContourShift1D.integral_univ_inv_one_add_sq]
      unfold BlockPart.partIntegral
      calc ‖∫ u : Fin d → ℝ, gaussFactor (2 * T) (P.partPt a hfin u) *
              yangPhiPoly a x (P.partPt a hfin u) (chamberFT Ψ (P.partPt a hfin u)) τ /
              P.restDen a (P.partPt a hfin u)‖
          ≤ ∫ u : Fin d → ℝ, ‖gaussFactor (2 * T) (P.partPt a hfin u) *
              yangPhiPoly a x (P.partPt a hfin u) (chamberFT Ψ (P.partPt a hfin u)) τ /
              P.restDen a (P.partPt a hfin u)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : Fin d → ℝ, (C_den * C_pw * C_FT * C_poly * C_abs *
              Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T)) *
              ∏ q : Fin d, (1 + u q ^ 2)⁻¹ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hint_prod.const_mul _) (Eventually.of_forall hdom)
        _ = (C_den * C_pw * C_FT * C_poly * C_abs *
              Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T)) * Real.pi ^ d := by
            rw [integral_const_mul, hprod_int]
        _ = C_P * Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) := by
            dsimp only [C_P]; ring
  -- Sum over `terms` and over `τ : PermN N`!
  choose Cfn hCfn_nn hCfn_le using hpart_bound
  let C_tot : ℝ := (Fintype.card (PermN N) : ℝ) *
    (terms.map fun item => ‖item.1‖ * Cfn item.2).sum
  have hC_tot_nn : 0 ≤ C_tot := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    exact List.sum_nonneg fun y hy => by
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (norm_nonneg _) (hCfn_nn item.2)
  refine ⟨C_tot, hC_tot_nn, fun T hT x hx => ?_⟩
  have hτ_bound : ∀ τ : PermN N, ‖yangHeatVec a (2 * T) Ψ x τ‖ ≤
      (terms.map fun item => ‖item.1‖ * Cfn item.2).sum *
        Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) := by
    intro τ
    rw [hterms_eq (2 * T) (by linarith) x τ]
    have hlist_norm : ∀ (L : List (ℂ × BlockPart N)),
        ‖(L.map fun item => item.1 *
          item.2.partIntegral a (2 * T) (BlockPart.stageHeight a ε N item.2) Ψ x τ).sum‖ ≤
        (L.map fun item => ‖item.1‖ * Cfn item.2).sum *
          Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [add_mul]
        calc ‖hd.1 * hd.2.partIntegral a (2 * T) (BlockPart.stageHeight a ε N hd.2) Ψ x τ + _‖
            ≤ ‖hd.1 * hd.2.partIntegral a (2 * T) (BlockPart.stageHeight a ε N hd.2) Ψ x τ‖ + ‖_‖ :=
              norm_add_le _ _
          _ ≤ (‖hd.1‖ * Cfn hd.2) * Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) +
              (tl.map fun item => ‖item.1‖ * Cfn item.2).sum *
                Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) := by
              refine add_le_add ?_ ih
              rw [norm_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (hCfn_le hd.2 T hT x hx τ) (norm_nonneg _)
    exact hlist_norm terms
  unfold stateNorm
  calc ∑ τ : PermN N, ‖yangHeatVec a (2 * T) Ψ x τ‖
      ≤ ∑ _τ : PermN N, ((terms.map fun item => ‖item.1‖ * Cfn item.2).sum *
          Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T)) :=
        Finset.sum_le_sum fun τ _ => hτ_bound τ
    _ = C_tot * Real.exp (((a ^ 2 * (minorityCount σ₀ : ℝ)) / 2 + (N : ℝ) * ε ^ 2) * T) := by
        simp [C_tot, Finset.sum_const, Finset.card_univ]; ring

end MaYang.YangContourShift
