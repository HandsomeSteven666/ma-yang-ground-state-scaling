import MaYang.YangHeatCore
import MaYang.CartesianContactSum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Analytic bridge from the Bethe-Yang heat kernel `yangHeatVec` to the scalar
attractive contact quadratic form on `ℝ^(n+2)`:
1. 1D piecewise Fundamental Theorem of Calculus on `ℝ`;
2. Unfolded scalar solution `yangHeatScalar` (`u(t)`), spatial partials (`du(t, p)`),
   second partials (`ddu(t, p)`), time derivative (`dt(t)`), and uniform Gaussian decay;
3. Coordinate-slice crossing geometry at simple walls `y_p = y_q`;
4. Weak coordinate derivatives (`IsDirectionalWeak`), scale-one contact trace identification
   (`cartesianTrace = pointwise wall restriction`), and weak heat equation
   `⟨v, u'(t)⟩ = -q_{-a}[v, u(t)]` via 1D Fubini + wall jump;
5. Semigroup symmetry `⟨u(s₁), u(s₂)⟩ = ‖u((s₁+s₂)/2)‖₂² = ⟨Ψ, u(s₁+s₂)⟩` and
   `L²(ℝ^N)` initial-data convergence `‖u(t) - Ψ‖₂ → 0` as `t ↓ 0`. -/

open Set MeasureTheory Filter Function Complex
open scoped BigOperators Topology ContDiff

namespace MaYang.YangHeatFlow

open ManyBodyCoordinates PairAccounting CartesianWeak SpectatorProjection CartesianContactSum
  YangMatrix YangBetheKernel YangContourBase YangHeatCore

/-! ### Part 1: 1D Piecewise Fundamental Theorem of Calculus -/

/-- Improper FTC on `Iic a` using only a left-hand limit `L` at `a⁻`. -/
theorem integral_Iic_hasDerivAt_of_tendsto_left {a : ℝ} {F F' : ℝ → ℂ} {L : ℂ}
    (hderiv : ∀ s ∈ Iio a, HasDerivAt F (F' s) s)
    (hF'_int : IntegrableOn F' (Iic a) volume)
    (hleft : Tendsto F (𝓝[<] a) (𝓝 L))
    (hbot : Tendsto F atBot (𝓝 0)) :
    (∫ s in Iic a, F' s) = L := by
  let G : ℝ → ℂ := fun s => if s = a then L else F s
  have hG_eq : ∀ s ∈ Iio a, G s = F s := fun s hs => if_neg (ne_of_lt hs)
  have hG_cont : ContinuousWithinAt G (Iic a) a := by
    rw [ContinuousWithinAt]
    have hGa : G a = L := if_pos rfl
    rw [hGa]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hleft ε hε
    refine ⟨δ, hδ, fun s hs hdist => ?_⟩
    rcases lt_or_eq_of_le (show s ≤ a from hs) with hlt | rfl
    · rw [hG_eq s hlt]; exact hL hlt hdist
    · simpa [hGa] using hε
  have hG_deriv : ∀ s ∈ Iio a, HasDerivAt G (F' s) s := by
    intro s hs
    refine (hderiv s hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hs] with u hu
    exact hG_eq u hu
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    refine hbot.congr' ?_
    filter_upwards [Iio_mem_atBot a] with u hu
    exact (hG_eq u hu).symm
  have h := integral_Iic_of_hasDerivAt_of_tendsto hG_cont hG_deriv hF'_int hG_bot
  simpa [G] using h

/-- Improper FTC on `Ioi a` using only a right-hand limit `R` at `a⁺`. -/
theorem integral_Ioi_hasDerivAt_of_tendsto_right {a : ℝ} {F F' : ℝ → ℂ} {R : ℂ}
    (hderiv : ∀ s ∈ Ioi a, HasDerivAt F (F' s) s)
    (hF'_int : IntegrableOn F' (Ioi a) volume)
    (hright : Tendsto F (𝓝[>] a) (𝓝 R))
    (htop : Tendsto F atTop (𝓝 0)) :
    (∫ s in Ioi a, F' s) = -R := by
  let G : ℝ → ℂ := fun s => if s = a then R else F s
  have hG_eq : ∀ s ∈ Ioi a, G s = F s := fun s hs => if_neg (ne_of_gt hs)
  have hG_cont : ContinuousWithinAt G (Ici a) a := by
    rw [ContinuousWithinAt]
    have hGa : G a = R := if_pos rfl
    rw [hGa]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hR⟩ := Metric.tendsto_nhdsWithin_nhds.mp hright ε hε
    refine ⟨δ, hδ, fun s hs hdist => ?_⟩
    rcases lt_or_eq_of_le (show a ≤ s from hs) with hlt | rfl
    · rw [hG_eq s hlt]; exact hR hlt hdist
    · simpa [hGa] using hε
  have hG_deriv : ∀ s ∈ Ioi a, HasDerivAt G (F' s) s := by
    intro s hs
    refine (hderiv s hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
    exact hG_eq u hu
  have hG_top : Tendsto G atTop (𝓝 0) := by
    refine htop.congr' ?_
    filter_upwards [Ioi_mem_atTop a] with u hu
    exact (hG_eq u hu).symm
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv hF'_int hG_top
  simpa [G] using h

/-- Bounded FTC on `Ioc c d` (`c < d`) using one-sided limits `R` at `c⁺` and `L` at `d⁻`. -/
theorem integral_Ioc_hasDerivAt_of_tendsto {c d : ℝ} (hcd : c < d) {F F' : ℝ → ℂ} {R L : ℂ}
    (hderiv : ∀ s ∈ Ioo c d, HasDerivAt F (F' s) s)
    (hF'_int : IntegrableOn F' (Ioc c d) volume)
    (hright : Tendsto F (𝓝[>] c) (𝓝 R))
    (hleft : Tendsto F (𝓝[<] d) (𝓝 L)) :
    (∫ s in Ioc c d, F' s) = L - R := by
  let G : ℝ → ℂ := fun s => if s = c then R else if s = d then L else F s
  have hG_eq : ∀ s ∈ Ioo c d, G s = F s := fun s hs => by
    simp [G, ne_of_gt hs.1, ne_of_lt hs.2]
  have hG_cont : ContinuousOn G (Icc c d) := by
    intro s hs
    rcases lt_or_eq_of_le hs.1 with hcs | rfl
    · rcases lt_or_eq_of_le hs.2 with hsd | rfl
      · have hd : HasDerivAt G (F' s) s := by
          refine (hderiv s ⟨hcs, hsd⟩).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hcs, hsd⟩] with u hu
          exact hG_eq u hu
        exact hd.continuousAt.continuousWithinAt
      · rw [ContinuousWithinAt]
        have hGd : G s = L := by simp [G, ne_of_gt hcd]
        rw [hGd, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hleft ε hε
        refine ⟨min δ (s - c), lt_min hδ (sub_pos.mpr hcd), fun u hu hdist => ?_⟩
        rcases lt_or_eq_of_le hu.2 with hlt | rfl
        · have hcu : c < u := by
            have := hdist.trans_le (min_le_right _ _)
            rw [Real.dist_eq, abs_lt] at this; linarith
          rw [hG_eq u ⟨hcu, hlt⟩]
          exact hL hlt (hdist.trans_le (min_le_left _ _))
        · simpa [hGd] using hε
    · rw [ContinuousWithinAt]
      have hGc : G c = R := if_pos rfl
      rw [hGc, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hR⟩ := Metric.tendsto_nhdsWithin_nhds.mp hright ε hε
      refine ⟨min δ (d - c), lt_min hδ (sub_pos.mpr hcd), fun u hu hdist => ?_⟩
      rcases lt_or_eq_of_le hu.1 with hlt | rfl
      · have hud : u < d := by
          have := hdist.trans_le (min_le_right _ _)
          rw [Real.dist_eq, abs_lt] at this; linarith
        rw [hG_eq u ⟨hlt, hud⟩]
        exact hR hlt (hdist.trans_le (min_le_left _ _))
      · simpa [hGc] using hε
  have hG_deriv : ∀ s ∈ Ioo c d, HasDerivAt G (F' s) s := by
    intro s hs
    refine (hderiv s hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    exact hG_eq u hu
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le hG_cont hG_deriv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr hF'_int)
  rw [intervalIntegral.integral_of_le hcd.le] at hint
  simpa [G, ne_of_gt hcd] using hint

/-- **Piecewise FTC on `ℝ`** with `m` strictly increasing breakpoints `b₀ < ... < b_{m-1}`:
`∫ s : ℝ, F' s = ∑ r, (F_left r - F_right r)`. -/
theorem integral_piecewise_hasDerivAt_of_tendsto :
    ∀ {m : ℕ} (b : Fin m → ℝ) (_hb : StrictMono b)
      (F F' : ℝ → ℂ) (F_left F_right : Fin m → ℂ)
      (_hF'_int : Integrable F' volume)
      (_hderiv : ∀ s, (∀ r : Fin m, s ≠ b r) → HasDerivAt F (F' s) s)
      (_hleft : ∀ r : Fin m, Tendsto F (𝓝[<] b r) (𝓝 (F_left r)))
      (_hright : ∀ r : Fin m, Tendsto F (𝓝[>] b r) (𝓝 (F_right r)))
      (_hbot : Tendsto F atBot (𝓝 0)) (_htop : Tendsto F atTop (𝓝 0)),
      (∫ s : ℝ, F' s) = ∑ r : Fin m, (F_left r - F_right r) := by
  intro m
  cases m with
  | zero =>
    intro b _ F F' _ _ hF'_int hderiv _ _ hbot htop
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 := integral_of_hasDerivAt_of_tendsto (fun s => hderiv s (fun r => r.elim0)) hF'_int hbot htop
    simpa using h1
  | succ k =>
    intro b hb F F' F_left F_right hF'_int hderiv hleft hright hbot htop
    -- First prove by induction on `j ≤ k` that `∫ s in Iic (b ⟨j, _⟩), F' s = F_left ⟨j, _⟩ + ∑_{r < j} (F_left r - F_right r)`
    have hprefix : ∀ (j : ℕ) (hj : j ≤ k),
        (∫ s in Iic (b ⟨j, by omega⟩), F' s) =
          F_left ⟨j, by omega⟩ +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => r.val < j), (F_left r - F_right r) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hemp : Finset.univ.filter (fun r : Fin (k + 1) => r.val < 0) = ∅ := by ext r; simp
        rw [hemp, Finset.sum_empty, add_zero]
        refine integral_Iic_hasDerivAt_of_tendsto_left ?_ hF'_int.integrableOn (hleft 0) hbot
        intro s hs
        refine hderiv s fun r hsr => ?_
        have hle : b 0 ≤ b r := hb.monotone (Fin.zero_le r)
        exact absurd (lt_of_lt_of_le hs hle) (by rw [hsr]; exact lt_irrefl _)
      | succ j ih =>
        intro hj
        have hlt : b ⟨j, by omega⟩ < b ⟨j + 1, by omega⟩ := hb (by simp [Fin.lt_def])
        have hunion : Iic (b ⟨j + 1, by omega⟩) = Iic (b ⟨j, by omega⟩) ∪ Ioc (b ⟨j, by omega⟩) (b ⟨j + 1, by omega⟩) := by
          ext s; simp only [mem_Iic, mem_union, mem_Ioc]; constructor
          · intro h; rcases le_or_gt s (b ⟨j, by omega⟩) with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨h2, h⟩
          · rintro (h | ⟨_, h⟩)
            · exact h.trans hlt.le
            · exact h
        rw [hunion]
        rw [setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hF'_int.integrableOn hF'_int.integrableOn, ih (by omega)]
        have hioc : (∫ s in Ioc (b ⟨j, by omega⟩) (b ⟨j + 1, by omega⟩), F' s) =
            F_left ⟨j + 1, by omega⟩ - F_right ⟨j, by omega⟩ := by
          refine integral_Ioc_hasDerivAt_of_tendsto hlt ?_ hF'_int.integrableOn
            (hright ⟨j, by omega⟩) (hleft ⟨j + 1, by omega⟩)
          intro s hs
          refine hderiv s fun r hsr => ?_
          rcases le_or_gt r.val j with hle | hgt
          · have : b r ≤ b ⟨j, by omega⟩ := hb.monotone (by exact hle)
            linarith [hs.1]
          · have : b ⟨j + 1, by omega⟩ ≤ b r := hb.monotone (by change j + 1 ≤ r.val; omega)
            linarith [hs.2]
        rw [hioc]
        have hfilt : Finset.univ.filter (fun r : Fin (k + 1) => r.val < j + 1) =
            insert (⟨j, by omega⟩ : Fin (k + 1)) (Finset.univ.filter (fun r : Fin (k + 1) => r.val < j)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp)]
        ring
    -- Split `ℝ = Iic (b last) ∪ Ioi (b last)`!
    have hsplit : (∫ s : ℝ, F' s) = (∫ s in Iic (b ⟨k, by omega⟩), F' s) + ∫ s in Ioi (b ⟨k, by omega⟩), F' s := by
      have hunion : (univ : Set ℝ) = Iic (b ⟨k, by omega⟩) ∪ Ioi (b ⟨k, by omega⟩) := (Iic_union_Ioi).symm
      rw [← setIntegral_univ, hunion,
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hF'_int.integrableOn hF'_int.integrableOn]
    rw [hsplit, hprefix k le_rfl]
    have hioi : (∫ s in Ioi (b ⟨k, by omega⟩), F' s) = -F_right ⟨k, by omega⟩ := by
      refine integral_Ioi_hasDerivAt_of_tendsto_right ?_ hF'_int.integrableOn (hright ⟨k, by omega⟩) htop
      intro s hs
      refine hderiv s fun r hsr => ?_
      have hle : b r ≤ b ⟨k, by omega⟩ := hb.monotone (by change r.val ≤ k; omega)
      have hgt : b ⟨k, by omega⟩ < s := hs
      linarith
    rw [hioi]
    have hall : (Finset.univ : Finset (Fin (k + 1))) =
        insert (⟨k, by omega⟩ : Fin (k + 1)) (Finset.univ.filter (fun r : Fin (k + 1) => r.val < k)) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]; omega
    conv_rhs => rw [hall]
    rw [Finset.sum_insert (by simp)]
    ring

/-! ### Part 2: Unfolded scalar solution and its derivatives -/

/-- Unfolded scalar Bethe-Yang heat solution `u(t, y)` on `ℝ^N`. -/
noncomputable def yangHeatScalar {N : ℕ} (a t : ℝ) (Ψ : (Fin N → ℝ) → ℂ) (y : Fin N → ℝ) : ℂ :=
  unfoldCont (yangHeatVec a t (vecOfScalar Ψ)) y

/-- Unfolded time derivative `∂_t u(t, y)` on `ℝ^N`. -/
noncomputable def yangHeatTimeDeriv {N : ℕ} (a t : ℝ) (Ψ : (Fin N → ℝ) → ℂ) (y : Fin N → ℝ) : ℂ :=
  unfoldCont (yangHeatDt a t (vecOfScalar Ψ)) y

/-- Unfolded first spatial partial derivative `∂_p u(t, y)` on `ℝ^N`. -/
noncomputable def yangHeatPartial {N : ℕ} (a t : ℝ) (Ψ : (Fin N → ℝ) → ℂ) (p : Fin N) (y : Fin N → ℝ) : ℂ :=
  let τ : PermN N := Tuple.sort (fun i => -y i)
  yangHeatDx a t (vecOfScalar Ψ) (fun j => y (τ j)) (τ⁻¹ p) τ

/-- Unfolded second spatial partial derivative `∂_p^2 u(t, y)` on `ℝ^N`. -/
noncomputable def yangHeatSecond {N : ℕ} (a t : ℝ) (Ψ : (Fin N → ℝ) → ℂ) (p : Fin N) (y : Fin N → ℝ) : ℂ :=
  let τ : PermN N := Tuple.sort (fun i => -y i)
  yangHeatDxx a t (vecOfScalar Ψ) (fun j => y (τ j)) (τ⁻¹ p) τ

theorem yangHeatPartial_eq_on_permChamber {N : ℕ} (a t : ℝ) (Ψ : (Fin N → ℝ) → ℂ) (p : Fin N)
    {τ : PermN N} {y : Fin N → ℝ} (hy : y ∈ permChamber τ) :
    yangHeatPartial a t Ψ p y = yangHeatDx a t (vecOfScalar Ψ) (fun j => y (τ j)) (τ⁻¹ p) τ := by
  unfold yangHeatPartial
  rw [sort_neg_eq_of_mem_permChamber hy]

theorem yangHeatSecond_eq_on_permChamber {N : ℕ} (a t : ℝ) (Ψ : (Fin N → ℝ) → ℂ) (p : Fin N)
    {τ : PermN N} {y : Fin N → ℝ} (hy : y ∈ permChamber τ) :
    yangHeatSecond a t Ψ p y = yangHeatDxx a t (vecOfScalar Ψ) (fun j => y (τ j)) (τ⁻¹ p) τ := by
  unfold yangHeatSecond
  rw [sort_neg_eq_of_mem_permChamber hy]

/-- Pointwise time derivative `∂_t u(t, y) = yangHeatTimeDeriv a t Ψ y` on all of `ℝ^N`. -/
theorem hasDerivAt_yangHeatScalar_t {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) (y : Fin N → ℝ) :
    HasDerivAt (fun r => yangHeatScalar a r Ψ y) (yangHeatTimeDeriv a t Ψ y) t := by
  unfold yangHeatScalar yangHeatTimeDeriv unfoldCont
  exact hasDerivAt_yangHeatVec_t ha ht (vecOfScalar_continuous hΨc) (vecOfScalar_hasCompactSupport hΨk) _ _

/-- Exact pointwise heat PDE for `yangHeatScalar` on all of `ℝ^N`. -/
theorem yangHeatScalar_pde {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) (y : Fin N → ℝ) :
    yangHeatTimeDeriv a t Ψ y = ((1 / 2 : ℝ) : ℂ) * ∑ p : Fin N, yangHeatSecond a t Ψ p y := by
  unfold yangHeatTimeDeriv yangHeatSecond unfoldCont
  let τ : PermN N := Tuple.sort (fun i => -y i)
  have hpde := congrFun (yangHeatVec_pde ha ht (vecOfScalar_continuous hΨc)
    (vecOfScalar_hasCompactSupport hΨk) (fun j => y (τ j))) τ
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hpde
  rw [hpde]
  congr 1
  exact (Fintype.sum_equiv τ⁻¹ _ _ (fun _ => rfl)).symm

/-- Uniform Gaussian decay on ALL of `ℝ^N` for `yangHeatScalar`, `yangHeatTimeDeriv`,
`yangHeatPartial`, and `yangHeatSecond` uniformly on `t ∈ [t₀, t₁]`. -/
theorem yangHeatScalar_all_gaussian_decay {N : ℕ} {a t₀ t₁ : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀) (ht01 : t₀ ≤ t₁)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) :
    ∃ K ≥ 0, ∀ (t : ℝ), t₀ ≤ t → t ≤ t₁ → ∀ (y : Fin N → ℝ),
      ‖yangHeatScalar a t Ψ y‖ ≤ K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * t₁)) ∧
      ‖yangHeatTimeDeriv a t Ψ y‖ ≤ K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * t₁)) ∧
      (∀ p : Fin N, ‖yangHeatPartial a t Ψ p y‖ ≤ K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * t₁))) ∧
      (∀ p : Fin N, ‖yangHeatSecond a t Ψ p y‖ ≤ K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * t₁))) := by
  obtain ⟨K, hK_nn, hK⟩ := yangHeatVec_all_gaussian_decay ha ht₀ ht01
    (vecOfScalar_continuous hΨc) (vecOfScalar_hasCompactSupport hΨk)
  refine ⟨K, hK_nn, fun t ht1 ht2 y => ?_⟩
  let τ : PermN N := Tuple.sort (fun i => -y i)
  have hanti : Antitone (fun j => y (τ j)) := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun r => -y r) hij
    change -y (τ i) ≤ -y (τ j) at hm
    linarith
  have hsum_sq : ∑ j : Fin N, (y (τ j)) ^ 2 = ∑ j : Fin N, (y j) ^ 2 :=
    Fintype.sum_equiv τ _ _ (fun _ => rfl)
  obtain ⟨h0, hdt, hdx, hdxx⟩ := hK t ht1 ht2 (fun j => y (τ j)) hanti
  rw [hsum_sq] at h0 hdt hdx hdxx
  have hcomp : ∀ v : StateVec N, ‖v τ‖ ≤ stateNorm v := fun v =>
    Finset.single_le_sum (f := fun σ => ‖v σ‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)
  exact ⟨(hcomp _).trans h0, (hcomp _).trans hdt,
    fun p => (hcomp _).trans (hdx (τ⁻¹ p)), fun p => (hcomp _).trans (hdxx (τ⁻¹ p))⟩

/-- Helper: `y ↦ exp(-(∑ j, (y j)^2) / c)` is integrable on `Fin N → ℝ` for `c > 0`. -/
lemma integrable_gaussian_rn {N : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : Fin N → ℝ => Real.exp (-(∑ j : Fin N, (y j) ^ 2) / c)) volume := by
  have hrew : (fun y : Fin N → ℝ => Real.exp (-(∑ j : Fin N, (y j) ^ 2) / c)) =
      fun y => ∏ j : Fin N, Real.exp (-(1 / c) * (y j) ^ 2) := by
    funext y; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring
  rw [hrew]
  exact integrable_fin_prod _ (fun _ => integrable_exp_neg_mul_sq (one_div_pos.mpr hc))

/-- Helper: `yangHeatTermPoly` is continuous in `x` on `ℝ^N`. -/
lemma continuous_yangHeatTermPoly_x {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (π : PermN N) {P : (Fin N → ℂ) → ℂ} (hP_cont : Continuous P)
    {CP : ℝ} (hP_le : ∀ z, ‖P z‖ ≤ CP * (1 + ∑ r : Fin N, ‖z r‖ ^ 2))
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) (τ : PermN N) :
    Continuous fun x : Fin N → ℝ => yangHeatTermPoly a t (canonContour N a) π P Ψ x τ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  unfold yangHeatTermPoly
  cases N with
  | zero => exact continuous_of_discreteTopology.continuousAt
  | succ m =>
    let c := canonContour (m + 1) a
    obtain ⟨R, M, hR_nn, hM_nn, hA_le⟩ := stateNorm_yangA_chamberFT_le ha ha π hcont hcomp
    let B0 : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (m + 1) => |c r|)
    have hB0_nn : 0 ≤ B0 := (abs_nonneg (c 0)).trans (Finset.le_sup' (fun r => |c r|) (Finset.mem_univ 0))
    obtain ⟨Kq, hKq_nn, hKq⟩ := quad_gauss_dom (N := m + 1) (half_pos ht) hB0_nn
    let C_pw : ℝ := Real.exp (∑ j : Fin (m + 1), |c (π j)| * (|x₀ j| + 1))
    let C_g : ℝ := Real.exp ((t / 2) * ∑ r : Fin (m + 1), (c r) ^ 2)
    obtain ⟨C_A, hCA_eq⟩ : ∃ v : ℝ, v = ((1 + 2 * a / a) ^ ((m + 1) * (m + 1)) *
      ((Fintype.card (PermN (m + 1)) : ℝ) * (2 * R) ^ (m + 1) * M)) * Real.exp (R * ∑ r : Fin (m + 1), |c r|) := ⟨_, rfl⟩
    have hCA_nn : 0 ≤ C_A := by
      rw [hCA_eq]
      exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) hM_nn)) (Real.exp_pos _).le
    have hCpw_nn : 0 ≤ C_pw := (Real.exp_pos _).le
    have hCg_nn : 0 ≤ C_g := (Real.exp_pos _).le
    have hCP_nn : 0 ≤ max CP 0 := le_max_right _ _
    have hcoef_nn : 0 ≤ max CP 0 * C_pw * C_g * C_A :=
      mul_nonneg (mul_nonneg (mul_nonneg hCP_nn hCpw_nn) hCg_nn) hCA_nn
    refine continuousAt_const.mul ?_
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun k => (max CP 0 * C_pw * C_g * C_A * Kq) * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹) ?_ ?_
      ((integrable_prod_inv_one_add_sq (m + 1)).const_mul _) ?_
    · refine Eventually.of_forall fun x =>
        (integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π) hP_cont hP_le hcont hcomp x τ).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      refine Eventually.of_forall fun k => ?_
      simp only [norm_mul]
      have hsq_nn : 0 ≤ 1 + ∑ r : Fin (m + 1), ‖contourPt c k r‖ ^ 2 :=
        add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h1 : ‖P (contourPt c k)‖ ≤ max CP 0 * (1 + ∑ r, ‖contourPt c k r‖ ^ 2) :=
        (hP_le _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_nn)
      have hpw : ‖planeWave x π (contourPt c k)‖ ≤ C_pw := by
        rw [planeWave_norm_eq]; dsimp only [C_pw]; refine Real.exp_le_exp.mpr ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hxj : |x j| ≤ |x₀ j| + 1 := by
          have h1' : |x j - x₀ j| < 1 := by
            have := (norm_le_pi_norm (x - x₀) j).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
            simpa [Real.norm_eq_abs] using this
          linarith [(abs_sub_abs_le_abs_sub (x j) (x₀ j))]
        have him : (contourPt c k (π j)).im = c (π j) := by simp [contourPt]
        rw [him]
        calc -(c (π j) * x j) ≤ |c (π j) * x j| := neg_le_abs _
          _ = |c (π j)| * |x j| := abs_mul _ _
          _ ≤ |c (π j)| * (|x₀ j| + 1) := mul_le_mul_of_nonneg_left hxj (abs_nonneg _)
      have h3 : ‖gaussFactor t (contourPt c k)‖ = C_g * Real.exp (-(t / 2) * ∑ r, (k r) ^ 2) := by
        rw [gaussFactor_norm]
        have hre_im : ∀ r : Fin (m + 1), (contourPt c k r).re ^ 2 - (contourPt c k r).im ^ 2 = (k r) ^ 2 - (c r) ^ 2 := by
          intro r; simp [contourPt]
        simp_rw [hre_im, Finset.sum_sub_distrib]
        have hsub : -(t / 2) * ((∑ r : Fin (m + 1), (k r) ^ 2) - ∑ r : Fin (m + 1), (c r) ^ 2) =
            (t / 2) * ∑ r : Fin (m + 1), (c r) ^ 2 + (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) := by ring
        rw [hsub, Real.exp_add]
      have h4 : ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖ ≤ C_A := by
        rw [hCA_eq]
        exact (Finset.single_le_sum (f := fun σ => ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) σ‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans (hA_le c (canonContour_sep ha π) k)
      have h5 := hKq k c (fun r => Finset.le_sup' (fun s => |c s|) (Finset.mem_univ r))
      have hCg_exp_nn : 0 ≤ C_g * Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2) :=
        mul_nonneg hCg_nn (Real.exp_pos _).le
      calc ‖P (contourPt c k)‖ * ‖planeWave x π (contourPt c k)‖ * ‖gaussFactor t (contourPt c k)‖ *
              ‖yangA a π (contourPt c k) (chamberFT Ψ (contourPt c k)) τ‖
          ≤ (max CP 0 * (1 + ∑ r, ‖contourPt c k r‖ ^ 2)) * C_pw *
              (C_g * Real.exp (-(t / 2) * ∑ r, (k r) ^ 2)) * C_A := by
            rw [h3]
            have ha1 := mul_le_mul h1 hpw (norm_nonneg _) (mul_nonneg hCP_nn hsq_nn)
            have ha2 := mul_le_mul_of_nonneg_right ha1 hCg_exp_nn
            exact mul_le_mul ha2 h4 (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hCP_nn hsq_nn) hCpw_nn) hCg_exp_nn)
        _ = (max CP 0 * C_pw * C_g * C_A) *
              ((1 + ∑ r : Fin (m + 1), ‖(k r : ℂ) + (c r : ℂ) * Complex.I‖ ^ 2) *
                Real.exp (-(t / 2) * ∑ r : Fin (m + 1), (k r) ^ 2)) := by
            simp only [contourPt]; ring
        _ ≤ (max CP 0 * C_pw * C_g * C_A) * (Kq * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h5 hcoef_nn
        _ = (max CP 0 * C_pw * C_g * C_A * Kq) * ∏ r : Fin (m + 1), (1 + (k r) ^ 2)⁻¹ := by ring
    · refine Eventually.of_forall fun k => ?_
      exact (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finset_sum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))))).mul
        continuous_const).mul continuous_const).continuousAt

lemma continuous_yangHeatVec_x {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) (τ : PermN N) :
    Continuous fun x : Fin N → ℝ => yangHeatVec a t Ψ x τ := by
  unfold yangHeatVec yangHeatVecOn
  simp only [Finset.sum_apply]
  refine continuous_finset_sum _ fun π _ => ?_
  simpa [yangHeatTerm, yangHeatTermPoly, canonContour] using
    continuous_yangHeatTermPoly_x ha ht π (P := fun _ => 1) continuous_const
      (CP := 1) (fun z => by simp; positivity) hcont hcomp τ

lemma continuous_yangHeatDt_x {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) (τ : PermN N) :
    Continuous fun x : Fin N → ℝ => yangHeatDt a t Ψ x τ := by
  unfold yangHeatDt
  simp only [Finset.sum_apply]
  refine continuous_finset_sum _ fun π _ =>
    continuous_yangHeatTermPoly_x ha ht π
      (continuous_const.mul (continuous_finset_sum _ fun r _ => (continuous_apply r).pow 2))
      (CP := 1 / 2) (fun z => by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc ‖∑ r : Fin N, (z r) ^ 2‖ ≤ ∑ r : Fin N, ‖(z r) ^ 2‖ := norm_sum_le _ _
          _ = ∑ r : Fin N, ‖z r‖ ^ 2 := by simp [norm_pow]
          _ ≤ 1 + ∑ r : Fin N, ‖z r‖ ^ 2 := by linarith)
      hcont hcomp τ

lemma continuous_yangHeatDx_x {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) (j : Fin N) (τ : PermN N) :
    Continuous fun x : Fin N → ℝ => yangHeatDx a t Ψ x j τ := by
  unfold yangHeatDx
  simp only [Finset.sum_apply]
  refine continuous_finset_sum _ fun π _ =>
    continuous_yangHeatTermPoly_x ha ht π
      (continuous_const.mul (continuous_apply (π j)))
      (CP := 1) (fun z => by
        rw [norm_mul, Complex.norm_I, one_mul, one_mul]
        have h1 : ‖z (π j)‖ ≤ 1 + ‖z (π j)‖ ^ 2 := by nlinarith [norm_nonneg (z (π j))]
        have h2 : ‖z (π j)‖ ^ 2 ≤ ∑ r : Fin N, ‖z r‖ ^ 2 :=
          Finset.single_le_sum (f := fun r : Fin N => ‖z r‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (π j))
        linarith)
      hcont hcomp τ

lemma continuous_yangHeatDxx_x {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → StateVec N}
    (hcont : ∀ τ, Continuous fun y => Ψ y τ)
    (hcomp : ∀ τ, HasCompactSupport fun y => Ψ y τ) (j : Fin N) (τ : PermN N) :
    Continuous fun x : Fin N → ℝ => yangHeatDxx a t Ψ x j τ := by
  unfold yangHeatDxx
  simp only [Finset.sum_apply]
  refine continuous_finset_sum _ fun π _ =>
    continuous_yangHeatTermPoly_x ha ht π
      ((continuous_apply (π j)).pow 2).neg
      (CP := 1) (fun z => by
        rw [norm_neg, norm_pow, one_mul]
        have h2 : ‖z (π j)‖ ^ 2 ≤ ∑ r : Fin N, ‖z r‖ ^ 2 :=
          Finset.single_le_sum (f := fun r : Fin N => ‖z r‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (π j))
        linarith)
      hcont hcomp τ

/-- Helper: any function equal on each open `permChamber τ` to a continuous function is a.e. strongly measurable! -/
lemma aestronglyMeasurable_of_permChamber_continuous {N : ℕ} (f : (Fin N → ℝ) → ℂ)
    (g : PermN N → (Fin N → ℝ) → ℂ) (hg : ∀ τ, Continuous (g τ))
    (heq : ∀ τ, ∀ y ∈ permChamber τ, f y = g τ y) :
    AEStronglyMeasurable f volume := by
  let h : (Fin N → ℝ) → ℂ := fun y => ∑ τ : PermN N, (permChamber τ).indicator (g τ) y
  have hh_meas : Measurable h :=
    Finset.measurable_sum _ fun τ _ => (hg τ).measurable.indicator (measurableSet_permChamber τ)
  refine hh_meas.aestronglyMeasurable.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (volume_compl_distinctSet N)] with y hy
  simp only [compl_compl] at hy
  rw [← iUnion_permChamber N, mem_iUnion] at hy
  obtain ⟨τ, hτ⟩ := hy
  dsimp only [h]
  rw [Finset.sum_eq_single τ]
  · rw [Set.indicator_of_mem hτ, heq τ y hτ]
  · intro σ _ hne
    exact Set.indicator_of_not_mem (fun hσ => Set.disjoint_left.mp (permChamber_disjoint hne) hσ hτ) _
  · intro h; exact absurd (Finset.mem_univ τ) h

/-- `L¹` and `L²` membership of `yangHeatScalar`, `yangHeatTimeDeriv`, `yangHeatPartial`, `yangHeatSecond`. -/
theorem yangHeatScalar_integrable_and_memLp {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) :
    (Integrable (yangHeatScalar a t Ψ) volume ∧ MemLp (yangHeatScalar a t Ψ) 2 volume) ∧
    (Integrable (yangHeatTimeDeriv a t Ψ) volume ∧ MemLp (yangHeatTimeDeriv a t Ψ) 2 volume) ∧
    (∀ p : Fin N, Integrable (yangHeatPartial a t Ψ p) volume ∧ MemLp (yangHeatPartial a t Ψ p) 2 volume) ∧
    (∀ p : Fin N, Integrable (yangHeatSecond a t Ψ p) volume ∧ MemLp (yangHeatSecond a t Ψ p) 2 volume) := by
  obtain ⟨K, hK_nn, hK⟩ := yangHeatScalar_all_gaussian_decay ha ht le_rfl hΨc hΨk
  have hg1 : Integrable (fun y : Fin N → ℝ => K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * t))) volume :=
    (integrable_gaussian_rn (by positivity : 0 < 4 * t)).const_mul K
  have hg2 : Integrable (fun y : Fin N → ℝ => (K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * t))) ^ 2) volume := by
    have hrew : (fun y : Fin N → ℝ => (K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * t))) ^ 2) =
        fun y => K ^ 2 * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (2 * t)) := by
      funext y; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [hrew]; exact (integrable_gaussian_rn (by positivity : 0 < 2 * t)).const_mul (K ^ 2)
  have hmake : ∀ (f : (Fin N → ℝ) → ℂ), AEStronglyMeasurable f volume →
      (∀ y, ‖f y‖ ≤ K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * t))) →
      Integrable f volume ∧ MemLp f 2 volume := by
    intro f hmeas hbd
    refine ⟨hg1.mono' hmeas (Eventually.of_forall hbd),
      (memLp_two_iff_integrable_sq_norm hmeas).mpr (hg2.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun y => ?_))⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd y) 2
  have hVc := vecOfScalar_continuous hΨc
  have hVk := vecOfScalar_hasCompactSupport hΨk
  refine ⟨hmake _ ?_ (fun y => (hK t le_rfl le_rfl y).1),
          hmake _ ?_ (fun y => (hK t le_rfl le_rfl y).2.1),
          fun p => hmake _ ?_ (fun y => (hK t le_rfl le_rfl y).2.2.1 p),
          fun p => hmake _ ?_ (fun y => (hK t le_rfl le_rfl y).2.2.2 p)⟩
  · exact aestronglyMeasurable_of_permChamber_continuous _
      (fun τ y => yangHeatVec a t (vecOfScalar Ψ) (fun j => y (τ j)) τ)
      (fun τ => (continuous_yangHeatVec_x ha ht hVc hVk τ).comp (continuous_pi fun j => continuous_apply (τ j)))
      (fun τ y hy => unfoldCont_eq_on_permChamber _ hy)
  · exact aestronglyMeasurable_of_permChamber_continuous _
      (fun τ y => yangHeatDt a t (vecOfScalar Ψ) (fun j => y (τ j)) τ)
      (fun τ => (continuous_yangHeatDt_x ha ht hVc hVk τ).comp (continuous_pi fun j => continuous_apply (τ j)))
      (fun τ y hy => unfoldCont_eq_on_permChamber _ hy)
  · exact aestronglyMeasurable_of_permChamber_continuous _
      (fun τ y => yangHeatDx a t (vecOfScalar Ψ) (fun j => y (τ j)) (τ⁻¹ p) τ)
      (fun τ => (continuous_yangHeatDx_x ha ht hVc hVk (τ⁻¹ p) τ).comp (continuous_pi fun j => continuous_apply (τ j)))
      (fun τ y hy => yangHeatPartial_eq_on_permChamber a t Ψ p hy)
  · exact aestronglyMeasurable_of_permChamber_continuous _
      (fun τ y => yangHeatDxx a t (vecOfScalar Ψ) (fun j => y (τ j)) (τ⁻¹ p) τ)
      (fun τ => (continuous_yangHeatDxx_x ha ht hVc hVk (τ⁻¹ p) τ).comp (continuous_pi fun j => continuous_apply (τ j)))
      (fun τ y hy => yangHeatSecond_eq_on_permChamber a t Ψ p hy)

/-! ### Part 3: Coordinate-slice wall-crossing geometry -/

/-- When all coordinates of `y` other than `p` are pairwise distinct, crossing `s = y q` (`q ≠ p`)
along `s ↦ Function.update y p s` transitions from `permChamber (τ * adjSwap i hi)` (for `s < y q`)
to `permChamber τ` (for `s > y q`), with `τ i = p` and `τ (i+1) = q`. -/
theorem coord_slice_crossing {N : ℕ} (y : Fin N → ℝ) (p q : Fin N) (hpq : q ≠ p)
    (hdist : ∀ r₁ r₂ : Fin N, r₁ ≠ p → r₂ ≠ p → r₁ ≠ r₂ → y r₁ ≠ y r₂) :
    ∃ (δ : ℝ) (τ : PermN N) (i : ℕ) (hi : i + 1 < N),
      0 < δ ∧
      τ ⟨i, by omega⟩ = p ∧ τ ⟨i + 1, hi⟩ = q ∧
      (∀ s ∈ Ioo (y q) (y q + δ), Function.update y p s ∈ permChamber τ) ∧
      (∀ s ∈ Ioo (y q - δ) (y q), Function.update y p s ∈ permChamber (τ * adjSwap i hi)) := by
  let S : Finset (Fin N) := Finset.univ.filter fun r => r ≠ p ∧ r ≠ q
  have hδ_ex : ∃ δ > 0, ∀ r ∈ S, δ ≤ |y r - y q| := by
    by_cases hne : S.Nonempty
    · let δ := S.inf' hne (fun r => |y r - y q|)
      have hpos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun r hr => by
        have hmem := (Finset.mem_filter.mp hr).2
        exact abs_pos.mpr (sub_ne_zero.mpr (hdist r q hmem.1 hpq hmem.2))
      exact ⟨δ, hpos, fun r hr => Finset.inf'_le (fun r => |y r - y q|) hr⟩
    · exact ⟨1, zero_lt_one, fun r hr => absurd ⟨r, hr⟩ hne⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
  let y_plus : Fin N → ℝ := Function.update y p (y q + δ / 2)
  have hy_plus_dist : y_plus ∈ distinctSet N := by
    intro r₁ r₂ hr heq
    by_cases h1 : r₁ = p
    · have h2 : r₂ ≠ p := fun h => hr (h1.trans h.symm)
      rw [h1] at heq
      simp only [y_plus, Function.update_self, Function.update_of_ne h2] at heq
      by_cases h2q : r₂ = q
      · rw [h2q] at heq; linarith
      · have := hδ_le r₂ (by simp [S, h2, h2q])
        rw [← heq] at this
        have : |y q + δ / 2 - y q| = δ / 2 := by rw [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        linarith
    · by_cases h2 : r₂ = p
      · rw [h2] at heq
        simp only [y_plus, Function.update_self, Function.update_of_ne h1] at heq
        by_cases h1q : r₁ = q
        · rw [h1q] at heq; linarith
        · have := hδ_le r₁ (by simp [S, h1, h1q])
          rw [heq] at this
          have : |y q + δ / 2 - y q| = δ / 2 := by rw [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
          linarith
      · simp only [y_plus, Function.update_of_ne h1, Function.update_of_ne h2] at heq
        exact hdist r₁ r₂ h1 h2 hr heq
  rw [← iUnion_permChamber N, mem_iUnion] at hy_plus_dist
  obtain ⟨τ, hτ⟩ := hy_plus_dist
  have hlt_pq : τ⁻¹ p < τ⁻¹ q := by
    by_contra hge
    push_neg at hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · have := hτ (τ⁻¹ q) (τ⁻¹ p) hlt
      simp only [Equiv.Perm.apply_inv_self, y_plus, Function.update_self, Function.update_of_ne hpq] at this
      linarith
    · exact hpq (τ⁻¹.injective heq)
  -- No index lies strictly between `τ⁻¹ p` and `τ⁻¹ q`!
  have hadj : (τ⁻¹ q).val = (τ⁻¹ p).val + 1 := by
    by_contra hne
    have hstep : (τ⁻¹ p).val + 1 < (τ⁻¹ q).val :=
      Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hlt_pq) (Ne.symm hne)
    let k : Fin N := ⟨(τ⁻¹ p).val + 1, by have := (τ⁻¹ q).isLt; omega⟩
    have hk1 : τ⁻¹ p < k := by simp [Fin.lt_def, k]
    have hk2 : k < τ⁻¹ q := by simp [Fin.lt_def, k]; exact hstep
    have h1 := hτ (τ⁻¹ p) k hk1
    have h2 := hτ k (τ⁻¹ q) hk2
    simp only [Equiv.Perm.apply_inv_self, y_plus, Function.update_self, Function.update_of_ne hpq] at h1 h2
    have hrp : τ k ≠ p := fun h => hk1.ne' (by rw [← h, Equiv.Perm.inv_apply_self])
    have hrq : τ k ≠ q := fun h => hk2.ne (by rw [← h, Equiv.Perm.inv_apply_self])
    simp only [Function.update_of_ne hrp] at h1 h2
    have hbd := hδ_le (τ k) (by simp [S, hrp, hrq])
    rw [abs_of_pos (sub_pos.mpr h2)] at hbd; linarith
  let i : ℕ := (τ⁻¹ p).val
  have hi : i + 1 < N := by rw [← hadj]; exact (τ⁻¹ q).isLt
  have hτi : τ ⟨i, by omega⟩ = p := by
    have : (⟨i, by omega⟩ : Fin N) = τ⁻¹ p := Fin.ext rfl
    rw [this, Equiv.Perm.apply_inv_self]
  have hτi1 : τ ⟨i + 1, hi⟩ = q := by
    have : (⟨i + 1, hi⟩ : Fin N) = τ⁻¹ q := Fin.ext hadj.symm
    rw [this, Equiv.Perm.apply_inv_self]
  -- Helper: any `r ∉ {p, q}` satisfies `y r > y q + δ/2 ↔ y r ≥ y q + δ` and `y r < y q + δ/2 ↔ y r ≤ y q - δ`
  have hsep_hi : ∀ r : Fin N, r ≠ p → r ≠ q → y q + δ / 2 < y r → y q + δ ≤ y r := by
    intro r hrp hrq hgt
    have := hδ_le r (by simp [S, hrp, hrq])
    rcases le_or_gt (y r) (y q) with hle | hgt'
    · linarith
    · rw [abs_of_pos (sub_pos.mpr hgt')] at this; linarith
  have hsep_lo : ∀ r : Fin N, r ≠ p → r ≠ q → y r < y q + δ / 2 → y r ≤ y q - δ := by
    intro r hrp hrq hlt
    have := hδ_le r (by simp [S, hrp, hrq])
    rcases le_or_gt (y r) (y q) with hle | hgt'
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at this; linarith
    · rw [abs_of_pos (sub_pos.mpr hgt')] at this; linarith
  refine ⟨δ, τ, i, hi, hδ_pos, hτi, hτi1, ?_, ?_⟩
  · -- `s ∈ (y q, y q + δ) → update y p s ∈ permChamber τ`
    intro s hs j₁ j₂ hj
    change Function.update y p s (τ j₂) < Function.update y p s (τ j₁)
    have hplus := hτ j₁ j₂ hj
    dsimp only [y_plus] at hplus
    by_cases h1 : τ j₁ = p
    · have h2 : τ j₂ ≠ p := fun h => hj.ne (τ.injective (h1.trans h.symm))
      rw [h1, Function.update_self, Function.update_of_ne h2] at hplus ⊢
      by_cases h2q : τ j₂ = q
      · rw [h2q]; exact hs.1
      · linarith [hsep_lo (τ j₂) h2 h2q hplus, hs.1]
    · by_cases h2 : τ j₂ = p
      · rw [h2, Function.update_self, Function.update_of_ne h1] at hplus ⊢
        by_cases h1q : τ j₁ = q
        · rw [h1q] at hplus; linarith
        · linarith [hsep_hi (τ j₁) h1 h1q hplus, hs.2]
      · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hplus ⊢; exact hplus
  · -- `s ∈ (y q - δ, y q) → update y p s ∈ permChamber (τ * adjSwap i hi)`
    intro s hs j₁ j₂ hj
    let σ := τ * adjSwap i hi
    change Function.update y p s (σ j₂) < Function.update y p s (σ j₁)
    have hσi : σ ⟨i, by omega⟩ = q := by simp [σ, Equiv.Perm.mul_apply, adjSwap, hτi1]
    have hσi1 : σ ⟨i + 1, hi⟩ = p := by simp [σ, Equiv.Perm.mul_apply, adjSwap, hτi]
    have hσ_other : ∀ j : Fin N, j ≠ ⟨i, by omega⟩ → j ≠ ⟨i + 1, hi⟩ → σ j = τ j := fun j hj1 hj2 => by
      simp [σ, Equiv.Perm.mul_apply, adjSwap, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    -- Compare `update y p s (σ j₂) < update y p s (σ j₁)`
    by_cases h1 : σ j₁ = p
    · have hj1 : j₁ = ⟨i + 1, hi⟩ := σ.injective (h1.trans hσi1.symm)
      have hj2_gt : (⟨i + 1, hi⟩ : Fin N) < j₂ := hj1 ▸ hj
      have h2p : σ j₂ ≠ p := fun h => hj.ne (σ.injective (h1.trans h.symm))
      have h2q : σ j₂ ≠ q := fun h => by
        have : j₂ = ⟨i, by omega⟩ := σ.injective (h.trans hσi.symm)
        rw [this] at hj2_gt; simp [Fin.lt_def] at hj2_gt
      have hσ2 : σ j₂ = τ j₂ := hσ_other j₂ (fun h => by rw [h] at hj2_gt; simp [Fin.lt_def] at hj2_gt) hj2_gt.ne'
      have hplus := hτ ⟨i, by omega⟩ j₂ (lt_trans (by simp [Fin.lt_def]) hj2_gt)
      dsimp only [y_plus] at hplus
      rw [hτi, Function.update_self, Function.update_of_ne (hσ2 ▸ h2p)] at hplus
      rw [h1, Function.update_self, Function.update_of_ne h2p, hσ2]
      linarith [hsep_lo (τ j₂) (hσ2 ▸ h2p) (hσ2 ▸ h2q) hplus, hs.1]
    · by_cases h2 : σ j₂ = p
      · have hj2 : j₂ = ⟨i + 1, hi⟩ := σ.injective (h2.trans hσi1.symm)
        have hj1_lt : j₁ < ⟨i + 1, hi⟩ := hj2 ▸ hj
        rw [h2, Function.update_self, Function.update_of_ne h1]
        by_cases h1q : σ j₁ = q
        · rw [h1q]; exact hs.2
        · have hj1_ne : j₁ ≠ ⟨i, by omega⟩ := fun h => h1q (by rw [h, hσi])
          have hj1_lti : j₁ < ⟨i, by omega⟩ := by
            have h1v : j₁.val < i + 1 := hj1_lt
            have hne : j₁.val ≠ i := fun hv => hj1_ne (Fin.ext hv)
            exact Fin.lt_def.mpr (by dsimp only; omega)
          have hσ1 : σ j₁ = τ j₁ := hσ_other j₁ hj1_ne hj1_lt.ne
          have hplus := hτ j₁ ⟨i, by omega⟩ hj1_lti
          dsimp only [y_plus] at hplus
          rw [hτi, Function.update_self, Function.update_of_ne (hσ1 ▸ h1)] at hplus
          rw [hσ1]
          linarith [hsep_hi (τ j₁) (hσ1 ▸ h1) (hσ1 ▸ h1q) hplus, hs.2]
      · -- Neither `σ j₁` nor `σ j₂` is `p`!
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
        by_cases h1q : σ j₁ = q
        · have hj1 : j₁ = ⟨i, by omega⟩ := σ.injective (h1q.trans hσi.symm)
          have hj2_gt : (⟨i + 1, hi⟩ : Fin N) < j₂ := by
            have hne : j₂ ≠ ⟨i + 1, hi⟩ := fun h => h2 (by rw [h, hσi1])
            have hgt : i < j₂.val := by
              have hlt' : (⟨i, by omega⟩ : Fin N) < j₂ := hj1 ▸ hj
              exact hlt'
            have hnev : j₂.val ≠ i + 1 := fun hv => hne (Fin.ext hv)
            exact Fin.lt_def.mpr (by dsimp only; omega)
          have hσ2 : σ j₂ = τ j₂ := hσ_other j₂ (by rw [← hj1]; exact hj.ne') hj2_gt.ne'
          have hplus := hτ ⟨i + 1, hi⟩ j₂ hj2_gt
          dsimp only [y_plus] at hplus
          rw [hτi1, Function.update_of_ne hpq, Function.update_of_ne (hσ2 ▸ h2)] at hplus
          rw [h1q, hσ2]; exact hplus
        · by_cases h2q : σ j₂ = q
          · have hj2 : j₂ = ⟨i, by omega⟩ := σ.injective (h2q.trans hσi.symm)
            have hj1_lt : j₁ < ⟨i, by omega⟩ := hj2 ▸ hj
            have hσ1 : σ j₁ = τ j₁ := hσ_other j₁ hj1_lt.ne (lt_trans hj1_lt (by simp [Fin.lt_def])).ne
            have hplus := hτ j₁ ⟨i + 1, hi⟩ (lt_trans hj1_lt (by simp [Fin.lt_def]))
            dsimp only [y_plus] at hplus
            rw [hτi1, Function.update_of_ne hpq, Function.update_of_ne (hσ1 ▸ h1)] at hplus
            rw [h2q, hσ1]; exact hplus
          · have hσ1 : σ j₁ = τ j₁ := hσ_other j₁ (fun h => h1q (by rw [h, hσi])) (fun h => h1 (by rw [h, hσi1]))
            have hσ2 : σ j₂ = τ j₂ := hσ_other j₂ (fun h => h2q (by rw [h, hσi])) (fun h => h2 (by rw [h, hσi1]))
            have hplus : Function.update y p (y q + δ / 2) (τ j₂) < Function.update y p (y q + δ / 2) (τ j₁) := hτ j₁ j₂ hj
            rw [← hσ1, ← hσ2, Function.update_of_ne h1, Function.update_of_ne h2] at hplus
            exact hplus

/-- Along any distinct-spectator 1D coordinate line `s ↦ Function.update y p s`,
`yangHeatScalar a t Ψ` is continuous at every crossing `y q` (`q ≠ p`), and its left/right
derivative limits are explicitly given by `yangHeatDx`! -/
theorem yangHeatScalar_slice_limits {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ)
    (y : Fin N → ℝ) (p q : Fin N) (hpq : q ≠ p)
    (hdist : ∀ r₁ r₂ : Fin N, r₁ ≠ p → r₂ ≠ p → r₁ ≠ r₂ → y r₁ ≠ y r₂) :
    ∃ (τ : PermN N) (i : ℕ) (hi : i + 1 < N),
      τ ⟨i, by omega⟩ = p ∧ τ ⟨i + 1, hi⟩ = q ∧
      let xstar : Fin N → ℝ := fun j => Function.update y p (y q) (τ j)
      xstar ⟨i, by omega⟩ = xstar ⟨i + 1, hi⟩ ∧
      Tendsto (fun s => yangHeatScalar a t Ψ (Function.update y p s)) (𝓝[>] (y q))
        (𝓝 (yangHeatVec a t (vecOfScalar Ψ) xstar τ)) ∧
      Tendsto (fun s => yangHeatScalar a t Ψ (Function.update y p s)) (𝓝[<] (y q))
        (𝓝 (yangHeatVec a t (vecOfScalar Ψ) xstar τ)) ∧
      Tendsto (fun s => yangHeatPartial a t Ψ p (Function.update y p s)) (𝓝[>] (y q))
        (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ τ)) ∧
      Tendsto (fun s => yangHeatPartial a t Ψ p (Function.update y p s)) (𝓝[<] (y q))
        (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ (τ * adjSwap i hi))) := by
  obtain ⟨δ, τ, i, hi, hδ_pos, hτi, hτi1, hright_ch, hleft_ch⟩ := coord_slice_crossing y p q hpq hdist
  let xstar : Fin N → ℝ := fun j => Function.update y p (y q) (τ j)
  have hwall : xstar ⟨i, by omega⟩ = xstar ⟨i + 1, hi⟩ := by
    dsimp only [xstar]; rw [hτi, hτi1, Function.update_self, Function.update_of_ne hpq]
  have hVc := vecOfScalar_continuous hΨc
  have hVk := vecOfScalar_hasCompactSupport hΨk
  have hwc := congrFun (yangHeatVec_wall_continuity ha ht hVc hVk i hi hwall) τ
  simp only [rightAct_apply] at hwc
  have hxstar_swap : (fun j => Function.update y p (y q) ((τ * adjSwap i hi) j)) = xstar := by
    funext j
    simp only [Equiv.Perm.mul_apply, adjSwap, xstar]
    by_cases h1 : j = ⟨i, by omega⟩
    · rw [h1, Equiv.swap_apply_left, hτi, hτi1, Function.update_self, Function.update_of_ne hpq]
    · by_cases h2 : j = ⟨i + 1, hi⟩
      · rw [h2, Equiv.swap_apply_right, hτi, hτi1, Function.update_self, Function.update_of_ne hpq]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hτinv_p : τ⁻¹ p = ⟨i, by omega⟩ := (Equiv.Perm.inv_eq_iff_eq).mpr hτi.symm
  have hσinv_p : (τ * adjSwap i hi)⁻¹ p = ⟨i + 1, hi⟩ := by
    rw [Equiv.Perm.inv_eq_iff_eq]; simp [Equiv.Perm.mul_apply, adjSwap, hτi]
  have hcont_upd : ∀ σ : PermN N, Continuous fun s : ℝ => fun j : Fin N => Function.update y p s (σ j) := fun σ =>
    continuous_pi fun j => by
      by_cases hj : σ j = p
      · have hfn : (fun s : ℝ => Function.update y p s (σ j)) = id := funext fun s => by rw [hj, Function.update_self]; rfl
        rw [hfn]; exact continuous_id
      · have hfn : (fun s : ℝ => Function.update y p s (σ j)) = fun _ => y (σ j) := funext fun s => Function.update_of_ne hj s y
        rw [hfn]; exact continuous_const
  refine ⟨τ, i, hi, hτi, hτi1, hwall, ?_, ?_, ?_, ?_⟩
  · -- Right limit of `u`
    have hlim : Tendsto (fun s : ℝ => yangHeatVec a t (vecOfScalar Ψ) (fun j => Function.update y p s (τ j)) τ)
        (𝓝[>] (y q)) (𝓝 (yangHeatVec a t (vecOfScalar Ψ) xstar τ)) :=
      ((continuous_yangHeatVec_x ha ht hVc hVk τ).comp (hcont_upd τ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right (y q) hδ_pos)] with s hs
    exact (unfoldCont_eq_on_permChamber _ (hright_ch s hs)).symm
  · -- Left limit of `u` (using wall continuity `hwc`!)
    have hlim : Tendsto (fun s : ℝ => yangHeatVec a t (vecOfScalar Ψ)
        (fun j => Function.update y p s ((τ * adjSwap i hi) j)) (τ * adjSwap i hi))
        (𝓝[<] (y q)) (𝓝 (yangHeatVec a t (vecOfScalar Ψ) xstar (τ * adjSwap i hi))) := by
      have h1 := ((continuous_yangHeatVec_x ha ht hVc hVk (τ * adjSwap i hi)).comp
        (hcont_upd (τ * adjSwap i hi))).continuousAt (x := y q)
      change ContinuousAt _ (y q) at h1
      have h1' : Tendsto (fun s : ℝ => yangHeatVec a t (vecOfScalar Ψ)
          (fun j => Function.update y p s ((τ * adjSwap i hi) j)) (τ * adjSwap i hi))
          (𝓝 (y q)) (𝓝 (yangHeatVec a t (vecOfScalar Ψ) xstar (τ * adjSwap i hi))) := by
        simpa only [Function.comp_apply, hxstar_swap] using h1.tendsto
      exact h1'.mono_left nhdsWithin_le_nhds
    rw [hwc] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (y q) hδ_pos)] with s hs
    exact (unfoldCont_eq_on_permChamber _ (hleft_ch s hs)).symm
  · -- Right limit of `∂_p u`
    have hlim : Tendsto (fun s : ℝ => yangHeatDx a t (vecOfScalar Ψ)
        (fun j => Function.update y p s (τ j)) ⟨i, by omega⟩ τ)
        (𝓝[>] (y q)) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ τ)) :=
      ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i, by omega⟩ τ).comp
        (hcont_upd τ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right (y q) hδ_pos)] with s hs
    rw [yangHeatPartial_eq_on_permChamber a t Ψ p (hright_ch s hs), hτinv_p]
  · -- Left limit of `∂_p u`
    have hlim : Tendsto (fun s : ℝ => yangHeatDx a t (vecOfScalar Ψ)
        (fun j => Function.update y p s ((τ * adjSwap i hi) j)) ⟨i + 1, hi⟩ (τ * adjSwap i hi))
        (𝓝[<] (y q)) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ (τ * adjSwap i hi))) := by
      have h1 := ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i + 1, hi⟩ (τ * adjSwap i hi)).comp
        (hcont_upd (τ * adjSwap i hi))).continuousAt (x := y q)
      have h1' : Tendsto (fun s : ℝ => yangHeatDx a t (vecOfScalar Ψ)
          (fun j => Function.update y p s ((τ * adjSwap i hi) j)) ⟨i + 1, hi⟩ (τ * adjSwap i hi))
          (𝓝 (y q)) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ (τ * adjSwap i hi))) := by
        simpa only [Function.comp_apply, hxstar_swap] using h1.tendsto
      exact h1'.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (y q) hδ_pos)] with s hs
    rw [yangHeatPartial_eq_on_permChamber a t Ψ p (hleft_ch s hs), hσinv_p]

/-- Pointwise derivative of `s ↦ yangHeatScalar a t Ψ (update y p s)` and `yangHeatPartial`
on any open chamber `permChamber τ`. -/
theorem hasDerivAt_yangHeatScalar_slice {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ)
    (y : Fin N → ℝ) (p : Fin N) {s : ℝ} (hs : Function.update y p s ∈ distinctSet N) :
    HasDerivAt (fun u => yangHeatScalar a t Ψ (Function.update y p u))
      (yangHeatPartial a t Ψ p (Function.update y p s)) s ∧
    HasDerivAt (fun u => yangHeatPartial a t Ψ p (Function.update y p u))
      (yangHeatSecond a t Ψ p (Function.update y p s)) s := by
  rw [← iUnion_permChamber N, mem_iUnion] at hs
  obtain ⟨τ, hτ⟩ := hs
  have hopen : IsOpen {u : ℝ | Function.update y p u ∈ permChamber τ} :=
    (isOpen_permChamber τ).preimage (continuous_pi fun r => by
      by_cases hr : r = p
      · subst hr; simpa using continuous_id
      · simp [Function.update_of_ne hr, continuous_const])
  have hmem : {u : ℝ | Function.update y p u ∈ permChamber τ} ∈ 𝓝 s := hopen.mem_nhds hτ
  let x₀ : Fin N → ℝ := fun j => Function.update y p s (τ j)
  have hupd_eq : ∀ u : ℝ, (fun j => Function.update y p u (τ j)) = Function.update x₀ (τ⁻¹ p) u := by
    intro u; funext j
    by_cases hj : j = τ⁻¹ p
    · rw [hj, Equiv.Perm.apply_inv_self, Function.update_self, Function.update_self]
    · have hne : τ j ≠ p := fun h => hj ((Equiv.Perm.inv_eq_iff_eq).mpr h.symm).symm
      simp [x₀, Function.update_of_ne hj, Function.update_of_ne hne]
  have hx0_self : x₀ (τ⁻¹ p) = s := by
    dsimp only [x₀]; rw [Equiv.Perm.apply_inv_self, Function.update_self]
  have hVc := vecOfScalar_continuous hΨc
  have hVk := vecOfScalar_hasCompactSupport hΨk
  constructor
  · have hd := hasDerivAt_yangHeatVec_coord ha ht hVc hVk x₀ (τ⁻¹ p) τ
    rw [hx0_self] at hd
    rw [yangHeatPartial_eq_on_permChamber a t Ψ p hτ]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with u hu
    change unfoldCont (yangHeatVec a t (vecOfScalar Ψ)) (Function.update y p u) = _
    rw [unfoldCont_eq_on_permChamber _ hu, hupd_eq u]
  · have hd := hasDerivAt_yangHeatDx_coord ha ht hVc hVk x₀ (τ⁻¹ p) τ
    rw [hx0_self] at hd
    rw [yangHeatSecond_eq_on_permChamber a t Ψ p hτ]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with u hu
    rw [yangHeatPartial_eq_on_permChamber a t Ψ p hu, hupd_eq u]

/-- Helper: sorted breakpoints `b : Fin m → ℝ` of `{y r | r ≠ p}` when pairwise distinct! -/
lemma exists_sorted_other_coords {m : ℕ} (y : Fin (m + 1) → ℝ) (p : Fin (m + 1))
    (hdist : ∀ r₁ r₂ : Fin (m + 1), r₁ ≠ p → r₂ ≠ p → r₁ ≠ r₂ → y r₁ ≠ y r₂) :
    ∃ (e : Fin m ≃ {q : Fin (m + 1) // q ≠ p}),
      StrictMono (fun r : Fin m => y (e r).1) := by
  let f : Fin m → ℝ := fun k => y (p.succAbove k)
  let σ : Equiv.Perm (Fin m) := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hinj : Function.Injective (f ∘ σ) := by
    intro a b hab
    have hne : p.succAbove (σ a) = p.succAbove (σ b) := by
      by_contra h
      exact hdist _ _ (Fin.succAbove_ne p _) (Fin.succAbove_ne p _) h hab
    exact σ.injective (Fin.succAbove_right_injective hne)
  let e : Fin m ≃ {q : Fin (m + 1) // q ≠ p} :=
    { toFun := fun r => ⟨p.succAbove (σ r), Fin.succAbove_ne p _⟩
      invFun := fun q => σ⁻¹ (Classical.choose (Fin.exists_succAbove_eq q.2))
      left_inv := fun r => by
        dsimp only
        have hspec := Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne p (σ r)))
        have := Fin.succAbove_right_injective hspec
        simp [this]
      right_inv := fun q => by
        apply Subtype.ext; dsimp only
        rw [Equiv.Perm.apply_inv_self]
        exact Classical.choose_spec (Fin.exists_succAbove_eq q.2) }
  exact ⟨e, hmono.strictMono_of_injective hinj⟩

/-- Helper: almost every spectator tuple `y_rest : Fin m → ℝ` has pairwise distinct coordinates. -/
lemma ae_distinct_spectators {m : ℕ} :
    ∀ᵐ z : Fin m → ℝ ∂volume, z ∈ distinctSet m := by
  filter_upwards [compl_mem_ae_iff.mpr (volume_compl_distinctSet m)] with z hz
  simpa using hz

/-! ### Part 4: Weak coordinate derivatives & scale-one contact trace -/

/-- `yangHeatScalar a t Ψ` has weak coordinate partial derivative `yangHeatPartial a t Ψ p`
for every `p : Fin N` and `t > 0`! -/
theorem isDirectionalWeak_yangHeatScalar {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) (p : Fin N) :
    IsDirectionalWeak (Pi.single p 1) (yangHeatScalar a t Ψ) (yangHeatPartial a t Ψ p) := by
  cases N with
  | zero => exact p.elim0
  | succ m =>
    intro φ hφ hφc
    have hmem := yangHeatScalar_integrable_and_memLp ha ht hΨc hΨk
    have htest := compactTest_memLp hφ.continuous hφc
    have hdtest := derivativeTest_memLp hφ hφc (Pi.single p 1)
    have hInt1 : Integrable (fun y => φ y • yangHeatPartial a t Ψ p y) volume :=
      WeakContact.kernel_pairing_integrable htest (hmem.2.2.1 p).2
    have hInt2 : Integrable (fun y => fderiv ℝ φ y (Pi.single p 1) • yangHeatScalar a t Ψ y) volume :=
      WeakContact.kernel_pairing_integrable hdtest hmem.1.2
    rw [← integral_add hInt1 hInt2]
    -- Apply Fubini along coordinate `p` via `piFinSuccAbove`!
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) p
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume := by
      simpa [Measure.volume_eq_prod] using (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) p).symm e
    rw [← hmp.integral_comp']
    have hcomp_int : Integrable (fun q : ℝ × (Fin m → ℝ) =>
        φ (e.symm q) • yangHeatPartial a t Ψ p (e.symm q) +
          fderiv ℝ φ (e.symm q) (Pi.single p 1) • yangHeatScalar a t Ψ (e.symm q)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr (hInt1.add hInt2)
    rw [integral_prod_symm _ hcomp_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_distinct_spectators (m := m), hcomp_int.prod_left_ae] with z hz hint_z
    let y₀ : Fin (m + 1) → ℝ := e.symm (0, z)
    have hupd_symm : ∀ s : ℝ, e.symm (s, z) = Function.update y₀ p s := by
      intro s; funext r
      by_cases hr : r = p
      · subst hr; simp [e, y₀, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr
        simp [e, y₀, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Function.update_of_ne hr]
    have hdist_y0 : ∀ r₁ r₂ : Fin (m + 1), r₁ ≠ p → r₂ ≠ p → r₁ ≠ r₂ → y₀ r₁ ≠ y₀ r₂ := by
      intro r₁ r₂ h1 h2 hne
      obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq h2
      have hk : k₁ ≠ k₂ := fun h => hne (congrArg p.succAbove h)
      have hy1 : y₀ (p.succAbove k₁) = z k₁ := by
        simp [y₀, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hy2 : y₀ (p.succAbove k₂) = z k₂ := by
        simp [y₀, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      rw [hy1, hy2]; exact hz k₁ k₂ hk
    obtain ⟨esort, hmono⟩ := exists_sorted_other_coords y₀ p hdist_y0
    let b : Fin m → ℝ := fun r => y₀ (esort r).1
    let F : ℝ → ℂ := fun s => φ (Function.update y₀ p s) • yangHeatScalar a t Ψ (Function.update y₀ p s)
    let F' : ℝ → ℂ := fun s =>
      φ (Function.update y₀ p s) • yangHeatPartial a t Ψ p (Function.update y₀ p s) +
        fderiv ℝ φ (Function.update y₀ p s) (Pi.single p 1) • yangHeatScalar a t Ψ (Function.update y₀ p s)
    have hF_lims : ∀ r : Fin m, ∃ L : ℂ,
        Tendsto F (𝓝[<] b r) (𝓝 L) ∧ Tendsto F (𝓝[>] b r) (𝓝 L) := by
      intro r
      obtain ⟨τ, i, hi, _, _, _, hr_lim, hl_lim, _, _⟩ :=
        yangHeatScalar_slice_limits ha ht hΨc hΨk y₀ p (esort r).1 (esort r).2 hdist_y0
      have hφ_cont : Continuous fun s : ℝ => φ (Function.update y₀ p s) :=
        hφ.continuous.comp (continuous_pi fun j => by
          by_cases hj : j = p
          · subst hj; simpa using continuous_id
          · simp [Function.update_of_ne hj, continuous_const])
      refine ⟨φ (Function.update y₀ p (b r)) • yangHeatVec a t (vecOfScalar Ψ)
          (fun j => Function.update y₀ p (b r) (τ j)) τ,
        (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul hl_lim,
        (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul hr_lim⟩
    choose Lfn hL_left hL_right using hF_lims
    have hF_deriv : ∀ s : ℝ, (∀ r : Fin m, s ≠ b r) → HasDerivAt F (F' s) s := by
      intro s hs
      have hdist_s : Function.update y₀ p s ∈ distinctSet (m + 1) := by
        intro r₁ r₂ hr heq
        by_cases h1 : r₁ = p
        · have h2 : r₂ ≠ p := fun h => hr (h1.trans h.symm)
          rw [h1] at heq
          simp only [Function.update_self, Function.update_of_ne h2] at heq
          exact hs (esort.symm ⟨r₂, h2⟩) (by simpa [b] using heq)
        · by_cases h2 : r₂ = p
          · rw [h2] at heq
            simp only [Function.update_self, Function.update_of_ne h1] at heq
            exact hs (esort.symm ⟨r₁, h1⟩) (by simpa [b] using heq.symm)
          · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at heq
            exact hdist_y0 r₁ r₂ h1 h2 hr heq
      have hupd_deriv : HasDerivAt (fun u : ℝ => Function.update y₀ p u) (Pi.single p (1 : ℝ)) s := by
        rw [hasDerivAt_pi]
        intro r
        by_cases hr : r = p
        · subst hr; simpa [Pi.single_eq_same] using hasDerivAt_id s
        · simpa [Function.update_of_ne hr, Pi.single_eq_of_ne hr] using hasDerivAt_const s (y₀ r)
      have hφ_d : HasDerivAt (fun u : ℝ => φ (Function.update y₀ p u))
          (fderiv ℝ φ (Function.update y₀ p s) (Pi.single p 1)) s :=
        ((hφ.differentiable (by norm_num) (Function.update y₀ p s)).hasFDerivAt).comp_hasDerivAt s hupd_deriv
      have hu_d := (hasDerivAt_yangHeatScalar_slice ha ht hΨc hΨk y₀ p hdist_s).1
      simpa [F, F', add_comm] using hφ_d.smul hu_d
    have hF_zero_inf : Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 0) := by
      obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : Fin (m + 1) → ℝ)
      have hzero_big : ∀ s : ℝ, R < |s| → F s = 0 := fun s hs => by
        have hnot : Function.update y₀ p s ∉ tsupport φ := fun hmem => by
          have hb := hR hmem
          rw [Metric.mem_closedBall, dist_zero_right] at hb
          have hp_le : |s| ≤ ‖Function.update y₀ p s‖ := by
            have := norm_le_pi_norm (Function.update y₀ p s) p
            simpa [Real.norm_eq_abs] using this
          linarith
        have hφ0 : φ (Function.update y₀ p s) = 0 := image_eq_zero_of_nmem_tsupport hnot
        simp [F, hφ0]
      constructor
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Iio_mem_atBot (-max R 0)] with s hs
        have hlt : s < -max R 0 := hs
        exact (hzero_big s (by rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith [le_max_left R 0])).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioi_mem_atTop (max R 0)] with s hs
        have hgt : max R 0 < s := hs
        exact (hzero_big s (by rw [abs_of_pos (by linarith [le_max_right R 0])]; linarith [le_max_left R 0])).symm
    have hrew_int : (∫ s : ℝ, φ (e.symm (s, z)) • yangHeatPartial a t Ψ p (e.symm (s, z)) +
        fderiv ℝ φ (e.symm (s, z)) (Pi.single p 1) • yangHeatScalar a t Ψ (e.symm (s, z))) =
        ∫ s : ℝ, F' s := integral_congr_ae (Eventually.of_forall fun s => by simp [F', hupd_symm s])
    rw [hrew_int]
    have hint_F' : Integrable F' volume := hint_z.congr (Eventually.of_forall fun s => by simp [F', hupd_symm s])
    rw [integral_piecewise_hasDerivAt_of_tendsto b hmono F F' Lfn Lfn hint_F' hF_deriv hL_left hL_right
      hF_zero_inf.1 hF_zero_inf.2]
    simp

private lemma adjSwap_lt_of_lt_ne {N : ℕ} (r : ℕ) (hr : r + 1 < N) {a b : Fin N}
    (hab : a < b) (hne : ¬(a = ⟨r, by omega⟩ ∧ b = ⟨r + 1, hr⟩)) :
    adjSwap r hr a < adjSwap r hr b := by
  let r0 : Fin N := ⟨r, by omega⟩
  let r1 : Fin N := ⟨r + 1, hr⟩
  change Equiv.swap r0 r1 a < Equiv.swap r0 r1 b
  have h1 : a.val < b.val := hab
  by_cases ha0 : a = r0
  · have hb1 : b ≠ r1 := fun h => hne ⟨ha0, h⟩
    have hb0 : b ≠ r0 := by rw [← ha0]; exact hab.ne'
    have hgt : r + 1 < b.val := by
      have ha_v : a.val = r := congrArg Fin.val ha0
      have : b.val ≠ r + 1 := fun h => hb1 (Fin.ext h)
      omega
    rw [ha0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
    exact Fin.lt_def.mpr hgt
  · by_cases ha1 : a = r1
    · have ha_v : a.val = r + 1 := congrArg Fin.val ha1
      have hb0 : b ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp [r0] at this; omega
      have hb1 : b ≠ r1 := by rw [← ha1]; exact hab.ne'
      rw [ha1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
      exact Fin.lt_def.mpr (by dsimp [r0, r1]; omega)
    · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
      by_cases hb0 : b = r0
      · have hb_v : b.val = r := congrArg Fin.val hb0
        rw [hb0, Equiv.swap_apply_left]; exact Fin.lt_def.mpr (by dsimp [r0, r1]; omega)
      · by_cases hb1 : b = r1
        · have hb_v : b.val = r + 1 := congrArg Fin.val hb1
          have : a.val ≠ r := fun h => ha0 (Fin.ext h)
          rw [hb1, Equiv.swap_apply_right]
          exact Fin.lt_def.mpr (by dsimp [r0, r1]; omega)
        · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact hab

private lemma permInvCount_mul_adjSwap_lt {N : ℕ} {w : PermN N} (r : ℕ) (hr : r + 1 < N)
    (hwr : w ⟨r + 1, hr⟩ < w ⟨r, by omega⟩) :
    permInvCount (w * adjSwap r hr) + 1 = permInvCount w := by
  let s := adjSwap r hr
  let w' := w * s
  let r0 : Fin N := ⟨r, by omega⟩
  let r1 : Fin N := ⟨r + 1, hr⟩
  have hmem_rr : (r0, r1) ∈ (upperPairs N).filter fun p => w p.2 < w p.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩, hwr⟩
  have hcard_er : (((upperPairs N).filter fun p => w p.2 < w p.1).erase (r0, r1)).card + 1 = permInvCount w := by
    rw [Finset.card_erase_of_mem hmem_rr, ← permInvCount]
    have hpos : 0 < permInvCount w := Finset.card_pos.mpr ⟨(r0, r1), hmem_rr⟩
    omega
  rw [← hcard_er]
  congr 1
  unfold permInvCount
  refine Finset.card_bij (fun p _ => (s p.1, s p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp ⊢
    obtain ⟨h12, hinv⟩ := hp
    have hne_rr : p ≠ (r0, r1) := by
      intro heq; rw [heq] at hinv
      have hs0 : w' r0 = w r1 := by simp [w', s, adjSwap, r0, r1]
      have hs1 : w' r1 = w r0 := by simp [w', s, adjSwap, r0, r1]
      rw [hs0, hs1] at hinv
      exact lt_asymm hwr hinv
    have hlt_s : s p.1 < s p.2 :=
      adjSwap_lt_of_lt_ne r hr h12 fun ⟨h1, h2⟩ => hne_rr (Prod.ext h1 h2)
    refine ⟨?_, hlt_s, ?_⟩
    · intro heq
      have h1 : s p.1 = r0 := congrArg Prod.fst heq
      have h2 : s p.2 = r1 := congrArg Prod.snd heq
      have hsq : ∀ x, s (s x) = x := fun x => by
        have := Equiv.congr_fun (adjSwap_sq r hr) x; simpa [s] using this
      have h1' : p.1 = r1 := by
        have := congrArg s h1; rw [hsq] at this; rw [this]; simp [s, adjSwap, r0, r1]
      have h2' : p.2 = r0 := by
        have := congrArg s h2; rw [hsq] at this; rw [this]; simp [s, adjSwap, r0, r1]
      rw [h1', h2'] at h12
      exact absurd h12 (not_lt.mpr (Fin.le_def.mpr (by dsimp [r0, r1]; omega)))
    · simpa [w', Equiv.Perm.mul_apply] using hinv
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (s.injective (congrArg Prod.fst heq)) (s.injective (congrArg Prod.snd heq))
  · intro q hq
    simp only [upperPairs, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨hne, h12, hinv⟩ := hq
    have hsq : ∀ x, s (s x) = x := fun x => by
      have := Equiv.congr_fun (adjSwap_sq r hr) x; simpa [s] using this
    refine ⟨(s q.1, s q.2), ?_, Prod.ext (hsq q.1) (hsq q.2)⟩
    simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adjSwap_lt_of_lt_ne r hr h12 fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2), by
      show w' (s q.2) < w' (s q.1)
      simp only [w', Equiv.Perm.mul_apply, hsq]; exact hinv⟩

/-- Helper: `yangHeatScalar a t Ψ` is continuous on ALL of `ℝ^N` along any line that only crosses
simple walls, and in particular for a.e. spectator `w : Cartesian n × ℝ`, `cartesianTrace` recovers
pointwise wall evaluation `u(t, fromRelative (w, 0))`! -/
theorem yangHeatScalar_continuous_everywhere {N : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) :
    Continuous (yangHeatScalar a t Ψ) := by
  -- Proof: for any `y₀`, every `y` close enough to `y₀` sorts via some `τ` that agrees with `y₀`'s
  -- tie-blocks, i.e., `τ⁻¹ * τ₀` lies in the subgroup generated by adjacent transpositions within
  -- tie-blocks of `y₀` — wait: even simpler, every permutation `τ` sorting `-y₀` (`Antitone (y₀ ∘ τ)`)
  -- gives the SAME value `yangHeatVec a t Ψ (y₀ ∘ τ) τ`!
  -- Proof of tie-invariance: if `Antitone (y₀ ∘ τ₁)` and `Antitone (y₀ ∘ τ₂)`, then `y₀ ∘ τ₁ = y₀ ∘ τ₂ =: x₀`,
  -- and `σ := τ₁⁻¹ * τ₂` fixes `x₀` (`x₀ ∘ σ = x₀`). Any permutation fixing an antitone vector `x₀`
  -- is a product of adjacent transpositions `adjSwap i hi` with `x₀ i = x₀ (i+1)`!
  have htie_inv : ∀ (x₀ : Fin N → ℝ) (hx₀ : Antitone x₀) (σ : PermN N),
      (∀ j, x₀ (σ j) = x₀ j) →
      rightAct σ (yangHeatVec a t (vecOfScalar Ψ) x₀) = yangHeatVec a t (vecOfScalar Ψ) x₀ := by
    intro x₀ hx₀ σ hfix
    -- Induction on inversion count `permInvCount σ`!
    induction hcnt : permInvCount σ generalizing σ with
    | zero =>
      have hσ1 : σ = 1 := by
        by_contra hne
        obtain ⟨m₀, hm₀, hst⟩ := perm_prefix_sum_strict_of_ne_one hne
        -- Wait: simpler! If `permInvCount σ = 0`, then `σ` is strictly monotone hence `σ = 1`!
        have hmono : Monotone σ := by
          intro a b hab
          rcases lt_or_eq_of_le hab with hlt | rfl
          · by_contra hgt; push_neg at hgt
            have hmem : (a, b) ∈ (upperPairs N).filter fun p => σ p.2 < σ p.1 := by
              simp [upperPairs, hlt, hgt]
            have hpos : 0 < permInvCount σ := Finset.card_pos.mpr ⟨(a, b), hmem⟩
            omega
          · exact le_rfl
        exact hne (Equiv.ext fun j => by
          have := (Tuple.sort_eq_refl_iff_monotone).mpr hmono
          -- `σ` is monotone bijection on `Fin N`, hence `id`!
          have hst : StrictMono σ := hmono.strictMono_of_injective σ.injective
          have heq : (id : Fin N → Fin N) ∘ σ = id ∘ (1 : PermN N) :=
            Tuple.unique_monotone hst.monotone monotone_id
          exact congrFun heq j)
      rw [hσ1, rightAct_one]; rfl
    | succ d ih =>
      -- There exists an adjacent inversion `i` (`σ (i+1) < σ i`)!
      have hex_adj : ∃ i : ℕ, ∃ hi : i + 1 < N, σ ⟨i + 1, hi⟩ < σ ⟨i, by omega⟩ := by
        by_contra hall; push_neg at hall
        have hmono : Monotone σ := by
          intro a b hab
          induction hdiff : b.val - a.val generalizing a b with
          | zero => have : a = b := Fin.ext (by omega); rw [this]
          | succ k ihk =>
            have hlt : a.val < b.val := by omega
            have ha1 : a.val + 1 < N := by have := b.isLt; omega
            have h1 : σ a ≤ σ ⟨a.val + 1, ha1⟩ := hall a.val ha1
            have h2 : σ ⟨a.val + 1, ha1⟩ ≤ σ b :=
              ihk (a := ⟨a.val + 1, ha1⟩) (b := b) (Fin.le_def.mpr (by dsimp; omega)) (by dsimp; omega)
            exact h1.trans h2
        have hzero : permInvCount σ = 0 := by
          unfold permInvCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp; simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact not_lt_of_ge (hmono hp.le)
        omega
      obtain ⟨i, hi, hinv⟩ := hex_adj
      -- Since `x₀` is antitone and `σ (i+1) < σ i`, we have `x₀ (σ i) ≤ x₀ (σ (i+1))`,
      -- i.e., `x₀ i ≤ x₀ (i+1)`, and also `x₀ (i+1) ≤ x₀ i` since `x₀` is antitone! Hence `x₀ i = x₀ (i+1)`!
      have hwall : x₀ ⟨i, by omega⟩ = x₀ ⟨i + 1, hi⟩ := by
        have h1 : x₀ ⟨i + 1, hi⟩ ≤ x₀ ⟨i, by omega⟩ := hx₀ (by simp [Fin.le_def])
        have h2 : x₀ (σ ⟨i, by omega⟩) ≤ x₀ (σ ⟨i + 1, hi⟩) := hx₀ hinv.le
        rw [hfix, hfix] at h2
        exact le_antisymm h2 h1
      let σ' := σ * adjSwap i hi
      have hfix' : ∀ j, x₀ (σ' j) = x₀ j := fun j => by
        simp only [σ', Equiv.Perm.mul_apply, hfix]
        by_cases h1 : j = ⟨i, by omega⟩
        · subst h1; simp [adjSwap, hwall]
        · by_cases h2 : j = ⟨i + 1, hi⟩
          · subst h2; simp [adjSwap, hwall]
          · simp [adjSwap, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hcnt' : permInvCount σ' = d := by
        -- Multiplying on the right by `adjSwap i hi` when `σ (i+1) < σ i` drops inversion count by exactly 1!
        have h1 := permInvCount_mul_adjSwap_lt (w := σ) i hi hinv
        rw [hcnt] at h1
        change permInvCount σ' + 1 = d + 1 at h1
        omega
      have hwc := yangHeatVec_wall_continuity ha ht (vecOfScalar_continuous hΨc)
        (vecOfScalar_hasCompactSupport hΨk) i hi hwall
      have hσ_eq : σ = σ' * adjSwap i hi := by simp [σ', mul_assoc, adjSwap_sq]
      rw [hσ_eq, rightAct_mul, Module.End.mul_apply, hwc]
      exact ih σ' hfix' hcnt'
  -- Now prove continuity at any `y₀ : Fin N → ℝ`!
  rw [continuous_iff_continuousAt]
  intro y₀
  -- There exists `δ > 0` such that whenever `‖y - y₀‖ < δ`, `Antitone (y₀ ∘ Tuple.sort (-y))`!
  let S : Finset (Fin N × Fin N) := Finset.univ.filter fun p => y₀ p.1 ≠ y₀ p.2
  have hδ_ex : ∃ δ > 0, ∀ p ∈ S, 2 * δ ≤ |y₀ p.1 - y₀ p.2| := by
    by_cases hne : S.Nonempty
    · let m := S.inf' hne (fun p => |y₀ p.1 - y₀ p.2|)
      have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun p hp =>
        abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
      exact ⟨m / 2, half_pos hm, fun p hp => by linarith [Finset.inf'_le (fun p : Fin N × Fin N => |y₀ p.1 - y₀ p.2|) hp]⟩
    · exact ⟨1, zero_lt_one, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
  have hVc := vecOfScalar_continuous hΨc
  have hVk := vecOfScalar_hasCompactSupport hΨk
  -- For EVERY `τ` with `Antitone (y₀ ∘ τ)`, `y ↦ yangHeatVec (y ∘ τ) τ` is continuous and at `y₀` equals `yangHeatScalar y₀`!
  have hval_eq : ∀ τ : PermN N, Antitone (y₀ ∘ τ) →
      yangHeatVec a t (vecOfScalar Ψ) (fun j => y₀ (τ j)) τ = yangHeatScalar a t Ψ y₀ := by
    intro τ hanti
    let τ₀ : PermN N := Tuple.sort (fun i => -y₀ i)
    have hanti0 : Antitone (y₀ ∘ τ₀) := fun i j hij => by
      have hm := Tuple.monotone_sort (fun r => -y₀ r) hij
      change -y₀ (τ₀ i) ≤ -y₀ (τ₀ j) at hm; change y₀ (τ₀ j) ≤ y₀ (τ₀ i); linarith
    have heq_x : y₀ ∘ τ = y₀ ∘ τ₀ := Tuple.unique_antitone hanti hanti0
    have hfun_eq : (fun j => y₀ (τ j)) = fun j => y₀ (τ₀ j) := funext (congrFun heq_x)
    let σ : PermN N := τ₀⁻¹ * τ
    have hfix : ∀ j, (fun r => y₀ (τ₀ r)) (σ j) = (fun r => y₀ (τ₀ r)) j := fun j => by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.Perm.apply_inv_self]
      exact congrFun heq_x j
    have hinv := congrFun (htie_inv (fun r => y₀ (τ₀ r)) hanti0 σ hfix) τ₀
    simp only [rightAct_apply, σ, mul_inv_cancel_left] at hinv
    unfold yangHeatScalar unfoldCont
    rw [hfun_eq]; exact hinv
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- For each `τ` with `Antitone (y₀ ∘ τ)`, pick `δ_τ > 0` from continuity of `y ↦ yangHeatVec (y ∘ τ) τ`!
  let T : Finset (PermN N) := Finset.univ.filter fun τ => Antitone (y₀ ∘ τ)
  have hT_ne : T.Nonempty := ⟨Tuple.sort (fun i => -y₀ i), by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i j hij
    have hm := Tuple.monotone_sort (fun r => -y₀ r) hij
    change -y₀ _ ≤ -y₀ _ at hm; change y₀ _ ≤ y₀ _; linarith⟩
  have hcont_τ : ∀ τ ∈ T, ∃ d > 0, ∀ y : Fin N → ℝ, dist y y₀ < d →
      dist (yangHeatVec a t (vecOfScalar Ψ) (fun j => y (τ j)) τ) (yangHeatScalar a t Ψ y₀) < ε := by
    intro τ hτ
    have hc : Continuous fun y : Fin N → ℝ => yangHeatVec a t (vecOfScalar Ψ) (fun j => y (τ j)) τ :=
      (continuous_yangHeatVec_x ha ht hVc hVk τ).comp (continuous_pi fun j => continuous_apply (τ j))
    obtain ⟨d, hd, hle⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
    refine ⟨d, hd, fun y hy => ?_⟩
    rw [← hval_eq τ (Finset.mem_filter.mp hτ).2]
    exact hle hy
  choose dfn hdf_pos hdf_le using fun τ : T => hcont_τ τ.1 τ.2
  let d_min : ℝ := min δ (T.attach.inf' (Finset.attach_nonempty_iff.mpr hT_ne) dfn)
  have hd_min_pos : 0 < d_min := lt_min hδ_pos ((Finset.lt_inf'_iff _).mpr fun τ _ => hdf_pos τ)
  refine ⟨d_min, hd_min_pos, fun y hy => ?_⟩
  let τ : PermN N := Tuple.sort (fun i => -y i)
  have hτ_mem : τ ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i j hij
    refine le_of_not_lt fun hlt => ?_
    have hlt' : y₀ (τ i) < y₀ (τ j) := hlt
    have hsep : 2 * δ ≤ |y₀ (τ i) - y₀ (τ j)| := hδ_le (τ i, τ j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt hlt'⟩)
    rw [abs_of_neg (sub_neg.mpr hlt')] at hsep
    have hy1 : |y (τ i) - y₀ (τ i)| < δ := by
      have := (norm_le_pi_norm (y - y₀) (τ i)).trans_lt (by
        rw [← dist_eq_norm]; exact hy.trans_le (min_le_left _ _))
      simpa [Real.norm_eq_abs] using this
    have hy2 : |y (τ j) - y₀ (τ j)| < δ := by
      have := (norm_le_pi_norm (y - y₀) (τ j)).trans_lt (by
        rw [← dist_eq_norm]; exact hy.trans_le (min_le_left _ _))
      simpa [Real.norm_eq_abs] using this
    have hm := Tuple.monotone_sort (fun r => -y r) hij
    change -y (τ i) ≤ -y (τ j) at hm
    linarith [(abs_lt.mp hy1).2, (abs_lt.mp hy2).1]
  have hy_d : dist y y₀ < dfn ⟨τ, hτ_mem⟩ :=
    hy.trans_le ((min_le_right _ _).trans (Finset.inf'_le dfn (Finset.mem_attach T ⟨τ, hτ_mem⟩)))
  exact hdf_le ⟨τ, hτ_mem⟩ y hy_d

set_option maxHeartbeats 400000 in
/-- Scale-one contact trace of `yangHeatScalar a t Ψ` equals its pointwise restriction
to the coincidence hyperplane `x_p = x_q`! -/
theorem cartesianTrace_yangHeatScalar_ae {n : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : Cartesian (n + 2) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    cartesianTrace i j (yangHeatScalar a t Ψ)
      (fun x => (1 / 2 : ℝ) • (yangHeatPartial a t Ψ i x - yangHeatPartial a t Ψ (i.succAbove j) x)) =ᵐ[volume]
      fun w => yangHeatScalar a t Ψ ((toRelative i j).symm (w, 0)) := by
  let u := yangHeatScalar a t Ψ
  let g := fun x => (1 / 2 : ℝ) • (yangHeatPartial a t Ψ i x - yangHeatPartial a t Ψ (i.succAbove j) x)
  have hu_cont : Continuous u := yangHeatScalar_continuous_everywhere ha ht hΨc hΨk
  obtain ⟨K, hK_nn, hK⟩ := yangHeatScalar_all_gaussian_decay ha ht le_rfl hΨc hΨk
  -- For a.e. `w = (w₁, c) : Cartesian n × ℝ`, all `n + 1` numbers `{w₁ k} ∪ {c}` are pairwise distinct!
  have hae_w : ∀ᵐ w : Cartesian n × ℝ ∂volume,
      (∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → w.1 k₁ ≠ w.1 k₂) ∧ (∀ k : Fin n, w.1 k ≠ w.2) := by
    let e : (Cartesian n × ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.prodComm).trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hmp : MeasurePreserving e volume volume := by
      have h1 : MeasurePreserving (MeasurableEquiv.prodComm : Cartesian n × ℝ ≃ᵐ ℝ × Cartesian n) volume volume := by
        simpa [Measure.volume_eq_prod] using Measure.measurePreserving_swap (μ := (volume : Measure (Cartesian n))) (ν := (volume : Measure ℝ))
      have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
      exact h2.comp h1
    have hnull : volume (e ⁻¹' (distinctSet (n + 1))ᶜ) = 0 := by
      have hmeas : MeasurableSet (distinctSet (n + 1))ᶜ := by
        have : distinctSet (n + 1) = ⋃ τ : PermN (n + 1), permChamber τ := (iUnion_permChamber (n + 1)).symm
        rw [this]; exact (MeasurableSet.iUnion fun τ => measurableSet_permChamber τ).compl
      rw [hmp.measure_preimage hmeas.nullMeasurableSet]
      exact volume_compl_distinctSet (n + 1)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
    simp only [mem_compl_iff, mem_preimage, not_not] at hw
    have he0 : e w 0 = w.2 := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, MeasurableEquiv.prodComm]
    have hes : ∀ k : Fin n, e w k.succ = w.1 k := fun k => by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, MeasurableEquiv.prodComm]
    refine ⟨fun k₁ k₂ hk => ?_, fun k => ?_⟩
    · rw [← hes k₁, ← hes k₂]; exact hw k₁.succ k₂.succ (Fin.succ_injective _ |>.ne hk)
    · rw [← hes k, ← he0]; exact hw k.succ 0 (Fin.succ_ne_zero k)
  filter_upwards [hae_w] with w hw
  -- Compute `traceAtScale 1 (r ↦ u (fromRelative (w, r))) (r ↦ g (fromRelative (w, r)))` via 1D piecewise FTC!
  let γ : ℝ → Cartesian (n + 2) := fun r => (toRelative i j).symm (w, r)
  have hγ_cont : Continuous γ := (fromRelative_continuous i j).comp (continuous_const.prodMk continuous_id)
  -- Finite set of collision values of `r`: `0`, and `± 2 * (w.1 k - w.2)`!
  let badFin : Finset ℝ :=
    insert (0 : ℝ) ((Finset.univ.image fun k : Fin n => 2 * (w.1 k - w.2)) ∪
                    (Finset.univ.image fun k : Fin n => 2 * (w.2 - w.1 k)))
  let badList : List ℝ := badFin.sort (· ≤ ·)
  let m : ℕ := badList.length
  let b : Fin m → ℝ := fun r => badList.get r
  have hb_strict : StrictMono b := by
    intro r₁ r₂ hr
    have hnd := Finset.sort_nodup (· ≤ ·) badFin
    have hst := Finset.sort_sorted (· ≤ ·) badFin
    exact lt_of_le_of_ne (List.pairwise_iff_get.mp hst r₁ r₂ hr)
      (fun h => hr.ne (List.nodup_iff_injective_get.mp hnd h))
  have hbad_mem : ∀ r : ℝ, (∃ r₀ : Fin m, r = b r₀) ↔ r ∈ badFin := fun r => by
    constructor
    · rintro ⟨r₀, rfl⟩; exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
    · intro hr
      obtain ⟨r₀, hr₀⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hr)
      exact ⟨r₀, hr₀.symm⟩
  -- For `r ∉ badFin`, `γ r ∈ distinctSet (n + 2)`!
  have hγ_dist : ∀ r : ℝ, (∀ r₀ : Fin m, r ≠ b r₀) → γ r ∈ distinctSet (n + 2) := by
    intro r hr
    have hnot : r ∉ badFin := fun h => by
      obtain ⟨r₀, rfl⟩ := (hbad_mem r).mpr h; exact hr r₀ rfl
    have hr0 : r ≠ 0 := fun h => hnot (by simp [badFin, h])
    intro p₁ p₂ hp heq
    induction p₁ using i.succAboveCases with
    | x =>
      induction p₂ using i.succAboveCases with
      | x => exact hp rfl
      | p q₂ =>
        induction q₂ using j.succAboveCases with
        | x => simp [γ, fromRelative_first, fromRelative_second] at heq; exact hr0 (by linarith)
        | p k₂ =>
          simp [γ, fromRelative_first, fromRelative_spectator] at heq
          exact hnot (by
            simp only [badFin, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            exact Or.inr (Or.inl ⟨k₂, by linarith⟩))
    | p q₁ =>
      induction q₁ using j.succAboveCases with
      | x =>
        induction p₂ using i.succAboveCases with
        | x => simp [γ, fromRelative_first, fromRelative_second] at heq; exact hr0 (by linarith)
        | p q₂ =>
          induction q₂ using j.succAboveCases with
          | x => exact hp rfl
          | p k₂ =>
            simp [γ, fromRelative_second, fromRelative_spectator] at heq
            exact hnot (by
              simp only [badFin, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
              exact Or.inr (Or.inr ⟨k₂, by linarith⟩))
      | p k₁ =>
        induction p₂ using i.succAboveCases with
        | x =>
          simp [γ, fromRelative_first, fromRelative_spectator] at heq
          exact hnot (by
            simp only [badFin, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            exact Or.inr (Or.inl ⟨k₁, by linarith⟩))
        | p q₂ =>
          induction q₂ using j.succAboveCases with
          | x =>
            simp [γ, fromRelative_second, fromRelative_spectator] at heq
            exact hnot (by
              simp only [badFin, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
              exact Or.inr (Or.inr ⟨k₁, by linarith⟩))
          | p k₂ =>
            simp [γ, fromRelative_spectator] at heq
            have hk : k₁ ≠ k₂ := fun h => hp (by rw [h])
            exact hw.1 k₁ k₂ hk heq
  -- Define `F(r) := if r < 0 then exp(r) * u(γ r) else -exp(-r) * u(γ r)`!
  -- Its derivative away from `badFin` is `evenKernel 1 r • u(γ r) - oddKernel 1 r • g(γ r)`!
  let F : ℝ → ℂ := fun r => if r < 0 then (Real.exp r : ℂ) * u (γ r) else -(Real.exp (-r) : ℂ) * u (γ r)
  let F' : ℝ → ℂ := fun r => WeakContact.evenKernel 1 r • u (γ r) - WeakContact.oddKernel 1 r • g (γ r)
  have hF_deriv : ∀ r : ℝ, (∀ r₀ : Fin m, r ≠ b r₀) → HasDerivAt F (F' r) r := by
    intro r hr
    have hdist := hγ_dist r hr
    have hr0 : r ≠ 0 := fun h => hr (Classical.choose ((hbad_mem 0).mpr (by simp [badFin]))) (by
      rw [h]; exact Classical.choose_spec ((hbad_mem 0).mpr (by simp [badFin])))
    -- Derivative of `u ∘ γ` at `r` equals `g (γ r)`!
    have hu_d : HasDerivAt (fun s => u (γ s)) (g (γ r)) r := by
      rw [← iUnion_permChamber (n + 2), mem_iUnion] at hdist
      obtain ⟨τ, hτ⟩ := hdist
      have hopen : IsOpen {s : ℝ | γ s ∈ permChamber τ} := (isOpen_permChamber τ).preimage hγ_cont
      -- `s ↦ yangHeatVec (γ s ∘ τ) τ` is `C¹` with chain rule derivative `∑_l (∂_l vec) * (γ'(r) (τ l))`!
      have hVc := vecOfScalar_continuous hΨc
      have hVk := vecOfScalar_hasCompactSupport hΨk
      have hγ_d := fromRelative_slice_deriv i j w r
      -- Differentiate `yangHeatVec a t (vecOfScalar Ψ) (fun l => γ s (τ l)) τ` using `hasDerivAt_yangHeatVec_coord`!
      -- Even simpler: since `γ s` ONLY varies in coordinates `i` and `i.succAbove j`:
      -- `γ s = update (update (γ r) i (w.2 + s/2)) (i.succAbove j) (w.2 - s/2)`!
      let p₁ := i; let p₂ := i.succAbove j
      have hp12 : p₁ ≠ p₂ := (Fin.succAbove_ne i j).symm
      let x₀ : Cartesian (n + 2) := fun l => γ r (τ l)
      have hcomp_deriv : HasDerivAt (fun s => yangHeatVec a t (vecOfScalar Ψ) (fun l => γ s (τ l)) τ)
          ((1 / 2 : ℝ) • (yangHeatDx a t (vecOfScalar Ψ) x₀ (τ⁻¹ p₁) τ -
            yangHeatDx a t (vecOfScalar Ψ) x₀ (τ⁻¹ p₂) τ)) r := by
        -- Differentiate under the `k`-integral directly via `yangHeatVec`? Wait: we already have
        -- `HasFDerivAt`? No, we have `HasDerivAt` for `s ↦ yangHeatVec ... (γ s ∘ τ) τ` by differentiating
        -- the plane wave `planeWave (γ s ∘ τ) π z`!
        unfold yangHeatVec yangHeatVecOn yangHeatDx
        simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_sub, Finset.sum_sub_distrib,
          Finset.smul_sum]
        rw [← Finset.sum_sub_distrib]
        refine HasDerivAt.sum fun π _ => ?_
        unfold yangHeatTerm yangHeatTermPoly
        have hfac : (1 / 2 : ℝ) • (((2 * Real.pi : ℂ) ^ (n + 2))⁻¹ *
              ∫ k, (Complex.I * contourPt (canonContour (n + 2) a) k (π (τ⁻¹ p₁))) *
                planeWave x₀ π (contourPt (canonContour (n + 2) a) k) *
                gaussFactor t (contourPt (canonContour (n + 2) a) k) *
                yangA a π (contourPt (canonContour (n + 2) a) k) (chamberFT (vecOfScalar Ψ) (contourPt (canonContour (n + 2) a) k)) τ) -
            (1 / 2 : ℝ) • (((2 * Real.pi : ℂ) ^ (n + 2))⁻¹ *
              ∫ k, (Complex.I * contourPt (canonContour (n + 2) a) k (π (τ⁻¹ p₂))) *
                planeWave x₀ π (contourPt (canonContour (n + 2) a) k) *
                gaussFactor t (contourPt (canonContour (n + 2) a) k) *
                yangA a π (contourPt (canonContour (n + 2) a) k) (chamberFT (vecOfScalar Ψ) (contourPt (canonContour (n + 2) a) k)) τ) =
            ((2 * Real.pi : ℂ) ^ (n + 2))⁻¹ *
              ∫ k, (Complex.I * ((1 / 2 : ℂ) * (contourPt (canonContour (n + 2) a) k (π (τ⁻¹ p₁)) -
                  contourPt (canonContour (n + 2) a) k (π (τ⁻¹ p₂))))) *
                planeWave x₀ π (contourPt (canonContour (n + 2) a) k) *
                gaussFactor t (contourPt (canonContour (n + 2) a) k) *
                yangA a π (contourPt (canonContour (n + 2) a) k) (chamberFT (vecOfScalar Ψ) (contourPt (canonContour (n + 2) a) k)) τ := by
          let c := canonContour (n + 2) a
          have hint1 := integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π)
            (P := fun z => Complex.I * z (π (τ⁻¹ p₁))) (continuous_const.mul (continuous_apply _))
            (CP := 1) (fun z => by
              rw [norm_mul, Complex.norm_I, one_mul, one_mul]
              have h1 : ‖z (π (τ⁻¹ p₁))‖ ≤ 1 + ‖z (π (τ⁻¹ p₁))‖ ^ 2 := by nlinarith [norm_nonneg (z (π (τ⁻¹ p₁)))]
              have h2 : ‖z (π (τ⁻¹ p₁))‖ ^ 2 ≤ ∑ l, ‖z l‖ ^ 2 :=
                Finset.single_le_sum (f := fun l => ‖z l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
              linarith) hVc hVk x₀ τ
          have hint2 := integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π)
            (P := fun z => Complex.I * z (π (τ⁻¹ p₂))) (continuous_const.mul (continuous_apply _))
            (CP := 1) (fun z => by
              rw [norm_mul, Complex.norm_I, one_mul, one_mul]
              have h1 : ‖z (π (τ⁻¹ p₂))‖ ≤ 1 + ‖z (π (τ⁻¹ p₂))‖ ^ 2 := by nlinarith [norm_nonneg (z (π (τ⁻¹ p₂)))]
              have h2 : ‖z (π (τ⁻¹ p₂))‖ ^ 2 ≤ ∑ l, ‖z l‖ ^ 2 :=
                Finset.single_le_sum (f := fun l => ‖z l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
              linarith) hVc hVk x₀ τ
          simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
          rw [← mul_sub, ← mul_sub, mul_left_comm ((1 : ℂ) / 2), ← integral_sub hint1 hint2, ← integral_const_mul]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun k => by dsimp only [c]; ring)
        rw [hfac]
        refine HasDerivAt.const_mul _ ?_
        let c := canonContour (n + 2) a
        let G : ℝ → Cartesian (n + 2) → ℂ := fun s k =>
          planeWave (fun l => γ s (τ l)) π (contourPt c k) * gaussFactor t (contourPt c k) *
            yangA a π (contourPt c k) (chamberFT (vecOfScalar Ψ) (contourPt c k)) τ
        let G' : ℝ → Cartesian (n + 2) → ℂ := fun s k =>
          (Complex.I * ((1 / 2 : ℂ) * (contourPt c k (π (τ⁻¹ p₁)) - contourPt c k (π (τ⁻¹ p₂))))) *
            planeWave (fun l => γ s (τ l)) π (contourPt c k) * gaussFactor t (contourPt c k) *
            yangA a π (contourPt c k) (chamberFT (vecOfScalar Ψ) (contourPt c k)) τ
        have hderiv_k : ∀ k s, HasDerivAt (fun u => G u k) (G' s k) s := by
          intro k s
          have hsum : HasDerivAt (fun u : ℝ => ∑ l : Fin (n + 2), contourPt c k (π l) * (γ u (τ l) : ℂ))
              ((1 / 2 : ℂ) * (contourPt c k (π (τ⁻¹ p₁)) - contourPt c k (π (τ⁻¹ p₂)))) s := by
            have hterm : ∀ l : Fin (n + 2), HasDerivAt (fun u : ℝ => contourPt c k (π l) * (γ u (τ l) : ℂ))
                (contourPt c k (π l) * ((relativeDirection i j (τ l) : ℝ) : ℂ)) s := fun l => by
              have hcoord := (hasDerivAt_pi.mp (fromRelative_slice_deriv i j w s) (τ l)).ofReal_comp
              exact hcoord.const_mul _
            have htot := HasDerivAt.sum (u := Finset.univ) fun l _ => hterm l
            convert htot using 1
            have hval : ∀ l : Fin (n + 2), (relativeDirection i j (τ l) : ℝ) =
                if l = τ⁻¹ p₁ then 1 / 2 else if l = τ⁻¹ p₂ then -(1 / 2) else 0 := fun l => by
              by_cases h1 : l = τ⁻¹ p₁
              · subst h1; simp [relativeDirection, p₁, p₂, Pi.single_eq_same, Pi.single_eq_of_ne hp12]
              · by_cases h2 : l = τ⁻¹ p₂
                · subst h2; simp [relativeDirection, p₁, p₂, Pi.single_eq_same, Pi.single_eq_of_ne hp12.symm]
                · have hn1 : τ l ≠ p₁ := fun h => h1 ((Equiv.symm_apply_eq τ).mpr h.symm).symm
                  have hn2 : τ l ≠ p₂ := fun h => h2 ((Equiv.symm_apply_eq τ).mpr h.symm).symm
                  simp [relativeDirection, p₁, p₂, Pi.single_eq_of_ne hn1, Pi.single_eq_of_ne hn2, h1, h2]
            simp_rw [hval]
            have hne_inv : τ⁻¹ p₁ ≠ τ⁻¹ p₂ := fun h => hp12 (τ⁻¹.injective h)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (τ⁻¹ p₁)),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_inv.symm, Finset.mem_univ (τ⁻¹ p₂)⟩)]
            have hzero : ∑ l ∈ (Finset.univ.erase (τ⁻¹ p₁)).erase (τ⁻¹ p₂),
                contourPt c k (π l) * ((if l = τ⁻¹ p₁ then (1 / 2 : ℝ) else if l = τ⁻¹ p₂ then -(1 / 2) else 0 : ℝ) : ℂ) = 0 :=
              Finset.sum_eq_zero fun l hl => by
                have h2 := Finset.ne_of_mem_erase hl
                have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
                simp [h1, h2]
            rw [hzero, add_zero, if_pos rfl, if_neg hne_inv.symm, if_pos rfl]
            push_cast; ring
          have hpw := (hsum.const_mul Complex.I).cexp
          have hmul := (hpw.mul_const (gaussFactor t (contourPt c k))).mul_const
            (yangA a π (contourPt c k) (chamberFT (vecOfScalar Ψ) (contourPt c k)) τ)
          convert hmul using 1
          dsimp only [G']; unfold planeWave; ring
        -- Dominate `G' s k` on `s ∈ Metric.ball r 1`
        obtain ⟨R, M, hR_nn, hM_nn, hA_le⟩ := stateNorm_yangA_chamberFT_le ha ha π hVc hVk
        let B0 : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun l : Fin (n + 2) => |c l|)
        have hB0_nn : 0 ≤ B0 := (abs_nonneg (c 0)).trans (Finset.le_sup' (fun l => |c l|) (Finset.mem_univ 0))
        obtain ⟨Kq, hKq_nn, hKq⟩ := quad_gauss_dom (N := n + 2) (half_pos ht) hB0_nn
        let C_pw : ℝ := Real.exp (∑ l : Fin (n + 2), |c (π l)| * (|x₀ l| + 1))
        let C_g : ℝ := Real.exp ((t / 2) * ∑ l : Fin (n + 2), (c l) ^ 2)
        obtain ⟨C_A, hCA_eq⟩ : ∃ v : ℝ, v = ((1 + 2 * a / a) ^ ((n + 2) * (n + 2)) *
          ((Fintype.card (PermN (n + 2)) : ℝ) * (2 * R) ^ (n + 2) * M)) * Real.exp (R * ∑ l : Fin (n + 2), |c l|) := ⟨_, rfl⟩
        have hCA_nn : 0 ≤ C_A := by
          rw [hCA_eq]
          exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) hM_nn)) (Real.exp_pos _).le
        have hCpw_nn : 0 ≤ C_pw := (Real.exp_pos _).le
        have hCg_nn : 0 ≤ C_g := (Real.exp_pos _).le
        have hcoef_nn : 0 ≤ C_pw * C_g * C_A := mul_nonneg (mul_nonneg hCpw_nn hCg_nn) hCA_nn
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := 1) zero_lt_one
          (Eventually.of_forall fun s =>
            (integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π) (P := fun _ => 1) continuous_const
              (CP := 1) (fun z => by simp; positivity) hVc hVk (fun l => γ s (τ l)) τ).aestronglyMeasurable.congr
              (Eventually.of_forall fun k => by simp [G, c]))
          (by
            have h1 := integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π) (P := fun _ => 1)
              continuous_const (CP := 1) (fun z => by simp; positivity) hVc hVk x₀ τ
            simpa [G, x₀, c] using h1)
          (by
            refine (integrable_yangHeatTermPoly ha ht π (canonContour_poleFree ha π)
              (P := fun z => Complex.I * ((1 / 2 : ℂ) * (z (π (τ⁻¹ p₁)) - z (π (τ⁻¹ p₂)))))
              (continuous_const.mul (continuous_const.mul ((continuous_apply _).sub (continuous_apply _))))
              (CP := 1) (fun z => by
                rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul,
                  show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                have h1 : ‖z (π (τ⁻¹ p₁)) - z (π (τ⁻¹ p₂))‖ ≤ ‖z (π (τ⁻¹ p₁))‖ + ‖z (π (τ⁻¹ p₂))‖ := norm_sub_le _ _
                have ha1 : ‖z (π (τ⁻¹ p₁))‖ ≤ 1 + ‖z (π (τ⁻¹ p₁))‖ ^ 2 := by nlinarith [norm_nonneg (z (π (τ⁻¹ p₁)))]
                have ha2 : ‖z (π (τ⁻¹ p₂))‖ ≤ 1 + ‖z (π (τ⁻¹ p₂))‖ ^ 2 := by nlinarith [norm_nonneg (z (π (τ⁻¹ p₂)))]
                have hb1 : ‖z (π (τ⁻¹ p₁))‖ ^ 2 ≤ ∑ l, ‖z l‖ ^ 2 :=
                  Finset.single_le_sum (f := fun l => ‖z l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
                have hb2 : ‖z (π (τ⁻¹ p₂))‖ ^ 2 ≤ ∑ l, ‖z l‖ ^ 2 :=
                  Finset.single_le_sum (f := fun l => ‖z l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
                linarith) hVc hVk x₀ τ).aestronglyMeasurable)
          (Eventually.of_forall fun k s hs => by
            rw [Metric.mem_ball, Real.dist_eq] at hs
            dsimp only [G']
            rw [norm_mul, norm_mul, norm_mul]
            have hP : ‖Complex.I * ((1 / 2 : ℂ) * (contourPt c k (π (τ⁻¹ p₁)) - contourPt c k (π (τ⁻¹ p₂))))‖ ≤
                1 + ∑ l : Fin (n + 2), ‖contourPt c k l‖ ^ 2 := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul,
                show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              have h1 := norm_sub_le (contourPt c k (π (τ⁻¹ p₁))) (contourPt c k (π (τ⁻¹ p₂)))
              have ha1 : ‖contourPt c k (π (τ⁻¹ p₁))‖ ≤ 1 + ‖contourPt c k (π (τ⁻¹ p₁))‖ ^ 2 := by nlinarith [norm_nonneg (contourPt c k (π (τ⁻¹ p₁)))]
              have ha2 : ‖contourPt c k (π (τ⁻¹ p₂))‖ ≤ 1 + ‖contourPt c k (π (τ⁻¹ p₂))‖ ^ 2 := by nlinarith [norm_nonneg (contourPt c k (π (τ⁻¹ p₂)))]
              have hb1 : ‖contourPt c k (π (τ⁻¹ p₁))‖ ^ 2 ≤ ∑ l, ‖contourPt c k l‖ ^ 2 :=
                Finset.single_le_sum (f := fun l => ‖contourPt c k l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
              have hb2 : ‖contourPt c k (π (τ⁻¹ p₂))‖ ^ 2 ≤ ∑ l, ‖contourPt c k l‖ ^ 2 :=
                Finset.single_le_sum (f := fun l => ‖contourPt c k l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
              linarith
            have hpw : ‖planeWave (fun l => γ s (τ l)) π (contourPt c k)‖ ≤ C_pw := by
              rw [planeWave_norm_eq]; dsimp only [C_pw]; refine Real.exp_le_exp.mpr ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_le_sum fun l _ => ?_
              have hxl : |γ s (τ l)| ≤ |x₀ l| + 1 := by
                have hdiff : |γ s (τ l) - x₀ l| ≤ |s - r| / 2 := by
                  dsimp only [γ, x₀]
                  induction τ l using i.succAboveCases with
                  | x => simp [fromRelative_first]; rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                  | p q' =>
                    induction q' using j.succAboveCases with
                    | x => simp [fromRelative_second]; rw [← sub_div, abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                    | p k' => simp [fromRelative_spectator]; positivity
                linarith [abs_sub_abs_le_abs_sub (γ s (τ l)) (x₀ l), hs, hdiff]
              have him : (contourPt c k (π l)).im = c (π l) := by simp [contourPt]
              rw [him]
              calc -(c (π l) * γ s (τ l)) ≤ |c (π l) * γ s (τ l)| := neg_le_abs _
                _ = |c (π l)| * |γ s (τ l)| := abs_mul _ _
                _ ≤ |c (π l)| * (|x₀ l| + 1) := mul_le_mul_of_nonneg_left hxl (abs_nonneg _)
            have h3 : ‖gaussFactor t (contourPt c k)‖ = C_g * Real.exp (-(t / 2) * ∑ l, (k l) ^ 2) := by
              rw [gaussFactor_norm]
              have hre_im : ∀ l : Fin (n + 2), (contourPt c k l).re ^ 2 - (contourPt c k l).im ^ 2 = (k l) ^ 2 - (c l) ^ 2 := fun l => by simp [contourPt]
              simp_rw [hre_im, Finset.sum_sub_distrib]
              have hsub : -(t / 2) * ((∑ l, (k l) ^ 2) - ∑ l, (c l) ^ 2) =
                  (t / 2) * ∑ l, (c l) ^ 2 + (-(t / 2) * ∑ l, (k l) ^ 2) := by ring
              rw [hsub, Real.exp_add]
            have h4 : ‖yangA a π (contourPt c k) (chamberFT (vecOfScalar Ψ) (contourPt c k)) τ‖ ≤ C_A := by
              rw [hCA_eq]
              exact (Finset.single_le_sum (f := fun σ => ‖yangA a π (contourPt c k) (chamberFT (vecOfScalar Ψ) (contourPt c k)) σ‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans (hA_le c (canonContour_sep ha π) k)
            have h5 := hKq k c (fun l => Finset.le_sup' (fun q' => |c q'|) (Finset.mem_univ l))
            have hsq_nn : 0 ≤ 1 + ∑ l : Fin (n + 2), ‖contourPt c k l‖ ^ 2 :=
              add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hCg_exp_nn : 0 ≤ C_g * Real.exp (-(t / 2) * ∑ l : Fin (n + 2), (k l) ^ 2) :=
              mul_nonneg hCg_nn (Real.exp_pos _).le
            calc _ ≤ (1 + ∑ l, ‖contourPt c k l‖ ^ 2) * C_pw * (C_g * Real.exp (-(t / 2) * ∑ l, (k l) ^ 2)) * C_A := by
                  rw [h3]
                  have ha1 := mul_le_mul hP hpw (norm_nonneg _) hsq_nn
                  have ha2 := mul_le_mul_of_nonneg_right ha1 hCg_exp_nn
                  exact mul_le_mul ha2 h4 (norm_nonneg _) (mul_nonneg (mul_nonneg hsq_nn hCpw_nn) hCg_exp_nn)
              _ = (C_pw * C_g * C_A) * ((1 + ∑ l, ‖(k l : ℂ) + (c l : ℂ) * Complex.I‖ ^ 2) * Real.exp (-(t / 2) * ∑ l, (k l) ^ 2)) := by
                  simp only [contourPt]; ring
              _ ≤ (C_pw * C_g * C_A * Kq) * ∏ l, (1 + (k l) ^ 2)⁻¹ := by
                  have := mul_le_mul_of_nonneg_left h5 hcoef_nn; linarith)
          ((integrable_prod_inv_one_add_sq (n + 2)).const_mul (C_pw * C_g * C_A * Kq))
          (Eventually.of_forall fun k s _ => hderiv_k k s)).2
      rw [show g (γ r) = (1 / 2 : ℝ) • (yangHeatDx a t (vecOfScalar Ψ) x₀ (τ⁻¹ p₁) τ -
            yangHeatDx a t (vecOfScalar Ψ) x₀ (τ⁻¹ p₂) τ) from by
        dsimp only [g, p₁, p₂, x₀]
        rw [yangHeatPartial_eq_on_permChamber a t Ψ i hτ, yangHeatPartial_eq_on_permChamber a t Ψ (i.succAbove j) hτ]]
      refine hcomp_deriv.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hτ] with s hs
      exact unfoldCont_eq_on_permChamber _ hs
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · have hF_eq : F =ᶠ[𝓝 r] fun s => (Real.exp s : ℂ) * u (γ s) := by
        filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs; simp [F, show s < 0 from hs]
      have hexp_d : HasDerivAt (fun s : ℝ => (Real.exp s : ℂ)) (Real.exp r : ℂ) r :=
        (Real.hasDerivAt_exp r).ofReal_comp
      refine (hexp_d.mul hu_d).congr_of_eventuallyEq hF_eq |>.congr_deriv ?_
      dsimp only [F', WeakContact.evenKernel, WeakContact.oddKernel]
      rw [if_pos hneg.le, abs_of_neg hneg]
      simp [Complex.real_smul]
    · have hF_eq : F =ᶠ[𝓝 r] fun s => -(Real.exp (-s) : ℂ) * u (γ s) := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
        simp [F, not_lt_of_gt (show 0 < s from hs)]
      have hexp_d : HasDerivAt (fun s : ℝ => -(Real.exp (-s) : ℂ)) (Real.exp (-r) : ℂ) r := by
        have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-r)) r := by
          simpa using (Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)
        simpa using h1.ofReal_comp.neg
      refine (hexp_d.mul hu_d).congr_of_eventuallyEq hF_eq |>.congr_deriv ?_
      dsimp only [F', WeakContact.evenKernel, WeakContact.oddKernel]
      rw [if_neg (not_le_of_gt hpos), abs_of_pos hpos]
      simp [Complex.real_smul]; ring
  -- Left and right limits at every `b r₀`
  let Lfn : Fin m → ℂ := fun r₀ => if b r₀ = 0 then u (γ 0) else F (b r₀)
  let Rfn : Fin m → ℂ := fun r₀ => if b r₀ = 0 then -u (γ 0) else F (b r₀)
  have hL : ∀ r₀ : Fin m, Tendsto F (𝓝[<] b r₀) (𝓝 (Lfn r₀)) := fun r₀ => by
    dsimp only [Lfn]
    by_cases h0 : b r₀ = 0
    · rw [if_pos h0, h0]
      have h1 : Tendsto (fun s : ℝ => (Real.exp s : ℂ) * u (γ s)) (𝓝[<] 0) (𝓝 (u (γ 0))) := by
        have := ((Complex.continuous_ofReal.comp Real.continuous_exp).mul (hu_cont.comp hγ_cont)).continuousAt (x := 0)
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; simp [F, show s < 0 from hs])
    · rw [if_neg h0]
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have h1 : Tendsto (fun s : ℝ => (Real.exp s : ℂ) * u (γ s)) (𝓝[<] b r₀) (𝓝 (F (b r₀))) := by
          have := ((Complex.continuous_ofReal.comp Real.continuous_exp).mul (hu_cont.comp hγ_cont)).continuousAt (x := b r₀)
          simpa [F, hneg] using this.tendsto.mono_left nhdsWithin_le_nhds
        exact h1.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp [F, lt_trans (show s < b r₀ from hs) hneg])
      · have h1 : Tendsto (fun s : ℝ => -(Real.exp (-s) : ℂ) * u (γ s)) (𝓝[<] b r₀) (𝓝 (F (b r₀))) := by
          have := (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).neg).mul
            (hu_cont.comp hγ_cont)).continuousAt (x := b r₀)
          simpa [F, not_lt_of_gt hpos] using this.tendsto.mono_left nhdsWithin_le_nhds
        exact h1.congr' (by
          filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
          simp [F, not_lt_of_gt hs.1])
  have hR : ∀ r₀ : Fin m, Tendsto F (𝓝[>] b r₀) (𝓝 (Rfn r₀)) := fun r₀ => by
    dsimp only [Rfn]
    by_cases h0 : b r₀ = 0
    · rw [if_pos h0, h0]
      have h1 : Tendsto (fun s : ℝ => -(Real.exp (-s) : ℂ) * u (γ s)) (𝓝[>] 0) (𝓝 (-u (γ 0))) := by
        have := (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).neg).mul
          (hu_cont.comp hγ_cont)).continuousAt (x := 0)
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; simp [F, not_lt_of_gt (show 0 < s from hs)])
    · rw [if_neg h0]
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have h1 : Tendsto (fun s : ℝ => (Real.exp s : ℂ) * u (γ s)) (𝓝[>] b r₀) (𝓝 (F (b r₀))) := by
          have := ((Complex.continuous_ofReal.comp Real.continuous_exp).mul (hu_cont.comp hγ_cont)).continuousAt (x := b r₀)
          simpa [F, hneg] using this.tendsto.mono_left nhdsWithin_le_nhds
        exact h1.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hneg] with s hs
          simp [F, hs.2])
      · have h1 : Tendsto (fun s : ℝ => -(Real.exp (-s) : ℂ) * u (γ s)) (𝓝[>] b r₀) (𝓝 (F (b r₀))) := by
          have := (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).neg).mul
            (hu_cont.comp hγ_cont)).continuousAt (x := b r₀)
          simpa [F, not_lt_of_gt hpos] using this.tendsto.mono_left nhdsWithin_le_nhds
        exact h1.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp [F, not_lt_of_gt (lt_trans hpos (show b r₀ < s from hs))])
  have hF_bd : ∀ s : ℝ, ‖F s‖ ≤ K * Real.exp (-|s|) := fun s => by
    have hu_bd : ‖u (γ s)‖ ≤ K := by
      have h1 := (hK t le_rfl le_rfl (γ s)).1
      have he1 : Real.exp (-(∑ l, (γ s l) ^ 2) / (4 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg (γ s l)) (mul_nonneg (by norm_num) ht.le)))
      exact h1.trans (by simpa using mul_le_mul_of_nonneg_left he1 hK_nn)
    dsimp only [F]
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_neg h, neg_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right hu_bd (Real.exp_pos _).le
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg (not_lt.mp h), mul_comm]
      exact mul_le_mul_of_nonneg_right hu_bd (Real.exp_pos _).le
  have hF_bot : Tendsto F atBot (𝓝 0) :=
    squeeze_zero_norm hF_bd (by
      have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_abs_atBot_atTop)).const_mul K
      simpa using this)
  have hF_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm hF_bd (by
      have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_abs_atTop_atTop)).const_mul K
      simpa using this)
  -- Integrability of `evenKernel 1 r • u (γ r)` and `oddKernel 1 r • g (γ r)`
  have hdom_exp : Integrable (fun r => K * Real.exp (-|r|)) volume := by
    have h2 := (memLp_two_iff_integrable_sq (WeakContact.even_continuous (1 / 2)).aestronglyMeasurable).mp
      (WeakContact.even_memLp (l := 1 / 2) (by norm_num))
    refine (h2.congr (Eventually.of_forall fun r => ?_)).const_mul K
    simp only [WeakContact.evenKernel, sq, ← Real.exp_add]; congr 1; ring
  have hu_int : Integrable (fun r => WeakContact.evenKernel 1 r • u (γ r)) volume := by
    refine hdom_exp.mono' ((WeakContact.even_continuous 1).aestronglyMeasurable.smul (hu_cont.comp hγ_cont).aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_)
    rw [norm_smul, Real.norm_eq_abs, WeakContact.evenKernel, abs_of_pos (Real.exp_pos _), mul_comm, neg_one_mul]
    have hu_bd : ‖u (γ r)‖ ≤ K := by
      have h1 := (hK t le_rfl le_rfl (γ r)).1
      have he1 : Real.exp (-(∑ l, (γ r l) ^ 2) / (4 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg (γ r l)) (mul_nonneg (by norm_num) ht.le)))
      exact h1.trans (by simpa using mul_le_mul_of_nonneg_left he1 hK_nn)
    exact mul_le_mul_of_nonneg_right hu_bd (Real.exp_pos _).le
  have hg_int : Integrable (fun r => WeakContact.oddKernel 1 r • g (γ r)) volume := by
    have hg_meas : AEStronglyMeasurable (fun r => g (γ r)) volume := by
      -- `g ∘ γ` is continuous off the finite set `badFin`!
      have hcont_off : ContinuousOn (fun r => g (γ r)) (badFin : Set ℝ)ᶜ := by
        intro r hr
        have hdist := hγ_dist r (fun r₀ h => hr ((hbad_mem r).mp ⟨r₀, h⟩))
        rw [← iUnion_permChamber (n + 2), mem_iUnion] at hdist
        obtain ⟨τ, hτ⟩ := hdist
        have hopen : IsOpen {s : ℝ | γ s ∈ permChamber τ} := (isOpen_permChamber τ).preimage hγ_cont
        have hVc := vecOfScalar_continuous hΨc
        have hVk := vecOfScalar_hasCompactSupport hΨk
        have hgc : Continuous fun s : ℝ => (1 / 2 : ℝ) •
            (yangHeatDx a t (vecOfScalar Ψ) (fun l => γ s (τ l)) (τ⁻¹ i) τ -
             yangHeatDx a t (vecOfScalar Ψ) (fun l => γ s (τ l)) (τ⁻¹ (i.succAbove j)) τ) :=
          continuous_const.smul
            (((continuous_yangHeatDx_x ha ht hVc hVk _ τ).comp (continuous_pi fun l => (continuous_apply (τ l)).comp hγ_cont)).sub
             ((continuous_yangHeatDx_x ha ht hVc hVk _ τ).comp (continuous_pi fun l => (continuous_apply (τ l)).comp hγ_cont)))
        refine (hgc.continuousAt.congr ?_).continuousWithinAt
        filter_upwards [hopen.mem_nhds hτ] with s hs
        dsimp only [g]
        rw [yangHeatPartial_eq_on_permChamber a t Ψ i hs, yangHeatPartial_eq_on_permChamber a t Ψ (i.succAbove j) hs]
      -- Use `aestronglyMeasurable_iff_aestronglyMeasurable_restrict_compl` since `badFin` is finite (measure 0)!
      have hnull : volume (badFin : Set ℝ) = 0 := badFin.countable_toSet.measure_zero volume
      have hres : volume.restrict (badFin : Set ℝ)ᶜ = volume :=
        Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr hnull)
      rw [← hres]
      exact hcont_off.aestronglyMeasurable badFin.measurableSet.compl
    refine hdom_exp.mono' ((WeakContact.odd_measurable 1).aestronglyMeasurable.smul hg_meas)
      (Eventually.of_forall fun r => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hodd : |WeakContact.oddKernel 1 r| = Real.exp (-|r|) := by
      unfold WeakContact.oddKernel WeakContact.evenKernel
      split_ifs <;> simp [abs_of_pos (Real.exp_pos _)]
    rw [hodd, mul_comm]
    have hg_bd : ‖g (γ r)‖ ≤ K := by
      have h1 := (hK t le_rfl le_rfl (γ r)).2.2.1 i
      have h2 := (hK t le_rfl le_rfl (γ r)).2.2.1 (i.succAbove j)
      have he1 : Real.exp (-(∑ l, (γ r l) ^ 2) / (4 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg (γ r l)) (mul_nonneg (by norm_num) ht.le)))
      have hK1 : K * Real.exp (-(∑ l, (γ r l) ^ 2) / (4 * t)) ≤ K := by
        calc K * Real.exp (-(∑ l, (γ r l) ^ 2) / (4 * t)) ≤ K * 1 := mul_le_mul_of_nonneg_left he1 hK_nn
          _ = K := mul_one K
      have h1' : ‖yangHeatPartial a t Ψ i (γ r)‖ ≤ K := h1.trans hK1
      have h2' : ‖yangHeatPartial a t Ψ (i.succAbove j) (γ r)‖ ≤ K := h2.trans hK1
      dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have htri := norm_sub_le (yangHeatPartial a t Ψ i (γ r)) (yangHeatPartial a t Ψ (i.succAbove j) (γ r))
      linarith
    exact mul_le_mul_of_nonneg_right hg_bd (Real.exp_pos _).le
  have hint_F' : Integrable F' volume := hu_int.sub hg_int
  have hFTC := integral_piecewise_hasDerivAt_of_tendsto b hb_strict F F' Lfn Rfn hint_F' hF_deriv hL hR hF_bot hF_top
  -- Evaluate `∑ r₀, (Lfn r₀ - Rfn r₀) = 2 • u (γ 0)`!
  obtain ⟨r_zero, hr_zero⟩ := (hbad_mem 0).mpr (by simp [badFin])
  have hsum_val : ∑ r₀ : Fin m, (Lfn r₀ - Rfn r₀) = (2 : ℝ) • u (γ 0) := by
    rw [Finset.sum_eq_single r_zero]
    · simp only [Lfn, Rfn, ← hr_zero, if_pos rfl, if_true, sub_neg_eq_add, two_smul]
    · intro r₀ _ hne
      have hne0 : b r₀ ≠ 0 := fun h => hne (hb_strict.injective (h.trans hr_zero))
      simp [Lfn, Rfn, hne0]
    · intro h; exact absurd (Finset.mem_univ r_zero) h
  rw [hsum_val] at hFTC
  -- Conclude `cartesianTrace i j u g w = u (γ 0)`!
  change WeakContact.traceAtScale 1 (fun r => u (γ r)) (fun r => g (γ r)) = u (γ 0)
  unfold WeakContact.traceAtScale
  rw [one_smul, ← integral_sub hu_int hg_int]
  change (1 / 2 : ℝ) • (∫ r : ℝ, F' r) = u (γ 0)
  rw [hFTC, smul_smul]; norm_num

/-! ### Part 5: Weak heat equation `⟨v, ∂_t u⟩ = -q_{-a}[v, u]` and semigroup symmetry -/

/-- The attractive contact sesquilinear form `q_{-a}[v, u]` for two scalar fields `v, u`
with partials `gv, gu`. -/
noncomputable def yangSesq {n : ℕ} (a : ℝ)
    (v : Cartesian (n + 2) → ℂ) (gv : Fin (n + 2) → Cartesian (n + 2) → ℂ)
    (u : Cartesian (n + 2) → ℂ) (gu : Fin (n + 2) → Cartesian (n + 2) → ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (∑ p : Fin (n + 2), ∫ y : Cartesian (n + 2), star (gv p y) * gu p y) -
    (a : ℂ) * ∑ p ∈ pairIndices (Fin (n + 2)),
      ∫ w : Cartesian n × ℝ,
        star (v ((toRelative p.1 (secondIndex p)).symm (w, 0))) *
          u ((toRelative p.1 (secondIndex p)).symm (w, 0))

/-- Hermitian symmetry of `yangSesq`: `star (yangSesq a v gv u gu) = yangSesq a u gu v gv`. -/
theorem star_yangSesq {n : ℕ} (a : ℝ)
    (v : Cartesian (n + 2) → ℂ) (gv : Fin (n + 2) → Cartesian (n + 2) → ℂ)
    (u : Cartesian (n + 2) → ℂ) (gu : Fin (n + 2) → Cartesian (n + 2) → ℂ) :
    star (yangSesq a v gv u gu) = yangSesq a u gu v gv := by
  unfold yangSesq
  change starRingEnd ℂ _ = _
  rw [map_sub, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, map_sum, map_sum]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => by simp [mul_comm])
  · congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun w => by simp [mul_comm])

/-- Predicate that all `n + 1` spectator-and-center coordinates of `w : Cartesian n × ℝ`
are pairwise distinct. -/
def wallGood {n : ℕ} (w : Cartesian n × ℝ) : Prop :=
  (∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → w.1 k₁ ≠ w.1 k₂) ∧ (∀ k : Fin n, w.1 k ≠ w.2)

lemma isOpen_wallGood (n : ℕ) : IsOpen {w : Cartesian n × ℝ | wallGood w} := by
  have heq : {w : Cartesian n × ℝ | wallGood w} =
      (⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {w : Cartesian n × ℝ | w.1 p.1.1 ≠ w.1 p.1.2}) ∩
      (⋂ k : Fin n, {w : Cartesian n × ℝ | w.1 k ≠ w.2}) := by
    ext w; simp [wallGood]
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun p => ?_) (isOpen_iInter_of_finite fun k => ?_)
  · exact isOpen_ne_fun ((continuous_apply p.1.1).comp continuous_fst) ((continuous_apply p.1.2).comp continuous_fst)
  · exact isOpen_ne_fun ((continuous_apply k).comp continuous_fst) continuous_snd

lemma ae_wallGood (n : ℕ) : ∀ᵐ w : Cartesian n × ℝ ∂volume, wallGood w := by
  let e : (Cartesian n × ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.prodComm).trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hmp : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.prodComm : Cartesian n × ℝ ≃ᵐ ℝ × Cartesian n) volume volume := by
      simpa [Measure.volume_eq_prod] using Measure.measurePreserving_swap
        (μ := (volume : Measure (Cartesian n))) (ν := (volume : Measure ℝ))
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
    exact h2.comp h1
  have hnull : volume (e ⁻¹' (distinctSet (n + 1))ᶜ) = 0 := by
    have hmeas : MeasurableSet (distinctSet (n + 1))ᶜ := by
      have : distinctSet (n + 1) = ⋃ τ : PermN (n + 1), permChamber τ := (iUnion_permChamber (n + 1)).symm
      rw [this]; exact (MeasurableSet.iUnion fun τ => measurableSet_permChamber τ).compl
    rw [hmp.measure_preimage hmeas.nullMeasurableSet]
    exact volume_compl_distinctSet (n + 1)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
  simp only [mem_compl_iff, mem_preimage, not_not] at hw
  have he0 : e w 0 = w.2 := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, MeasurableEquiv.prodComm]
  have hes : ∀ k : Fin n, e w k.succ = w.1 k := fun k => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, MeasurableEquiv.prodComm]
  refine ⟨fun k₁ k₂ hk => ?_, fun k => ?_⟩
  · rw [← hes k₁, ← hes k₂]; exact hw k₁.succ k₂.succ (Fin.succ_injective _ |>.ne hk)
  · rw [← hes k, ← he0]; exact hw k.succ 0 (Fin.succ_ne_zero k)

/-- Symmetry of the coincidence hyperplane parameterization: swapping `(p₁, p₂)` produces
the EXACT SAME point `(toRelative p₁ j₁₂).symm (w, 0) = (toRelative p₂ j₂₁).symm (w, 0)`! -/
lemma fromRelative_zero_symm {n : ℕ} {p₁ p₂ : Fin (n + 2)} (hp : p₁ ≠ p₂) (w : Cartesian n × ℝ) :
    (toRelative p₁ (secondIndex (p₁, p₂))).symm (w, 0) =
      (toRelative p₂ (secondIndex (p₂, p₁))).symm (w, 0) := by
  let j₁₂ := secondIndex (p₁, p₂)
  let j₂₁ := secondIndex (p₂, p₁)
  have h12 : p₁.succAbove j₁₂ = p₂ := secondIndex_spec_of_ne hp.symm
  have h21 : p₂.succAbove j₂₁ = p₁ := secondIndex_spec_of_ne hp
  -- Both `k ↦ p₁.succAbove (j₁₂.succAbove k)` and `k ↦ p₂.succAbove (j₂₁.succAbove k)` are
  -- strictly monotone with identical range `{r | r ≠ p₁ ∧ r ≠ p₂}`, hence pointwise equal!
  let f : Fin n → Fin (n + 2) := fun k => p₁.succAbove (j₁₂.succAbove k)
  let g : Fin n → Fin (n + 2) := fun k => p₂.succAbove (j₂₁.succAbove k)
  have hf_mono : StrictMono f := (Fin.strictMono_succAbove p₁).comp (Fin.strictMono_succAbove j₁₂)
  have hg_mono : StrictMono g := (Fin.strictMono_succAbove p₂).comp (Fin.strictMono_succAbove j₂₁)
  have hrange_f : ∀ r : Fin (n + 2), r ∈ Set.range f ↔ r ≠ p₁ ∧ r ≠ p₂ := fun r => by
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨Fin.succAbove_ne p₁ _, fun h => Fin.succAbove_ne j₁₂ k (Fin.succAbove_right_injective (h.trans h12.symm))⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq h1
      have hq : q ≠ j₁₂ := fun h => h2 (by rw [h, h12])
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
      exact ⟨k, rfl⟩
  have hrange_g : ∀ r : Fin (n + 2), r ∈ Set.range g ↔ r ≠ p₁ ∧ r ≠ p₂ := fun r => by
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨fun h => Fin.succAbove_ne j₂₁ k (Fin.succAbove_right_injective (h.trans h21.symm)), Fin.succAbove_ne p₂ _⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq h2
      have hq : q ≠ j₂₁ := fun h => h1 (by rw [h, h21])
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
      exact ⟨k, rfl⟩
  have hfg : ∀ k : Fin n, f k = g k := by
    intro k
    induction hk : k.val using Nat.strong_induction_on generalizing k with
    | h m ih =>
      obtain ⟨l, hl⟩ := (hrange_g (f k)).mpr ((hrange_f (f k)).mp ⟨k, rfl⟩)
      obtain ⟨r, hr⟩ := (hrange_f (g k)).mpr ((hrange_g (g k)).mp ⟨k, rfl⟩)
      have hlk : k ≤ l := by
        by_contra hlt; push_neg at hlt
        have heq := ih l.val (by omega) l rfl
        have h1 : f l < f k := hf_mono hlt
        rw [heq, hl] at h1; exact lt_irrefl _ h1
      have hrk : k ≤ r := by
        by_contra hlt; push_neg at hlt
        have heq := ih r.val (by omega) r rfl
        have h1 : g r < g k := hg_mono hlt
        rw [← heq, hr] at h1; exact lt_irrefl _ h1
      have hle1 : g k ≤ f k := by rw [← hl]; exact hg_mono.monotone hlk
      have hle2 : f k ≤ g k := by rw [← hr]; exact hf_mono.monotone hrk
      exact le_antisymm hle2 hle1
  funext r
  induction r using p₁.succAboveCases with
  | x =>
    have h1 := fromRelative_first p₁ j₁₂ (w, 0)
    have h2 := fromRelative_second p₂ j₂₁ (w, 0)
    rw [h21] at h2
    rw [h1, h2]; ring
  | p q =>
    induction q using j₁₂.succAboveCases with
    | x =>
      have h1 := fromRelative_second p₁ j₁₂ (w, 0)
      have h2 := fromRelative_first p₂ j₂₁ (w, 0)
      rw [h1, h12, h2]; ring
    | p k =>
      have h1 := fromRelative_spectator p₁ j₁₂ (w, 0) k
      have h2 := fromRelative_spectator p₂ j₂₁ (w, 0) k
      change (toRelative p₁ j₁₂).symm (w, 0) (f k) = (toRelative p₂ j₂₁).symm (w, 0) (f k)
      rw [h1, hfg k, h2]

/-- Canonical 1D jump of `∂_p u` across the wall `y_p = y_{p.succAbove j}`:
`lim_{s ↑ w.2} ∂_p u(update y₀ p s) - lim_{s ↓ w.2} ∂_p u(update y₀ p s)`. -/
noncomputable def wallJump {n : ℕ} (a t : ℝ) (Ψ : Cartesian (n + 2) → ℂ)
    (p : Fin (n + 2)) (j : Fin (n + 1)) (w : Cartesian n × ℝ) : ℂ :=
  let y₀ := (toRelative p j).symm (w, 0)
  limUnder (𝓝[<] w.2) (fun s => yangHeatPartial a t Ψ p (Function.update y₀ p s)) -
  limUnder (𝓝[>] w.2) (fun s => yangHeatPartial a t Ψ p (Function.update y₀ p s))

lemma wallGood_to_distinct_others {n : ℕ} (p : Fin (n + 2)) (j : Fin (n + 1))
    {w : Cartesian n × ℝ} (hw : wallGood w) :
    let y₀ := (toRelative p j).symm (w, 0)
    ∀ r₁ r₂ : Fin (n + 2), r₁ ≠ p → r₂ ≠ p → r₁ ≠ r₂ → y₀ r₁ ≠ y₀ r₂ := by
  intro y₀ r₁ r₂ h1 h2 hne
  obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq h1
  obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq h2
  have hq : q₁ ≠ q₂ := fun h => hne (congrArg p.succAbove h)
  induction q₁ using j.succAboveCases with
  | x =>
    induction q₂ using j.succAboveCases with
    | x => exact absurd rfl hq
    | p k₂ =>
      simp only [y₀, fromRelative_second, fromRelative_spectator, zero_div, sub_zero]
      exact (hw.2 k₂).symm
  | p k₁ =>
    induction q₂ using j.succAboveCases with
    | x =>
      simp only [y₀, fromRelative_second, fromRelative_spectator, zero_div, sub_zero]
      exact hw.2 k₁
    | p k₂ =>
      simp only [y₀, fromRelative_spectator]
      exact hw.1 k₁ k₂ (fun h => hq (congrArg j.succAbove h))

/-- Explicit value, continuity, and Gaussian decay of `wallJump`, plus the exact symmetric
pair sum `wallJump (p₁, p₂) + wallJump (p₂, p₁) = 2 a * u(y₀)`! -/
lemma wallJump_props {n : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : Cartesian (n + 2) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) :
    (∀ (p : Fin (n + 2)) (j : Fin (n + 1)),
      ContinuousOn (wallJump a t Ψ p j) {w : Cartesian n × ℝ | wallGood w}) ∧
    (∃ K ≥ 0, ∀ (p : Fin (n + 2)) (j : Fin (n + 1)) (w : Cartesian n × ℝ), wallGood w →
      ‖wallJump a t Ψ p j w‖ ≤ 2 * K * Real.exp (-(∑ k : Fin n, (w.1 k) ^ 2 + 2 * (w.2) ^ 2) / (4 * t))) ∧
    (∀ {p₁ p₂ : Fin (n + 2)} (hp : p₁ ≠ p₂) (w : Cartesian n × ℝ), wallGood w →
      wallJump a t Ψ p₁ (secondIndex (p₁, p₂)) w + wallJump a t Ψ p₂ (secondIndex (p₂, p₁)) w =
        (2 * (a : ℂ)) * yangHeatScalar a t Ψ ((toRelative p₁ (secondIndex (p₁, p₂))).symm (w, 0))) := by
  have hVc := vecOfScalar_continuous hΨc
  have hVk := vecOfScalar_hasCompactSupport hΨk
  obtain ⟨K, hK_nn, hK⟩ := yangHeatVec_all_gaussian_decay ha ht le_rfl hVc hVk
  refine ⟨?_, ⟨K, hK_nn, ?_⟩, ?_⟩
  · -- Continuity on the open set `{w | wallGood w}`
    intro p j w₀ hw₀
    let q := p.succAbove j
    let y₀ := (toRelative p j).symm (w₀, 0)
    have hdist₀ := wallGood_to_distinct_others p j hw₀
    obtain ⟨δ, τ, i, hi, hδ_pos, hτi, hτi1, hright₀, hleft₀⟩ :=
      coord_slice_crossing y₀ p q (Fin.succAbove_ne p j) hdist₀
    -- On a sufficiently small ball `‖w - w₀‖ < η`, the exact same `(τ, i)` governs the crossing!
    have hpt_pos : Function.update y₀ p (w₀.2 + δ / 2) ∈ permChamber τ := by
      have hyq : y₀ q = w₀.2 := by simp [y₀, q, fromRelative_second]
      exact hright₀ (w₀.2 + δ / 2) ⟨by linarith, by linarith⟩
    let Φ_plus : (Cartesian n × ℝ) → Cartesian (n + 2) := fun w =>
      Function.update ((toRelative p j).symm (w, 0)) p (w.2 + δ / 2)
    have hΦ_cont : Continuous Φ_plus := by
      refine continuous_pi fun r => ?_
      by_cases hr : r = p
      · subst hr; simpa [Φ_plus] using continuous_snd.add continuous_const
      · simp only [Φ_plus, Function.update_of_ne hr]
        exact (continuous_apply r).comp ((fromRelative_continuous p j).comp (continuous_id.prodMk continuous_const))
    -- Even better: for `w` close to `w₀` (all `n + 1` coords within `ε_gap / 4` of `w₀`),
    -- `update y_w p s ∈ permChamber τ` on `(w.2, w.2 + ε_gap / 4)` and `∈ permChamber (τ * s_i)` on `(w.2 - ε_gap / 4, w.2)`!
    let S : Finset (Fin (n + 2) × Fin (n + 2)) := Finset.univ.filter fun e => e.1 ≠ p ∧ e.2 ≠ p ∧ e.1 ≠ e.2
    have hη_ex : ∃ η > 0, ∀ e ∈ S, 4 * η ≤ |y₀ e.1 - y₀ e.2| := by
      by_cases hne : S.Nonempty
      · let m := S.inf' hne fun e => |y₀ e.1 - y₀ e.2|
        have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun e he => by
          have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp he).2
          exact abs_pos.mpr (sub_ne_zero.mpr (hdist₀ e.1 e.2 h1 h2 h3))
        exact ⟨m / 4, by linarith, fun e he => by linarith [Finset.inf'_le (fun e : Fin (n + 2) × Fin (n + 2) => |y₀ e.1 - y₀ e.2|) he]⟩
      · exact ⟨1, zero_lt_one, fun e he => absurd ⟨e, he⟩ hne⟩
    obtain ⟨η, hη_pos, hη_le⟩ := hη_ex
    let U : Set (Cartesian n × ℝ) :=
      {w | wallGood w} ∩ ⋂ r : Fin (n + 2), {w | |(toRelative p j).symm (w, 0) r - y₀ r| < η}
    have hU_open : IsOpen U :=
      (isOpen_wallGood n).inter (isOpen_iInter_of_finite fun r =>
        isOpen_lt ((_root_.continuous_abs.comp (((continuous_apply r).comp
          ((fromRelative_continuous p j).comp (continuous_id.prodMk continuous_const))).sub continuous_const)))
          continuous_const)
    have hw₀_U : w₀ ∈ U := ⟨hw₀, Set.mem_iInter.mpr fun r => by simp [y₀, hη_pos]⟩
    have hval_U : ∀ w ∈ U, wallJump a t Ψ p j w =
        yangHeatDx a t (vecOfScalar Ψ) (fun l => (toRelative p j).symm (w, 0) (τ l)) ⟨i + 1, hi⟩ (τ * adjSwap i hi) -
        yangHeatDx a t (vecOfScalar Ψ) (fun l => (toRelative p j).symm (w, 0) (τ l)) ⟨i, by omega⟩ τ := by
      intro w hwU
      let yw := (toRelative p j).symm (w, 0)
      have hyw_dist : ∀ r : Fin (n + 2), |yw r - y₀ r| < η := fun r => Set.mem_iInter.mp hwU.2 r
      have hyw_p : yw p = w.2 := by simp [yw, fromRelative_first]
      have hyw_q : yw q = w.2 := by simp [yw, q, fromRelative_second]
      have hy0_q : y₀ q = w₀.2 := by simp [y₀, q, fromRelative_second]
      -- Ordering of `r ≠ p` is identical for `yw` and `y₀`!
      have hord : ∀ r₁ r₂ : Fin (n + 2), r₁ ≠ p → r₂ ≠ p → y₀ r₂ < y₀ r₁ → yw r₂ + 2 * η < yw r₁ := by
        intro r₁ r₂ h1 h2 hlt
        have hrne : r₁ ≠ r₂ := fun h => lt_irrefl _ (h ▸ hlt)
        have hsep := hη_le (r₁, r₂) (by simp [S, h1, h2, hrne])
        rw [abs_of_pos (sub_pos.mpr hlt)] at hsep
        have d1 := abs_lt.mp (hyw_dist r₁)
        have d2 := abs_lt.mp (hyw_dist r₂)
        linarith
      -- For `s ∈ (w.2, w.2 + η)`, `update yw p s ∈ permChamber τ`!
      have hright_w : ∀ s ∈ Ioo w.2 (w.2 + η), Function.update yw p s ∈ permChamber τ := by
        intro s hs j₁ j₂ hj
        change Function.update yw p s (τ j₂) < Function.update yw p s (τ j₁)
        have h0 : Function.update y₀ p (w₀.2 + δ / 2) (τ j₂) < Function.update y₀ p (w₀.2 + δ / 2) (τ j₁) :=
          hright₀ (w₀.2 + δ / 2) ⟨by linarith [hy0_q], by linarith [hy0_q]⟩ j₁ j₂ hj
        by_cases h1 : τ j₁ = p
        · have h2 : τ j₂ ≠ p := fun h => hj.ne (τ.injective (h1.trans h.symm))
          rw [h1, Function.update_self, Function.update_of_ne h2]
          by_cases h2q : τ j₂ = q
          · rw [h2q, hyw_q]; exact hs.1
          · have hlt0 : y₀ (τ j₂) < y₀ q := by
              have hj1 : j₁ = ⟨i, by omega⟩ := τ.injective (h1.trans hτi.symm)
              have hj2_ne : j₂ ≠ ⟨i + 1, hi⟩ := fun h => h2q (by rw [h, hτi1])
              have hj2_gt : (⟨i + 1, hi⟩ : Fin (n + 2)) < j₂ := by
                have : i < j₂.val := by
                  have hlt' : (⟨i, by omega⟩ : Fin (n + 2)) < j₂ := hj1 ▸ hj
                  exact hlt'
                have : j₂.val ≠ i + 1 := fun hv => hj2_ne (Fin.ext hv)
                exact Fin.lt_def.mpr (by dsimp only; omega)
              have hq_gt : Function.update y₀ p (w₀.2 + δ / 2) (τ j₂) < Function.update y₀ p (w₀.2 + δ / 2) (τ ⟨i + 1, hi⟩) :=
                hright₀ (w₀.2 + δ / 2) ⟨by linarith [hy0_q], by linarith [hy0_q]⟩ ⟨i + 1, hi⟩ j₂ hj2_gt
              rw [hτi1, Function.update_of_ne (Fin.succAbove_ne p j), Function.update_of_ne h2] at hq_gt
              exact hq_gt
            have := hord q (τ j₂) (Fin.succAbove_ne p j) h2 hlt0
            rw [hyw_q] at this; linarith [hs.1]
        · by_cases h2 : τ j₂ = p
          · rw [h2, Function.update_self, Function.update_of_ne h1]
            have hj2 : j₂ = ⟨i, by omega⟩ := τ.injective (h2.trans hτi.symm)
            have hj1_lt : j₁ < ⟨i + 1, hi⟩ := lt_trans (hj2 ▸ hj) (by simp [Fin.lt_def])
            have hq_lt : Function.update y₀ p (w₀.2 + δ / 2) (τ ⟨i + 1, hi⟩) < Function.update y₀ p (w₀.2 + δ / 2) (τ j₁) :=
              hright₀ (w₀.2 + δ / 2) ⟨by linarith [hy0_q], by linarith [hy0_q]⟩ j₁ ⟨i + 1, hi⟩ hj1_lt
            rw [hτi1, Function.update_of_ne (Fin.succAbove_ne p j), Function.update_of_ne h1] at hq_lt
            have := hord (τ j₁) q h1 (Fin.succAbove_ne p j) hq_lt
            rw [hyw_q] at this; linarith [hs.2]
          · rw [Function.update_of_ne h1, Function.update_of_ne h2] at h0 ⊢
            linarith [hord (τ j₁) (τ j₂) h1 h2 h0]
      -- For `s ∈ (w.2 - η, w.2)`, `update yw p s ∈ permChamber (τ * adjSwap i hi)`!
      have hleft_w : ∀ s ∈ Ioo (w.2 - η) w.2, Function.update yw p s ∈ permChamber (τ * adjSwap i hi) := by
        intro s hs j₁ j₂ hj
        let σ := τ * adjSwap i hi
        change Function.update yw p s (σ j₂) < Function.update yw p s (σ j₁)
        have hσi : σ ⟨i, by omega⟩ = q := by simp [σ, Equiv.Perm.mul_apply, adjSwap, hτi1]
        have hσi1 : σ ⟨i + 1, hi⟩ = p := by simp [σ, Equiv.Perm.mul_apply, adjSwap, hτi]
        have h0 : Function.update y₀ p (w₀.2 - δ / 2) (σ j₂) < Function.update y₀ p (w₀.2 - δ / 2) (σ j₁) :=
          hleft₀ (w₀.2 - δ / 2) ⟨by linarith [hy0_q], by linarith [hy0_q]⟩ j₁ j₂ hj
        by_cases h1 : σ j₁ = p
        · have h2 : σ j₂ ≠ p := fun h => hj.ne (σ.injective (h1.trans h.symm))
          rw [h1, Function.update_self, Function.update_of_ne h2]
          have hj1 : j₁ = ⟨i + 1, hi⟩ := σ.injective (h1.trans hσi1.symm)
          have hj2_gt : (⟨i, by omega⟩ : Fin (n + 2)) < j₂ := lt_trans (by simp [Fin.lt_def]) (hj1 ▸ hj)
          have hq_gt : Function.update y₀ p (w₀.2 - δ / 2) (σ j₂) < Function.update y₀ p (w₀.2 - δ / 2) (σ ⟨i, by omega⟩) :=
            hleft₀ (w₀.2 - δ / 2) ⟨by linarith [hy0_q], by linarith [hy0_q]⟩ ⟨i, by omega⟩ j₂ hj2_gt
          rw [hσi, Function.update_of_ne (Fin.succAbove_ne p j), Function.update_of_ne h2] at hq_gt
          have := hord q (σ j₂) (Fin.succAbove_ne p j) h2 hq_gt
          rw [hyw_q] at this; linarith [hs.1]
        · by_cases h2 : σ j₂ = p
          · rw [h2, Function.update_self, Function.update_of_ne h1]
            by_cases h1q : σ j₁ = q
            · rw [h1q, hyw_q]; exact hs.2
            · have hj2 : j₂ = ⟨i + 1, hi⟩ := σ.injective (h2.trans hσi1.symm)
              have hj1_ne : j₁ ≠ ⟨i, by omega⟩ := fun h => h1q (by rw [h, hσi])
              have hj1_lt : j₁ < ⟨i, by omega⟩ := by
                have : j₁.val < i + 1 := by
                  have hlt' : j₁ < (⟨i + 1, hi⟩ : Fin (n + 2)) := hj2 ▸ hj
                  exact hlt'
                have : j₁.val ≠ i := fun hv => hj1_ne (Fin.ext hv)
                exact Fin.lt_def.mpr (by dsimp only; omega)
              have hq_lt : Function.update y₀ p (w₀.2 - δ / 2) (σ ⟨i, by omega⟩) < Function.update y₀ p (w₀.2 - δ / 2) (σ j₁) :=
                hleft₀ (w₀.2 - δ / 2) ⟨by linarith [hy0_q], by linarith [hy0_q]⟩ j₁ ⟨i, by omega⟩ hj1_lt
              rw [hσi, Function.update_of_ne (Fin.succAbove_ne p j), Function.update_of_ne h1] at hq_lt
              have := hord (σ j₁) q h1 (Fin.succAbove_ne p j) hq_lt
              rw [hyw_q] at this; linarith [hs.2]
          · rw [Function.update_of_ne h1, Function.update_of_ne h2] at h0 ⊢
            linarith [hord (σ j₁) (σ j₂) h1 h2 h0]
      have hx_swap : (fun l => yw ((τ * adjSwap i hi) l)) = fun l => yw (τ l) := by
        funext l; simp only [Equiv.Perm.mul_apply, adjSwap]
        by_cases h1 : l = ⟨i, by omega⟩
        · subst h1; simp [hτi, hτi1, hyw_p, hyw_q]
        · by_cases h2 : l = ⟨i + 1, hi⟩
          · subst h2; simp [hτi, hτi1, hyw_p, hyw_q]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hτinv_p : τ⁻¹ p = ⟨i, by omega⟩ := (Equiv.Perm.inv_eq_iff_eq).mpr hτi.symm
      have hσinv_p : (τ * adjSwap i hi)⁻¹ p = ⟨i + 1, hi⟩ := by
        rw [Equiv.Perm.inv_eq_iff_eq]; simp [Equiv.Perm.mul_apply, adjSwap, hτi]
      have hcont_upd : ∀ σ : PermN (n + 2), Continuous fun s : ℝ => fun l => Function.update yw p s (σ l) := fun σ =>
        continuous_pi fun l => by
          by_cases hl : σ l = p
          · have hfn : (fun s : ℝ => Function.update yw p s (σ l)) = id := funext fun s => by rw [hl, Function.update_self]; rfl
            rw [hfn]; exact continuous_id
          · have hfn : (fun s : ℝ => Function.update yw p s (σ l)) = fun _ => yw (σ l) := funext fun s => Function.update_of_ne hl s yw
            rw [hfn]; exact continuous_const
      have hR_lim : Tendsto (fun s => yangHeatPartial a t Ψ p (Function.update yw p s)) (𝓝[>] w.2)
          (𝓝 (yangHeatDx a t (vecOfScalar Ψ) (fun l => yw (τ l)) ⟨i, by omega⟩ τ)) := by
        have h1 := ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i, by omega⟩ τ).comp
          (hcont_upd τ)).continuousAt (x := w.2)
        have hupd0 : (fun l => Function.update yw p w.2 (τ l)) = fun l => yw (τ l) := by
          funext l; rw [← hyw_p, Function.update_eq_self]
        have h1' : Tendsto (fun s => yangHeatDx a t (vecOfScalar Ψ) (fun l => Function.update yw p s (τ l)) ⟨i, by omega⟩ τ)
            (𝓝 w.2) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) (fun l => yw (τ l)) ⟨i, by omega⟩ τ)) := by
          simpa only [Function.comp_apply, hupd0] using h1.tendsto
        refine (h1'.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right w.2 hη_pos)] with s hs
        rw [yangHeatPartial_eq_on_permChamber a t Ψ p (hright_w s hs), hτinv_p]
      have hL_lim : Tendsto (fun s => yangHeatPartial a t Ψ p (Function.update yw p s)) (𝓝[<] w.2)
          (𝓝 (yangHeatDx a t (vecOfScalar Ψ) (fun l => yw (τ l)) ⟨i + 1, hi⟩ (τ * adjSwap i hi))) := by
        have h1 := ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i + 1, hi⟩ (τ * adjSwap i hi)).comp
          (hcont_upd (τ * adjSwap i hi))).continuousAt (x := w.2)
        have hupd0 : (fun l => Function.update yw p w.2 ((τ * adjSwap i hi) l)) = fun l => yw (τ l) := by
          funext l; rw [← hyw_p, Function.update_eq_self]; exact congrFun hx_swap l
        have h1' : Tendsto (fun s => yangHeatDx a t (vecOfScalar Ψ)
            (fun l => Function.update yw p s ((τ * adjSwap i hi) l)) ⟨i + 1, hi⟩ (τ * adjSwap i hi))
            (𝓝 w.2) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) (fun l => yw (τ l)) ⟨i + 1, hi⟩ (τ * adjSwap i hi))) := by
          simpa only [Function.comp_apply, hupd0] using h1.tendsto
        refine (h1'.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (sub_lt_self w.2 hη_pos)] with s hs
        rw [yangHeatPartial_eq_on_permChamber a t Ψ p (hleft_w s hs), hσinv_p]
      unfold wallJump
      change limUnder (𝓝[<] w.2) (fun s => yangHeatPartial a t Ψ p (Function.update yw p s)) -
          limUnder (𝓝[>] w.2) (fun s => yangHeatPartial a t Ψ p (Function.update yw p s)) = _
      rw [hL_lim.limUnder_eq, hR_lim.limUnder_eq]
    have hcont_rhs : Continuous fun w : Cartesian n × ℝ =>
        yangHeatDx a t (vecOfScalar Ψ) (fun l => (toRelative p j).symm (w, 0) (τ l)) ⟨i + 1, hi⟩ (τ * adjSwap i hi) -
        yangHeatDx a t (vecOfScalar Ψ) (fun l => (toRelative p j).symm (w, 0) (τ l)) ⟨i, by omega⟩ τ := by
      have hmap : Continuous fun w : Cartesian n × ℝ => fun l : Fin (n + 2) => (toRelative p j).symm (w, 0) (τ l) :=
        continuous_pi fun l => (continuous_apply (τ l)).comp
          ((fromRelative_continuous p j).comp (continuous_id.prodMk continuous_const))
      exact ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i + 1, hi⟩ (τ * adjSwap i hi)).comp hmap).sub
        ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i, by omega⟩ τ).comp hmap)
    refine (hcont_rhs.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [hU_open.mem_nhds hw₀_U] with w hw
    exact (hval_U w hw).symm
  · -- Gaussian decay bound for `wallJump`
    intro p j w hw
    let y₀ := (toRelative p j).symm (w, 0)
    have hdist := wallGood_to_distinct_others p j hw
    have hy0_q : y₀ (p.succAbove j) = w.2 := by simp [y₀, fromRelative_second]
    have hy0_p : y₀ p = w.2 := by simp [y₀, fromRelative_first]
    obtain ⟨δ, τ, i, hi, hδ_pos, hτi, hτi1, hright, hleft⟩ :=
      coord_slice_crossing y₀ p (p.succAbove j) (Fin.succAbove_ne p j) hdist
    let xstar : Cartesian (n + 2) := fun l => y₀ (τ l)
    have hxstar_anti : Antitone xstar := by
      intro a₁ a₂ ha12
      rcases eq_or_lt_of_le ha12 with rfl | hlt
      · exact le_rfl
      · -- For every `s ∈ (w.2, w.2 + δ)`, `update y₀ p s (τ a₂) < update y₀ p s (τ a₁)`; send `s ↓ w.2`!
        have hlt_s : ∀ s ∈ Ioo w.2 (w.2 + δ),
            Function.update y₀ p s (τ a₂) ≤ Function.update y₀ p s (τ a₁) := fun s hs =>
          (hright s (by rwa [hy0_q]) a₁ a₂ hlt).le
        have hlim1 : Tendsto (fun s : ℝ => Function.update y₀ p s (τ a₁)) (𝓝[>] w.2) (𝓝 (xstar a₁)) := by
          by_cases h1 : τ a₁ = p
          · have hfn : (fun s : ℝ => Function.update y₀ p s (τ a₁)) = id := funext fun s => by rw [h1, Function.update_self]; rfl
            rw [hfn]; dsimp only [xstar]; rw [h1, hy0_p]
            exact tendsto_id.mono_left nhdsWithin_le_nhds
          · have hfn : (fun s : ℝ => Function.update y₀ p s (τ a₁)) = fun _ => xstar a₁ :=
              funext fun s => Function.update_of_ne h1 s y₀
            rw [hfn]; exact tendsto_const_nhds
        have hlim2 : Tendsto (fun s : ℝ => Function.update y₀ p s (τ a₂)) (𝓝[>] w.2) (𝓝 (xstar a₂)) := by
          by_cases h2 : τ a₂ = p
          · have hfn : (fun s : ℝ => Function.update y₀ p s (τ a₂)) = id := funext fun s => by rw [h2, Function.update_self]; rfl
            rw [hfn]; dsimp only [xstar]; rw [h2, hy0_p]
            exact tendsto_id.mono_left nhdsWithin_le_nhds
          · have hfn : (fun s : ℝ => Function.update y₀ p s (τ a₂)) = fun _ => xstar a₂ :=
              funext fun s => Function.update_of_ne h2 s y₀
            rw [hfn]; exact tendsto_const_nhds
        exact le_of_tendsto_of_tendsto hlim2 hlim1 (by
          filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right w.2 hδ_pos)] with s hs
          exact hlt_s s hs)
    have hx_swap : (fun l => y₀ ((τ * adjSwap i hi) l)) = xstar := by
      funext l; simp only [Equiv.Perm.mul_apply, adjSwap, xstar]
      by_cases h1 : l = ⟨i, by omega⟩
      · rw [h1, Equiv.swap_apply_left, hτi, hτi1, hy0_p, hy0_q]
      · by_cases h2 : l = ⟨i + 1, hi⟩
        · rw [h2, Equiv.swap_apply_right, hτi, hτi1, hy0_p, hy0_q]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hτinv_p : τ⁻¹ p = ⟨i, by omega⟩ := (Equiv.Perm.inv_eq_iff_eq).mpr hτi.symm
    have hσinv_p : (τ * adjSwap i hi)⁻¹ p = ⟨i + 1, hi⟩ := by
      rw [Equiv.Perm.inv_eq_iff_eq]; simp [Equiv.Perm.mul_apply, adjSwap, hτi]
    have hcont_upd : ∀ ρ : PermN (n + 2), Continuous fun s : ℝ => fun l => Function.update y₀ p s (ρ l) := fun ρ =>
      continuous_pi fun l => by
        by_cases hl : ρ l = p
        · have hfn : (fun s : ℝ => Function.update y₀ p s (ρ l)) = id := funext fun s => by rw [hl, Function.update_self]; rfl
          rw [hfn]; exact continuous_id
        · have hfn : (fun s : ℝ => Function.update y₀ p s (ρ l)) = fun _ => y₀ (ρ l) := funext fun s => Function.update_of_ne hl s y₀
          rw [hfn]; exact continuous_const
    have hR_lim : Tendsto (fun s => yangHeatPartial a t Ψ p (Function.update y₀ p s)) (𝓝[>] w.2)
        (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ τ)) := by
      have h1 := ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i, by omega⟩ τ).comp (hcont_upd τ)).continuousAt (x := w.2)
      have hupd0 : (fun l => Function.update y₀ p w.2 (τ l)) = xstar := by
        funext l; rw [← hy0_p, Function.update_eq_self]
      have h1' : Tendsto (fun s => yangHeatDx a t (vecOfScalar Ψ) (fun l => Function.update y₀ p s (τ l)) ⟨i, by omega⟩ τ)
          (𝓝 w.2) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ τ)) := by
        simpa only [Function.comp_apply, hupd0] using h1.tendsto
      refine (h1'.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right w.2 hδ_pos)] with s hs
      rw [yangHeatPartial_eq_on_permChamber a t Ψ p (hright s (by rwa [hy0_q])), hτinv_p]
    have hL_lim : Tendsto (fun s => yangHeatPartial a t Ψ p (Function.update y₀ p s)) (𝓝[<] w.2)
        (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ (τ * adjSwap i hi))) := by
      have h1 := ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i + 1, hi⟩ (τ * adjSwap i hi)).comp
        (hcont_upd (τ * adjSwap i hi))).continuousAt (x := w.2)
      have hupd0 : (fun l => Function.update y₀ p w.2 ((τ * adjSwap i hi) l)) = xstar := by
        funext l; rw [← hy0_p, Function.update_eq_self]; exact congrFun hx_swap l
      have h1' : Tendsto (fun s => yangHeatDx a t (vecOfScalar Ψ)
          (fun l => Function.update y₀ p s ((τ * adjSwap i hi) l)) ⟨i + 1, hi⟩ (τ * adjSwap i hi))
          (𝓝 w.2) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ (τ * adjSwap i hi))) := by
        simpa only [Function.comp_apply, hupd0] using h1.tendsto
      refine (h1'.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self w.2 hδ_pos)] with s hs
      rw [yangHeatPartial_eq_on_permChamber a t Ψ p (hleft s (by rwa [hy0_q])), hσinv_p]
    unfold wallJump
    change ‖limUnder (𝓝[<] w.2) (fun s => yangHeatPartial a t Ψ p (Function.update y₀ p s)) -
        limUnder (𝓝[>] w.2) (fun s => yangHeatPartial a t Ψ p (Function.update y₀ p s))‖ ≤ _
    rw [hL_lim.limUnder_eq, hR_lim.limUnder_eq]
    have hnorm1 : ‖yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ (τ * adjSwap i hi)‖ ≤
        K * Real.exp (-(∑ l, (xstar l) ^ 2) / (4 * t)) := by
      have hbd := (hK t le_rfl le_rfl xstar hxstar_anti).2.2.1 ⟨i + 1, hi⟩
      unfold stateNorm at hbd
      exact (Finset.single_le_sum (f := fun σ : PermN (n + 2) => ‖yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ σ‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ (τ * adjSwap i hi))).trans hbd
    have hnorm2 : ‖yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ τ‖ ≤
        K * Real.exp (-(∑ l, (xstar l) ^ 2) / (4 * t)) := by
      have hbd := (hK t le_rfl le_rfl xstar hxstar_anti).2.2.1 ⟨i, by omega⟩
      unfold stateNorm at hbd
      exact (Finset.single_le_sum (f := fun σ : PermN (n + 2) => ‖yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ σ‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)).trans hbd
    have hsum_sq : ∑ l : Fin (n + 2), (xstar l) ^ 2 = ∑ k : Fin n, (w.1 k) ^ 2 + 2 * (w.2) ^ 2 := by
      have h1 : ∑ l : Fin (n + 2), (xstar l) ^ 2 = ∑ r : Fin (n + 2), (y₀ r) ^ 2 :=
        Fintype.sum_equiv τ _ _ (fun _ => rfl)
      rw [h1, Fin.sum_univ_succAbove _ p, Fin.sum_univ_succAbove _ j]
      simp only [y₀, fromRelative_first, fromRelative_second, fromRelative_spectator, zero_div, add_zero, sub_zero]
      ring
    rw [hsum_sq] at hnorm1 hnorm2
    calc ‖yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ (τ * adjSwap i hi) -
            yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ τ‖
        ≤ ‖yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ (τ * adjSwap i hi)‖ +
            ‖yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ τ‖ := norm_sub_le _ _
      _ ≤ 2 * K * Real.exp (-(∑ k : Fin n, (w.1 k) ^ 2 + 2 * (w.2) ^ 2) / (4 * t)) := by linarith
  · -- Exact symmetric pair sum `wallJump (p₁, p₂) + wallJump (p₂, p₁) = (2 * a) * u(y₀)`!
    intro p₁ p₂ hp w hw
    let j₁₂ := secondIndex (p₁, p₂)
    let j₂₁ := secondIndex (p₂, p₁)
    have h12 : p₁.succAbove j₁₂ = p₂ := secondIndex_spec_of_ne hp.symm
    have h21 : p₂.succAbove j₂₁ = p₁ := secondIndex_spec_of_ne hp
    let y₀ := (toRelative p₁ j₁₂).symm (w, 0)
    have hy0_sym : (toRelative p₂ j₂₁).symm (w, 0) = y₀ := (fromRelative_zero_symm hp w).symm
    have hdist₁ := wallGood_to_distinct_others p₁ j₁₂ hw
    have hy0_p1 : y₀ p₁ = w.2 := by simp [y₀, fromRelative_first]
    have hy0_p2 : y₀ p₂ = w.2 := by rw [← h12]; simp [y₀, fromRelative_second]
    obtain ⟨δ, τ, i, hi, hδ_pos, hτi, hτi1, hright₁, hleft₁⟩ :=
      coord_slice_crossing y₀ p₁ p₂ hp.symm hdist₁
    let xstar : Cartesian (n + 2) := fun l => y₀ (τ l)
    have hwall : xstar ⟨i, by omega⟩ = xstar ⟨i + 1, hi⟩ := by
      simp [xstar, hτi, hτi1, hy0_p1, hy0_p2]
    let σ := τ * adjSwap i hi
    have hσi : σ ⟨i, by omega⟩ = p₂ := by simp [σ, Equiv.Perm.mul_apply, adjSwap, hτi1]
    have hσi1 : σ ⟨i + 1, hi⟩ = p₁ := by simp [σ, Equiv.Perm.mul_apply, adjSwap, hτi]
    have hσ_swap : σ * adjSwap i hi = τ := by simp [σ, mul_assoc, adjSwap_sq]
    have hx_swap : (fun l => y₀ (σ l)) = xstar := by
      funext l; simp only [σ, Equiv.Perm.mul_apply, adjSwap, xstar]
      by_cases h1 : l = ⟨i, by omega⟩
      · rw [h1, Equiv.swap_apply_left, hτi, hτi1, hy0_p1, hy0_p2]
      · by_cases h2 : l = ⟨i + 1, hi⟩
        · rw [h2, Equiv.swap_apply_right, hτi, hτi1, hy0_p1, hy0_p2]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    -- `update y₀ p₂ s` has the EXACT OPPOSITE chamber assignments on `(w.2, w.2+δ)` and `(w.2-δ, w.2)`!
    have hright₂ : ∀ s ∈ Ioo w.2 (w.2 + δ), Function.update y₀ p₂ s ∈ permChamber σ := by
      intro s hs j₁ j₂ hj
      have h1 := hright₁ s (by rwa [hy0_p2]) j₁ j₂ hj
      -- Compare `update y₀ p₂ s (σ j)` with `update y₀ p₁ s (τ j)`: THEY ARE IDENTICAL FOR EVERY `j`!
      have heq_coord : ∀ l : Fin (n + 2), Function.update y₀ p₂ s (σ l) = Function.update y₀ p₁ s (τ l) := fun l => by
        by_cases hl1 : l = ⟨i, by omega⟩
        · rw [hl1, hσi, hτi, Function.update_self, Function.update_self]
        · by_cases hl2 : l = ⟨i + 1, hi⟩
          · rw [hl2, hσi1, hτi1, Function.update_of_ne hp, Function.update_of_ne hp.symm, hy0_p1, hy0_p2]
          · have hσl : σ l = τ l := by simp [σ, Equiv.Perm.mul_apply, adjSwap, Equiv.swap_apply_of_ne_of_ne hl1 hl2]
            have hne1 : τ l ≠ p₁ := fun h => hl1 (τ.injective (h.trans hτi.symm))
            have hne2 : τ l ≠ p₂ := fun h => hl2 (τ.injective (h.trans hτi1.symm))
            rw [hσl, Function.update_of_ne hne2, Function.update_of_ne hne1]
      change Function.update y₀ p₂ s (σ j₂) < Function.update y₀ p₂ s (σ j₁)
      rw [heq_coord j₁, heq_coord j₂]; exact h1
    have hleft₂ : ∀ s ∈ Ioo (w.2 - δ) w.2, Function.update y₀ p₂ s ∈ permChamber τ := by
      intro s hs j₁ j₂ hj
      have h1 := hleft₁ s (by rwa [hy0_p2]) j₁ j₂ hj
      have heq_coord : ∀ l : Fin (n + 2), Function.update y₀ p₂ s (τ l) = Function.update y₀ p₁ s (σ l) := fun l => by
        by_cases hl1 : l = ⟨i, by omega⟩
        · rw [hl1, hσi, hτi, Function.update_of_ne hp, Function.update_of_ne hp.symm, hy0_p1, hy0_p2]
        · by_cases hl2 : l = ⟨i + 1, hi⟩
          · rw [hl2, hσi1, hτi1, Function.update_self, Function.update_self]
          · have hσl : σ l = τ l := by simp [σ, Equiv.Perm.mul_apply, adjSwap, Equiv.swap_apply_of_ne_of_ne hl1 hl2]
            have hne1 : τ l ≠ p₁ := fun h => hl1 (τ.injective (h.trans hτi.symm))
            have hne2 : τ l ≠ p₂ := fun h => hl2 (τ.injective (h.trans hτi1.symm))
            rw [hσl, Function.update_of_ne hne2, Function.update_of_ne hne1]
      change Function.update y₀ p₂ s (τ j₂) < Function.update y₀ p₂ s (τ j₁)
      rw [heq_coord j₁, heq_coord j₂]; exact h1
    have hcont_upd : ∀ (p : Fin (n + 2)) (ρ : PermN (n + 2)),
        Continuous fun s : ℝ => fun l => Function.update y₀ p s (ρ l) := fun p ρ =>
      continuous_pi fun l => by
        by_cases hl : ρ l = p
        · have hfn : (fun s : ℝ => Function.update y₀ p s (ρ l)) = id := funext fun s => by rw [hl, Function.update_self]; rfl
          rw [hfn]; exact continuous_id
        · have hfn : (fun s : ℝ => Function.update y₀ p s (ρ l)) = fun _ => y₀ (ρ l) := funext fun s => Function.update_of_ne hl s y₀
          rw [hfn]; exact continuous_const
    have hupd_self1 : (fun l => Function.update y₀ p₁ w.2 (τ l)) = xstar := by
      funext l; rw [← hy0_p1, Function.update_eq_self]
    have hupd_self1σ : (fun l => Function.update y₀ p₁ w.2 (σ l)) = xstar := by
      funext l; rw [← hy0_p1, Function.update_eq_self]; exact congrFun hx_swap l
    have hupd_self2 : (fun l => Function.update y₀ p₂ w.2 (τ l)) = xstar := by
      funext l; rw [← hy0_p2, Function.update_eq_self]
    have hupd_self2σ : (fun l => Function.update y₀ p₂ w.2 (σ l)) = xstar := by
      funext l; rw [← hy0_p2, Function.update_eq_self]; exact congrFun hx_swap l
    have hτinv1 : τ⁻¹ p₁ = ⟨i, by omega⟩ := (Equiv.Perm.inv_eq_iff_eq).mpr hτi.symm
    have hσinv1 : σ⁻¹ p₁ = ⟨i + 1, hi⟩ := (Equiv.Perm.inv_eq_iff_eq).mpr hσi1.symm
    have hσinv2 : σ⁻¹ p₂ = ⟨i, by omega⟩ := (Equiv.Perm.inv_eq_iff_eq).mpr hσi.symm
    have hτinv2 : τ⁻¹ p₂ = ⟨i + 1, hi⟩ := (Equiv.Perm.inv_eq_iff_eq).mpr hτi1.symm
    have hR1 : Tendsto (fun s => yangHeatPartial a t Ψ p₁ (Function.update y₀ p₁ s)) (𝓝[>] w.2)
        (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ τ)) := by
      have h1 := ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i, by omega⟩ τ).comp (hcont_upd p₁ τ)).continuousAt (x := w.2)
      have h1' : Tendsto (fun s => yangHeatDx a t (vecOfScalar Ψ) (fun l => Function.update y₀ p₁ s (τ l)) ⟨i, by omega⟩ τ)
          (𝓝 w.2) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ τ)) := by
        simpa only [Function.comp_apply, hupd_self1] using h1.tendsto
      refine (h1'.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right w.2 hδ_pos)] with s hs
      rw [yangHeatPartial_eq_on_permChamber a t Ψ p₁ (hright₁ s (by rwa [hy0_p2])), hτinv1]
    have hL1 : Tendsto (fun s => yangHeatPartial a t Ψ p₁ (Function.update y₀ p₁ s)) (𝓝[<] w.2)
        (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ σ)) := by
      have h1 := ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i + 1, hi⟩ σ).comp (hcont_upd p₁ σ)).continuousAt (x := w.2)
      have h1' : Tendsto (fun s => yangHeatDx a t (vecOfScalar Ψ) (fun l => Function.update y₀ p₁ s (σ l)) ⟨i + 1, hi⟩ σ)
          (𝓝 w.2) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ σ)) := by
        simpa only [Function.comp_apply, hupd_self1σ] using h1.tendsto
      refine (h1'.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self w.2 hδ_pos)] with s hs
      rw [yangHeatPartial_eq_on_permChamber a t Ψ p₁ (hleft₁ s (by rwa [hy0_p2])), hσinv1]
    have hR2 : Tendsto (fun s => yangHeatPartial a t Ψ p₂ (Function.update y₀ p₂ s)) (𝓝[>] w.2)
        (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ σ)) := by
      have h1 := ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i, by omega⟩ σ).comp (hcont_upd p₂ σ)).continuousAt (x := w.2)
      have h1' : Tendsto (fun s => yangHeatDx a t (vecOfScalar Ψ) (fun l => Function.update y₀ p₂ s (σ l)) ⟨i, by omega⟩ σ)
          (𝓝 w.2) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ σ)) := by
        simpa only [Function.comp_apply, hupd_self2σ] using h1.tendsto
      refine (h1'.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right w.2 hδ_pos)] with s hs
      rw [yangHeatPartial_eq_on_permChamber a t Ψ p₂ (hright₂ s hs), hσinv2]
    have hL2 : Tendsto (fun s => yangHeatPartial a t Ψ p₂ (Function.update y₀ p₂ s)) (𝓝[<] w.2)
        (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ τ)) := by
      have h1 := ((continuous_yangHeatDx_x ha ht hVc hVk ⟨i + 1, hi⟩ τ).comp (hcont_upd p₂ τ)).continuousAt (x := w.2)
      have h1' : Tendsto (fun s => yangHeatDx a t (vecOfScalar Ψ) (fun l => Function.update y₀ p₂ s (τ l)) ⟨i + 1, hi⟩ τ)
          (𝓝 w.2) (𝓝 (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ τ)) := by
        simpa only [Function.comp_apply, hupd_self2] using h1.tendsto
      refine (h1'.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self w.2 hδ_pos)] with s hs
      rw [yangHeatPartial_eq_on_permChamber a t Ψ p₂ (hleft₂ s hs), hτinv2]
    have hu_eq : yangHeatVec a t (vecOfScalar Ψ) xstar τ = yangHeatScalar a t Ψ y₀ := by
      have hlim_u : Tendsto (fun s => yangHeatScalar a t Ψ (Function.update y₀ p₁ s)) (𝓝[>] w.2)
          (𝓝 (yangHeatVec a t (vecOfScalar Ψ) xstar τ)) := by
        have h1 := ((continuous_yangHeatVec_x ha ht hVc hVk τ).comp (hcont_upd p₁ τ)).continuousAt (x := w.2)
        have h1' : Tendsto (fun s => yangHeatVec a t (vecOfScalar Ψ) (fun l => Function.update y₀ p₁ s (τ l)) τ)
            (𝓝 w.2) (𝓝 (yangHeatVec a t (vecOfScalar Ψ) xstar τ)) := by
          simpa only [Function.comp_apply, hupd_self1] using h1.tendsto
        refine (h1'.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right w.2 hδ_pos)] with s hs
        exact (unfoldCont_eq_on_permChamber _ (hright₁ s (by rwa [hy0_p2]))).symm
      have hlim_c : Tendsto (fun s => yangHeatScalar a t Ψ (Function.update y₀ p₁ s)) (𝓝[>] w.2)
          (𝓝 (yangHeatScalar a t Ψ y₀)) := by
        have hcont_line : Continuous fun s : ℝ => Function.update y₀ p₁ s :=
          continuous_pi fun l => by
            by_cases hl : l = p₁
            · have hfn : (fun s : ℝ => Function.update y₀ p₁ s l) = id := funext fun s => by rw [hl, Function.update_self]; rfl
              rw [hfn]; exact continuous_id
            · have hfn : (fun s : ℝ => Function.update y₀ p₁ s l) = fun _ => y₀ l := funext fun s => Function.update_of_ne hl s y₀
              rw [hfn]; exact continuous_const
        have h1 := ((yangHeatScalar_continuous_everywhere ha ht hΨc hΨk).comp hcont_line).continuousAt (x := w.2)
        have hupd0 : Function.update y₀ p₁ w.2 = y₀ := by rw [← hy0_p1, Function.update_eq_self]
        have h1' : Tendsto (fun s => yangHeatScalar a t Ψ (Function.update y₀ p₁ s))
            (𝓝 w.2) (𝓝 (yangHeatScalar a t Ψ y₀)) := by
          simpa only [Function.comp_apply, hupd0] using h1.tendsto
        exact h1'.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique hlim_u hlim_c
    have hwj := congrFun (yangHeatVec_wall_jump ha ht hVc hVk i hi hwall) τ
    simp only [LinearMap.add_apply, Module.End.one_apply, rightAct_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hwj
    unfold wallJump
    change (limUnder (𝓝[<] w.2) (fun s => yangHeatPartial a t Ψ p₁ (Function.update y₀ p₁ s)) -
            limUnder (𝓝[>] w.2) (fun s => yangHeatPartial a t Ψ p₁ (Function.update y₀ p₁ s))) +
           (limUnder (𝓝[<] w.2) (fun s => yangHeatPartial a t Ψ p₂ (Function.update ((toRelative p₂ j₂₁).symm (w, 0)) p₂ s)) -
            limUnder (𝓝[>] w.2) (fun s => yangHeatPartial a t Ψ p₂ (Function.update ((toRelative p₂ j₂₁).symm (w, 0)) p₂ s))) = _
    rw [hy0_sym, hL1.limUnder_eq, hR1.limUnder_eq, hL2.limUnder_eq, hR2.limUnder_eq, ← hu_eq]
    change (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ σ -
            yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ τ) +
           (yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i + 1, hi⟩ τ -
            yangHeatDx a t (vecOfScalar Ψ) xstar ⟨i, by omega⟩ σ) = _
    linear_combination -hwj

/-- **Weak heat equation** via 1D Fubini + piecewise FTC + `yangHeatVec_wall_jump`:
for any `t > 0` and any test pair `(v, gv)` that is continuous everywhere, piecewise `C¹`
on open chambers with derivative `gv p`, and `L²`-bounded with `v, gv p ∈ L²`:
`∫ y, star (v y) * ∂_t u(t, y) = -yangSesq a v gv (u t) (du t)`! -/
theorem weak_heat_equation {n : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : Cartesian (n + 2) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ)
    {v : Cartesian (n + 2) → ℂ} {gv : Fin (n + 2) → Cartesian (n + 2) → ℂ}
    (hv_cont : Continuous v) (hv_bd : ∃ Mv ≥ 0, ∀ y, ‖v y‖ ≤ Mv)
    (hv_mem : MemLp v 2 volume) (hgv_mem : ∀ p, MemLp (gv p) 2 volume)
    (hv_deriv : ∀ (y : Cartesian (n + 2)) (p : Fin (n + 2)) (s : ℝ),
      Function.update y p s ∈ distinctSet (n + 2) →
      HasDerivAt (fun r => v (Function.update y p r)) (gv p (Function.update y p s)) s) :
    (∫ y : Cartesian (n + 2), star (v y) * yangHeatTimeDeriv a t Ψ y) =
      -yangSesq a v gv (yangHeatScalar a t Ψ) (fun p => yangHeatPartial a t Ψ p) := by
  let u := yangHeatScalar a t Ψ
  let du := fun p => yangHeatPartial a t Ψ p
  let ddu := fun p => yangHeatSecond a t Ψ p
  let dt := yangHeatTimeDeriv a t Ψ
  have hmem := yangHeatScalar_integrable_and_memLp ha ht hΨc hΨk
  obtain ⟨K, hK_nn, hK⟩ := yangHeatScalar_all_gaussian_decay ha ht le_rfl hΨc hΨk
  obtain ⟨Mv, hMv_nn, hMv⟩ := hv_bd
  obtain ⟨hwj_cont, ⟨Kwj, hKwj_nn, hwj_bd⟩, hwj_sym⟩ := wallJump_props ha ht hΨc hΨk
  have hint_gdu : ∀ p : Fin (n + 2), Integrable (fun y => star (gv p y) * du p y) volume := fun p => by
    have h1 : MemLp (fun y => star (gv p y)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable (hgv_mem p).aestronglyMeasurable)).mpr
        ((memLp_two_iff_integrable_sq_norm (hgv_mem p).aestronglyMeasurable).mp (hgv_mem p) |>.congr
          (Eventually.of_forall fun y => by simp))
    exact h1.integrable_mul (hmem.2.2.1 p).2
  have hint_vddu : ∀ p : Fin (n + 2), Integrable (fun y => star (v y) * ddu p y) volume := fun p => by
    have h1 : MemLp (fun y => star (v y)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hv_mem.aestronglyMeasurable)).mpr
        ((memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem |>.congr
          (Eventually.of_forall fun y => by simp))
    exact h1.integrable_mul (hmem.2.2.2 p).2
  -- Step 1: Pointwise heat PDE `dt = (1/2) * ∑_p ddu p`
  have hpde_int : (∫ y, star (v y) * dt y) = ((1 / 2 : ℝ) : ℂ) * ∑ p : Fin (n + 2), ∫ y, star (v y) * ddu p y := by
    rw [← integral_finset_sum _ (fun p _ => hint_vddu p), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [dt, ddu]
    rw [yangHeatScalar_pde ha ht hΨc hΨk y, ← mul_assoc, mul_comm (star (v y)), mul_assoc, Finset.mul_sum]
  -- Step 2: Integrability of wall terms `w ↦ star (v y₀) * wallJump p j w`
  have hgauss_w : Integrable (fun w : Cartesian n × ℝ =>
      Real.exp (-(∑ k : Fin n, (w.1 k) ^ 2 + 2 * (w.2) ^ 2) / (4 * t))) volume := by
    have h1 : Integrable (fun w₁ : Cartesian n => Real.exp (-(∑ k : Fin n, (w₁ k) ^ 2) / (4 * t))) volume := by
      have hrew : (fun w₁ : Cartesian n => Real.exp (-(∑ k : Fin n, (w₁ k) ^ 2) / (4 * t))) =
          fun w₁ => ∏ k : Fin n, Real.exp (-(4 * t)⁻¹ * (w₁ k) ^ 2) := by
        funext w₁; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring
      rw [hrew]; exact integrable_fin_prod _ (fun _ => integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity)))
    have h2 : Integrable (fun c : ℝ => Real.exp (-(2 * c ^ 2) / (4 * t))) volume := by
      have hrew : (fun c : ℝ => Real.exp (-(2 * c ^ 2) / (4 * t))) = fun c => Real.exp (-(2 * t)⁻¹ * c ^ 2) := by
        funext c; congr 1; field_simp [ht.ne']; ring
      rw [hrew]; exact integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))
    have hprod : Integrable (fun w : Cartesian n × ℝ =>
        Real.exp (-(∑ k : Fin n, (w.1 k) ^ 2) / (4 * t)) * Real.exp (-(2 * (w.2) ^ 2) / (4 * t))) volume := by
      simpa [Measure.volume_eq_prod] using h1.mul_prod h2
    refine hprod.congr (Eventually.of_forall fun w => ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hint_wall : ∀ (p : Fin (n + 2)) (j : Fin (n + 1)),
      Integrable (fun w : Cartesian n × ℝ =>
        star (v ((toRelative p j).symm (w, 0))) * wallJump a t Ψ p j w) volume := fun p j => by
    have hmeas_wj : AEStronglyMeasurable (wallJump a t Ψ p j) volume := by
      have hres : volume.restrict {w : Cartesian n × ℝ | wallGood w} = volume :=
        Measure.restrict_eq_self_of_ae_mem (ae_wallGood n)
      rw [← hres]
      exact (hwj_cont p j).aestronglyMeasurable (isOpen_wallGood n).measurableSet
    have hmeas_v : AEStronglyMeasurable (fun w : Cartesian n × ℝ => star (v ((toRelative p j).symm (w, 0)))) volume :=
      (Complex.continuous_conj.comp (hv_cont.comp ((fromRelative_continuous p j).comp
        (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    refine (hgauss_w.const_mul (Mv * (2 * Kwj))).mono' (hmeas_v.mul hmeas_wj) ?_
    filter_upwards [ae_wallGood n] with w hw
    rw [norm_mul, norm_star]
    calc ‖v ((toRelative p j).symm (w, 0))‖ * ‖wallJump a t Ψ p j w‖
        ≤ Mv * (2 * Kwj * Real.exp (-(∑ k : Fin n, (w.1 k) ^ 2 + 2 * (w.2) ^ 2) / (4 * t))) :=
          mul_le_mul (hMv _) (hwj_bd p j w hw) (norm_nonneg _) hMv_nn
      _ = (Mv * (2 * Kwj)) * Real.exp (-(∑ k : Fin n, (w.1 k) ^ 2 + 2 * (w.2) ^ 2) / (4 * t)) := by ring
  -- Step 3: For each `p`, 1D Fubini + piecewise FTC gives
  -- `∫ y, (star (gv p y) * du p y + star (v y) * ddu p y) = ∑ j, ∫ w, star (v y₀) * wallJump p j w`!
  have hcoord_ibp : ∀ p : Fin (n + 2),
      (∫ y : Cartesian (n + 2), (star (gv p y) * du p y + star (v y) * ddu p y)) =
        ∑ j : Fin (n + 1), ∫ w : Cartesian n × ℝ,
          star (v ((toRelative p j).symm (w, 0))) * wallJump a t Ψ p j w := by
    intro p
    let ep := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) p
    have hmp : MeasurePreserving ep.symm (volume.prod volume) volume := by
      simpa [Measure.volume_eq_prod] using (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) p).symm ep
    rw [← hmp.integral_comp']
    have hcomp_int : Integrable (fun q : ℝ × (Fin (n + 1) → ℝ) =>
        star (gv p (ep.symm q)) * du p (ep.symm q) + star (v (ep.symm q)) * ddu p (ep.symm q)) (volume.prod volume) :=
      (hmp.integrable_comp_emb ep.symm.measurableEmbedding).mpr ((hint_gdu p).add (hint_vddu p))
    rw [integral_prod_symm _ hcomp_int]
    -- For each `j : Fin (n + 1)`, pull `∫ w, star (v y₀) * wallJump p j w` back to `∫ z : Fin (n+1) → ℝ, ...`
    -- via the measure-preserving map `ej : (Fin (n+1) → ℝ) ≃ᵐ Cartesian n × ℝ` given by `(piFinSuccAbove j).trans prodComm`!
    let ej : Fin (n + 1) → ((Fin (n + 1) → ℝ) ≃ᵐ Cartesian n × ℝ) := fun j =>
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).trans MeasurableEquiv.prodComm
    have hej_mp : ∀ j : Fin (n + 1), MeasurePreserving (ej j) volume volume := fun j => by
      have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
      have h2 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × Cartesian n ≃ᵐ Cartesian n × ℝ) volume volume := by
        simpa [Measure.volume_eq_prod] using Measure.measurePreserving_swap
          (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Cartesian n)))
      simpa [Measure.volume_eq_prod] using h2.comp h1
    have hej_pt : ∀ (j : Fin (n + 1)) (z : Fin (n + 1) → ℝ),
        (toRelative p j).symm (ej j z, 0) = ep.symm (z j, z) := fun j z => by
      funext r
      induction r using p.succAboveCases with
      | x =>
        simp [ej, ep, fromRelative_first, MeasurableEquiv.piFinSuccAbove_apply,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, MeasurableEquiv.prodComm]
      | p q =>
        induction q using j.succAboveCases with
        | x =>
          simp [ej, ep, fromRelative_second, MeasurableEquiv.piFinSuccAbove_apply,
            MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, MeasurableEquiv.prodComm]
        | p k =>
          simp [ej, ep, fromRelative_spectator, MeasurableEquiv.piFinSuccAbove_apply,
            MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, MeasurableEquiv.prodComm, Fin.removeNth]
    have hrhs_pull : (∑ j : Fin (n + 1), ∫ w : Cartesian n × ℝ,
          star (v ((toRelative p j).symm (w, 0))) * wallJump a t Ψ p j w) =
        ∫ z : Fin (n + 1) → ℝ, ∑ j : Fin (n + 1),
          star (v ((toRelative p j).symm (ej j z, 0))) * wallJump a t Ψ p j (ej j z) := by
      have hterm : ∀ j : Fin (n + 1),
          (∫ w : Cartesian n × ℝ, star (v ((toRelative p j).symm (w, 0))) * wallJump a t Ψ p j w) =
          ∫ z : Fin (n + 1) → ℝ, star (v ((toRelative p j).symm (ej j z, 0))) * wallJump a t Ψ p j (ej j z) :=
        fun j => ((hej_mp j).integral_comp' (g := fun w => star (v ((toRelative p j).symm (w, 0))) * wallJump a t Ψ p j w)).symm
      simp_rw [hterm]
      rw [← integral_finset_sum]
      intro j _
      exact ((hej_mp j).integrable_comp_emb (ej j).measurableEmbedding).mpr (hint_wall p j)
    rw [hrhs_pull]
    refine integral_congr_ae ?_
    filter_upwards [ae_distinct_spectators (m := n + 1), hcomp_int.prod_left_ae] with z hz hint_z
    let y₀ : Cartesian (n + 2) := ep.symm (0, z)
    have hupd_symm : ∀ s : ℝ, ep.symm (s, z) = Function.update y₀ p s := by
      intro s; funext r
      by_cases hr : r = p
      · subst hr; simp [ep, y₀, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr
        simp [ep, y₀, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Function.update_of_ne hr]
    have hdist_y0 : ∀ r₁ r₂ : Fin (n + 2), r₁ ≠ p → r₂ ≠ p → r₁ ≠ r₂ → y₀ r₁ ≠ y₀ r₂ := by
      intro r₁ r₂ h1 h2 hne
      obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq h2
      have hk : k₁ ≠ k₂ := fun h => hne (congrArg p.succAbove h)
      have hy1 : y₀ (p.succAbove k₁) = z k₁ := by
        simp [y₀, ep, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hy2 : y₀ (p.succAbove k₂) = z k₂ := by
        simp [y₀, ep, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      rw [hy1, hy2]; exact hz k₁ k₂ hk
    obtain ⟨esort, hmono⟩ := exists_sorted_other_coords y₀ p hdist_y0
    let b : Fin (n + 1) → ℝ := fun r => y₀ (esort r).1
    let F : ℝ → ℂ := fun s => star (v (Function.update y₀ p s)) * du p (Function.update y₀ p s)
    let F' : ℝ → ℂ := fun s =>
      star (gv p (Function.update y₀ p s)) * du p (Function.update y₀ p s) +
        star (v (Function.update y₀ p s)) * ddu p (Function.update y₀ p s)
    -- Map each sorted index `r : Fin (n+1)` to the `j : Fin (n+1)` with `p.succAbove j = (esort r).1`!
    let jOf : Fin (n + 1) ≃ Fin (n + 1) :=
      { toFun := fun r => Classical.choose (Fin.exists_succAbove_eq (esort r).2)
        invFun := fun j => esort.symm ⟨p.succAbove j, Fin.succAbove_ne p j⟩
        left_inv := fun r => by
          dsimp only
          have hspec := Classical.choose_spec (Fin.exists_succAbove_eq (esort r).2)
          have : (⟨p.succAbove (Classical.choose (Fin.exists_succAbove_eq (esort r).2)),
            Fin.succAbove_ne p _⟩ : {q : Fin (n + 2) // q ≠ p}) = esort r := Subtype.ext hspec
          rw [this, Equiv.symm_apply_apply]
        right_inv := fun j => by
          dsimp only
          rw [Equiv.apply_symm_apply]
          exact Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne p j))) }
    have hjOf_spec : ∀ r : Fin (n + 1), p.succAbove (jOf r) = (esort r).1 := fun r =>
      Classical.choose_spec (Fin.exists_succAbove_eq (esort r).2)
    have hb_eq_z : ∀ r : Fin (n + 1), b r = z (jOf r) := fun r => by
      dsimp only [b]; rw [← hjOf_spec r]
      simp [y₀, ep, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hL_ex : ∀ r : Fin (n + 1), ∃ L R : ℂ,
        Tendsto F (𝓝[<] b r) (𝓝 L) ∧ Tendsto F (𝓝[>] b r) (𝓝 R) ∧
        L - R = star (v ((toRelative p (jOf r)).symm (ej (jOf r) z, 0))) * wallJump a t Ψ p (jOf r) (ej (jOf r) z) := by
      intro r
      obtain ⟨τ, i, hi, _, _, _, _, _, hR_du, hL_du⟩ :=
        yangHeatScalar_slice_limits ha ht hΨc hΨk y₀ p (esort r).1 (esort r).2 hdist_y0
      have hv_line : Continuous fun s : ℝ => star (v (Function.update y₀ p s)) :=
        Complex.continuous_conj.comp (hv_cont.comp (continuous_pi fun l => by
          by_cases hl : l = p
          · subst hl; simpa using continuous_id
          · simp [Function.update_of_ne hl, continuous_const]))
      let vstar := star (v (Function.update y₀ p (b r)))
      let duL := yangHeatDx a t (vecOfScalar Ψ) (fun l => Function.update y₀ p (b r) (τ l)) ⟨i + 1, hi⟩ (τ * adjSwap i hi)
      let duR := yangHeatDx a t (vecOfScalar Ψ) (fun l => Function.update y₀ p (b r) (τ l)) ⟨i, by omega⟩ τ
      have hL_F : Tendsto F (𝓝[<] b r) (𝓝 (vstar * duL)) :=
        (hv_line.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hL_du
      have hR_F : Tendsto F (𝓝[>] b r) (𝓝 (vstar * duR)) :=
        (hv_line.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hR_du
      refine ⟨vstar * duL, vstar * duR, hL_F, hR_F, ?_⟩
      have hpt_eq : (toRelative p (jOf r)).symm (ej (jOf r) z, 0) = Function.update y₀ p (b r) := by
        rw [hej_pt (jOf r) z, ← hb_eq_z r, hupd_symm]
      have hupd_id : ∀ s : ℝ, Function.update ((toRelative p (jOf r)).symm (ej (jOf r) z, 0)) p s = Function.update y₀ p s := fun s => by
        rw [hpt_eq, Function.update_idem]
      have hw2 : (ej (jOf r) z).2 = b r := by
        rw [hb_eq_z r]; simp [ej, MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.prodComm]
      unfold wallJump
      simp_rw [hupd_id, hw2]
      rw [hL_du.limUnder_eq, hR_du.limUnder_eq, hpt_eq]
      dsimp only [vstar, duL, duR]; ring
    choose Lfn Rfn hL_lim hR_lim hLR_eq using hL_ex
    have hF_deriv : ∀ s : ℝ, (∀ r : Fin (n + 1), s ≠ b r) → HasDerivAt F (F' s) s := by
      intro s hs
      have hdist_s : Function.update y₀ p s ∈ distinctSet (n + 2) := by
        intro r₁ r₂ hr heq
        by_cases h1 : r₁ = p
        · have h2 : r₂ ≠ p := fun h => hr (h1.trans h.symm)
          rw [h1] at heq
          simp only [Function.update_self, Function.update_of_ne h2] at heq
          exact hs (esort.symm ⟨r₂, h2⟩) (by simpa [b] using heq)
        · by_cases h2 : r₂ = p
          · rw [h2] at heq
            simp only [Function.update_self, Function.update_of_ne h1] at heq
            exact hs (esort.symm ⟨r₁, h1⟩) (by simpa [b] using heq.symm)
          · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at heq
            exact hdist_y0 r₁ r₂ h1 h2 hr heq
      have hv_d : HasDerivAt (fun u' => star (v (Function.update y₀ p u')))
          (star (gv p (Function.update y₀ p s))) s := by
        have h1 := hv_deriv y₀ p s hdist_s
        exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s h1
      have hdu_d := (hasDerivAt_yangHeatScalar_slice ha ht hΨc hΨk y₀ p hdist_s).2
      simpa [F, F'] using hv_d.mul hdu_d
    have hF_bd : ∀ s : ℝ, ‖F s‖ ≤ (Mv * K) * Real.exp (-(s ^ 2) / (4 * t)) := fun s => by
      dsimp only [F]
      rw [norm_mul, norm_star]
      have h1 := (hK t le_rfl le_rfl (Function.update y₀ p s)).2.2.1 p
      have hs_le : s ^ 2 ≤ ∑ l : Fin (n + 2), (Function.update y₀ p s l) ^ 2 := by
        have := Finset.single_le_sum (f := fun l : Fin (n + 2) => (Function.update y₀ p s l) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
        simpa [Function.update_self] using this
      have hexp_le : Real.exp (-(∑ l, (Function.update y₀ p s l) ^ 2) / (4 * t)) ≤ Real.exp (-(s ^ 2) / (4 * t)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have hdu_le : ‖du p (Function.update y₀ p s)‖ ≤ K * Real.exp (-(s ^ 2) / (4 * t)) :=
        h1.trans (mul_le_mul_of_nonneg_left hexp_le hK_nn)
      calc ‖v (Function.update y₀ p s)‖ * ‖du p (Function.update y₀ p s)‖
          ≤ Mv * (K * Real.exp (-(s ^ 2) / (4 * t))) := mul_le_mul (hMv _) hdu_le (norm_nonneg _) hMv_nn
        _ = (Mv * K) * Real.exp (-(s ^ 2) / (4 * t)) := by ring
    have hgauss_lim_bot : Tendsto (fun s : ℝ => (Mv * K) * Real.exp (-(s ^ 2) / (4 * t))) atBot (𝓝 0) := by
      have hsq : Tendsto (fun s : ℝ => s ^ 2 / (4 * t)) atBot atTop := by
        have h1 : Tendsto (fun s : ℝ => s ^ 2) atBot atTop := by
          have := (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp tendsto_abs_atBot_atTop
          exact this.congr fun s => sq_abs s
        exact h1.atTop_div_const (by positivity)
      have he := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).const_mul (Mv * K)
      simpa [neg_div] using he
    have hgauss_lim_top : Tendsto (fun s : ℝ => (Mv * K) * Real.exp (-(s ^ 2) / (4 * t))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun s : ℝ => s ^ 2 / (4 * t)) atTop atTop :=
        (tendsto_pow_atTop (n := 2) (by norm_num)).atTop_div_const (by positivity)
      have he := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).const_mul (Mv * K)
      simpa [neg_div] using he
    have hF_bot : Tendsto F atBot (𝓝 0) := squeeze_zero_norm hF_bd hgauss_lim_bot
    have hF_top : Tendsto F atTop (𝓝 0) := squeeze_zero_norm hF_bd hgauss_lim_top
    have hrew_int : (∫ s : ℝ, star (gv p (ep.symm (s, z))) * du p (ep.symm (s, z)) +
        star (v (ep.symm (s, z))) * ddu p (ep.symm (s, z))) = ∫ s : ℝ, F' s :=
      integral_congr_ae (Eventually.of_forall fun s => by simp [F', hupd_symm s])
    rw [hrew_int]
    have hint_F' : Integrable F' volume := hint_z.congr (Eventually.of_forall fun s => by simp [F', hupd_symm s])
    rw [integral_piecewise_hasDerivAt_of_tendsto b hmono F F' Lfn Rfn hint_F' hF_deriv hL_lim hR_lim hF_bot hF_top]
    simp_rw [hLR_eq]
    exact Fintype.sum_equiv jOf _ _ (fun _ => rfl)
  -- Step 4: Sum `hcoord_ibp` over `p : Fin (n + 2)` and pair `(p₁, p₂)` with `(p₂, p₁)`!
  have hsum_ibp : (∑ p : Fin (n + 2), ∫ y, star (gv p y) * du p y) +
      (∑ p : Fin (n + 2), ∫ y, star (v y) * ddu p y) =
      (2 * (a : ℂ)) * ∑ e ∈ pairIndices (Fin (n + 2)),
        ∫ w : Cartesian n × ℝ,
          star (v ((toRelative e.1 (secondIndex e)).symm (w, 0))) *
            u ((toRelative e.1 (secondIndex e)).symm (w, 0)) := by
    rw [← Finset.sum_add_distrib]
    have hlhs : ∑ p : Fin (n + 2), ((∫ y, star (gv p y) * du p y) + ∫ y, star (v y) * ddu p y) =
        ∑ p : Fin (n + 2), ∑ j : Fin (n + 1), ∫ w : Cartesian n × ℝ,
          star (v ((toRelative p j).symm (w, 0))) * wallJump a t Ψ p j w :=
      Finset.sum_congr rfl fun p _ => by rw [← integral_add (hint_gdu p) (hint_vddu p), hcoord_ibp p]
    rw [hlhs]
    -- Reindex `(p, j)` as off-diagonal ordered pairs `(p₁, p₂)` with `p₁ ≠ p₂`, then fold into `pairIndices`!
    let offDiag : Finset (Fin (n + 2) × Fin (n + 2)) := Finset.univ.filter fun e => e.1 ≠ e.2
    let term : Fin (n + 2) × Fin (n + 2) → ℂ := fun e =>
      ∫ w : Cartesian n × ℝ,
        star (v ((toRelative e.1 (secondIndex e)).symm (w, 0))) * wallJump a t Ψ e.1 (secondIndex e) w
    have hbij_off : (∑ p : Fin (n + 2), ∑ j : Fin (n + 1), ∫ w : Cartesian n × ℝ,
          star (v ((toRelative p j).symm (w, 0))) * wallJump a t Ψ p j w) =
        ∑ e ∈ offDiag, term e := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun (pj : Fin (n + 2) × Fin (n + 1)) _ => (pj.1, pj.1.succAbove pj.2)) ?_ ?_ ?_ ?_
      · intro pj _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.succAbove_ne pj.1 pj.2).symm⟩
      · intro a₁ _ a₂ _ heq
        dsimp only at heq
        have h1 : a₁.1 = a₂.1 := (Prod.mk.inj heq).1
        have h2 : a₁.1.succAbove a₁.2 = a₂.1.succAbove a₂.2 := (Prod.mk.inj heq).2
        rw [h1] at h2
        exact Prod.ext h1 (Fin.succAbove_right_injective h2)
      · intro e he
        have hne : e.2 ≠ e.1 := (Finset.mem_filter.mp he).2.symm
        exact ⟨(e.1, secondIndex e), Finset.mem_univ _, Prod.ext rfl (secondIndex_spec_of_ne hne)⟩
      · intro pj _
        dsimp only [term]
        have hsec : secondIndex (pj.1, pj.1.succAbove pj.2) = pj.2 :=
          Fin.succAbove_right_injective (secondIndex_spec_of_ne (Fin.succAbove_ne pj.1 pj.2))
        rw [hsec]
    rw [hbij_off]
    -- Partition `offDiag` into `e.1 < e.2` (`pairIndices`) and `e.2 < e.1` (its swap)!
    have hpart : offDiag = pairIndices (Fin (n + 2)) ∪
        (pairIndices (Fin (n + 2))).image Prod.swap := by
      ext ⟨a', b'⟩
      simp only [offDiag, pairIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr ⟨b', a', hgt, rfl, rfl⟩
      · rintro (hlt | ⟨c', d', hlt, rfl, rfl⟩)
        · exact ne_of_lt hlt
        · exact ne_of_gt hlt
    have hdisj : Disjoint (pairIndices (Fin (n + 2))) ((pairIndices (Fin (n + 2))).image Prod.swap) := by
      rw [Finset.disjoint_left]
      rintro ⟨a', b'⟩ h1 h2
      simp only [pairIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨c', d', hlt, rfl, rfl⟩
      exact lt_asymm h1 hlt
    rw [hpart, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he).2
    dsimp only [term, Prod.swap]
    rw [← integral_add (hint_wall e.1 (secondIndex e)) (hint_wall e.2 (secondIndex (e.2, e.1))),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_wallGood n] with w hw
    rw [← fromRelative_zero_symm hne w, ← mul_add, hwj_sym hne w hw]
    ring
  -- Step 5: Combine `hpde_int` and `hsum_ibp`!
  unfold yangSesq
  rw [hpde_int]
  have h1 : ((1 / 2 : ℝ) : ℂ) * ∑ p : Fin (n + 2), ∫ y, star (v y) * ddu p y =
      ((1 / 2 : ℝ) : ℂ) * ((2 * (a : ℂ)) * (∑ e ∈ pairIndices (Fin (n + 2)),
          ∫ w : Cartesian n × ℝ,
            star (v ((toRelative e.1 (secondIndex e)).symm (w, 0))) *
              u ((toRelative e.1 (secondIndex e)).symm (w, 0))) -
        ∑ p : Fin (n + 2), ∫ y, star (gv p y) * du p y) := by
    congr 1; linear_combination hsum_ibp
  rw [h1]
  dsimp only [u, du]
  push_cast
  ring

/-- Global `L²(ℝ^N)` convergence `∫_y ‖u(t, y) - Ψ(y)‖² dy → 0` as `t ↓ 0`. -/
theorem tendsto_yangHeatScalar_L2 {N : ℕ} {a : ℝ} (ha : 0 < a)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) :
    Tendsto (fun t : ℝ => ∫ y : Fin N → ℝ, ‖yangHeatScalar a t Ψ y - Ψ y‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hVc := vecOfScalar_continuous hΨc
  have hVk := vecOfScalar_hasCompactSupport hΨk
  have hsum_lim : Tendsto (fun t : ℝ =>
      ∑ τ : PermN N, ∫ x in chamber N, ‖yangHeatVec a t (vecOfScalar Ψ) x τ - vecOfScalar Ψ x τ‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : 𝓝 (0 : ℝ) = 𝓝 (∑ _τ : PermN N, (0 : ℝ)) := by simp
    rw [h0]
    exact tendsto_finset_sum _ fun τ _ => tendsto_yangHeatVec_L2_chamber ha hVc hVk τ
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hmem := yangHeatScalar_integrable_and_memLp ha ht hΨc hΨk
  have hΨ_mem : MemLp Ψ 2 volume :=
    (memLp_two_iff_integrable_sq_norm hΨc.aestronglyMeasurable).mpr
      ((hΨc.norm.pow 2).integrable_of_hasCompactSupport
        (hΨk.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)))
  have hdiff_int : Integrable (fun y : Fin N → ℝ => ‖yangHeatScalar a t Ψ y - Ψ y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hmem.1.2.sub hΨ_mem).aestronglyMeasurable).mp (hmem.1.2.sub hΨ_mem)
  rw [integral_eq_sum_chamber hdiff_int]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine setIntegral_congr_fun (measurableSet_chamber N) fun x hx => ?_
  have hmem_ch : (fun p => x (τ⁻¹ p)) ∈ permChamber τ := by
    intro i j hij; simpa using hx i j hij
  have hu := unfoldCont_eq_on_permChamber (yangHeatVec a t (vecOfScalar Ψ)) hmem_ch
  have hx_eq : (fun j => (fun p => x (τ⁻¹ p)) (τ j)) = x := by funext j; simp
  rw [hx_eq] at hu
  have hsc : yangHeatScalar a t Ψ (fun p => x (τ⁻¹ p)) = yangHeatVec a t (vecOfScalar Ψ) x τ := hu
  rw [hsc]
  congr 2

/-- Differentiating `t ↦ ∫ y, star (v y) * yangHeatScalar a t Ψ y` at `t₀ > 0` for any `v ∈ L²`. -/
theorem hasDerivAt_inner_yangHeatScalar_right {N : ℕ} {a t₀ : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ)
    {v : (Fin N → ℝ) → ℂ} (hv : MemLp v 2 volume) :
    HasDerivAt (fun t => ∫ y : Fin N → ℝ, star (v y) * yangHeatScalar a t Ψ y)
      (∫ y : Fin N → ℝ, star (v y) * yangHeatTimeDeriv a t₀ Ψ y) t₀ := by
  have ht1 : 0 < t₀ / 2 := half_pos ht₀
  have ht2 : t₀ / 2 ≤ 3 * t₀ / 2 := by linarith
  obtain ⟨K, hK_nn, hK⟩ := yangHeatScalar_all_gaussian_decay ha ht1 ht2 hΨc hΨk
  let g_dom : (Fin N → ℝ) → ℝ := fun y => ‖v y‖ * (K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * (3 * t₀ / 2))))
  have hg_int : Integrable g_dom volume := by
    have hgauss2 : MemLp (fun y : Fin N → ℝ => K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * (3 * t₀ / 2)))) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
      · exact (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_finset_sum _ fun j _ => (continuous_apply j).pow 2).neg.div_const _))).aestronglyMeasurable
      · have hrew : (fun y : Fin N → ℝ => ‖K * Real.exp (-(∑ j : Fin N, (y j) ^ 2) / (4 * (3 * t₀ / 2)))‖ ^ 2) =
            fun y => K ^ 2 * ∏ j : Fin N, Real.exp (-(3 * t₀)⁻¹ * (y j) ^ 2) := by
          funext y
          rw [Real.norm_of_nonneg (mul_nonneg hK_nn (Real.exp_pos _).le), mul_pow,
            ← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_sum, ← Finset.mul_sum]
          congr 2; field_simp [ht₀.ne']; ring
        rw [hrew]
        exact (integrable_fin_prod _ fun _ => integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))).const_mul _
    exact hv.norm.integrable_mul hgauss2
  have hv_star : MemLp (fun y => star (v y)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hv.aestronglyMeasurable)).mpr
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv |>.congr (Eventually.of_forall fun _ => by simp))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => star (v y) * yangHeatScalar a t Ψ y)
    (F' := fun t y => star (v y) * yangHeatTimeDeriv a t Ψ y)
    (bound := g_dom) (ε := t₀ / 2) ht1 ?_ ?_ ?_ ?_ hg_int ?_).2
  · filter_upwards [Metric.ball_mem_nhds t₀ ht1] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_pos : 0 < t := by linarith [(abs_lt.mp ht).1]
    exact (hv_star.integrable_mul (yangHeatScalar_integrable_and_memLp ha ht_pos hΨc hΨk).1.2).aestronglyMeasurable
  · exact hv_star.integrable_mul (yangHeatScalar_integrable_and_memLp ha ht₀ hΨc hΨk).1.2
  · exact (hv_star.integrable_mul (yangHeatScalar_integrable_and_memLp ha ht₀ hΨc hΨk).2.1.2).aestronglyMeasurable
  · refine Eventually.of_forall fun y t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have h1 : t₀ / 2 ≤ t := by linarith [(abs_lt.mp ht).1]
    have h2 : t ≤ 3 * t₀ / 2 := by linarith [(abs_lt.mp ht).2]
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (hK t h1 h2 y).2.1 (norm_nonneg _)
  · refine Eventually.of_forall fun y t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_pos : 0 < t := by linarith [(abs_lt.mp ht).1]
    exact (hasDerivAt_yangHeatScalar_t ha ht_pos hΨc hΨk y).const_mul (star (v y))

/-- Differentiating `t ↦ ∫ y, star (yangHeatScalar a t Ψ y) * v y` at `t₀ > 0` for any `v ∈ L²`. -/
theorem hasDerivAt_inner_yangHeatScalar_left {N : ℕ} {a t₀ : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀)
    {Ψ : (Fin N → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ)
    {v : (Fin N → ℝ) → ℂ} (hv : MemLp v 2 volume) :
    HasDerivAt (fun t => ∫ y : Fin N → ℝ, star (yangHeatScalar a t Ψ y) * v y)
      (∫ y : Fin N → ℝ, star (yangHeatTimeDeriv a t₀ Ψ y) * v y) t₀ := by
  have h1 := hasDerivAt_inner_yangHeatScalar_right ha ht₀ hΨc hΨk hv
  have hconj := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t₀ h1
  have heq : (fun t => Complex.conjCLE (∫ y : Fin N → ℝ, star (v y) * yangHeatScalar a t Ψ y)) =
      fun t => ∫ y : Fin N → ℝ, star (yangHeatScalar a t Ψ y) * v y := by
    funext t
    change starRingEnd ℂ _ = _
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => by simp [mul_comm])
  have hd_eq : Complex.conjCLE (∫ y : Fin N → ℝ, star (v y) * yangHeatTimeDeriv a t₀ Ψ y) =
      ∫ y : Fin N → ℝ, star (yangHeatTimeDeriv a t₀ Ψ y) * v y := by
    change starRingEnd ℂ _ = _
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => by simp [mul_comm])
  change HasDerivAt (fun t => Complex.conjCLE (∫ y : Fin N → ℝ, star (v y) * yangHeatScalar a t Ψ y))
    (Complex.conjCLE (∫ y : Fin N → ℝ, star (v y) * yangHeatTimeDeriv a t₀ Ψ y)) t₀ at hconj
  rw [heq, hd_eq] at hconj
  exact hconj

/-- **3-line Semigroup Symmetry**: for all `s₁ > 0, s₂ > 0`,
`∫ y, star (u s₁ y) * u s₂ y = ((∫ y, ‖u ((s₁ + s₂) / 2) y‖^2 : ℝ) : ℂ)`! -/
theorem semigroup_symmetry {n : ℕ} {a s₁ s₂ : ℝ} (ha : 0 < a) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {Ψ : Cartesian (n + 2) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) :
    (∫ y : Cartesian (n + 2), star (yangHeatScalar a s₁ Ψ y) * yangHeatScalar a s₂ Ψ y) =
      ((∫ y : Cartesian (n + 2), ‖yangHeatScalar a ((s₁ + s₂) / 2) Ψ y‖ ^ 2 : ℝ) : ℂ) := by
  let T : ℝ := s₁ + s₂
  have hT : 0 < T := by positivity
  let φ : ℝ → ℂ := fun s => ∫ y : Cartesian (n + 2), star (yangHeatScalar a s Ψ y) * yangHeatScalar a (T - s) Ψ y
  -- On `(0, T)`, `φ'(s) = ⟨dt s, u (T-s)⟩ - ⟨u s, dt (T-s)⟩ = 0` by `weak_heat_equation` + `star_yangSesq`!
  have hderiv_zero : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt φ 0 s := by
    intro s hs
    have hs1 : 0 < s := hs.1
    have hs2 : 0 < T - s := sub_pos.mpr hs.2
    have hε : 0 < min (s / 2) ((T - s) / 2) := lt_min (half_pos hs1) (half_pos hs2)
    let t₀ := min (s / 2) ((T - s) / 2)
    let t₁ := T - t₀
    have ht01 : t₀ ≤ t₁ := by dsimp [t₀, t₁]; linarith [min_le_left (s / 2) ((T - s) / 2), min_le_right (s / 2) ((T - s) / 2)]
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hε ht01
    obtain ⟨K, hK_nn, hK⟩ := yangHeatScalar_all_gaussian_decay ha hε ht01 hΨc hΨk
    let g_dom : Cartesian (n + 2) → ℝ := fun y =>
      (2 * K ^ 2) * Real.exp (-(∑ j, (y j) ^ 2) / (2 * t₁))
    have hg_int : Integrable g_dom volume := by
      have hrew : g_dom = fun y => (2 * K ^ 2) * ∏ j : Fin (n + 2), Real.exp (-(2 * t₁)⁻¹ * (y j) ^ 2) := by
        funext y; dsimp only [g_dom]; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 2; ring
      rw [hrew]
      exact (integrable_fin_prod _ fun _ => integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))).const_mul _
    have hmem1 := yangHeatScalar_integrable_and_memLp ha hs1 hΨc hΨk
    have hmem2 := yangHeatScalar_integrable_and_memLp ha hs2 hΨc hΨk
    have hφ_deriv : HasDerivAt φ
        ((∫ y, star (yangHeatTimeDeriv a s Ψ y) * yangHeatScalar a (T - s) Ψ y) -
         (∫ y, star (yangHeatScalar a s Ψ y) * yangHeatTimeDeriv a (T - s) Ψ y)) s := by
      have h1 : Integrable (fun y => star (yangHeatTimeDeriv a s Ψ y) * yangHeatScalar a (T - s) Ψ y) volume := by
        have hdt_star : MemLp (fun y => star (yangHeatTimeDeriv a s Ψ y)) 2 volume :=
          (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hmem1.2.1.2.aestronglyMeasurable)).mpr
            ((memLp_two_iff_integrable_sq_norm hmem1.2.1.2.aestronglyMeasurable).mp hmem1.2.1.2 |>.congr (Eventually.of_forall fun _ => by simp))
        exact hdt_star.integrable_mul hmem2.1.2
      have h2 : Integrable (fun y => star (yangHeatScalar a s Ψ y) * yangHeatTimeDeriv a (T - s) Ψ y) volume := by
        have hu_star : MemLp (fun y => star (yangHeatScalar a s Ψ y)) 2 volume :=
          (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hmem1.1.2.aestronglyMeasurable)).mpr
            ((memLp_two_iff_integrable_sq_norm hmem1.1.2.aestronglyMeasurable).mp hmem1.1.2 |>.congr (Eventually.of_forall fun _ => by simp))
        exact hu_star.integrable_mul hmem2.2.1.2
      rw [← integral_sub h1 h2]
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun r y => star (yangHeatScalar a r Ψ y) * yangHeatScalar a (T - r) Ψ y)
        (F' := fun r y => star (yangHeatTimeDeriv a r Ψ y) * yangHeatScalar a (T - r) Ψ y -
          star (yangHeatScalar a r Ψ y) * yangHeatTimeDeriv a (T - r) Ψ y)
        (bound := g_dom) (ε := min (s / 2) ((T - s) / 2)) hε ?_ ?_ (h1.sub h2).aestronglyMeasurable ?_ hg_int ?_).2
      · filter_upwards [Metric.ball_mem_nhds s hε] with r hr
        rw [Metric.mem_ball, Real.dist_eq] at hr
        have hr_lo : -(s / 2) < r - s := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) (abs_lt.mp hr).1
        have hr_hi : r - s < (T - s) / 2 := (abs_lt.mp hr).2.trans_le (min_le_right _ _)
        have hr1 : 0 < r := by linarith only [hs1, hr_lo]
        have hr2 : 0 < T - r := by
          calc (0 : ℝ) < (T - s) / 2 := half_pos hs2
            _ = (T - s) - (T - s) / 2 := by ring
            _ < (T - s) - (r - s) := sub_lt_sub_left hr_hi (T - s)
            _ = T - r := by ring
        have hm1 := yangHeatScalar_integrable_and_memLp ha hr1 hΨc hΨk
        have hm2 := yangHeatScalar_integrable_and_memLp ha hr2 hΨc hΨk
        have hu_star : MemLp (fun y => star (yangHeatScalar a r Ψ y)) 2 volume :=
          (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hm1.1.2.aestronglyMeasurable)).mpr
            ((memLp_two_iff_integrable_sq_norm hm1.1.2.aestronglyMeasurable).mp hm1.1.2 |>.congr (Eventually.of_forall fun _ => by simp))
        exact (hu_star.integrable_mul hm2.1.2).aestronglyMeasurable
      · have hu_star : MemLp (fun y => star (yangHeatScalar a s Ψ y)) 2 volume :=
          (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hmem1.1.2.aestronglyMeasurable)).mpr
            ((memLp_two_iff_integrable_sq_norm hmem1.1.2.aestronglyMeasurable).mp hmem1.1.2 |>.congr (Eventually.of_forall fun _ => by simp))
        exact hu_star.integrable_mul hmem2.1.2
      · refine Eventually.of_forall fun y r hr => ?_
        rw [Metric.mem_ball, Real.dist_eq] at hr
        have hr_lo : -t₀ < r - s := (abs_lt.mp hr).1
        have hr_hi : r - s < t₀ := (abs_lt.mp hr).2
        have ht0_1 : t₀ ≤ s / 2 := min_le_left _ _
        have ht0_2 : t₀ ≤ (T - s) / 2 := min_le_right _ _
        have hr1_lo : t₀ ≤ r := by linarith only [hr_lo, ht0_1]
        have hr2_lo : t₀ ≤ T - r := by
          have h2t0 : 2 * t₀ ≤ T - s := by
            calc 2 * t₀ ≤ 2 * ((T - s) / 2) := mul_le_mul_of_nonneg_left ht0_2 (by norm_num)
              _ = T - s := by ring
          calc t₀ = 2 * t₀ - t₀ := by ring
            _ ≤ (T - s) - t₀ := sub_le_sub_right h2t0 t₀
            _ ≤ (T - s) - (r - s) := sub_le_sub_left hr_hi.le (T - s)
            _ = T - r := by ring
        have hr1_hi : r ≤ t₁ := by dsimp [t₁]; linarith only [hr2_lo]
        have hr2_hi : T - r ≤ t₁ := by dsimp [t₁]; linarith only [hr1_lo]
        have b1 := (hK r hr1_lo hr1_hi y).2.1
        have b2 := (hK (T - r) hr2_lo hr2_hi y).1
        have b3 := (hK r hr1_lo hr1_hi y).1
        have b4 := (hK (T - r) hr2_lo hr2_hi y).2.1
        have hsq_exp : Real.exp (-(∑ j, (y j) ^ 2) / (4 * t₁)) * Real.exp (-(∑ j, (y j) ^ 2) / (4 * t₁)) =
            Real.exp (-(∑ j, (y j) ^ 2) / (2 * t₁)) := by rw [← Real.exp_add]; congr 1; ring
        calc ‖star (yangHeatTimeDeriv a r Ψ y) * yangHeatScalar a (T - r) Ψ y -
                star (yangHeatScalar a r Ψ y) * yangHeatTimeDeriv a (T - r) Ψ y‖
            ≤ ‖star (yangHeatTimeDeriv a r Ψ y) * yangHeatScalar a (T - r) Ψ y‖ +
                ‖star (yangHeatScalar a r Ψ y) * yangHeatTimeDeriv a (T - r) Ψ y‖ := norm_sub_le _ _
          _ = ‖yangHeatTimeDeriv a r Ψ y‖ * ‖yangHeatScalar a (T - r) Ψ y‖ +
                ‖yangHeatScalar a r Ψ y‖ * ‖yangHeatTimeDeriv a (T - r) Ψ y‖ := by simp [norm_mul]
          _ ≤ (K * Real.exp (-(∑ j, (y j) ^ 2) / (4 * t₁))) * (K * Real.exp (-(∑ j, (y j) ^ 2) / (4 * t₁))) +
                (K * Real.exp (-(∑ j, (y j) ^ 2) / (4 * t₁))) * (K * Real.exp (-(∑ j, (y j) ^ 2) / (4 * t₁))) :=
              add_le_add (mul_le_mul b1 b2 (norm_nonneg _) (mul_nonneg hK_nn (Real.exp_pos _).le))
                (mul_le_mul b3 b4 (norm_nonneg _) (mul_nonneg hK_nn (Real.exp_pos _).le))
          _ = g_dom y := by
              dsimp only [g_dom]; rw [← hsq_exp]; ring
      · refine Eventually.of_forall fun y r hr => ?_
        rw [Metric.mem_ball, Real.dist_eq] at hr
        have hr_lo : -(s / 2) < r - s := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) (abs_lt.mp hr).1
        have hr_hi : r - s < (T - s) / 2 := (abs_lt.mp hr).2.trans_le (min_le_right _ _)
        have hr1 : 0 < r := by linarith only [hs1, hr_lo]
        have hr2 : 0 < T - r := by
          calc (0 : ℝ) < (T - s) / 2 := half_pos hs2
            _ = (T - s) - (T - s) / 2 := by ring
            _ < (T - s) - (r - s) := sub_lt_sub_left hr_hi (T - s)
            _ = T - r := by ring
        have hd1 : HasDerivAt (fun u' => star (yangHeatScalar a u' Ψ y)) (star (yangHeatTimeDeriv a r Ψ y)) r :=
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_yangHeatScalar_t ha hr1 hΨc hΨk y)
        have hd2 : HasDerivAt (fun u' => yangHeatScalar a (T - u') Ψ y) (-yangHeatTimeDeriv a (T - r) Ψ y) r := by
          have hsub_d : HasDerivAt (fun u' : ℝ => T - u') (-1 : ℝ) r := by
            simpa using (hasDerivAt_id r).const_sub T
          have := (hasDerivAt_yangHeatScalar_t ha hr2 hΨc hΨk y).scomp r hsub_d
          simpa using this
        have hmul := hd1.mul hd2
        convert hmul using 1; ring
    -- Evaluate the derivative via `weak_heat_equation` on BOTH terms!
    have hbd1 : ∃ M ≥ 0, ∀ y, ‖yangHeatScalar a s Ψ y‖ ≤ M := by
      obtain ⟨Ks, hKs_nn, hKs⟩ := yangHeatScalar_all_gaussian_decay ha hs1 le_rfl hΨc hΨk
      refine ⟨Ks, hKs_nn, fun y => (hKs s le_rfl le_rfl y).1.trans ?_⟩
      have he1 : Real.exp (-(∑ j, (y j) ^ 2) / (4 * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
      simpa using mul_le_mul_of_nonneg_left he1 hKs_nn
    have hbd2 : ∃ M ≥ 0, ∀ y, ‖yangHeatScalar a (T - s) Ψ y‖ ≤ M := by
      obtain ⟨Ks, hKs_nn, hKs⟩ := yangHeatScalar_all_gaussian_decay ha hs2 le_rfl hΨc hΨk
      refine ⟨Ks, hKs_nn, fun y => (hKs (T - s) le_rfl le_rfl y).1.trans ?_⟩
      have he1 : Real.exp (-(∑ j, (y j) ^ 2) / (4 * (T - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
      simpa using mul_le_mul_of_nonneg_left he1 hKs_nn
    have hterm2 := weak_heat_equation ha hs2 hΨc hΨk
      (yangHeatScalar_continuous_everywhere ha hs1 hΨc hΨk) hbd1 hmem1.1.2 (fun p => (hmem1.2.2.1 p).2)
      (fun y p r hr => (hasDerivAt_yangHeatScalar_slice ha hs1 hΨc hΨk y p hr).1)
    have hterm1_conj := weak_heat_equation ha hs1 hΨc hΨk
      (yangHeatScalar_continuous_everywhere ha hs2 hΨc hΨk) hbd2 hmem2.1.2 (fun p => (hmem2.2.2.1 p).2)
      (fun y p r hr => (hasDerivAt_yangHeatScalar_slice ha hs2 hΨc hΨk y p hr).1)
    have hterm1 : (∫ y, star (yangHeatTimeDeriv a s Ψ y) * yangHeatScalar a (T - s) Ψ y) =
        -yangSesq a (yangHeatScalar a s Ψ) (fun p => yangHeatPartial a s Ψ p)
          (yangHeatScalar a (T - s) Ψ) (fun p => yangHeatPartial a (T - s) Ψ p) := by
      have h1 := congrArg (starRingEnd ℂ) hterm1_conj
      rw [← integral_conj, map_neg] at h1
      have h2 : (∫ y, (starRingEnd ℂ) (star (yangHeatScalar a (T - s) Ψ y) * yangHeatTimeDeriv a s Ψ y)) =
          ∫ y, star (yangHeatTimeDeriv a s Ψ y) * yangHeatScalar a (T - s) Ψ y :=
        integral_congr_ae (Eventually.of_forall fun y => by simp [mul_comm])
      rw [h2] at h1
      exact h1.trans (by rw [← star_yangSesq]; exact congrArg Neg.neg (star_star _))
    rw [hterm1, hterm2, sub_self] at hφ_deriv
    exact hφ_deriv
  -- `φ` has derivative 0 on the convex open interval `Ioo 0 T`, hence `φ s₁ = φ (T / 2)`!
  have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (0 : ℝ) T)
    (fun s hs => (hderiv_zero s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_of_isOpen isOpen_Ioo hs, (hderiv_zero s hs).hasFDerivAt.fderiv]
      ext; simp)
    (show s₁ ∈ Ioo 0 T from ⟨hs₁, by dsimp [T]; linarith⟩)
    (show T / 2 ∈ Ioo 0 T from ⟨half_pos hT, by linarith⟩)
  have hsub1 : T - s₁ = s₂ := by dsimp [T]; ring
  have hsub2 : T - T / 2 = (s₁ + s₂) / 2 := by dsimp [T]; ring
  have hhalf : T / 2 = (s₁ + s₂) / 2 := rfl
  have hphi1 : φ s₁ = ∫ y : Cartesian (n + 2), star (yangHeatScalar a s₁ Ψ y) * yangHeatScalar a s₂ Ψ y := by
    simp only [φ, hsub1]
  rw [← hphi1, hconst]
  dsimp only [φ]
  rw [hsub2, hhalf]
  have hcast : ((∫ y : Cartesian (n + 2), ‖yangHeatScalar a ((s₁ + s₂) / 2) Ψ y‖ ^ 2 : ℝ) : ℂ) =
      ∫ y : Cartesian (n + 2), ((‖yangHeatScalar a ((s₁ + s₂) / 2) Ψ y‖ ^ 2 : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hcast]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change starRingEnd ℂ _ * _ = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Sending `s₁ ↓ 0` in `semigroup_symmetry`: for all `t > 0`,
`∫ y, star (Ψ y) * yangHeatScalar a t Ψ y = ((∫ y, ‖yangHeatScalar a (t / 2) Ψ y‖^2 : ℝ) : ℂ)`! -/
theorem inner_initial_eq_mass {n : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {Ψ : Cartesian (n + 2) → ℂ} (hΨc : Continuous Ψ) (hΨk : HasCompactSupport Ψ) :
    (∫ y : Cartesian (n + 2), star (Ψ y) * yangHeatScalar a t Ψ y) =
      ((∫ y : Cartesian (n + 2), ‖yangHeatScalar a (t / 2) Ψ y‖ ^ 2 : ℝ) : ℂ) := by
  have hmem_t := yangHeatScalar_integrable_and_memLp ha ht hΨc hΨk
  have hΨ_mem : MemLp Ψ 2 volume :=
    (memLp_two_iff_integrable_sq_norm hΨc.aestronglyMeasurable).mpr
      ((hΨc.norm.pow 2).integrable_of_hasCompactSupport
        (hΨk.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)))
  -- LHS limit as `s ↓ 0`: `∫ star (u s) * u t → ∫ star Ψ * u t` by Cauchy–Schwarz + `tendsto_yangHeatScalar_L2`!
  have hLHS_lim : Tendsto (fun s : ℝ => ∫ y : Cartesian (n + 2), star (yangHeatScalar a s Ψ y) * yangHeatScalar a t Ψ y)
      (𝓝[>] 0) (𝓝 (∫ y : Cartesian (n + 2), star (Ψ y) * yangHeatScalar a t Ψ y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C_t : ℝ := Real.sqrt (∫ y : Cartesian (n + 2), ‖yangHeatScalar a t Ψ y‖ ^ 2)
    have hdom_lim : Tendsto (fun s : ℝ => Real.sqrt (∫ y, ‖yangHeatScalar a s Ψ y - Ψ y‖ ^ 2) * C_t) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => Real.sqrt (∫ y : Cartesian (n + 2), ‖yangHeatScalar a s Ψ y - Ψ y‖ ^ 2) * C_t)
          (𝓝[>] 0) (𝓝 (Real.sqrt 0 * C_t)) :=
        ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp (tendsto_yangHeatScalar_L2 ha hΨc hΨk)).mul_const C_t
      rw [Real.sqrt_zero, zero_mul] at h1
      exact h1
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom_lim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hms := yangHeatScalar_integrable_and_memLp ha hs hΨc hΨk
    have hstar_s : MemLp (fun y => star (yangHeatScalar a s Ψ y)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hms.1.2.aestronglyMeasurable)).mpr
        ((memLp_two_iff_integrable_sq_norm hms.1.2.aestronglyMeasurable).mp hms.1.2 |>.congr (Eventually.of_forall fun _ => by simp))
    have hstar_Ψ : MemLp (fun y => star (Ψ y)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hΨ_mem.aestronglyMeasurable)).mpr
        ((memLp_two_iff_integrable_sq_norm hΨ_mem.aestronglyMeasurable).mp hΨ_mem |>.congr (Eventually.of_forall fun _ => by simp))
    have hint1 : Integrable (fun y => star (yangHeatScalar a s Ψ y) * yangHeatScalar a t Ψ y) volume :=
      hstar_s.integrable_mul hmem_t.1.2
    have hint2 : Integrable (fun y => star (Ψ y) * yangHeatScalar a t Ψ y) volume :=
      hstar_Ψ.integrable_mul hmem_t.1.2
    rw [← integral_sub hint1 hint2]
    have hdiff_mem : MemLp (fun y => ‖yangHeatScalar a s Ψ y - Ψ y‖) 2 volume := (hms.1.2.sub hΨ_mem).norm
    have hCS := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      (by constructor <;> norm_num)
      (Eventually.of_forall fun y => norm_nonneg (yangHeatScalar a s Ψ y - Ψ y))
      (Eventually.of_forall fun y => norm_nonneg (yangHeatScalar a t Ψ y))
      (by simpa using hdiff_mem) (by simpa using hmem_t.1.2.norm)
    have hrew_sub : (∫ y, (star (yangHeatScalar a s Ψ y) * yangHeatScalar a t Ψ y - star (Ψ y) * yangHeatScalar a t Ψ y)) =
        ∫ y, star (yangHeatScalar a s Ψ y - Ψ y) * yangHeatScalar a t Ψ y :=
      integral_congr_ae (Eventually.of_forall fun y => by simp [sub_mul])
    rw [hrew_sub]
    calc ‖∫ y, star (yangHeatScalar a s Ψ y - Ψ y) * yangHeatScalar a t Ψ y‖
        ≤ ∫ y, ‖star (yangHeatScalar a s Ψ y - Ψ y) * yangHeatScalar a t Ψ y‖ := norm_integral_le_integral_norm _
      _ = ∫ y, ‖yangHeatScalar a s Ψ y - Ψ y‖ * ‖yangHeatScalar a t Ψ y‖ :=
          integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [norm_mul, norm_star])
      _ ≤ (∫ y, ‖yangHeatScalar a s Ψ y - Ψ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫ y, ‖yangHeatScalar a t Ψ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hCS
      _ = Real.sqrt (∫ y, ‖yangHeatScalar a s Ψ y - Ψ y‖ ^ 2) * C_t := by
          simp [Real.sqrt_eq_rpow, C_t]
  -- RHS limit as `s ↓ 0`: `((∫ ‖u ((s+t)/2)‖² : ℝ) : ℂ) → ((∫ ‖u (t/2)‖² : ℝ) : ℂ)` by continuity at `t / 2 > 0`!
  have hRHS_lim : Tendsto (fun s : ℝ => ((∫ y : Cartesian (n + 2), ‖yangHeatScalar a ((s + t) / 2) Ψ y‖ ^ 2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((∫ y : Cartesian (n + 2), ‖yangHeatScalar a (t / 2) Ψ y‖ ^ 2 : ℝ) : ℂ)) := by
    have hcont_r : ContinuousAt (fun r : ℝ => ∫ y : Cartesian (n + 2), ‖yangHeatScalar a r Ψ y‖ ^ 2) (t / 2) := by
      have ht_lo : 0 < t / 4 := by linarith
      obtain ⟨K, hK_nn, hK⟩ := yangHeatScalar_all_gaussian_decay ha ht_lo (by linarith : t / 4 ≤ t) hΨc hΨk
      have hdom : Integrable (fun y : Cartesian (n + 2) => K ^ 2 * Real.exp (-(∑ j, (y j) ^ 2) / (2 * t))) volume := by
        have hrew : (fun y : Cartesian (n + 2) => K ^ 2 * Real.exp (-(∑ j, (y j) ^ 2) / (2 * t))) =
            fun y => K ^ 2 * ∏ j : Fin (n + 2), Real.exp (-(2 * t)⁻¹ * (y j) ^ 2) := by
          funext y; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 2; ring
        rw [hrew]; exact (integrable_fin_prod _ fun _ => integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))).const_mul _
      refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hdom ?_
      · filter_upwards [Metric.ball_mem_nhds (t / 2) ht_lo] with r hr
        rw [Metric.mem_ball, Real.dist_eq] at hr
        have hr_pos : 0 < r := by linarith [(abs_lt.mp hr).1]
        exact ((yangHeatScalar_continuous_everywhere ha hr_pos hΨc hΨk).norm.pow 2).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds (t / 2) ht_lo] with r hr
        rw [Metric.mem_ball, Real.dist_eq] at hr
        refine Eventually.of_forall fun y => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (hK r (by linarith [(abs_lt.mp hr).1]) (by linarith [(abs_lt.mp hr).2]) y).1 2
        rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] at h1
        exact h1.trans_eq (by congr 2; ring)
      · refine Eventually.of_forall fun y => ?_
        exact ((hasDerivAt_yangHeatScalar_t ha (half_pos ht) hΨc hΨk y).continuousAt.norm.pow 2)
    have hmap : Tendsto (fun s : ℝ => (s + t) / 2) (𝓝[>] 0) (𝓝 (t / 2)) := by
      have h1 : Tendsto (fun s : ℝ => (s + t) / 2) (𝓝 0) (𝓝 ((0 + t) / 2)) :=
        (tendsto_id.add tendsto_const_nhds).div_const 2
      rw [zero_add] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hcont_r.tendsto.comp hmap)
  have hRHS_lim' : Tendsto (fun s : ℝ => ∫ y : Cartesian (n + 2), star (yangHeatScalar a s Ψ y) * yangHeatScalar a t Ψ y)
      (𝓝[>] 0) (𝓝 ((∫ y : Cartesian (n + 2), ‖yangHeatScalar a (t / 2) Ψ y‖ ^ 2 : ℝ) : ℂ)) :=
    hRHS_lim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (semigroup_symmetry ha hs ht hΨc hΨk).symm)
  exact tendsto_nhds_unique hLHS_lim hRHS_lim'

end MaYang.YangHeatFlow
