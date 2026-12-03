import MaYang.HardCoreDrift
import MaYang.NeumannGrandPotential

/-! Finite rank-shift algebra for the repulsive oscillator lower bound.
The coordinate-line interface and form estimate are separate. -/
open scoped BigOperators
namespace MaYang.RankShiftDrift
open ManyBodyCoordinates HardCoreDrift
variable {N : ℕ}

noncomputable def rank (x : Cartesian N) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j => x j < x i).card

theorem rank_lt_of_lt (x : Cartesian N) {i j : Fin N} (h : x i < x j) :
    rank x i < rank x j := by
  classical
  unfold rank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro k hk
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact hk.trans h
  · intro he
    have hi : i ∈ Finset.univ.filter (fun k => x k < x j) := by simp [h]
    rw [← he] at hi
    simp at hi

theorem rank_lt (x : Cartesian N) (i : Fin N) : rank x i < N := by
  classical
  unfold rank
  calc
    _ < (Finset.univ : Finset (Fin N)).card := ?_
    _ = N := by simp
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
  intro he
  have hi : i ∈ Finset.univ := Finset.mem_univ _
  rw [← he] at hi
  simp at hi

noncomputable def rankPerm (x : Cartesian N) (hx : Function.Injective x) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun i => ⟨rank x i, rank_lt x i⟩)
    ((Finite.injective_iff_bijective).1 (by
      intro i j h
      have hn : rank x i = rank x j := congrArg Fin.val h
      apply hx
      rcases lt_trichotomy (x i) (x j) with ht | ht | ht
      · exact False.elim ((rank_lt_of_lt x ht).ne hn)
      · exact ht
      · exact False.elim ((rank_lt_of_lt x ht).ne hn.symm)))

noncomputable def shift (e : ℝ) (x : Cartesian N) (i : Fin N) : ℝ :=
  e*((rank x i:ℝ)-((N:ℝ)-1)/2)

noncomputable def shifted (e : ℝ) (x : Cartesian N) (i : Fin N) : ℝ :=
  x i + shift e x i

theorem shifted_gap (e : ℝ) (he : 0 < e) (x : Cartesian N)
    {i j : Fin N} (h : x i < x j) : e ≤ shifted e x j-shifted e x i := by
  have hr : (rank x i:ℝ)+1 ≤ (rank x j:ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (rank_lt_of_lt x h))
  unfold shifted shift
  nlinarith [mul_nonneg he.le (sub_nonneg.mpr hr)]

theorem shifted_injective (e : ℝ) (he : 0 < e) (x : Cartesian N)
    (hx : Function.Injective x) : Function.Injective (shifted e x) := by
  intro i j h
  apply hx
  rcases lt_trichotomy (x i) (x j) with ht | ht | ht
  · have := shifted_gap e he x ht
    linarith
  · exact ht
  · have := shifted_gap e he x ht
    linarith

noncomputable def scaledDrift (α : ℝ) (y : Cartesian N) (i : Fin N) : ℝ :=
  α*y i-logGap y i
noncomputable def scaledDiag (α : ℝ) (y : Cartesian N) (i : Fin N) : ℝ :=
  α+∑ j, (invGap y i j)^2

theorem scaled_drift_identity (α : ℝ) (y : Cartesian N) (hy : Function.Injective y) :
    (∑ i, ((scaledDrift α y i)^2-scaledDiag α y i)) =
      α^2*(∑ i, y i ^ 2)-α*(N:ℝ)^2 := by
  have h (i : Fin N) : (scaledDrift α y i)^2-scaledDiag α y i =
      α^2*y i^2-(2*α)*(y i*logGap y i)+(logGap y i)^2-
      (α+∑ j, (invGap y i j)^2) := by unfold scaledDrift scaledDiag; ring
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [← Finset.mul_sum,← Finset.mul_sum,logGap_sq y hy]
  simp
  have H := congrArg (α * ·) (weighted_logGap y hy)
  linear_combination -H

theorem trap_square_lower (α x s : ℝ) (ha : 0 ≤ α) (ha' : α < 1) :
    -(α^2*s^2/(1-α^2)) ≤ x^2-α^2*(x+s)^2 := by
  have h : 0 < 1-α^2 := by nlinarith [mul_pos (sub_pos.mpr ha') (show 0<1+α by linarith)]
  have H := sq_nonneg ((1-α^2)*x-α^2*s)
  rw [← neg_div]
  apply (div_le_iff₀ h).2
  linear_combination H

theorem inverse_crossing_nonneg (u e w : ℝ) (he : 0<e)
    (hw : w<u ∨ u+e<w) :
    0 ≤ (u-w)⁻¹ - (u+e-w)⁻¹ := by
  have hp : 0 < (u-w)*(u+e-w) := by
    rcases hw with h | h
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h1 : u-w ≠ 0 := left_ne_zero_of_mul hp.ne'
  have h2 : u+e-w ≠ 0 := right_ne_zero_of_mul hp.ne'
  have heq : (u-w)⁻¹ - (u+e-w)⁻¹ = e/((u-w)*(u+e-w)) := by
    field_simp
  rw [heq]
  exact div_nonneg he.le hp.le

/-- At a swap, the direct pair of reciprocal gaps gives −2/e and all
spectator reciprocal differences have the favorable sign. -/
theorem crossing_jump_lower {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (α u e : ℝ) (hα : 0≤α) (he : 0<e) (hw : ∀ k ∈ S, w k<u ∨ u+e<w k) :
    -(2/e) ≤
      (α*(u+e) - (e⁻¹ + ∑ k ∈ S, (u+e-w k)⁻¹)) -
      (α*u - ((-e)⁻¹ + ∑ k ∈ S, (u-w k)⁻¹)) := by
  have H := Finset.sum_nonneg (s:=S) (fun k hk => inverse_crossing_nonneg u e (w k) he (hw k hk))
  rw [Finset.sum_sub_distrib] at H
  rw [inv_neg,div_eq_mul_inv]
  nlinarith [mul_nonneg hα he.le]


theorem shift_sq_sum (e : ℝ) (x : Cartesian N) (hx : Function.Injective x) :
    (∑ i, shift e x i ^ 2) = e^2*(N:ℝ)*((N:ℝ)^2-1)/12 := by
  have h : (∑ i, shift e x i ^ 2) =
      ∑ k : Fin N, (e*((k.val:ℝ)-((N:ℝ)-1)/2))^2 :=
    Fintype.sum_equiv (rankPerm x hx) _ _ (fun _ => rfl)
  rw [h,Fin.sum_univ_eq_sum_range (fun k : ℕ => (e*((k:ℝ)-((N:ℝ)-1)/2))^2)]
  have hs := NeumannGrandPotential.neumannCost_poly 1 N
  simp only [NeumannGrandPotential.neumannCost,one_mul] at hs
  have hl := MaYang.oscillator_filling_sum N
  rw [Finset.sum_add_distrib] at hl
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hl
  have he (k : ℕ) : (e*((k:ℝ)-((N:ℝ)-1)/2))^2 =
      e^2 * ((k:ℝ)^2 - ((N:ℝ)-1)*(k:ℝ) + (((N:ℝ)-1)/2)^2) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,hs]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linear_combination -(e^2*((N:ℝ)-1))*hl

theorem trap_shift_sum_lower (α e : ℝ) (x : Cartesian N) (hx : Function.Injective x)
    (ha : 0 ≤ α) (ha' : α < 1) :
    -(α^2*(e^2*(N:ℝ)*((N:ℝ)^2-1)/12)/(1-α^2)) ≤
      (∑ i, x i^2)-α^2*(∑ i, shifted e x i^2) := by
  have H := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => trap_square_lower α (x i) (shift e x i) ha ha')
  simp only [shifted,Finset.sum_sub_distrib] at H ⊢
  rw [← Finset.mul_sum] at H
  simp_rw [← neg_div] at H
  rw [← Finset.sum_div,Finset.sum_neg_distrib,← Finset.mul_sum,shift_sq_sum e x hx] at H
  simpa only [neg_div] using H

/-- A simple wall, with every spectator strictly on one side of the two
moving points. These rank identities specify both neighboring chambers. -/
theorem wall_ranks (x : Cartesian N) {i j : Fin N} (hij : i ≠ j)
    (hwall : x i = x j) (t : ℝ)
    (hs : ∀ k, k ≠ i → k ≠ j →
      (x k < min t (x i) ∨ max t (x i) < x k)) :
    let y := Function.update x i t
    (rank y i = rank x i + if x i < t then 1 else 0) ∧
    (rank y j = rank x i + if t < x i then 1 else 0) ∧
    (∀ k, k ≠ i → k ≠ j → rank y k = rank x k) := by
  classical
  intro y
  have hyi : y i = t := Function.update_self i t x
  have hyo (k : Fin N) (hk : k ≠ i) : y k = x k := Function.update_of_ne hk t x
  let S := Finset.univ.filter (fun k => x k < x i)
  have hSi : i ∉ S := by simp [S]
  have hSj : j ∉ S := by simp [S,hwall]
  have ha (k : Fin N) (hi : k ≠ i) (hj : k ≠ j) :
      (x k < t ↔ x k < x i) ∧ (t < x k ↔ x i < x k) := by
    rcases hs k hi hj with h | h
    · have h₁ := h.trans_le (min_le_left _ _)
      have h₂ := h.trans_le (min_le_right _ _)
      constructor <;> constructor <;> intro h₃ <;> linarith
    · have h₁ := (le_max_left t (x i)).trans_lt h
      have h₂ := (le_max_right t (x i)).trans_lt h
      constructor <;> constructor <;> intro h₃ <;> linarith
  have hri : Finset.univ.filter (fun k => y k < y i) =
      if x i < t then insert j S else S := by
    ext k
    rw [hyi]
    by_cases h : x i < t
    · by_cases hi : k = i
      · subst k
        simp [h,hyi,hij,hSi]
      · by_cases hj : k = j
        · subst k
          simp [h,hyo j hij.symm,← hwall]
        · simp [h,hyo k hi,hj,S,(ha k hi hj).1]
    · by_cases hi : k = i
      · subst k
        simp [h,hyi,hSi]
      · by_cases hj : k = j
        · subst k
          simp [h,hyo j hij.symm,← hwall,hSj]
        · simp [h,hyo k hi,S,(ha k hi hj).1]
  have hrj : Finset.univ.filter (fun k => y k < y j) =
      if t < x i then insert i S else S := by
    ext k
    rw [hyo j hij.symm,← hwall]
    by_cases h : t < x i
    · by_cases hi : k = i
      · subst k
        simp [h,hyi]
      · simp [h,hyo k hi,hi,S]
    · by_cases hi : k = i
      · subst k
        simp [h,hyi,hSi]
      · simp [h,hyo k hi,S]
  refine ⟨?_,?_,?_⟩
  · unfold rank
    rw [hri]
    split_ifs with h
    · rw [Finset.card_insert_of_not_mem hSj]
    · simp [S]
  · unfold rank
    rw [hrj]
    split_ifs with h
    · rw [Finset.card_insert_of_not_mem hSi]
    · simp [S]
  · intro k hi hj
    unfold rank
    congr 1
    ext l
    rw [hyo k hi]
    by_cases hl : l = i
    · subst l
      simp [hyi,(ha k hi hj).2]
    · simp [hyo l hl]

/-- Above a double wall both colliding indices enter the rank count. -/
theorem wall_rank_spectator_ge (x : Cartesian N) {i j k : Fin N} (hij : i ≠ j)
    (hwall : x i = x j) (hk : x i < x k) :
    rank x i + 2 ≤ rank x k := by
  classical
  let S := Finset.univ.filter (fun l => x l < x i)
  have hSi : i ∉ S := by simp [S]
  have hSj : j ∉ S := by simp [S,← hwall]
  have hSji : j ∉ insert i S := by simp [hij.symm,hSj]
  have hsub : insert j (insert i S) ⊆ Finset.univ.filter (fun l => x l < x k) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa [← hwall] using hk
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hk
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.trans hk⟩
  calc
    rank x i + 2 = (insert j (insert i S)).card := by
      rw [Finset.card_insert_of_not_mem hSji,Finset.card_insert_of_not_mem hSi]
      rfl
    _ ≤ rank x k := Finset.card_le_card hsub

theorem shifted_wall_spectator (e : ℝ) (he : 0<e) (x : Cartesian N)
    {i j k : Fin N} (hij : i ≠ j) (hwall : x i = x j) (hk : x k ≠ x i) :
    shifted e x k < shifted e x i ∨ shifted e x i + e < shifted e x k := by
  rcases lt_or_gt_of_ne hk with hh | hh
  · left
    have H := shifted_gap e he x hh
    linarith
  · right
    have H : (rank x i : ℝ) + 2 ≤ (rank x k : ℝ) := by
      exact_mod_cast wall_rank_spectator_ge x hij hwall hh
    unfold shifted shift
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr H)]

/-- Interior derivative along a coordinate line on any chamber with frozen
rank shifts. The shifts need not come from a rank permutation in this lemma. -/
theorem frozen_drift_hasDerivAt (α : ℝ) (y : Cartesian N) (hy : Function.Injective y)
    (i : Fin N) :
    HasDerivAt (fun t : ℝ => scaledDrift α (Function.update y i t) i)
      (scaledDiag α y i) (y i) := by
  have h := (drift_coordinate_derivative y hy i).add
    ((hasDerivAt_id (y i)).const_mul (α-1))
  convert h using 1
  · ext t
    simp only [scaledDrift,drift,Function.update_self, id_def]
    ring
  · unfold driftDiag scaledDiag
    ring

open scoped Topology
open Filter

theorem eventually_wall_spectators (x : Cartesian N) {i j : Fin N}
    (hk : ∀ k, k ≠ i → k ≠ j → x k ≠ x i) :
    ∀ᶠ t : ℝ in 𝓝 (x i), ∀ k, k ≠ i → k ≠ j →
      x k < min t (x i) ∨ max t (x i) < x k := by
  apply Filter.eventually_all.2
  intro k
  by_cases hi : k = i
  · exact Filter.Eventually.of_forall fun _ hk _ => False.elim (hk hi)
  by_cases hj : k = j
  · exact Filter.Eventually.of_forall fun _ _ hk => False.elim (hk hj)
  rcases lt_or_gt_of_ne (hk k hi hj) with h | h
  · exact (lt_mem_nhds h).mono fun _ ht _ _ => Or.inl (lt_min ht h)
  · exact (eventually_lt_nhds h).mono fun _ ht _ _ => Or.inr (max_lt ht h)

/-- The wall values are evaluated with the one-sided ranks, not with
the simultaneous tie rank on the wall itself. -/
noncomputable def wallBranch (e : ℝ) (x : Cartesian N) (bump : Fin N) : Cartesian N :=
  fun k => shifted e x k + if k = bump then e else 0

theorem shifted_update_eq_wallBranch (e : ℝ) (x : Cartesian N)
    {i j : Fin N} (hij : i ≠ j) (hwall : x i = x j) (t : ℝ) (ht : t ≠ x i)
    (hs : ∀ k, k ≠ i → k ≠ j → x k < min t (x i) ∨ max t (x i) < x k) :
    let b := if t < x i then j else i
    shifted e (Function.update x i t) =
      Function.update (wallBranch e x b) i (wallBranch e x b i + (t - x i)) := by
  classical
  intro b
  obtain ⟨hi, hj, hk⟩ := wall_ranks x hij hwall t hs
  by_cases hl : t < x i
  · have hnot : ¬x i < t := not_lt_of_gt hl
    have hir : rank (Function.update x i t) i = rank x i := by simpa [hnot] using hi
    have hjr : rank (Function.update x i t) j = rank x i + 1 := by simpa [hl] using hj
    have heq : rank x j = rank x i := by unfold rank; rw [hwall]
    funext k
    by_cases hki : k = i
    · subst k
      simp [b,hl,wallBranch,shifted,shift,hij,hir]
      ring
    by_cases hkj : k = j
    · subst k
      simp [b,hl,wallBranch,shifted,shift,hki,hjr,heq]
      ring
    · simp [b,hl,wallBranch,shifted,shift,hki,hkj,hk k hki hkj]
  · have hr : x i < t := lt_of_le_of_ne (le_of_not_gt hl) ht.symm
    have hir : rank (Function.update x i t) i = rank x i + 1 := by simpa [hr] using hi
    have hjr : rank (Function.update x i t) j = rank x i := by simpa [hl] using hj
    have heq : rank x j = rank x i := by unfold rank; rw [hwall]
    funext k
    by_cases hki : k = i
    · subst k
      simp [b,hl,wallBranch,shifted,shift,hir]
      ring
    by_cases hkj : k = j
    · subst k
      simp [b,hl,wallBranch,shifted,shift,hki,hjr,heq]
    · simp [b,hl,wallBranch,shifted,shift,hki,hk k hki hkj]

theorem wallBranch_jump_lower (e α : ℝ) (he : 0<e) (hα : 0≤α)
    (x : Cartesian N) {i j : Fin N} (hij : i ≠ j) (hwall : x i = x j)
    (hk : ∀ k, k ≠ i → k ≠ j → x k ≠ x i) :
    -(2/e) ≤ scaledDrift α (wallBranch e x i) i -
      scaledDrift α (wallBranch e x j) i := by
  classical
  let S := ((Finset.univ : Finset (Fin N)).erase i).erase j
  let u := shifted e x i
  have heq : shifted e x j = u := by
    have hr : rank x j = rank x i := by unfold rank; rw [hwall]
    simp [u,shifted,shift,hr,← hwall]
  have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i := by simp [hij.symm]
  have hf (b : Fin N) :
      logGap (wallBranch e x b) i =
        invGap (wallBranch e x b) i j + ∑ k ∈ S, invGap (wallBranch e x b) i k := by
    unfold logGap
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),invGap_diag,add_zero,
        ← Finset.sum_erase_add _ _ hj]
    simp only [S,add_comm]
  have H := crossing_jump_lower S (shifted e x) α u e hα he (by
    intro k hmem
    have hne := (Finset.mem_erase.mp hmem).1
    have hne' := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
    exact shifted_wall_spectator e he x hij hwall (hk k hne' hne))
  have hsum (b : Fin N) (hb : b = i ∨ b = j) :
      ∑ k ∈ S, invGap (wallBranch e x b) i k =
        ∑ k ∈ S, (wallBranch e x b i-shifted e x k)⁻¹ := by
    apply Finset.sum_congr rfl
    intro k hmem
    have hne := (Finset.mem_erase.mp hmem).1
    have hne' := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
    have hnb : k ≠ b := by rcases hb with rfl | rfl <;> assumption
    simp [invGap,wallBranch,hnb]
  unfold scaledDrift
  rw [hf,hf,hsum i (Or.inl rfl),hsum j (Or.inr rfl)]
  have hip : wallBranch e x i i = u+e := by simp [wallBranch,u]
  have hjm : wallBranch e x j i = u := by simp [wallBranch,hij,u]
  have hjp : wallBranch e x i j = u := by simp [wallBranch,hij.symm,heq]
  have hjq : wallBranch e x j j = u+e := by simp [wallBranch,heq]
  have hp : u+e-u=e := by ring
  have hm : u-(u+e) = -e := by ring
  simpa only [invGap,hip,hjm,hjp,hjq,hp,hm] using H

theorem frozen_drift_continuousAt (α : ℝ) (y : Cartesian N) (i : Fin N)
    (hy : ∀ k, k ≠ i → y k ≠ y i) :
    ContinuousAt (fun t : ℝ => scaledDrift α (Function.update y i t) i) (y i) := by
  classical
  have h (k : Fin N) : HasDerivAt
      (fun t : ℝ => invGap (Function.update y i t) i k)
      (-(invGap y i k)^2) (y i) := by
    by_cases hk : k = i
    · subst k
      simp only [invGap_diag,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero]
      exact hasDerivAt_const _ _
    · have hd := ((hasDerivAt_id (y i)).sub_const (y k)).inv
          (sub_ne_zero.mpr (hy k hk).symm)
      convert hd using 1
      · funext t
        simp [invGap,Function.update_of_ne hk,id_def]
      · simp [invGap,div_eq_mul_inv,inv_pow,id_def]
  have hS := (HasDerivAt.sum (u := Finset.univ) (fun k _ => h k)).continuousAt
  have hA : ContinuousAt (fun t : ℝ => α*t) (y i) := continuousAt_id.const_mul α
  simpa [scaledDrift,logGap] using hA.sub hS

theorem wallBranch_coord_ne (e : ℝ) (he : 0<e) (x : Cartesian N) {i j : Fin N}
    (hij : i ≠ j) (hwall : x i = x j)
    (hk : ∀ k, k ≠ i → k ≠ j → x k ≠ x i)
    {b : Fin N} (hb : b = i ∨ b = j) :
    ∀ k, k ≠ i → wallBranch e x b k ≠ wallBranch e x b i := by
  classical
  have heq : shifted e x j = shifted e x i := by
    have hr : rank x j = rank x i := by unfold rank; rw [hwall]
    simp [shifted,shift,hr,← hwall]
  intro k hi
  by_cases hj : k = j
  · subst k
    rcases hb with rfl | rfl
    · simp [wallBranch,hij.symm,heq,he.ne']
    · simp [wallBranch,hij,heq,he.ne']
  · have H := shifted_wall_spectator e he x hij hwall (hk k hi hj)
    rcases hb with rfl | rfl
    · simp only [wallBranch,if_neg hi,if_true,add_zero]
      rcases H with H | H <;> intro hn <;> linarith
    · simp only [wallBranch,if_neg hj,if_neg hij,add_zero]
      rcases H with H | H <;> intro hn <;> linarith

open Set

theorem tendsto_wallBranch (e α : ℝ) (he : 0<e) (x : Cartesian N) {i j : Fin N}
    (hij : i ≠ j) (hwall : x i = x j)
    (hk : ∀ k, k ≠ i → k ≠ j → x k ≠ x i) :
    Tendsto (fun t => scaledDrift α (shifted e (Function.update x i t)) i)
      (𝓝[<] (x i)) (𝓝 (scaledDrift α (wallBranch e x j) i)) ∧
    Tendsto (fun t => scaledDrift α (shifted e (Function.update x i t)) i)
      (𝓝[>] (x i)) (𝓝 (scaledDrift α (wallBranch e x i) i)) := by
  have hlim (b : Fin N) (hb : b = i ∨ b = j) :
      Tendsto (fun t => scaledDrift α
        (Function.update (wallBranch e x b) i (wallBranch e x b i + (t-x i))) i)
      (𝓝 (x i)) (𝓝 (scaledDrift α (wallBranch e x b) i)) := by
    have hc : ContinuousAt (fun t : ℝ => wallBranch e x b i + (t-x i)) (x i) :=
      continuousAt_const.add (continuousAt_id.sub continuousAt_const)
    have hh := frozen_drift_continuousAt α _ i (wallBranch_coord_ne e he x hij hwall hk hb)
    have hdc : Tendsto (fun t : ℝ => scaledDrift α (Function.update (wallBranch e x b) i t) i)
        (𝓝 (wallBranch e x b i)) (𝓝 (scaledDrift α (wallBranch e x b) i)) := by
      simpa [ContinuousAt,Function.update_eq_self] using hh
    exact hdc.comp (by simpa [ContinuousAt] using hc)
  have hS := eventually_wall_spectators x hk
  constructor
  · apply ((hlim j (Or.inr rfl)).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hS.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : Iio (x i) ∈ 𝓝[<] (x i))] with t ht hlt
    have hlt' : t < x i := hlt
    have H := shifted_update_eq_wallBranch e x hij hwall t hlt'.ne ht
    dsimp at H
    rw [if_pos hlt'] at H
    rw [H]
  · apply ((hlim i (Or.inl rfl)).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hS.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : Ioi (x i) ∈ 𝓝[>] (x i))] with t ht hgt
    have hgt' : x i < t := hgt
    have H := shifted_update_eq_wallBranch e x hij hwall t hgt'.ne' ht
    dsimp at H
    rw [if_neg (not_lt_of_gt hgt')] at H
    rw [H]

open MeasureTheory

/-- Integrating two open chambers gives the negative of the jump, not the
positive jump, plus the outer endpoint terms. -/
theorem integral_deriv_two_chambers {f F : ℝ → ℝ} {a c b fa fl fr fb : ℝ}
    (hac : a < c) (hcb : c < b)
    (hleft : ∀ x ∈ Ioo a c, HasDerivAt f (F x) x)
    (hright : ∀ x ∈ Ioo c b, HasDerivAt f (F x) x)
    (hI : IntervalIntegrable F volume a c) (hJ : IntervalIntegrable F volume c b)
    (ha : Tendsto f (𝓝[>] a) (𝓝 fa)) (hl : Tendsto f (𝓝[<] c) (𝓝 fl))
    (hr : Tendsto f (𝓝[>] c) (𝓝 fr)) (hb : Tendsto f (𝓝[<] b) (𝓝 fb)) :
    (∫ x in a..b, F x) = fb - fa - (fr - fl) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hJ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hac hleft hI ha hl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hcb hright hJ hr hb]
  ring

theorem eventually_shifted_update (e : ℝ) (x : Cartesian N)
    (hx : Function.Injective x) (i : Fin N) :
    ∀ᶠ t in 𝓝 (x i), shifted e (Function.update x i t) =
      Function.update (shifted e x) i (shifted e x i + (t - x i)) := by
  classical
  have h : ∀ᶠ t : ℝ in 𝓝 (x i), ∀ k, k ≠ i →
      (x k < t ↔ x k < x i) ∧ (t < x k ↔ x i < x k) := by
    apply Filter.eventually_all.2
    intro k
    by_cases hk : k = i
    · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hk)
    rcases lt_or_gt_of_ne (fun H => hk (hx H)) with H | H
    · exact (lt_mem_nhds H).mono fun _ H' _ =>
        ⟨iff_of_true H' H,iff_of_false (not_lt_of_gt H') (not_lt_of_gt H)⟩
    · exact (eventually_lt_nhds H).mono fun _ H' _ =>
        ⟨iff_of_false (not_lt_of_gt H') (not_lt_of_gt H),iff_of_true H' H⟩
  filter_upwards [h] with t ht
  have hr (k : Fin N) : rank (Function.update x i t) k = rank x k := by
    unfold rank
    congr 1
    ext l
    by_cases hk : k = i
    · subst k
      by_cases hl : l = i
      · subst l; simp
      · simp [Function.update_of_ne hl,(ht l hl).1]
    · by_cases hl : l = i
      · subst l
        simp [Function.update_of_ne hk,(ht k hk).2]
      · simp [Function.update_of_ne hk,Function.update_of_ne hl]
  funext k
  by_cases hk : k = i
  · subst k
    simp [shifted,shift,hr]
    ring
  · simp [shifted,shift,hr,Function.update_of_ne hk]

theorem shifted_drift_derivative (e α : ℝ) (he : 0<e) (x : Cartesian N)
    (hx : Function.Injective x) (i : Fin N) :
    HasDerivAt (fun t => scaledDrift α (shifted e (Function.update x i t)) i)
      (scaledDiag α (shifted e x) i) (x i) := by
  let y := shifted e x
  have hA : HasDerivAt (fun t : ℝ => y i + (t - x i)) 1 (x i) :=
    ((hasDerivAt_id (x i)).sub_const _).const_add _
  have h := frozen_drift_hasDerivAt α y (shifted_injective e he x hx) i
  have h' : HasDerivAt (fun t => scaledDrift α (Function.update y i t) i)
      (scaledDiag α y i) (y i + (x i - x i)) := by simpa using h
  have hc := h'.comp (x i) hA
  have hd : HasDerivAt (fun t => scaledDrift α (Function.update y i (y i + (t-x i))) i)
      (scaledDiag α y i) (x i) := by simpa [Function.comp_def] using hc
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_shifted_update e x hx i] with t ht
  rw [ht]

/-- Telescoping FTC for finitely many open chambers. The sum includes
the leftmost formal jump; set its two values equal when there is no wall
at the left exterior endpoint. -/
theorem integral_deriv_finite_chambers {f F L R : ℝ → ℝ} {n : ℕ}
    {q : ℕ → ℝ}
    (hinc : ∀ k < n, q k < q (k+1))
    (hD : ∀ k < n, ∀ x ∈ Ioo (q k) (q (k+1)), HasDerivAt f (F x) x)
    (hI : ∀ k < n, IntervalIntegrable F volume (q k) (q (k+1)))
    (hR : ∀ k < n, Tendsto f (𝓝[>] (q k)) (𝓝 (R (q k))))
    (hL : ∀ k < n, Tendsto f (𝓝[<] (q (k+1))) (𝓝 (L (q (k+1))))) :
    (∫ x in (q 0)..(q n), F x) =
      L (q n) - L (q 0) - ∑ k ∈ Finset.range n, (R (q k)-L (q k)) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals hI]
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      (∫ x in (q k)..(q (k+1)), F x) =
        (L (q (k+1))-L (q k)) - (R (q k)-L (q k)) := by
    have hk' := Finset.mem_range.mp hk
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (hinc k hk') (hD k hk') (hI k hk') (hR k hk') (hL k hk')]
    ring
  rw [Finset.sum_congr rfl hterm,Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun k => L (q k))]

/-- Inserting the spectator's coordinate into the moving slot is exactly
the zero-relative-coordinate map, with product Lebesgue measure and no
extra factor of two. -/
theorem wall_eval_integral {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (f : Cartesian (n+2) → ℝ) :
    (∫ z : Cartesian (n+1), f (i.insertNth (z j) z)) =
      ∫ w : Cartesian n × ℝ, f ((toRelative i j).symm (w,0)) := by
  let e : Cartesian (n+1) ≃ᵐ Cartesian n × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).trans
      MeasurableEquiv.prodComm
  have hv₁ := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  have hv₂ : MeasurePreserving (Prod.swap : ℝ × Cartesian n → Cartesian n × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure (Cartesian n)))
      ((volume : Measure (Cartesian n)).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  have hv : MeasurePreserving e volume volume := hv₂.comp hv₁
  have h (z : Cartesian (n+1)) :
      i.insertNth (z j) z = (toRelative i j).symm (e z,0) := by
    funext k
    refine i.succAboveCases ?_ (fun l => ?_) k
    · rw [Fin.insertNth_apply_same,fromRelative_first]
      simp [e]; rfl
    · rw [Fin.insertNth_apply_succAbove]
      refine j.succAboveCases ?_ (fun m => ?_) l
      · rw [fromRelative_second]
        simp [e]; rfl
      · rw [fromRelative_spectator]
        simp [e]; rfl
  simp_rw [h]
  exact hv.integral_comp e.measurableEmbedding (fun w => f ((toRelative i j).symm (w,0)))

end MaYang.RankShiftDrift
