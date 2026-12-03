import MaYang.RankShiftSquare
import MaYang.RankShiftWallSum
import MaYang.RankShiftPointwise

/-! A strictly ordered finite partition of each generic coordinate fiber. -/
open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace MaYang.RankShiftPartition
open ManyBodyCoordinates RankShiftDrift
variable {N : ℕ}

noncomputable def sorted (z : Cartesian N) (hz : Function.Injective z) (j : Fin N) : ℝ :=
  z ((rankPerm z hz).symm j)

theorem rank_sorted (z : Cartesian N) (hz : Function.Injective z) (j : Fin N) :
    rank z ((rankPerm z hz).symm j) = j.val :=
  congrArg Fin.val ((rankPerm z hz).apply_symm_apply j)

theorem sorted_strictMono (z : Cartesian N) (hz : Function.Injective z) :
    StrictMono (sorted z hz) := by
  intro i j hij
  rcases lt_trichotomy (sorted z hz i) (sorted z hz j) with h | h | h
  · exact h
  · exact False.elim (hij.ne ((rankPerm z hz).symm.injective (hz h)))
  · have hh := rank_lt_of_lt z h
    rw [rank_sorted,rank_sorted] at hh
    exact False.elim (Nat.not_lt_of_ge hij.le hh)

noncomputable def breaks (z : Cartesian N) (hz : Function.Injective z)
    (a b : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then a else if h : k-1 < N then sorted z hz ⟨k-1,h⟩ else b

@[simp] theorem breaks_zero (z : Cartesian N) (hz : Function.Injective z) (a b : ℝ) :
    breaks z hz a b 0 = a := by simp [breaks]

theorem breaks_succ (z : Cartesian N) (hz : Function.Injective z) (a b : ℝ) (j : Fin N) :
    breaks z hz a b (j.val+1) = sorted z hz j := by
  simp [breaks,j.isLt]

@[simp] theorem breaks_last (z : Cartesian N) (hz : Function.Injective z) (a b : ℝ) :
    breaks z hz a b (N+1) = b := by simp [breaks]

theorem breaks_step (z : Cartesian N) (hz : Function.Injective z) {a b : ℝ}
    (hab : a<b) (ha : ∀ j, a<z j) (hb : ∀ j, z j<b)
    (k : ℕ) (hk : k < N+1) :
    breaks z hz a b k < breaks z hz a b (k+1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [breaks_zero]
    by_cases hN : 0<N
    · rw [breaks_succ z hz a b (⟨0,hN⟩ : Fin N)]
      exact ha _
    · have hN' : N=0 := by omega
      simp [breaks,hN',hab]
  · let j : Fin N := ⟨k-1, by omega⟩
    have hj : j.val+1=k := by dsimp [j]; omega
    rw [← hj,breaks_succ]
    by_cases he : k=N
    · rw [hj,he,breaks_last]
      exact hb _
    · let l : Fin N := ⟨k, by omega⟩
      rw [hj,breaks_succ z hz a b l]
      apply sorted_strictMono z hz
      change k-1<k
      omega

theorem no_wall_between (z : Cartesian N) (hz : Function.Injective z) (a b : ℝ)
    (k : ℕ) (hk : k<N+1) (t : ℝ) (ht : t ∈ Ioo (breaks z hz a b k)
      (breaks z hz a b (k+1))) :
    ∀ j, t ≠ z j := by
  intro j he
  let l := rankPerm z hz j
  have hl : sorted z hz l = z j := by simp [sorted,l]
  have hwall := breaks_succ z hz a b l
  rw [hl] at hwall
  by_cases h : l.val+1 ≤ k
  · have hk0 : 0<k := by omega
    let k' : Fin N := ⟨k-1,by omega⟩
    have hk' : k'.val+1=k := by dsimp [k']; omega
    have H : sorted z hz l ≤ sorted z hz k' :=
      (sorted_strictMono z hz).monotone (show l≤k' from by change l.val≤k-1; omega)
    rw [← hk',breaks_succ] at ht
    linarith [ht.1]
  · let k' : Fin N := ⟨k,by omega⟩
    have H : sorted z hz k' ≤ sorted z hz l :=
      (sorted_strictMono z hz).monotone (show k'≤l from by change k≤l.val; omega)
    have hR : breaks z hz a b (k+1) = sorted z hz k' := breaks_succ z hz a b k'
    rw [hR] at ht
    linarith [ht.2]

theorem update_insertNth {m : ℕ} (i : Fin (m+1)) (z : Cartesian m) (t u : ℝ) :
    Function.update (i.insertNth (α := fun _ => ℝ) t z) i u =
      i.insertNth (α := fun _ => ℝ) u z := by
  funext j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp
  · simp [Fin.succAbove_ne]

theorem insertNth_injective_of_no_wall {m : ℕ} (i : Fin (m+1))
    (z : Cartesian m) (hz : Function.Injective z) (t : ℝ) (ht : ∀ j, t ≠ z j) :
    Function.Injective (i.insertNth t z) := by
  intro j k h
  revert h
  refine i.succAboveCases ?_ (fun j' => ?_) j
  · refine i.succAboveCases ?_ (fun k' => ?_) k
    · simp
    · intro he
      exact False.elim (ht k' (by simpa using he))
  · refine i.succAboveCases ?_ (fun k' => ?_) k
    · intro he
      exact False.elim (ht j' (by simpa using he.symm))
    · intro he
      exact congrArg i.succAbove (hz (by simpa using he))

noncomputable def fiberDrift {m : ℕ} (e α : ℝ) (i : Fin (m+1))
    (z : Cartesian m) (t : ℝ) : ℝ :=
  scaledDrift α (shifted e (i.insertNth t z)) i

noncomputable def wallLeft {m : ℕ} (e α : ℝ) (i : Fin (m+1))
    (z : Cartesian m) (j : Fin m) : ℝ :=
  scaledDrift α (wallBranch e (i.insertNth (z j) z) (i.succAbove j)) i

noncomputable def wallRight {m : ℕ} (e α : ℝ) (i : Fin (m+1))
    (z : Cartesian m) (j : Fin m) : ℝ :=
  scaledDrift α (wallBranch e (i.insertNth (z j) z) i) i

theorem fiberDrift_deriv {m : ℕ} (e α : ℝ) (he : 0<e) (i : Fin (m+1))
    (z : Cartesian m) (hz : Function.Injective z) (t : ℝ) (ht : ∀ j, t ≠ z j) :
    HasDerivAt (fiberDrift e α i z) (scaledDiag α (shifted e (i.insertNth t z)) i) t := by
  have h := shifted_drift_derivative e α he (i.insertNth t z)
    (insertNth_injective_of_no_wall i z hz t ht) i
  simpa [update_insertNth,fiberDrift] using h

theorem fiberDrift_wall {m : ℕ} (e α : ℝ) (he : 0<e) (hα : 0≤α) (i : Fin (m+1))
    (z : Cartesian m) (hz : Function.Injective z) (j : Fin m) :
    Tendsto (fiberDrift e α i z) (𝓝[<] (z j)) (𝓝 (wallLeft e α i z j)) ∧
    Tendsto (fiberDrift e α i z) (𝓝[>] (z j)) (𝓝 (wallRight e α i z j)) ∧
    -(2/e) ≤ wallRight e α i z j - wallLeft e α i z j := by
  let y : Cartesian (m+1) := i.insertNth (z j) z
  have hij : i ≠ i.succAbove j := (Fin.succAbove_ne i j).symm
  have hwall : y i = y (i.succAbove j) := by simp [y]
  have hs : ∀ k, k ≠ i → k ≠ i.succAbove j → y k ≠ y i := by
    intro k hk hkj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
    have hl : l ≠ j := fun he => hkj (congrArg i.succAbove he)
    simpa [y] using (fun he => hl (hz he) : z l ≠ z j)
  obtain ⟨hl,hr⟩ := tendsto_wallBranch e α he y hij hwall hs
  have hj := wallBranch_jump_lower e α he hα y hij hwall hs
  refine ⟨?_,?_,?_⟩
  · simpa [y,update_insertNth,fiberDrift,wallLeft] using hl
  · simpa [y,update_insertNth,fiberDrift,wallRight] using hr
  · simpa [y,wallLeft,wallRight] using hj

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def wallValue {m : ℕ} (z : Cartesian m) (J : Fin m → ℝ) (t : ℝ) : ℝ :=
  haveI := Classical.propDecidable
  if h : ∃ j, z j = t then J (Classical.choose h) else 0

theorem wallValue_apply {m : ℕ} (z : Cartesian m) (hz : Function.Injective z)
    (J : Fin m → ℝ) (j : Fin m) : wallValue z J (z j) = J j := by
  classical
  unfold wallValue
  have h : ∃ k, z k = z j := ⟨j,rfl⟩
  rw [dif_pos h,hz (Classical.choose_spec h)]

theorem wallValue_off {m : ℕ} (z : Cartesian m) (J : Fin m → ℝ) (t : ℝ)
    (ht : ∀ j, t ≠ z j) : wallValue z J t = 0 := by
  classical
  unfold wallValue
  rw [dif_neg (fun ⟨j,hj⟩ => ht j hj.symm)]

/-- The actual product derivative on a generic fiber integrates to
the negative of the sum of its genuine physical wall jumps. -/
theorem fiber_product_integral {m : ℕ} (e α : ℝ) (he : 0<e) (hα : 0≤α)
    (i : Fin (m+1)) (z : Cartesian m) (hz : Function.Injective z)
    {a b : ℝ} (hab : a<b) (ha : ∀ j, a<z j) (hb : ∀ j, z j<b)
    {v v' : ℝ → H} (hV : ∀ t, HasDerivAt v (v' t) t) (hVa : v a=0) (hVb : v b=0)
    {D : ℝ → ℝ}
    (hD : ∀ t, D t = scaledDiag α (shifted e (i.insertNth t z)) i * ‖v t‖^2 +
        fiberDrift e α i z t * (2*⟪v' t,v t⟫_ℝ))
    (hI : Integrable D) :
    (∫ t in a..b, D t) =
      ∑ j : Fin m, (wallLeft e α i z j-wallRight e α i z j)*‖v (z j)‖^2 := by
  let q := breaks z hz a b
  let f : ℝ → ℝ := fun t => fiberDrift e α i z t * ‖v t‖^2
  let Jl : Fin m → ℝ := fun j => wallLeft e α i z j * ‖v (z j)‖^2
  let Jr : Fin m → ℝ := fun j => wallRight e α i z j * ‖v (z j)‖^2
  let l := wallValue z Jl
  let r := wallValue z Jr
  have hoa (j : Fin m) : a ≠ z j := (ha j).ne
  have hob (j : Fin m) : b ≠ z j := (hb j).ne'
  have hwall (j : Fin m) :
      Tendsto f (𝓝[<] (z j)) (𝓝 (l (z j))) ∧
      Tendsto f (𝓝[>] (z j)) (𝓝 (r (z j))) := by
    obtain ⟨HL,HR,_⟩ := fiberDrift_wall e α he hα i z hz j
    have hv := (hV (z j)).continuousAt.norm.pow 2
    have hl : Tendsto (fun t => ‖v t‖^2) (𝓝[<] (z j)) (𝓝 (‖v (z j)‖^2)) :=
      hv.tendsto.mono_left nhdsWithin_le_nhds
    have hr : Tendsto (fun t => ‖v t‖^2) (𝓝[>] (z j)) (𝓝 (‖v (z j)‖^2)) :=
      hv.tendsto.mono_left nhdsWithin_le_nhds
    exact ⟨by simpa [f,l,Jl,wallValue_apply z hz] using HL.mul hl,
      by simpa [f,r,Jr,wallValue_apply z hz] using HR.mul hr⟩
  have hra : Tendsto f (𝓝[>] a) (𝓝 (r a)) := by
    have H := ((fiberDrift_deriv e α he i z hz a hoa).continuousAt.mul
      ((hV a).continuousAt.norm.pow 2)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi a))
    simpa [f,r,wallValue_off z Jr a hoa,hVa] using H
  have hlb : Tendsto f (𝓝[<] b) (𝓝 (l b)) := by
    have H := ((fiberDrift_deriv e α he i z hz b hob).continuousAt.mul
      ((hV b).continuousAt.norm.pow 2)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio b))
    simpa [f,l,wallValue_off z Jl b hob,hVb] using H
  have hl (k : ℕ) (hk : k<m+1) :
      Tendsto f (𝓝[<] (q (k+1))) (𝓝 (l (q (k+1)))) := by
    by_cases h : k=m
    · rw [h]
      simpa [q] using hlb
    · let j : Fin m := ⟨k,by omega⟩
      have heq : q (k+1) = z ((rankPerm z hz).symm j) :=
        breaks_succ z hz a b j
      rw [heq]
      exact (hwall _).1
  have hr (k : ℕ) (hk : k<m+1) :
      Tendsto f (𝓝[>] (q k)) (𝓝 (r (q k))) := by
    by_cases h : k=0
    · rw [h]
      simpa [q] using hra
    · let j : Fin m := ⟨k-1,by omega⟩
      have h' : j.val+1=k := by dsimp [j]; omega
      have heq : q k = z ((rankPerm z hz).symm j) := by
        rw [← h']
        exact breaks_succ z hz a b j
      rw [heq]
      exact (hwall _).2
  have hf := integral_deriv_finite_chambers (q:=q) (n:=m+1)
    (breaks_step z hz hab ha hb)
    (fun k hk t ht => by
      rw [hD]
      exact RankShiftSquare.weighted_drift_hasDerivAt (hV t)
        (fiberDrift_deriv e α he i z hz t (no_wall_between z hz a b k hk t ht)))
    (fun _ _ => hI.intervalIntegrable) hr hl
  have hla0 : l a = 0 := wallValue_off z Jl a hoa
  have hra0 : r a = 0 := wallValue_off z Jr a hoa
  have hlb0 : l b = 0 := wallValue_off z Jl b hob
  rw [show q 0=a from breaks_zero z hz a b,show q (m+1)=b from breaks_last z hz a b,
    hla0,hlb0,zero_sub,neg_zero,zero_sub] at hf
  rw [hf,Finset.sum_range_succ',show q 0=a from breaks_zero z hz a b,hra0,hla0,sub_zero,add_zero,← Finset.sum_neg_distrib]
  rw [← Fin.sum_univ_eq_sum_range (fun k => -(r (q (k+1))-l (q (k+1))))]
  calc
    _ = ∑ k : Fin m, (wallLeft e α i z ((rankPerm z hz).symm k) -
          wallRight e α i z ((rankPerm z hz).symm k)) *
        ‖v (z ((rankPerm z hz).symm k))‖^2 := by
      apply Finset.sum_congr rfl
      intro k _
      have heq : q (k.val+1) = z ((rankPerm z hz).symm k) := breaks_succ z hz a b k
      rw [heq]
      simp only [l,r,Jl,Jr,wallValue_apply z hz]
      ring
    _ = _ := Fintype.sum_equiv (rankPerm z hz).symm _ _ (fun _ => rfl)

theorem fiber_kinetic_lower_weighted {m : ℕ} (e α w : ℝ) (he : 0<e) (hα : 0≤α) (hw : 0≤w)
    (i : Fin (m+1)) (z : Cartesian m) (hz : Function.Injective z)
    {a b : ℝ} (hab : a<b) (ha : ∀ j, a<z j) (hb : ∀ j, z j<b)
    {v v' : ℝ → H} (hV : ∀ t, HasDerivAt v (v' t) t) (hVa : v a=0) (hVb : v b=0)
    {D A : ℝ → ℝ}
    (hD : ∀ t, D t = scaledDiag α (shifted e (i.insertNth t z)) i * ‖v t‖^2 +
        fiberDrift e α i z t * (2*⟪v' t,v t⟫_ℝ))
    (hA : ∀ t, A t = (w*scaledDiag α (shifted e (i.insertNth t z)) i -
        (w*fiberDrift e α i z t)^2)*‖v t‖^2)
    (hI : Integrable D) (hIA : IntervalIntegrable A volume a b)
    (hIK : IntervalIntegrable (fun t => ‖v' t‖^2) volume a b) :
    (∫ t in a..b, A t) - (w*(2/e))*(∑ j : Fin m, ‖v (z j)‖^2) ≤
      ∫ t in a..b, ‖v' t‖^2 := by
  have hd := fiber_product_integral e α he hα i z hz hab ha hb hV hVa hVb hD hI
  have hj : (∫ t in a..b, D t) ≤ (2/e)*(∑ j : Fin m, ‖v (z j)‖^2) := by
    rw [hd,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := (fiberDrift_wall e α he hα i z hz j).2.2
    have hh : wallLeft e α i z j-wallRight e α i z j ≤ 2/e := by linarith
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have hDj := mul_le_mul_of_nonneg_left hj hw
  rw [← mul_assoc] at hDj
  have hID : IntervalIntegrable (fun t => w*D t) volume a b := hI.intervalIntegrable.const_mul _
  have hpen : (∫ t in a..b, A t) - w*(∫ t in a..b, D t) ≤ ∫ t in a..b, ‖v' t‖^2 := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hIA hID]
    apply intervalIntegral.integral_mono_on hab.le (hIA.sub hID) hIK
    intro t _
    rw [hA]
    apply RankShiftSquare.square_lower_pointwise
    rw [hD]
    ring
  linarith only [hpen,hDj]

theorem fiber_kinetic_lower_full_weighted {m : ℕ} (e α w : ℝ) (he : 0<e) (hα : 0≤α) (hw : 0≤w)
    (i : Fin (m+1)) (z : Cartesian m) (hz : Function.Injective z)
    {v v' : ℝ → H} (hV : ∀ t, HasDerivAt v (v' t) t) (hc : HasCompactSupport v)
    {D A : ℝ → ℝ}
    (hD : ∀ t, D t = scaledDiag α (shifted e (i.insertNth t z)) i * ‖v t‖^2 +
        fiberDrift e α i z t * (2*⟪v' t,v t⟫_ℝ))
    (hA : ∀ t, A t = (w*scaledDiag α (shifted e (i.insertNth t z)) i -
        (w*fiberDrift e α i z t)^2)*‖v t‖^2)
    (hI : Integrable D) (hIA : Integrable A) (hIK : Integrable (fun t => ‖v' t‖^2)) :
    (∫ t, A t) - (w*(2/e))*(∑ j : Fin m, ‖v (z j)‖^2) ≤ ∫ t, ‖v' t‖^2 := by
  let S := tsupport v ∪ Set.range z
  have hS : IsCompact S := hc.union (Set.finite_range z).isCompact
  obtain ⟨a,ha'⟩ := hS.bddBelow
  obtain ⟨b,hb'⟩ := hS.bddAbove
  let L := min a b - 1
  let R := max a b + 1
  have hLR : L<R := by dsimp [L,R]; linarith [min_le_max (a := a) (b := b)]
  have hwin (x : ℝ) (hx : x∈S) : x∈Ioo L R :=
    ⟨by dsimp [L]; linarith [ha' hx,min_le_left a b],
     by dsimp [R]; linarith [hb' hx,le_max_right a b]⟩
  have hl (j : Fin m) : L<z j := (hwin _ (Or.inr ⟨j,rfl⟩)).1
  have hr (j : Fin m) : z j<R := (hwin _ (Or.inr ⟨j,rfl⟩)).2
  have hv (x : ℝ) (hx : x∉Ioo L R) : v x=0 := by
    by_contra hn
    exact hx (hwin _ (Or.inl (subset_closure hn)))
  have hd (x : ℝ) (hx : x∉Ioo L R) : v' x=0 := by
    have h : x ∉ tsupport v := fun ht => hx (hwin _ (Or.inl ht))
    have hEv : v =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
      exact by_contra (fun hn => hy (subset_closure hn))
    exact (hV x).unique ((hasDerivAt_const x (0:H)).congr_of_eventuallyEq hEv)
  have h_toFull (F : ℝ → ℝ) (hF : ∀ t, t∉Ioo L R → F t=0) :
      (∫ t in L..R, F t) = ∫ t, F t := by
    rw [intervalIntegral.integral_of_le hLR.le,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t∈Ioc L R
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_not_mem ht,hF t (fun h => ht (Ioo_subset_Ioc_self h))]
  have HK := fiber_kinetic_lower_weighted e α w he hα hw i z hz hLR hl hr hV
    (hv L (by simp)) (hv R (by simp)) hD hA hI hIA.intervalIntegrable hIK.intervalIntegrable
  rw [h_toFull A (fun t ht => by rw [hA,hv t ht]; simp),
    h_toFull (fun t => ‖v' t‖^2) (fun t ht => by simp [hd t ht])] at HK
  exact HK

theorem fiber_kinetic_lower {m : ℕ} (e α : ℝ) (he : 0<e) (hα : 0≤α)
    (i : Fin (m+1)) (z : Cartesian m) (hz : Function.Injective z)
    {a b : ℝ} (hab : a<b) (ha : ∀ j, a<z j) (hb : ∀ j, z j<b)
    {v v' : ℝ → H} (hV : ∀ t, HasDerivAt v (v' t) t) (hVa : v a=0) (hVb : v b=0)
    {D A : ℝ → ℝ}
    (hD : ∀ t, D t = scaledDiag α (shifted e (i.insertNth t z)) i * ‖v t‖^2 +
        fiberDrift e α i z t * (2*⟪v' t,v t⟫_ℝ))
    (hA : ∀ t, A t = (scaledDiag α (shifted e (i.insertNth t z)) i -
        (fiberDrift e α i z t)^2)*‖v t‖^2)
    (hI : Integrable D) (hIA : IntervalIntegrable A volume a b)
    (hIK : IntervalIntegrable (fun t => ‖v' t‖^2) volume a b) :
    (∫ t in a..b, A t) - (2/e)*(∑ j : Fin m, ‖v (z j)‖^2) ≤
      ∫ t in a..b, ‖v' t‖^2 := by
  simpa only [one_mul] using fiber_kinetic_lower_weighted e α 1 he hα zero_le_one i z hz
    hab ha hb hV hVa hVb hD (fun t => by simpa only [one_mul] using hA t) hI hIA hIK

theorem fiber_kinetic_lower_full {m : ℕ} (e α : ℝ) (he : 0<e) (hα : 0≤α)
    (i : Fin (m+1)) (z : Cartesian m) (hz : Function.Injective z)
    {v v' : ℝ → H} (hV : ∀ t, HasDerivAt v (v' t) t) (hc : HasCompactSupport v)
    {D A : ℝ → ℝ}
    (hD : ∀ t, D t = scaledDiag α (shifted e (i.insertNth t z)) i * ‖v t‖^2 +
        fiberDrift e α i z t * (2*⟪v' t,v t⟫_ℝ))
    (hA : ∀ t, A t = (scaledDiag α (shifted e (i.insertNth t z)) i -
        (fiberDrift e α i z t)^2)*‖v t‖^2)
    (hI : Integrable D) (hIA : Integrable A) (hIK : Integrable (fun t => ‖v' t‖^2)) :
    (∫ t, A t) - (2/e)*(∑ j : Fin m, ‖v (z j)‖^2) ≤ ∫ t, ‖v' t‖^2 := by
  simpa only [one_mul] using fiber_kinetic_lower_full_weighted e α 1 he hα zero_le_one i z hz
    hV hc hD (fun t => by simpa only [one_mul] using hA t) hI hIA hIK

end MaYang.RankShiftPartition
