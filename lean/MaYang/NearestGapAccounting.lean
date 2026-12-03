import MaYang.MinorityGraphHardy
import MaYang.AttractiveTent

/-! Each adjacent gap is assigned to at most two sites; inverse-square
adjacent gap cost is controlled by the already verified full Hardy weight. -/
open scoped BigOperators NNReal
namespace MaYang.NearestGapAccounting
open ManyBodyCoordinates HardCoreDrift MinorityHardy
variable {m : ℕ}

noncomputable def incident (j : Fin (m+1)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => j=i.castSucc ∨ j=i.succ

noncomputable def nearInv (g : Fin m → ℝ≥0) (j : Fin (m+1)) : ℝ≥0 :=
  (incident j).sup g

theorem le_nearInv_left (g : Fin m → ℝ≥0) (i : Fin m) : g i ≤ nearInv g i.castSucc := by
  apply Finset.le_sup
  simp [incident]

theorem le_nearInv_right (g : Fin m → ℝ≥0) (i : Fin m) : g i ≤ nearInv g i.succ := by
  apply Finset.le_sup
  simp [incident]

theorem sum_nearInv_le (g : Fin m → ℝ≥0) :
    (∑ j : Fin (m+1), nearInv g j) ≤ 2 * (∑ i : Fin m, g i) := by
  classical
  have hi (j : Fin (m+1)) : nearInv g j ≤ ∑ i ∈ incident j, g i := by
    apply Finset.sup_le
    intro i h
    exact Finset.single_le_sum (fun j _ => zero_le (g j)) h
  apply (Finset.sum_le_sum (fun j _ => hi j)).trans
  simp only [incident,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have h' := congrArg Fin.val h
    simp at h'
  have h (j : Fin (m+1)) :
      (if j=i.castSucc ∨ j=i.succ then g i else 0) =
        (if j=i.castSucc then g i else 0)+(if j=i.succ then g i else 0) := by
    by_cases hl : j=i.castSucc
    · subst j; simp [hne]
    · by_cases hr : j=i.succ
      · subst j; simp [Ne.symm hne]
      · simp [hl,hr]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,two_mul]
  exact le_rfl

/-- Relabeling does not change the ordered inverse square sum. -/
theorem ordered_relabel {N : ℕ} (x : Cartesian N) (τ : Equiv.Perm (Fin N)) :
    orderedInverseSq (x ∘ τ) = orderedInverseSq x := by
  let f : Fin N × Fin N → ℝ := fun p => invGap x p.1 p.2 ^ 2
  let g : Fin N × Fin N → ℝ := fun p => invGap (x ∘ τ) p.1 p.2 ^ 2
  have h := Fintype.sum_equiv (Equiv.prodCongr τ τ) g f (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  exact h

theorem adjacent_sq_le (x : Cartesian (m+1)) :
    (∑ i : Fin m, invGap x i.castSucc i.succ ^2) ≤ (1/2)*orderedInverseSq x := by
  let f : Fin (m+1) × Fin (m+1) → ℝ := fun p => invGap x p.1 p.2 ^2
  let e : Fin m ↪ Fin (m+1) × Fin (m+1) :=
    ⟨fun i => (i.castSucc,i.succ), fun _ _ h => Fin.castSucc_injective _ (congrArg Prod.fst h)⟩
  let S := (Finset.univ : Finset (Fin m)).map e
  have hS : S ⊆ PairAccounting.pairIndices (Fin (m+1)) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
    simp [PairAccounting.pairIndices,e,Fin.castSucc_lt_succ]
  have h := Finset.sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => sq_nonneg (invGap x p.1 p.2))
  rw [ordered_eq_twice_unordered]
  change _ ≤ (1/2)*(2*∑ p ∈ PairAccounting.pairIndices (Fin (m+1)), f p)
  rw [show ∀ A : ℝ, (1/2)*(2*A)=A from fun A => by ring]
  rw [show (∑ i : Fin m, invGap x i.castSucc i.succ ^2) = ∑ p ∈ S, f p from
    (Finset.sum_map _ e f).symm]
  exact h

noncomputable def inverseEdge (x : Cartesian (m+1)) (i : Fin m) : ℝ≥0 :=
  Real.toNNReal (x i.succ-x i.castSucc)⁻¹

noncomputable def width (x : Cartesian (m+1)) (cap : ℝ) (j : Fin (m+1)) : ℝ :=
  if nearInv (inverseEdge x) j=0 then cap else min cap (((nearInv (inverseEdge x) j:ℝ≥0):ℝ)⁻¹/2)

theorem width_pos (x : Cartesian (m+1)) (cap : ℝ) (hc : 0<cap) (j : Fin (m+1)) :
    0 < width x cap j := by
  unfold width
  split_ifs with h
  · exact hc
  · have hn : 0 < (nearInv (inverseEdge x) j : ℝ≥0) := pos_iff_ne_zero.2 h
    exact lt_min hc (by exact div_pos (inv_pos.mpr (by exact_mod_cast hn)) (by norm_num))

theorem width_le_cap (x : Cartesian (m+1)) (cap : ℝ) (j : Fin (m+1)) :
    width x cap j ≤ cap := by
  unfold width
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem width_le_gap {x : Cartesian (m+1)} (hx : StrictMono x)
    (cap : ℝ) (j : Fin (m+1)) (i : Fin m)
    (hi : inverseEdge x i ≤ nearInv (inverseEdge x) j) :
    width x cap j ≤ (x i.succ-x i.castSucc)/2 := by
  have hg : 0 < x i.succ-x i.castSucc := sub_pos.mpr (hx (Fin.castSucc_lt_succ i))
  have he : (inverseEdge x i:ℝ) = (x i.succ-x i.castSucc)⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.2 hg.le)
  have hh : (x i.succ-x i.castSucc)⁻¹ ≤ ((nearInv (inverseEdge x) j:ℝ≥0):ℝ) := by
    rw [← he]
    exact_mod_cast hi
  have hp : 0 < ((nearInv (inverseEdge x) j:ℝ≥0):ℝ) := (inv_pos.2 hg).trans_le hh
  have hne : nearInv (inverseEdge x) j ≠ 0 := by
    intro h
    rw [h,NNReal.coe_zero] at hp
    exact (lt_irrefl 0 hp)
  unfold width
  rw [if_neg hne]
  refine (min_le_right _ _).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  have H := (inv_le_inv₀ hp (inv_pos.2 hg)).2 hh
  rwa [inv_inv] at H

theorem widths_separated {x : Cartesian (m+1)} (hx : StrictMono x) (cap : ℝ)
    {i j : Fin (m+1)} (hij : i<j) :
    width x cap i + width x cap j ≤ x j-x i := by
  have hi : i ≠ Fin.last m := fun h => (not_lt_of_ge (Fin.le_last j)) (h ▸ hij)
  have hj : j ≠ 0 := fun h => (not_lt_of_ge (Fin.zero_le i)) (h ▸ hij)
  obtain ⟨l,hl⟩ := Fin.eq_castSucc_of_ne_last hi
  obtain ⟨r,hr⟩ := Fin.exists_succ_eq_of_ne_zero hj
  have hl' : l.succ ≤ j := by
    rw [← hl] at hij
    change l.val+1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  have hr' : i ≤ r.castSucc := by
    rw [← hr] at hij
    change i.val ≤ r.val
    exact Nat.le_of_lt_succ hij
  have ha := width_le_gap hx cap l.castSucc l (le_nearInv_left (inverseEdge x) l)
  have hb := width_le_gap hx cap r.succ r (le_nearInv_right (inverseEdge x) r)
  have hL := hx.monotone hl'
  have hR := hx.monotone hr'
  rw [hl] at ha
  rw [hr] at hb
  linarith

theorem intervals_disjoint {x : Cartesian (m+1)} (hx : StrictMono x) (cap : ℝ)
    {i j : Fin (m+1)} (hij : i≠j) :
    Disjoint (Set.Ioc (x i-width x cap i) (x i+width x cap i))
      (Set.Ioc (x j-width x cap j) (x j+width x cap j)) := by
  rw [Set.Ioc_disjoint_Ioc]
  rcases lt_or_gt_of_ne hij with h|h
  · have hh := widths_separated hx cap h
    exact (min_le_left _ _).trans ((show x i+width x cap i ≤ x j-width x cap j by linarith).trans (le_max_right _ _))
  · have hh := widths_separated hx cap h
    exact (min_le_right _ _).trans ((show x j+width x cap j ≤ x i-width x cap i by linarith).trans (le_max_left _ _))

theorem coefficient_bound (x : Cartesian (m+1)) {a α : ℝ} (hA : 0<a) (hα : 0<α)
    (j : Fin (m+1)) :
    let d := width x (3*α/(2*a)) j
    a/(2*d*(1-a*d/(3*α))) ≤ a*(nearInv (inverseEdge x) j:ℝ)+2*a^2/(3*α) := by
  dsimp only
  unfold width
  set v := nearInv (inverseEdge x) j with hv
  by_cases h : v=0
  · rw [if_pos h,h,NNReal.coe_zero,mul_zero,zero_add]
    have he : a*(3*α/(2*a))/(3*α)=1/2 := by field_simp; ring
    rw [he]
    have hh : a/(2*(3*α/(2*a))*(1-1/2))=2*a^2/(3*α) := by field_simp; ring
    rw [hh]
  · rw [if_neg h]
    let D : ℝ := ((v:ℝ)⁻¹)/2
    have hV : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.2 h : 0<v)
    have hD : 0 < D := by dsimp [D]; positivity
    have h := AttractiveTent.capped_coefficient hD hA hα
    dsimp only at h
    rw [min_comm] at h
    have he : a/(2*D)=a*(v:ℝ) := by dsimp [D]; field_simp; ring
    rwa [he] at h

end MaYang.NearestGapAccounting
