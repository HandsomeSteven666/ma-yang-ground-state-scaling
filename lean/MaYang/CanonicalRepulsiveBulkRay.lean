import MaYang.CanonicalDirichletSubadditive
import MaYang.CanonicalBulkSpinRelabel
import Mathlib.Analysis.Subadditive

/-! An actual repulsive homogeneous Dirichlet thermodynamic limit along
each fixed-density, fixed-spin rational population ray. -/
open Set Function Filter
open scoped Topology BigOperators
namespace MaYang.CanonicalRepulsiveBulkRay
open PhysicalSpin ManyBodyCoordinates SmoothTrappedTrial TrappedGraphLinear
  CanonicalDirichletSubadditive CanonicalHomogeneousDirichlet
  CanonicalHomogeneousGraph CanonicalTensorEnergy CanonicalBulkSpinRelabel
variable {d N : ℕ}

theorem energy_translation (a b L c : ℝ) (hL : 0 < L) (hN : 2 ≤ N)
    (σ : Configuration N) : energy a L c σ = energy b L c σ := by
  rcases N with _ | _ | n
  · omega
  · omega
  rw [energy_eq_unit a L c hL, energy_eq_unit b L c hL]

theorem energy_nonneg (a L c : ℝ) (hL : 0 < L) (hc : 0 ≤ c)
    (σ : Configuration N) : 0 ≤ energy a L c σ := by
  apply le_csInf (values_nonempty a L c hL σ)
  rintro _ ⟨u,hd,hcu,_,_,hm,rfl⟩
  apply div_nonneg _ hm.le
  have hkin : 0 ≤ kinetic (fromSmooth hd hcu) := by
    unfold kinetic
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rcases N with _ | _ | n
  · rw [homogeneous_small c (by omega)]
    exact hkin
  · rw [homogeneous_small c (by omega)]
    exact hkin
  rw [homogeneous_components]
  exact add_nonneg hkin (mul_nonneg hc (Finset.sum_nonneg fun p _ => sq_nonneg _))

theorem energy_adjacent_of_le (hN : 2 ≤ N) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin N)
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    (σ : Configuration N) (a L R c : ℝ) (hL : 0 < L) (hR : 0 < R) :
    energy a (L+R) c σ ≤ energy a L c (fun i => σ (e (.inl i))) +
      energy (a+L) R c (fun i => σ (e (.inr i))) := by
  rcases N with _ | _ | n
  · omega
  · omega
  exact energy_adjacent e el er σ a L R c hL hR

/-- Repeat a finite spin pattern in its natural coordinate order. -/
def repeatSpin {d : ℕ} (hd : 0 < d) (σ : Configuration d) (m : ℕ) : Configuration (m*d) :=
  fun i => σ ⟨i.val % d,Nat.mod_lt _ hd⟩

def repeatSplit (m n d : ℕ) : Fin (m*d) ⊕ Fin (n*d) ≃ Fin ((m+n)*d) :=
  finSumFinEquiv.trans (finCongr (Nat.add_mul m n d).symm)

theorem repeatSplit_left_mono (m n d : ℕ) :
    StrictMono fun i : Fin (m*d) => repeatSplit m n d (.inl i) := by
  intro i j hij
  exact hij

theorem repeatSplit_right_mono (m n d : ℕ) :
    StrictMono fun i : Fin (n*d) => repeatSplit m n d (.inr i) := by
  intro i j hij
  exact Nat.add_lt_add_left hij _

theorem repeatSpin_split_left (hd : 0 < d) (σ : Configuration d) (m n : ℕ) :
    (fun i => repeatSpin hd σ (m+n) (repeatSplit m n d (.inl i))) = repeatSpin hd σ m := by
  rfl

theorem repeatSpin_split_right (hd : 0 < d) (σ : Configuration d) (m n : ℕ) :
    (fun i => repeatSpin hd σ (m+n) (repeatSplit m n d (.inr i))) = repeatSpin hd σ n := by
  funext i
  unfold repeatSpin
  congr 1
  apply Fin.ext
  change (m*d+i.val) % d = i.val % d
  rw [Nat.add_mod, Nat.mul_mod_left,zero_add,Nat.mod_mod]

theorem block_count_le (hd : 2 ≤ d) {m : ℕ} (hm : 0 < m) : 2 ≤ m*d := by
  calc
    2 ≤ d := hd
    _ = 1*d := (one_mul d).symm
    _ ≤ m*d := Nat.mul_le_mul_right d hm

theorem repeatSpin_weight (hd : 0 < d) (σ : Configuration d) (m : ℕ) :
    weight (repeatSpin hd σ m) = (m:ℝ) * weight σ := by
  have hr (p : Fin m × Fin d) : repeatSpin hd σ m (finProdFinEquiv p) = σ p.2 := by
    unfold repeatSpin
    congr 1
    apply Fin.ext
    change (p.2.val+d*p.1.val) % d = p.2.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.isLt]
  unfold weight
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin m × Fin d ≃ Fin (m*d))]
  simp only [Function.comp_apply,hr,Fintype.sum_prod_type]
  let W : ℝ := ∑ i : Fin d, if σ i then (1/2:ℝ) else -(1/2)
  change (∑ _i : Fin m, W) = (m:ℝ) * W
  simp [nsmul_eq_mul]

theorem repeatSpin_downCount (hd : 0 < d) (σ : Configuration d) (m : ℕ) :
    SpinWeights.downCount (repeatSpin hd σ m) = m * SpinWeights.downCount σ := by
  have h := repeatSpin_weight hd σ m
  rw [SpinWeights.weight_eq_count,SpinWeights.weight_eq_count,Nat.cast_mul] at h
  have he : (SpinWeights.downCount (repeatSpin hd σ m) : ℝ) =
      (m:ℝ) * (SpinWeights.downCount σ : ℝ) := by linarith
  exact_mod_cast he

/-- Physical energy in a box of length m*L, with m repeats of the fixed
population pattern, at the same physical coupling c in every box. -/
noncomputable def rayEnergy (hd : 0 < d) (σ : Configuration d) (L c : ℝ) (m : ℕ) : ℝ :=
  if m=0 then 0 else energy 0 ((m:ℝ)*L) c (repeatSpin hd σ m)

theorem rayEnergy_subadditive (hd : 2 ≤ d) (σ : Configuration d) (L c : ℝ)
    (hL : 0 < L) : Subadditive (rayEnergy (show 0 < d by omega) σ L c) := by
  intro m n
  by_cases hm : m = 0
  · subst m
    rw [zero_add]
    simp [rayEnergy]
  by_cases hn : n = 0
  · subst n
    rw [add_zero]
    simp [rayEnergy]
  have hd' : 0 < d := by omega
  have hm' : 0 < (m:ℝ)*L := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) hL
  have hn' : 0 < (n:ℝ)*L := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hL
  have hb := energy_adjacent_of_le (block_count_le hd (m := m+n) (by omega))
    (repeatSplit m n d) (repeatSplit_left_mono m n d) (repeatSplit_right_mono m n d)
    (repeatSpin hd' σ (m+n)) 0 ((m:ℝ)*L) ((n:ℝ)*L) c hm' hn'
  rw [repeatSpin_split_left,repeatSpin_split_right,← add_mul,← Nat.cast_add,
    energy_translation (0+(m:ℝ)*L) 0 _ c hn' (block_count_le hd (Nat.pos_of_ne_zero hn))] at hb
  simpa only [rayEnergy,if_neg hm,if_neg hn,if_neg (show m+n ≠ 0 by omega)] using hb

theorem rayEnergy_normalized_bddBelow (hd : 2 ≤ d) (σ : Configuration d) (L c : ℝ)
    (hL : 0 < L) (hc : 0 ≤ c) :
    BddBelow (range fun m => rayEnergy (show 0 < d by omega) σ L c m / (m:ℝ)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨m,rfl⟩
  apply div_nonneg _ (Nat.cast_nonneg _)
  by_cases hm : m=0
  · simp [rayEnergy,hm]
  rw [rayEnergy,if_neg hm]
  exact energy_nonneg 0 _ c (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) hL) hc _

theorem rayEnergy_perLength_tendsto (hd : 2 ≤ d) (σ : Configuration d) (L c : ℝ)
    (hL : 0 < L) (hc : 0 ≤ c) :
    Tendsto (fun m : ℕ => rayEnergy (show 0 < d by omega) σ L c m / ((m:ℝ)*L)) atTop
      (𝓝 ((rayEnergy_subadditive hd σ L c hL).lim / L)) := by
  have h := (rayEnergy_subadditive hd σ L c hL).tendsto_lim
    (rayEnergy_normalized_bddBelow hd σ L c hL hc)
  simpa only [div_div] using h.div_const L

/-- The same limit holds for every reordering of those populations at
each length; labels need not literally be periodic. -/
theorem bulk_perLength_tendsto_of_weight (hd : 2 ≤ d) (σ : Configuration d)
    (L c : ℝ) (hL : 0 < L) (hc : 0 ≤ c) (a : ℕ → ℝ)
    (τ : (m : ℕ) → Configuration (m*d))
    (hτ : ∀ m, weight (τ m) = (m:ℝ) * weight σ) :
    Tendsto (fun m : ℕ => energy (a m) ((m:ℝ)*L) c (τ m) / ((m:ℝ)*L)) atTop
      (𝓝 ((rayEnergy_subadditive hd σ L c hL).lim / L)) := by
  apply (rayEnergy_perLength_tendsto hd σ L c hL hc).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have hm' : 0 < (m:ℝ)*L := mul_pos (Nat.cast_pos.mpr hm) hL
  have hN := block_count_le hd hm
  have he := energy_of_same_weight 0 ((m:ℝ)*L) c hN
    (repeatSpin (show 0 < d by omega) σ m) (τ m) ((repeatSpin_weight _ σ m).trans (hτ m).symm)
  simp only [rayEnergy, if_neg (show m ≠ 0 by omega), he,
    energy_translation 0 (a m) _ c hm' hN]

end MaYang.CanonicalRepulsiveBulkRay
