import MaYang.CanonicalBoxLowerLift
import Mathlib.Data.Finset.Sort

/-! Ordered enumeration and exact finite energy accounting for cell labels. -/
open Filter MeasureTheory Set Function
open scoped BigOperators
namespace MaYang.CanonicalCellCounting
open ManyBodyCoordinates CanonicalCellPartition CanonicalCellProduct CanonicalWallSlices
  CartesianContactSum PairAccounting PhysicalLadderEnergy TrappedGraphLinear
set_option linter.unusedSectionVars false
variable {d n : ℕ}

noncomputable def orderedSplit (s : Finset (Fin d)) {j k : ℕ}
    (hj : s.card = j) (hk : sᶜ.card = k) : Fin j ⊕ Fin k ≃ Fin d :=
  (((s.orderIsoOfFin hj).toEquiv).sumCongr (((sᶜ.orderIsoOfFin hk).toEquiv).trans
    (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ s))

theorem orderedSplit_left_mem (s : Finset (Fin d)) {j k : ℕ}
    (hj : s.card = j) (hk : sᶜ.card = k) (i : Fin j) :
    orderedSplit s hj hk (.inl i) ∈ s :=
  ((s.orderIsoOfFin hj) i).property

theorem orderedSplit_right_not_mem (s : Finset (Fin d)) {j k : ℕ}
    (hj : s.card = j) (hk : sᶜ.card = k) (i : Fin k) :
    orderedSplit s hj hk (.inr i) ∉ s :=
  Finset.mem_compl.mp (((sᶜ.orderIsoOfFin hk) i).property)

theorem orderedSplit_left_mono (s : Finset (Fin d)) {j k : ℕ}
    (hj : s.card = j) (hk : sᶜ.card = k) :
    StrictMono (fun i : Fin j => orderedSplit s hj hk (.inl i)) :=
  fun _ _ hab => (s.orderIsoOfFin hj).strictMono hab

theorem orderedSplit_left_surj (s : Finset (Fin d)) {j k : ℕ}
    (hj : s.card = j) (hk : sᶜ.card = k) {v : Fin d} (hv : v ∈ s) :
    ∃ i : Fin j, orderedSplit s hj hk (.inl i) = v := by
  obtain ⟨l,hl⟩ := (orderedSplit s hj hk).surjective v
  cases l with
  | inl i => exact ⟨i,hl⟩
  | inr t => exact ((orderedSplit_right_not_mem s hj hk t) (hl ▸ hv)).elim

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

def labelSites (a : Fin d → κ) (b : κ) : Finset (Fin d) :=
  Finset.univ.filter (fun i => a i = b)

theorem mem_labelSites {a : Fin d → κ} {b : κ} {i : Fin d} :
    i ∈ labelSites a b ↔ a i = b := by simp [labelSites]

def labelPairs (a : Fin (n+2) → κ) (b : κ) : Finset (Pair n) :=
  (pairIndices (Fin (n+2))).filter (fun p => a p.1 = b ∧ a p.2 = b)

theorem sum_labelSites (a : Fin d → κ) (f : Fin d → ℝ) :
    (∑ b : κ, ∑ i ∈ labelSites a b, f i) = ∑ i, f i :=
  Finset.sum_fiberwise Finset.univ a f

theorem sum_labelPairs (a : Fin (n+2) → κ) (f : Pair n → ℝ)
    (hz : ∀ p ∈ pairIndices (Fin (n+2)), a p.1 ≠ a p.2 → f p = 0) :
    (∑ b : κ, ∑ p ∈ labelPairs a b, f p) =
      ∑ p ∈ pairIndices (Fin (n+2)), f p := by
  let P := (pairIndices (Fin (n+2))).filter (fun p : Pair n => a p.1 = a p.2)
  have h := Finset.sum_fiberwise P (fun p => a p.1) f
  have he (b : κ) : (P.filter (fun p : Pair n => a p.1 = b)) = labelPairs a b := by
    ext p
    simp only [P,labelPairs,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp,he⟩,hb⟩
      exact ⟨hp,hb,he.symm.trans hb⟩
    · rintro ⟨hp,h₁,h₂⟩
      exact ⟨⟨hp,h₁.trans h₂.symm⟩,h₁⟩
  simp_rw [he] at h
  rw [h]
  unfold P
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  split_ifs with he
  · rfl
  · exact (hz p hp he).symm

noncomputable def labelEnergy (label : ℝ → κ) (a : Fin (n+2) → κ)
    (b : κ) (c : ℝ) (u : D n) : ℝ :=
    (1/2 : ℝ) * ∑ i ∈ labelSites a b, bulkSquare label a (derivativeLinear i u) +
      c * ∑ p ∈ labelPairs a b, wallSquare label a p u

theorem cellForm_eq_trap_plus_blocks (label : ℝ → κ) (a : Fin (n+2) → κ)
    (c : ℝ) (u : D n) :
    cellForm label a c u =
      (1/2 : ℝ) * (∑ i, bulkSquare label a (multiplierLinear i u)) +
      ∑ b : κ, labelEnergy label a b c u := by
  unfold cellForm
  simp_rw [labelEnergy,Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_labelSites, sum_labelPairs a _ (fun p hp h => wallSquare_zero_distinct_cells label hp h u)]
  ring

theorem cellForm_lower_of_labelBlocks (label : ℝ → κ) (a : Fin (n+2) → κ)
    (c T : ℝ) (bnd : κ → ℝ) (u : D n)
    (hT : T * bulkSquare label a (stateLinear (n+2) u) ≤
      (1/2 : ℝ) * (∑ i, bulkSquare label a (multiplierLinear i u)))
    (hB : ∀ b, bnd b * bulkSquare label a (stateLinear (n+2) u) ≤ labelEnergy label a b c u) :
    (T + ∑ b, bnd b) * bulkSquare label a (stateLinear (n+2) u) ≤ cellForm label a c u := by
  rw [cellForm_eq_trap_plus_blocks,add_mul,Finset.sum_mul]
  exact add_le_add hT (Finset.sum_le_sum fun b _ => hB b)


theorem orderedSplit_sum_sites (s : Finset (Fin d)) {j k : ℕ}
    (hj : s.card = j) (hk : sᶜ.card = k) (f : Fin d → ℝ) :
    (∑ i : Fin j, f (orderedSplit s hj hk (.inl i))) = ∑ i ∈ s, f i := by
  apply Finset.sum_bij (fun i _ => orderedSplit s hj hk (.inl i))
  · exact fun i _ => orderedSplit_left_mem s hj hk i
  · intro i _ v _ he
    exact Sum.inl.inj ((orderedSplit s hj hk).injective he)
  · intro i hi
    obtain ⟨j,hj⟩ := orderedSplit_left_surj s hj hk hi
    exact ⟨j,Finset.mem_univ _,hj⟩
  · intros
    rfl

theorem orderedSplit_sum_pairs {m k : ℕ} (a : Fin (n+2) → κ) (b : κ)
    (hm : (labelSites a b).card = m+2) (hk : (labelSites a b)ᶜ.card = k)
    (f : Pair n → ℝ) :
    (∑ p ∈ pairIndices (Fin (m+2)), f (liftedPair (orderedSplit (labelSites a b) hm hk) p)) =
      ∑ p ∈ labelPairs a b, f p := by
  let e := orderedSplit (labelSites a b) hm hk
  have horder := orderedSplit_left_mono (labelSites a b) hm hk
  apply Finset.sum_bij (fun p _ => liftedPair e p)
  · intro p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,horder (Finset.mem_filter.mp hp).2⟩,
        mem_labelSites.mp (orderedSplit_left_mem (labelSites a b) hm hk p.1),
        mem_labelSites.mp (orderedSplit_left_mem (labelSites a b) hm hk p.2)⟩
  · intro p _ q _ h
    exact Prod.ext (Sum.inl.inj (e.injective (congrArg Prod.fst h)))
      (Sum.inl.inj (e.injective (congrArg Prod.snd h)))
  · intro p hp
    obtain ⟨ho,ha,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,hi⟩ := orderedSplit_left_surj (labelSites a b) hm hk (mem_labelSites.mpr ha)
    obtain ⟨j,hj⟩ := orderedSplit_left_surj (labelSites a b) hm hk (mem_labelSites.mpr hb)
    have hij : i < j := horder.lt_iff_lt.mp (hi.symm ▸ hj.symm ▸ (Finset.mem_filter.mp ho).2)
    exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,Prod.ext hi hj⟩
  · intros
    rfl

theorem labelEnergy_eq_ordered {m k : ℕ} (label : ℝ → κ) (a : Fin (n+2) → κ) (b : κ)
    (hm : (labelSites a b).card = m+2) (hk : (labelSites a b)ᶜ.card = k)
    (c : ℝ) (u : D n) :
    labelEnergy label a b c u =
      (1/2 : ℝ) * (∑ i : Fin (m+2),
        bulkSquare label a (derivativeLinear (orderedSplit (labelSites a b) hm hk (.inl i)) u)) +
      c * ∑ p ∈ pairIndices (Fin (m+2)),
        wallSquare label a (liftedPair (orderedSplit (labelSites a b) hm hk) p) u := by
  unfold labelEnergy
  rw [orderedSplit_sum_sites (labelSites a b) hm hk (fun i => bulkSquare label a (derivativeLinear i u)),
    orderedSplit_sum_pairs a b hm hk (fun p => wallSquare label a p u)]


theorem labelEnergy_nonneg_small (label : ℝ → κ) (a : Fin (n+2) → κ) (b : κ)
    (hs : (labelSites a b).card ≤ 1) (c : ℝ) (u : D n) :
    0 ≤ labelEnergy label a b c u := by
  have he : labelPairs a b = ∅ := by
    ext p
    simp only [Finset.not_mem_empty, iff_false]
    intro hp
    obtain ⟨hpair,h₁,h₂⟩ := Finset.mem_filter.mp hp
    have hh : 1 < (labelSites a b).card :=
      Finset.one_lt_card.mpr ⟨p.1,mem_labelSites.mpr h₁,p.2,mem_labelSites.mpr h₂,
        (Finset.mem_filter.mp hpair).2.ne⟩
    exact (not_lt_of_ge hs hh)
  unfold labelEnergy
  rw [he, Finset.sum_empty, mul_zero, add_zero]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ =>
    integral_nonneg (fun _ => sq_nonneg _)))

open CanonicalBoxLowerLift PhysicalSpin FermionicSector SmoothTrappedTrial
open scoped ContDiff

theorem labelEnergy_lower_from_canonical {m k : ℕ} {label : ℝ → κ} (hl : Measurable label)
    (a : Fin (n+2) → κ) (b : κ)
    (hm : (labelSites a b).card = m+2) (hk : (labelSites a b)ᶜ.card = k)
    (σ : Configuration (n+2)) (c E₀ : ℝ)
    (h : ∀ (v : Cartesian (m+2) → ℂ) (hd : ContDiff ℝ 1 v) (hc : HasCompactSupport v),
      blockAntisym (σ ∘ orderedSplit (labelSites a b) hm hk ∘ Sum.inl) v →
      E₀ * bulkSquare label (fun _ : Fin (m+2) => b) (stateLinear (m+2) (fromSmooth hd hc)) ≤
        (1/2 : ℝ) * ∑ i, bulkSquare label (fun _ : Fin (m+2) => b) (derivativeLinear i (fromSmooth hd hc)) +
        c * ∑ p ∈ pairIndices (Fin (m+2)), wallSquare label (fun _ : Fin (m+2) => b) p (fromSmooth hd hc))
    {u : Configuration (n+2) → D n}
    (hu : (fun τ => (u τ).val.1) ∈ antisymmetric) :
    E₀ * bulkSquare label a (stateLinear (n+2) (u σ)) ≤ labelEnergy label a b c (u σ) := by
  let e := orderedSplit (labelSites a b) hm hk
  have he : a ∘ e ∘ Sum.inl = fun _ : Fin (m+2) => b := by
    funext i
    change a (orderedSplit (labelSites a b) hm hk (.inl i)) = b
    exact mem_labelSites.mp (orderedSplit_left_mem (labelSites a b) hm hk i)
  rw [labelEnergy_eq_ordered label a b hm hk c (u σ)]
  exact lift_interacting_weak_block_lower hl e a c E₀
    (orderedSplit_left_mono (labelSites a b) hm hk) σ
    (by simpa only [he] using h) hu


theorem trap_lower_from_cell_pointwise {label : ℝ → κ} (hl : Measurable label)
    (a : Fin (n+2) → κ) (u : D n) (T : ℝ)
    (h : ∀ x ∈ cell label a, T ≤ (1/2 : ℝ) * ∑ i, (x i)^2) :
    T * bulkSquare label a (stateLinear (n+2) u) ≤
      (1/2 : ℝ) * ∑ i, bulkSquare label a (multiplierLinear i u) := by
  let muLoc := (volume : Measure (Cartesian (n+2))).restrict (cell label a)
  let G := fun x : Cartesian (n+2) => ‖stateLinear (n+2) u x‖^2
  let B := fun i : Fin (n+2) => fun x : Cartesian (n+2) => ‖multiplierLinear i u x‖^2
  have hG : Integrable G muLoc :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (stateLinear (n+2) u)).aestronglyMeasurable).1
      (Lp.memLp (stateLinear (n+2) u))).integrableOn
  have hB (i : Fin (n+2)) : Integrable (B i) muLoc :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (multiplierLinear i u)).aestronglyMeasurable).1
      (Lp.memLp (multiplierLinear i u))).integrableOn
  have hm (i : Fin (n+2)) : ∀ᵐ x ∂muLoc,
      multiplierLinear i u x = (x i : ℝ) • stateLinear (n+2) u x :=
    ae_mono Measure.restrict_le_self (u.property.2 i)
  have hall := ae_all_iff.mpr hm
  have hM : ∀ᵐ x ∂muLoc, x ∈ cell label a := ae_restrict_mem (measurable_cell hl a)
  have hpoint : ∀ᵐ x ∂muLoc, T * G x ≤ (1/2 : ℝ) * ∑ i, B i x := by
    filter_upwards [hall,hM] with x hx hx'
    have he (i : Fin (n+2)) : B i x = (x i)^2 * G x := by
      simp [B,G,hx i,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    simp_rw [he,← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x hx') (sq_nonneg _)
  have H := integral_mono_ae (hG.const_mul T)
    ((integrable_finset_sum Finset.univ (fun i _ => hB i)).const_mul (1/2:ℝ)) hpoint
  rwa [integral_const_mul,integral_const_mul,integral_finset_sum _ (fun i _ => hB i)] at H

end MaYang.CanonicalCellCounting
