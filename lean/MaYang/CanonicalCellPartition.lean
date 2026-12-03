import MaYang.ScalarSameSpinTrace

/-! Sharp measurable cell partitions of the actual configuration and contact-wall integrals.
Only the already-defined weak graph fields are integrated; no indicator is differentiated. -/
open MeasureTheory Set Function Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace MaYang.CanonicalCellPartition
open ManyBodyCoordinates CartesianContactSum WallPermutation PairAccounting SpectatorProjection
variable {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
variable {d n : ℕ}

def assignment (label : ℝ → κ) (x : Cartesian d) : Fin d → κ := fun i => label (x i)

def cell (label : ℝ → κ) (a : Fin d → κ) : Set (Cartesian d) :=
  {x | assignment label x = a}

theorem measurable_assignment {label : ℝ → κ} (hl : Measurable label) :
    Measurable (assignment (d := d) label) := by
  exact measurable_pi_lambda _ (fun i => hl.comp (measurable_pi_apply i))

theorem measurable_cell {label : ℝ → κ} (hl : Measurable label) (a : Fin d → κ) :
    MeasurableSet (cell label a) :=
  (measurable_assignment hl) (measurableSet_singleton a)

theorem pairwise_cell (label : ℝ → κ) :
    Pairwise (Disjoint on cell (d := d) label) := by
  intro a b hab
  rw [onFun, Set.disjoint_left]
  intro x ha hb
  exact hab ((show assignment label x = a from ha).symm.trans hb)

theorem iUnion_cell (label : ℝ → κ) : ⋃ a, cell (d := d) label a = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨assignment label x,rfl⟩

theorem integral_cell_sum {label : ℝ → κ} (hl : Measurable label)
    {f : Cartesian d → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∑ a : Fin d → κ, ∫ x in cell label a, f x := by
  classical
  have h := integral_fintype_iUnion (μ := volume) (f := f) (measurable_cell hl)
    (pairwise_cell label) (fun _ => hf.integrableOn)
  rw [iUnion_cell, Measure.restrict_univ] at h
  exact h

def wallCell (label : ℝ → κ) (p : Pair n) (a : Fin (n+2) → κ) :
    Set (Cartesian n × ℝ) :=
  wallPoint p ⁻¹' cell label a

theorem measurable_wallPoint (p : Pair n) : Measurable (wallPoint p) := by
  unfold wallPoint
  exact (toRelative p.1 (secondIndex p)).symm.measurable.comp
    (measurable_id.prodMk measurable_const)

theorem measurable_wallCell {label : ℝ → κ} (hl : Measurable label)
    (p : Pair n) (a : Fin (n+2) → κ) :
    MeasurableSet (wallCell label p a) :=
  measurable_wallPoint p (measurable_cell hl a)

theorem wallCell_empty_of_ne (label : ℝ → κ) {p : Pair n} (hp : p.2 ≠ p.1)
    {a : Fin (n+2) → κ} (ha : a p.1 ≠ a p.2) :
    wallCell label p a = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro w hw
  have he : assignment label (wallPoint p w) = a := hw
  have h₁ := congrFun he p.1
  have h₂ := congrFun he p.2
  change label (wallPoint p w p.1) = a p.1 at h₁
  change label (wallPoint p w p.2) = a p.2 at h₂
  rw [wallPoint_first] at h₁
  rw [wallPoint_second p hp] at h₂
  exact ha (h₁.symm.trans h₂)

theorem pairwise_wallCell (label : ℝ → κ) (p : Pair n) :
    Pairwise (Disjoint on wallCell label p) := by
  intro a b hab
  rw [onFun, Set.disjoint_left]
  intro w ha hb
  exact Set.disjoint_left.mp (pairwise_cell label hab) ha hb

theorem iUnion_wallCell (label : ℝ → κ) (p : Pair n) :
    ⋃ a, wallCell label p a = univ := by
  ext w
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨assignment label (wallPoint p w),rfl⟩

theorem integral_wallCell_sum {label : ℝ → κ} (hl : Measurable label)
    (p : Pair n) {f : Cartesian n × ℝ → ℝ} (hf : Integrable f) :
    (∫ w, f w) = ∑ a : Fin (n+2) → κ, ∫ w in wallCell label p a, f w := by
  classical
  have h := integral_fintype_iUnion (μ := volume) (f := f) (measurable_wallCell hl p)
    (pairwise_wallCell label p) (fun _ => hf.integrableOn)
  rw [iUnion_wallCell, Measure.restrict_univ] at h
  exact h

theorem integral_wallCell_same_label_sum {label : ℝ → κ} (hl : Measurable label)
    {p : Pair n} (hp : p.2 ≠ p.1) {f : Cartesian n × ℝ → ℝ} (hf : Integrable f) :
    (∫ w, f w) = ∑ a ∈ Finset.univ.filter (fun a : Fin (n+2) → κ => a p.1 = a p.2),
      ∫ w in wallCell label p a, f w := by
  rw [integral_wallCell_sum hl p hf, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs with ha
  · rfl
  · rw [wallCell_empty_of_ne label hp ha, setIntegral_empty]


theorem mem_wallCell_iff (label : ℝ → κ) {p : Pair n} (hp : p.2 ≠ p.1)
    (a : Fin (n+2) → κ) (w : Cartesian n × ℝ) :
    w ∈ wallCell label p a ↔
      label w.2 = a p.1 ∧ a p.1 = a p.2 ∧ ∀ j, label (w.1 j) = a (spectator p j) := by
  change assignment label (wallPoint p w) = a ↔ _
  constructor
  · intro he
    have h₁ := congrFun he p.1
    have h₂ := congrFun he p.2
    change label (wallPoint p w p.1) = a p.1 at h₁
    change label (wallPoint p w p.2) = a p.2 at h₂
    rw [wallPoint_first] at h₁
    rw [wallPoint_second p hp] at h₂
    refine ⟨h₁,h₁.symm.trans h₂,fun j => ?_⟩
    have hj := congrFun he (spectator p j)
    change label (wallPoint p w (spectator p j)) = _ at hj
    rwa [wallPoint_spectator] at hj
  · rintro ⟨h₁,h₂,h₃⟩
    funext i
    change label (wallPoint p w i) = a i
    by_cases hi : i = p.1
    · subst i
      rwa [wallPoint_first]
    by_cases hj : i = p.2
    · subst i
      rw [wallPoint_second p hp, ← h₂]
      exact h₁
    obtain ⟨j,rfl⟩ := exists_spectator p hp hi hj
    rw [wallPoint_spectator]
    exact h₃ j

private theorem lp_integrable_sq {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (v : Lp ℂ 2 μ) : Integrable (fun x => ‖v x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).1 (Lp.memLp v)

private theorem lp_norm_sq_integral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (v : Lp ℂ 2 μ) : ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ v,L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp [inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]

open PhysicalLadderEnergy TrappedGraphLinear CartesianTraceLinear SpinOrbitComponent
open FermionicSector ScalarSameSpinTrace CartesianFormComplete PhysicalSpin CartesianWeakGraph

noncomputable def bulkSquare (label : ℝ → κ) (a : Fin d → κ) (v : Ltwo d) : ℝ :=
  ∫ x in cell label a, ‖v x‖^2

theorem bulkSquare_sum {label : ℝ → κ} (hl : Measurable label) (v : Ltwo d) :
    ‖v‖^2 = ∑ a : Fin d → κ, bulkSquare label a v := by
  rw [lp_norm_sq_integral]
  exact integral_cell_sum hl (lp_integrable_sq v)

noncomputable def wallSquare (label : ℝ → κ) (a : Fin (n+2) → κ)
    (p : Pair n) (u : D n) : ℝ :=
  ∫ w in wallCell label p a, ‖traceLinear p u w‖^2

theorem wallSquare_sum {label : ℝ → κ} (hl : Measurable label) (p : Pair n) (u : D n) :
    ‖traceLinear p u‖^2 = ∑ a : Fin (n+2) → κ, wallSquare label a p u := by
  rw [lp_norm_sq_integral]
  exact integral_wallCell_sum hl p (lp_integrable_sq (traceLinear p u))

theorem wallSquare_zero_distinct_cells (label : ℝ → κ) {a : Fin (n+2) → κ}
    {p : Pair n} (hp : p ∈ pairIndices (Fin (n+2))) (h : a p.1 ≠ a p.2) (u : D n) :
    wallSquare label a p u = 0 := by
  unfold wallSquare
  rw [wallCell_empty_of_ne label (Finset.mem_filter.mp hp).2.ne' h, setIntegral_empty]

theorem wallSquare_zero_equal_spins (label : ℝ → κ) (a : Fin (n+2) → κ)
    {σ : Configuration (n+2)} {u : D n} (hu : u ∈ scalarSector σ) (p : Pair n)
    (hp : p ∈ pairIndices (Fin (n+2))) (hs : σ p.1 = σ p.2) : wallSquare label a p u = 0 := by
  unfold wallSquare
  rw [same_spin_trace_zero hu p hp hs]
  simp

noncomputable def cellForm (label : ℝ → κ) (a : Fin (n+2) → κ) (c : ℝ) (u : D n) : ℝ :=
    (1/2 : ℝ) * (∑ k, bulkSquare label a (derivativeLinear k u)) +
    (1/2 : ℝ) * (∑ k, bulkSquare label a (multiplierLinear k u)) +
    c * (∑ p ∈ pairIndices (Fin (n+2)), wallSquare label a p u)

theorem unshifted_eq_sum_cellForm {label : ℝ → κ} (hl : Measurable label) (c : ℝ) (u : D n) :
    shifted c u.val - (shift n c + 1)*‖stateLinear (n+2) u‖^2 =
      ∑ a : Fin (n+2) → κ, cellForm label a c u := by
  rw [shifted_components, add_sub_cancel_right]
  simp_rw [bulkSquare_sum hl, wallSquare_sum hl, cellForm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1 <;> congr 1 <;> exact Finset.sum_comm
  · congr 1
    exact Finset.sum_comm

theorem cell_contacts_eq_opposite_local (label : ℝ → κ)
    (a : Fin (n+2) → κ) {σ : Configuration (n+2)} {u : D n} (hu : u ∈ scalarSector σ) :
    (∑ p ∈ pairIndices (Fin (n+2)), wallSquare label a p u) =
    ∑ p ∈ (pairIndices (Fin (n+2))).filter
      (fun p : Pair n => σ p.1 ≠ σ p.2 ∧ a p.1 = a p.2), wallSquare label a p u := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  split_ifs with h
  · rfl
  · by_cases hs : σ p.1 = σ p.2
    · exact wallSquare_zero_equal_spins label a hu p hp hs
    · exact wallSquare_zero_distinct_cells label hp (fun ha => h ⟨hs,ha⟩) u


theorem exists_measurable_label (s : κ → Set ℝ) (hm : ∀ k, MeasurableSet (s k))
    (hd : Pairwise (Disjoint on s)) (hc : ⋃ k, s k = univ) :
    ∃ label : ℝ → κ, Measurable label ∧ ∀ x k, label x = k ↔ x ∈ s k := by
  classical
  have hex (x : ℝ) : ∃ k, x ∈ s k :=
    mem_iUnion.mp (by rw [hc]; exact mem_univ x)
  let label : ℝ → κ := fun x => Classical.choose (hex x)
  have he (x : ℝ) (k : κ) : label x = k ↔ x ∈ s k := by
    have hx : x ∈ s (label x) := Classical.choose_spec (hex x)
    constructor
    · intro h
      rwa [h] at hx
    · intro hk
      by_contra h
      exact Set.disjoint_left.mp (hd h) hx hk
  refine ⟨label,fun t _ => ?_,he⟩
  have hpre : label ⁻¹' t = ⋃ k ∈ t, s k := by
    ext x
    simp only [mem_preimage,mem_iUnion]
    constructor
    · intro h
      exact ⟨label x,h,(he x (label x)).1 rfl⟩
    · rintro ⟨k,hk,hx⟩
      rwa [← (he x k).2 hx] at hk
  rw [hpre]
  exact MeasurableSet.iUnion (fun k => MeasurableSet.iUnion (fun _ => hm k))

theorem cell_lower_bounds_assemble {label : ℝ → κ} (hl : Measurable label) (c : ℝ)
    (u : D n) (m : ℝ)
    (h : ∀ a : Fin (n+2) → κ,
      m * bulkSquare label a (stateLinear (n+2) u) ≤ cellForm label a c u) :
    m * ‖stateLinear (n+2) u‖^2 ≤ shifted c u.val - (shift n c + 1)*‖stateLinear (n+2) u‖^2 := by
  rw [unshifted_eq_sum_cellForm hl,bulkSquare_sum hl,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => h a


private theorem mask_memLp {S : Type*} [MeasurableSpace S] {μ : Measure S} {s : Set S}
    (hs : MeasurableSet s) (v : Lp ℂ 2 μ) : MemLp (s.indicator (⇑v)) 2 μ :=
  (Lp.memLp v).indicator hs

private theorem mask_ae {S : Type*} [MeasurableSpace S] {μ : Measure S} {s : Set S}
    (hs : MeasurableSet s) (v : Lp ℂ 2 μ) :
    (⇑((mask_memLp hs v).toLp _) : S → ℂ) =ᵐ[μ] s.indicator (⇑v) :=
  (mask_memLp hs v).coeFn_toLp

theorem restricted_square_continuous {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {s : Set S} (hs : MeasurableSet s) :
    Continuous (fun v : Lp ℂ 2 μ => ∫ x in s, ‖v x‖^2 ∂μ) := by
  classical
  let M : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ :=
    { toFun := fun v => (mask_memLp hs v).toLp _
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [mask_ae hs (u+v),mask_ae hs u,mask_ae hs v,Lp.coeFn_add u v,
          Lp.coeFn_add ((mask_memLp hs u).toLp _) ((mask_memLp hs v).toLp _)] with x h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₄ h₅
        rw [h₁,h₅]
        by_cases hx : x ∈ s
        · simpa only [h₂,h₃,Set.indicator_of_mem hx] using h₄
        · simp [hx,h₂,h₃]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [mask_ae hs (c • u),mask_ae hs u,Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((mask_memLp hs u).toLp _)] with x h₁ h₂ h₃ h₄
        simp only [Pi.smul_apply, RingHom.id_apply] at h₃ h₄ ⊢
        rw [h₁,h₄]
        by_cases hx : x ∈ s <;> simp [hx,h₂,h₃] }
  have hmask (v : Lp ℂ 2 μ) : ‖M v‖^2 = ∫ x in s, ‖v x‖^2 ∂μ := by
    rw [lp_norm_sq_integral, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [mask_ae hs v] with x hx
    change ‖((mask_memLp hs v).toLp _) x‖^2 = _
    rw [hx]
    by_cases h : x ∈ s <;> simp [h]
  have hb (v : Lp ℂ 2 μ) : ‖M v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),hmask,lp_norm_sq_integral]
    exact setIntegral_le_integral (lp_integrable_sq v)
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
  let A := M.mkContinuous 1 hb
  have h : (fun v : Lp ℂ 2 μ => ∫ x in s, ‖v x‖^2 ∂μ) = fun v => ‖A v‖^2 :=
    funext fun v => (hmask v).symm
  rw [h]
  exact A.continuous.norm.pow 2

theorem bulkSquare_continuous {label : ℝ → κ} (hl : Measurable label) (a : Fin d → κ) :
    Continuous (bulkSquare label a) :=
  restricted_square_continuous (measurable_cell hl a)

theorem wallSquare_continuous {label : ℝ → κ} (hl : Measurable label)
    (a : Fin (n+2) → κ) {p : Pair n} (hp : p ∈ pairIndices (Fin (n+2))) :
    Continuous (wallSquare label a p) :=
  (restricted_square_continuous (measurable_wallCell hl p a)).comp
    (ModulusEnergy.traceLinear_continuous hp)

theorem cellForm_continuous {label : ℝ → κ} (hl : Measurable label)
    (a : Fin (n+2) → κ) (c : ℝ) : Continuous (cellForm label a c) := by
  have hd (k : Fin (n+2)) : Continuous (fun u : D n => bulkSquare label a (derivativeLinear k u)) :=
    (bulkSquare_continuous hl a).comp ((continuous_apply k).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  have hw (k : Fin (n+2)) : Continuous (fun u : D n => bulkSquare label a (multiplierLinear k u)) :=
    (bulkSquare_continuous hl a).comp ((continuous_apply k).comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  unfold cellForm
  exact ((continuous_const.mul (continuous_finset_sum _ (fun k _ => hd k))).add
    (continuous_const.mul (continuous_finset_sum _ (fun k _ => hw k)))).add
    (continuous_const.mul (continuous_finset_sum _ (fun _ hp => wallSquare_continuous hl a hp)))


open SmoothTrappedTrial SpinSmoothDensity
open scoped ContDiff

theorem bulkSquare_congr_ae {v : Ltwo d} {f : Cartesian d → ℂ}
    (h : (⇑v : Cartesian d → ℂ) =ᵐ[volume] f)
    (label : ℝ → κ) (a : Fin d → κ) :
    bulkSquare label a v = ∫ x in cell label a, ‖f x‖^2 := by
  apply integral_congr_ae
  have hr : (⇑v : Cartesian d → ℂ) =ᵐ[volume.restrict (cell label a)] f :=
    ae_mono Measure.restrict_le_self h
  exact hr.mono (fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)

theorem wallSquare_fromSmooth (label : ℝ → κ) (a : Fin (n+2) → κ)
    {f : Cartesian (n+2) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {p : Pair n} (hp : p ∈ pairIndices (Fin (n+2))) :
    wallSquare label a p (fromSmooth hf hc) =
      ∫ w in wallCell label p a, ‖f (wallPoint p w)‖^2 := by
  apply integral_congr_ae
  have h : (⇑(traceLinear p (fromSmooth hf hc)) : Cartesian n × ℝ → ℂ) =ᵐ[volume]
      fun w => f (wallPoint p w) := fromSmooth_trace_eval_ae hf hc p hp
  have hr : (⇑(traceLinear p (fromSmooth hf hc)) : Cartesian n × ℝ → ℂ)
      =ᵐ[volume.restrict (wallCell label p a)] fun w => f (wallPoint p w) :=
    ae_mono Measure.restrict_le_self h
  exact hr.mono (fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)

theorem cell_lower_of_core {label : ℝ → κ} (hl : Measurable label)
    (a : Fin (n+2) → κ) (c m : ℝ) (σ : Configuration (n+2))
    (h : ∀ q ∈ antisymCore (n+2),
      m * bulkSquare label a (stateLinear (n+2) (q σ)) ≤ cellForm label a c (q σ))
    {u : Configuration (n+2) → D n} (hu : (fun τ => (u τ).val.1) ∈ antisymmetric) :
    m * bulkSquare label a (stateLinear (n+2) (u σ)) ≤ cellForm label a c (u σ) := by
  let S : Set (Configuration (n+2) → D n) := {q |
    m * bulkSquare label a (stateLinear (n+2) (q σ)) ≤ cellForm label a c (q σ)}
  have hcS : IsClosed S := by
    unfold S
    exact isClosed_le
      (continuous_const.mul ((bulkSquare_continuous hl a).comp
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_apply σ)))))
      ((cellForm_continuous hl a c).comp (continuous_apply σ))
  exact (closure_minimal h hcS) (graph_mem_closure hu)

end MaYang.CanonicalCellPartition
