import MaYang.CartesianWeakGraph

/-! Sequential completeness of the original scalar shifted energy. -/

open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace MaYang.CartesianFormComplete
open ManyBodyCoordinates CartesianWeak CartesianWeakGraph CartesianContactSum

noncomputable abbrev Space (N : ℕ) :=
  Ltwo N × (Fin N → Ltwo N) × (Fin N → Ltwo N)

private theorem integral_sub_lp {N : ℕ} {a b : Ltwo N} {k : Cartesian N → ℝ}
    (hk : MemLp k 2 volume) :
    (∫ x, k x • (a-b) x) = (∫ x, k x • a x) - (∫ x, k x • b x) := by
  refine (integral_congr_ae ((Lp.coeFn_sub a b).mono (fun x hx => congrArg (k x • ·) hx))).trans ?_
  simp only [Pi.sub_apply, smul_sub]
  exact integral_sub (WeakContact.kernel_pairing_integrable hk (Lp.memLp a))
    (WeakContact.kernel_pairing_integrable hk (Lp.memLp b))

private theorem test_memLp {N : ℕ} {f : Cartesian N → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) : MemLp f 2 volume := by
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  exact (hc.pow 2).integrable_of_hasCompactSupport (hs.comp_left (g := fun x => x^2) (by simp))

theorem trapped_graph_sub {N : ℕ} {p q : Space N} (hp : p ∈ trappedGraph N)
    (hq : q ∈ trappedGraph N) : p-q ∈ trappedGraph N := by
  refine ⟨?_, ?_⟩
  · intro i φ hφ hc
    let v : Cartesian N := Pi.single i 1
    have hφm := test_memLp hφ.continuous hc
    have hdm : MemLp (fun x => fderiv ℝ φ x v) 2 volume :=
      test_memLp ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        (hφ.continuous_fderiv (by norm_num))) (hc.fderiv_apply ℝ v)
    change (∫ x, φ x • (p.2.1 i - q.2.1 i) x) +
      (∫ x, (fderiv ℝ φ x v) • (p.1-q.1) x) = 0
    rw [integral_sub_lp hφm, integral_sub_lp hdm]
    have h := congrArg₂ (· - ·) (hp.1 i φ hφ hc) (hq.1 i φ hφ hc)
    linear_combination h
  · intro i
    change (↑(p.2.2 i-q.2.2 i) : Cartesian N → ℂ) =ᵐ[volume]
      fun x => x i • (p.1-q.1) x
    filter_upwards [Lp.coeFn_sub (p.2.2 i) (q.2.2 i),
      Lp.coeFn_sub p.1 q.1, hp.2 i, hq.2 i] with x h1 h2 h3 h4
    rw [h1,h2]
    simp [h3,h4,smul_sub]

/-- The auxiliary graph variables are uniquely determined by the
underlying L² state, so graph completion adds no extra physical states. -/
theorem graph_state_injective {N : ℕ} {p q : Space N} (hp : p ∈ trappedGraph N)
    (hq : q ∈ trappedGraph N) (he : p.1 = q.1) : p = q := by
  apply Prod.ext he
  apply Prod.ext
  · funext k
    apply Lp.ext
    have hu : (⇑p.1 : Cartesian N → ℂ) =ᵐ[volume] ⇑q.1 := by rw [he]
    exact SpectatorProjection.cartesianDirectional_unique hu
      (Lp.memLp _) (Lp.memLp _) (hp.1 k) (hq.1 k)
  · funext k
    apply Lp.ext
    exact (hp.2 k).trans (by rw [he]; exact (hq.2 k).symm)

variable {n : ℕ}

theorem mass_lp (u : Ltwo (n+2)) : mass u = ‖u‖^2 := by
  have h := norm_lp_sq (Lp.memLp u)
  rwa [Lp.toLp_coeFn, eq_comm] at h

theorem kinetic_graph (p : Space (n+2)) :
    kinetic (fun k => ⇑(p.2.1 k)) = (1/2 : ℝ) * ∑ k, ‖p.2.1 k‖^2 := by
  unfold kinetic
  simp_rw [mass_lp]

theorem trap_graph {p : Space (n+2)} (hp : p ∈ trappedGraph (n+2)) :
    trap p.1 = (1/2 : ℝ) * ∑ k, ‖p.2.2 k‖^2 := by
  unfold trap
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← mass_lp (p.2.2 k)]
  exact integral_congr_ae ((hp.2 k).symm.mono (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))

noncomputable def shifted (c : ℝ) (p : Space (n+2)) : ℝ :=
  form c p.1 (fun k => ⇑(p.2.1 k)) + (shift n c + 1) * mass p.1

private theorem explicit_bounds (c : ℝ) {p : Space (n+2)} (hp : p ∈ trappedGraph (n+2)) :
    (1/4 : ℝ) * (∑ k, ‖p.2.1 k‖^2) + (1/2 : ℝ) * (∑ k, ‖p.2.2 k‖^2) + ‖p.1‖^2 ≤ shifted c p ∧
    shifted c p ≤ (3/4 : ℝ) * (∑ k, ‖p.2.1 k‖^2) + (1/2 : ℝ) * (∑ k, ‖p.2.2 k‖^2) +
      (2 * shift n c + 1) * ‖p.1‖^2 := by
  have h := shifted_form_bounds (Lp.memLp p.1) (fun i => Lp.memLp (p.2.1 i)) hp.1 c
  change _ ≤ shifted c p ∧ shifted c p ≤ _ at h
  rw [kinetic_graph, trap_graph hp, mass_lp] at h
  convert h using 1 <;> ring_nf

theorem shifted_nonneg (c : ℝ) {p : Space (n+2)} (hp : p ∈ trappedGraph (n+2)) :
    0 ≤ shifted c p := le_trans (by positivity) (explicit_bounds c hp).1

theorem norm_sq_le_shifted (c : ℝ) {p : Space (n+2)} (hp : p ∈ trappedGraph (n+2)) :
    ‖p‖^2 ≤ 4 * shifted c p := by
  have hQ := shifted_nonneg c hp
  have hL := (explicit_bounds c hp).1
  have hn₁ : 0 ≤ ∑ k, ‖p.2.1 k‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn₂ : 0 ≤ ∑ k, ‖p.2.2 k‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb (a : ℝ) (ha : 0 ≤ a) (h : a^2 ≤ 4 * shifted c p) :
      a ≤ Real.sqrt (4 * shifted c p) := (Real.le_sqrt ha (by positivity)).2 h
  have hnorm : ‖p‖ ≤ Real.sqrt (4 * shifted c p) := by
    simp only [Prod.norm_def, max_le_iff]
    refine ⟨hb _ (norm_nonneg _) (by nlinarith), ?_, ?_⟩
    · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro i
      have hi : ‖p.2.1 i‖^2 ≤ ∑ k, ‖p.2.1 k‖^2 :=
        Finset.single_le_sum (f := fun k => ‖p.2.1 k‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      exact hb _ (norm_nonneg _) (by nlinarith)
    · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro i
      have hi : ‖p.2.2 i‖^2 ≤ ∑ k, ‖p.2.2 k‖^2 :=
        Finset.single_le_sum (f := fun k => ‖p.2.2 k‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      exact hb _ (norm_nonneg _) (by nlinarith)
  calc
    _ ≤ (Real.sqrt (4 * shifted c p))^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = _ := Real.sq_sqrt (by positivity)

theorem shifted_pos_of_ne_zero (c : ℝ) {p : Space (n+2)} (hp : p ∈ trappedGraph (n+2))
    (h : p ≠ 0) : 0 < shifted c p := by
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr h
  have hb := norm_sq_le_shifted c hp
  nlinarith [sq_pos_of_pos hn]

noncomputable def upperConstant (n : ℕ) (c : ℝ) : ℝ :=
  (5/4 : ℝ) * (n+2 : ℝ) + 2 * shift n c + 1

theorem upperConstant_pos (n : ℕ) (c : ℝ) : 0 < upperConstant n c := by
  unfold upperConstant shift
  positivity

theorem shifted_le_norm_sq (c : ℝ) {p : Space (n+2)} (hp : p ∈ trappedGraph (n+2)) :
    shifted c p ≤ upperConstant n c * ‖p‖^2 := by
  have hS₁ : ∑ k, ‖p.2.1 k‖^2 ≤ (n+2 : ℝ) * ‖p‖^2 := by
    calc
      _ ≤ ∑ _k : Fin (n+2), ‖p‖^2 := Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ k).trans
          ((le_max_left _ _).trans (le_max_right _ _))) _
      _ = _ := by simp [nsmul_eq_mul]
  have hS₂ : ∑ k, ‖p.2.2 k‖^2 ≤ (n+2 : ℝ) * ‖p‖^2 := by
    calc
      _ ≤ ∑ _k : Fin (n+2), ‖p‖^2 := Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ k).trans
          ((le_max_right _ _).trans (le_max_right _ _))) _
      _ = _ := by simp [nsmul_eq_mul]
  have hM : ‖p.1‖^2 ≤ ‖p‖^2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
  have hcoef : 0 ≤ 2 * shift n c + 1 := by unfold shift; positivity
  refine (explicit_bounds c hp).2.trans ?_
  unfold upperConstant
  nlinarith only [hS₁,hS₂,mul_le_mul_of_nonneg_left hM hcoef]

/-- Any sequence Cauchy in the original shifted energy difference
converges on the graph, and its energy difference to the limit vanishes. -/
theorem shifted_cauchy_converges (c : ℝ) (f : ℕ → trappedGraph (n+2))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
      shifted c ((f i).val - (f j).val) < ε) :
    ∃ p : trappedGraph (n+2), Tendsto f atTop (𝓝 p) ∧
      Tendsto (fun i => shifted c ((f i).val - p.val)) atTop (𝓝 0) := by
  letI := trapped_graph_complete (n+2)
  have hC : CauchySeq f := Metric.cauchySeq_iff.2 (by
    intro ε hε
    obtain ⟨K,hK⟩ := hf (ε^2/4) (by positivity)
    refine ⟨K,fun i hi j hj => ?_⟩
    have h := norm_sq_le_shifted c (trapped_graph_sub (f i).property (f j).property)
    have ht := hK i hi j hj
    change dist (f i).val (f j).val < ε
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((f i).val - (f j).val)])
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨p,hp,?_⟩
  have hd : Tendsto (fun i => ‖(f i).val - p.val‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp hp)
  have hu : Tendsto (fun i => upperConstant n c * ‖(f i).val - p.val‖^2) atTop (𝓝 0) := by
    simpa using ((hd.pow 2).const_mul (upperConstant n c))
  have hm (i : ℕ) := trapped_graph_sub (f i).property p.property
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => shifted_nonneg c (hm i)) (fun i => shifted_le_norm_sq c (hm i))

/-- All spin components can be completed jointly; take the finite label
type to be the functions from particle labels to the two spin values. -/
theorem finite_component_shifted_cauchy {I : Type*} [Fintype I] (c : ℝ)
    (f : ℕ → I → trappedGraph (n+2))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
      (∑ k, shifted c ((f i k).val - (f j k).val)) < ε) :
    ∃ p : I → trappedGraph (n+2), Tendsto f atTop (𝓝 p) ∧
      Tendsto (fun i => ∑ k, shifted c ((f i k).val - (p k).val)) atTop (𝓝 0) := by
  classical
  have he (k : I) := shifted_cauchy_converges c (fun i => f i k) (by
    intro ε hε
    obtain ⟨K,hK⟩ := hf ε hε
    refine ⟨K,fun i hi j hj => ?_⟩
    exact (Finset.single_le_sum
      (f := fun a => shifted c ((f i a).val - (f j a).val))
      (fun a _ => shifted_nonneg c (trapped_graph_sub (f i a).property (f j a).property))
      (Finset.mem_univ k)).trans_lt (hK i hi j hj))
  choose p hT hQ using he
  refine ⟨p,tendsto_pi_nhds.2 hT,?_⟩
  simpa using (tendsto_finset_sum (Finset.univ : Finset I) (fun k _ => hQ k))

end MaYang.CartesianFormComplete
