import MaYang.MollifierCutoff
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! Compact approximant families in the original trapped L² topology. -/
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace MaYang.TrappedCompact
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear
open PhysicalMollifier MollifierLtwo MollifierError MollifierEquicont MollifierCutoff
variable {N : ℕ}

theorem box_compact (N : ℕ) (A : ℝ) : IsCompact (box N A) := by
  convert isCompact_closedBall (0 : Cartesian N) A using 1
  ext x
  simp [box, Metric.mem_closedBall, dist_eq_norm]

abbrev BoxMap (N : ℕ) (A : ℝ) := BoundedContinuousFunction ↥(box N A) ℂ

private theorem box_measurable (N : ℕ) (A : ℝ) : MeasurableSet (box N A) :=
  (box_compact N A).measurableSet

noncomputable def zeroExtend {A : ℝ} (f : BoxMap N A) : Cartesian N → ℂ :=
  Function.extend (Subtype.val : box N A → Cartesian N) f 0

theorem zeroExtend_inside {A : ℝ} (f : BoxMap N A) (x : box N A) :
    zeroExtend f x = f x :=
  Subtype.val_injective.extend_apply f 0 x

theorem zeroExtend_outside {A : ℝ} (f : BoxMap N A) (x : Cartesian N)
    (hx : x ∉ box N A) : zeroExtend f x = 0 := by
  unfold zeroExtend
  apply Function.extend_apply'
  rintro ⟨y,hy⟩
  exact hx (hy ▸ y.property)

private theorem zeroExtend_memLp {A : ℝ} (f : BoxMap N A) :
    MemLp (zeroExtend f) 2 volume := by
  have hm : AEStronglyMeasurable (zeroExtend f) volume :=
    ((MeasurableEmbedding.subtype_coe (box_measurable N A)).measurable_extend
      f.continuous.measurable measurable_const).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  have hi : Integrable ((box N A).indicator (fun _ => ‖f‖^2)) volume :=
    (integrable_indicator_iff (box_measurable N A)).2
      (integrableOn_const.2 (Or.inr (box_compact N A).measure_lt_top))
  apply hi.mono' (hm.norm.pow 2)
  filter_upwards with x
  change ‖‖zeroExtend f x‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ box N A
  · rw [indicator_of_mem hx, zeroExtend_inside f ⟨x,hx⟩]
    exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm ⟨x,hx⟩) 2
  · simp [hx,zeroExtend_outside f x hx]

noncomputable def boxLp {A : ℝ} (f : BoxMap N A) : Ltwo N :=
  (zeroExtend_memLp f).toLp _

theorem boxLp_ae {A : ℝ} (f : BoxMap N A) :
    (⇑(boxLp f) : Cartesian N → ℂ) =ᵐ[volume] zeroExtend f :=
  (zeroExtend_memLp f).coeFn_toLp

theorem boxLp_sq_dist {A : ℝ} (f g : BoxMap N A) :
    ‖boxLp f-boxLp g‖^2 ≤
      (volume (box N A)).toReal * (dist f g)^2 := by
  let K := box N A
  let D := dist f g
  have hm := box_measurable N A
  have hi : Integrable (K.indicator (fun _ => D^2)) volume :=
    (integrable_indicator_iff hm).2
      (integrableOn_const.2 (Or.inr (box_compact N A).measure_lt_top))
  rw [norm_sq_integral]
  calc
    _ ≤ ∫ x, K.indicator (fun _ => D^2) x := by
      apply integral_mono_ae ((Lp.memLp (boxLp f-boxLp g)).integrable_norm_pow (by norm_num)) hi
      filter_upwards [Lp.coeFn_sub (boxLp f) (boxLp g),boxLp_ae f,boxLp_ae g] with x h0 h1 h2
      rw [h0]
      change ‖boxLp f x - boxLp g x‖^2 ≤ _
      rw [h1,h2]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx,zeroExtend_inside f ⟨x,hx⟩,zeroExtend_inside g ⟨x,hx⟩]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by dsimp only [D]; simpa only [dist_eq_norm] using
            (BoundedContinuousFunction.dist_coe_le_dist (f:=f) (g:=g) ⟨x,hx⟩)) 2
      · simp [hx,zeroExtend_outside f x hx,zeroExtend_outside g x hx]
    _ = _ := by
      rw [integral_indicator hm,integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
      rfl

theorem continuous_boxLp (N : ℕ) (A : ℝ) : Continuous (boxLp (N:=N) (A:=A)) := by
  let B := (volume (box N A)).toReal
  have h (f g : BoxMap N A) : dist (boxLp f) (boxLp g) ≤ Real.sqrt B * dist f g := by
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
    exact boxLp_sq_dist f g
  have hL : LipschitzWith ⟨Real.sqrt B, Real.sqrt_nonneg _⟩ (boxLp (N:=N) (A:=A)) :=
    LipschitzWith.of_dist_le_mul h
  exact hL.continuous

noncomputable def restrictSmooth (R A : ℝ) (hR : R ≠ 0) (u : Ltwo N) :
    BoxMap N (A+2*R) := by
  letI : CompactSpace (box N (A+2*R)) := isCompact_iff_compactSpace.1 (box_compact N _)
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun x : ↥(box N (A+2*R)) => smooth R (cutoff A u) x.val,
      (smooth_contDiff hR (Lp.memLp (cutoff A u))).continuous.comp continuous_subtype_val⟩

theorem boxLp_restrictSmooth {R A : ℝ} (hR : 0 < R) (u : Ltwo N) :
    boxLp (restrictSmooth R A hR.ne' u) = smoothCLM N hR.ne' (cutoff A u) := by
  apply Lp.ext
  filter_upwards [boxLp_ae (restrictSmooth R A hR.ne' u), smoothLp_ae hR.ne' (cutoff A u)]
    with x h1 h2
  change boxLp (restrictSmooth R A hR.ne' u) x = smoothLp N hR.ne' (cutoff A u) x
  rw [h1,h2]
  by_cases hx : x ∈ box N (A+2*R)
  · exact zeroExtend_inside _ ⟨x,hx⟩
  · rw [zeroExtend_outside _ x hx,smooth_cutoff_zero hR u x (lt_of_not_ge hx)]

theorem compact_smoothed_cutoffs {R A M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ K : Set (Ltwo N), IsCompact K ∧
      ∀ u : Ltwo N, ‖u‖ ≤ M → smoothCLM N hR.ne' (cutoff A u) ∈ K := by
  let T := box N (A+2*R)
  letI : CompactSpace T := isCompact_iff_compactSpace.1 (box_compact N _)
  let F := restrictSmooth (N:=N) R A hR.ne'
  let S : Set (BoxMap N (A+2*R)) := F '' {u | ‖u‖ ≤ M}
  obtain ⟨B,L,hB,hL,h1,h2⟩ := smooth_uniform_control (N:=N) hR.ne'
  have hbound {u : Ltwo N} (hu : ‖u‖ ≤ M) : ‖cutoff A u‖ ≤ M :=
    (cutoff_norm_le A u).trans hu
  have hs : IsCompact (Metric.closedBall (0 : ℂ) (B*M)) := isCompact_closedBall _ _
  have hRange : ∀ f : BoxMap N (A+2*R), ∀ x, f ∈ S →
      f x ∈ Metric.closedBall (0 : ℂ) (B*M) := by
    rintro f x ⟨u,hu,rfl⟩
    rw [Metric.mem_closedBall,dist_eq_norm,sub_zero]
    exact (h1 (cutoff A u) x).trans (mul_le_mul_of_nonneg_left (hbound hu) hB)
  have hEq : Equicontinuous ((↑) : S → T → ℂ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro e he
    let c := L*M+1
    have hc : 0 < c := by dsimp [c]; positivity
    refine ⟨e/c,div_pos he hc,?_⟩
    intro y hy f
    obtain ⟨u,hu,huF⟩ := f.property
    rw [← huF]
    change dist (smooth R (cutoff A u) x) (smooth R (cutoff A u) y) < e
    rw [dist_eq_norm]
    refine (h2 (cutoff A u) y x).trans_lt ?_
    have hxy : ‖(x : Cartesian N)-(y : Cartesian N)‖ = dist y x := by
      rw [dist_comm,Subtype.dist_eq,dist_eq_norm]
    rw [hxy]
    have hL' : L * ‖cutoff A u‖ ≤ c := by
      have H := mul_le_mul_of_nonneg_left (hbound hu) hL
      dsimp [c]
      linarith
    exact ((mul_le_mul_of_nonneg_right hL' dist_nonneg).trans_lt
      (mul_lt_mul_of_pos_left hy hc)).trans_eq (by field_simp)
  have hcompact := BoundedContinuousFunction.arzela_ascoli _ hs S hRange hEq
  refine ⟨boxLp '' closure S,hcompact.image (continuous_boxLp N _),?_⟩
  intro u hu
  exact ⟨F u,subset_closure ⟨u,hu,rfl⟩, boxLp_restrictSmooth hR u⟩


/-- Rellich compactness for the actual Cartesian trapped state component. -/
theorem trapped_states_totallyBounded (N : ℕ) {M D T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) :
    TotallyBounded {u : Ltwo N | ∃ p : trappedSubmodule N, p.val.1 = u ∧
      ‖u‖ ≤ M ∧ (∑ i, ‖p.val.2.1 i‖^2) ≤ D ∧ (∑ i, ‖p.val.2.2 i‖^2) ≤ T} := by
  rw [Metric.totallyBounded_iff]
  intro e he
  let d := Real.sqrt ((N : ℝ)*D)
  let t := Real.sqrt T
  let R := e/(12*(d+1))
  let A := 6*(t+1)/e
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hdR : 2*R*d ≤ e/6 := by
    dsimp only [R]
    have h : d/(d+1) ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
    calc
      _ = (e/6)*(d/(d+1)) := by field_simp; ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ e/6)
  have htA : t/A ≤ e/6 := by
    dsimp only [A]
    have h : t/(t+1) ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
    calc
      _ = (e/6)*(t/(t+1)) := by field_simp; ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ e/6)
  obtain ⟨K,hK,hmem⟩ := compact_smoothed_cutoffs (N:=N) (A:=A) hR hM
  obtain ⟨F,_,hF,hcover⟩ := hK.finite_cover_balls (show 0 < e/3 by positivity)
  refine ⟨F,hF,?_⟩
  rintro u ⟨p,rfl,hu,huD,huT⟩
  let v := smoothCLM N hR.ne' (cutoff A p.val.1)
  have hav : dist p.val.1 v ≤ e/3 := by
    rw [dist_eq_norm]
    refine (smooth_cutoff_approx hR hA p).trans ?_
    have h₁ : Real.sqrt (((N:ℝ)*(2*R)^2)* ∑ i, ‖p.val.2.1 i‖^2) ≤ 2*R*d := by
      have H := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left huD (by positivity :
        0 ≤ (N:ℝ)*(2*R)^2))
      convert H using 1
      rw [show ((N:ℝ)*(2*R)^2)*D = (2*R)^2*((N:ℝ)*D) by ring,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ 2*R)]
    have h₂ : Real.sqrt ((∑ i, ‖p.val.2.2 i‖^2)/A^2) ≤ t/A := by
      have H := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right huT (sq_nonneg A))
      convert H using 1
      rw [Real.sqrt_div hT,Real.sqrt_sq hA.le]
    linarith
  obtain ⟨y,hy,hyv⟩ := mem_iUnion₂.mp (hcover (hmem p.val.1 hu))
  refine mem_iUnion₂.mpr ⟨y,hy,?_⟩
  have hdist : dist v y < e/3 := hyv
  show dist p.val.1 y < e
  linarith [dist_triangle p.val.1 v y]


/-- Uniform trapped energy forces a strongly convergent state subsequence. -/
theorem trapped_state_subseq {M D T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (p : ℕ → trappedSubmodule N) (hm : ∀ n, ‖(p n).val.1‖ ≤ M)
    (hd : ∀ n, (∑ i, ‖(p n).val.2.1 i‖^2) ≤ D)
    (ht : ∀ n, (∑ i, ‖(p n).val.2.2 i‖^2) ≤ T) :
    ∃ u : Ltwo N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (p (φ n)).val.1) atTop (𝓝 u) := by
  let K := {u : Ltwo N | ∃ a : trappedSubmodule N, a.val.1 = u ∧
      ‖u‖ ≤ M ∧ (∑ i, ‖a.val.2.1 i‖^2) ≤ D ∧ (∑ i, ‖a.val.2.2 i‖^2) ≤ T}
  have hk : TotallyBounded K := trapped_states_totallyBounded N hM hT
  have hh : IsCompact (closure K) :=
    isCompact_of_totallyBounded_isClosed hk.closure isClosed_closure
  have H (n : ℕ) : (p n).val.1 ∈ closure K :=
    subset_closure ⟨p n,rfl,hm n,hd n,ht n⟩
  obtain ⟨u,_,φ,hφ,hl⟩ := hh.tendsto_subseq H
  exact ⟨u,φ,hφ,hl⟩


/-- For a finite spin index, one subsequence converges strongly in all
components simultaneously, in the finite product L² topology. -/
theorem trapped_spin_subseq {σ : Type*} [Fintype σ] {M D T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (p : ℕ → σ → trappedSubmodule N)
    (hm : ∀ n a, ‖(p n a).val.1‖ ≤ M)
    (hd : ∀ n a, (∑ i, ‖(p n a).val.2.1 i‖^2) ≤ D)
    (ht : ∀ n a, (∑ i, ‖(p n a).val.2.2 i‖^2) ≤ T) :
    ∃ u : σ → Ltwo N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n a => (p (φ n) a).val.1) atTop (𝓝 u) := by
  let K := {u : Ltwo N | ∃ a : trappedSubmodule N, a.val.1 = u ∧
      ‖u‖ ≤ M ∧ (∑ i, ‖a.val.2.1 i‖^2) ≤ D ∧ (∑ i, ‖a.val.2.2 i‖^2) ≤ T}
  have hk : TotallyBounded K := trapped_states_totallyBounded N hM hT
  have hh : IsCompact (closure K) :=
    isCompact_of_totallyBounded_isClosed hk.closure isClosed_closure
  have hP : IsCompact ((univ : Set σ).pi (fun _ => closure K)) :=
    isCompact_univ_pi (fun _ => hh)
  let f := fun n a => (p n a).val.1
  have H (n : ℕ) : f n ∈ (univ : Set σ).pi (fun _ => closure K) := by
    intro a _
    exact subset_closure ⟨p n a,rfl,hm n a,hd n a,ht n a⟩
  obtain ⟨u,_,φ,hφ,hl⟩ := hP.tendsto_subseq H
  exact ⟨u,φ,hφ,hl⟩

end MaYang.TrappedCompact
