import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Normed.Module.Convex

/-! A direct nested-tail alternative to sequential weak compactness. -/
open Set Filter
open scoped Topology
namespace MaYang.HilbertConvexTail

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem exists_mem_nested {C : ℕ → Set H} (hclose : ∀ n, IsClosed (C n))
    (hconv : ∀ n, Convex ℝ (C n)) (hanti : Antitone C) {B : ℝ}
    (hex : ∀ n, ∃ x ∈ C n, ‖x‖ ≤ B) : ∃ x, ∀ n, x ∈ C n := by
  classical
  have hmin (n : ℕ) : ∃ v ∈ C n, ∀ w ∈ C n, ‖v‖ ≤ ‖w‖ := by
    obtain ⟨x,hx,_⟩ := hex n
    obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex
      ⟨x,hx⟩ (hclose n).isComplete (hconv n) (0:H)
    refine ⟨v,hv,?_⟩
    intro w hw
    simpa only [zero_sub,norm_neg] using he.le.trans
      (ciInf_le (f:=fun z : C n => ‖(0:H)-z‖)
        ⟨0,Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ ⟨w,hw⟩)
  choose v hv hminv using hmin
  let s := fun n => ‖v n‖^2
  have hs : Monotone s := by
    intro n m h
    exact pow_le_pow_left₀ (norm_nonneg _) (hminv n (v m) (hanti h (hv m))) 2
  have hb : BddAbove (range s) := by
    refine ⟨B^2,?_⟩
    rintro z ⟨n,rfl⟩
    obtain ⟨x,hx,hxB⟩ := hex n
    exact pow_le_pow_left₀ (norm_nonneg _) ((hminv n x hx).trans hxB) 2
  let L := ⨆ n, s n
  have hsL (n : ℕ) : s n ≤ L := le_ciSup hb n
  have ht : Tendsto s atTop (𝓝 L) := tendsto_atTop_ciSup hs hb
  have hcloseSq {n m : ℕ} (h : n ≤ m) :
      ‖v n - v m‖^2 ≤ 2*(s m-s n) := by
    have hm : v m ∈ C n := hanti h (hv m)
    have hmid : (1/2:ℝ) • (v n+v m) ∈ C n := by
      rw [smul_add]
      exact hconv n (hv n) hm (by norm_num) (by norm_num) (by norm_num)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hminv n _ hmid) 2
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ (1/2:ℝ) by norm_num),mul_pow] at h2
    have hpar := parallelogram_law_with_norm ℝ (v n) (v m)
    dsimp only [s]
    linarith
  have hc : CauchySeq v := by
    apply cauchySeq_iff_le_tendsto_0.2
    refine ⟨fun n => Real.sqrt (2*(L-s n)),fun _ => Real.sqrt_nonneg _,?_,?_⟩
    · intro n m N hn hm
      have hN : 0 ≤ 2*(L-s N) := by linarith [hsL N]
      rw [dist_eq_norm]
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      rw [Real.sq_sqrt hN]
      rcases le_total n m with he | he
      · exact (hcloseSq he).trans (by linarith [hs hn,hsL m])
      · rw [norm_sub_rev]
        exact (hcloseSq he).trans (by linarith [hs hm,hsL n])
    · have HH : Tendsto (fun n => 2*(L-s n)) atTop (𝓝 (2*(L-L))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub ht)
      simpa only [sub_self,mul_zero,Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp HH)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,?_⟩
  intro n
  exact (hclose n).mem_of_tendsto hx
    (eventually_atTop.2 ⟨n,fun _ hm => hanti hm (hv _)⟩)

def closedTail (x : ℕ → H) (n : ℕ) : Set H :=
  closure (convexHull ℝ (x '' Ici n))

omit [CompleteSpace H] in
theorem tail_mem (x : ℕ → H) {n m : ℕ} (h : n ≤ m) :
    x m ∈ closedTail x n :=
  subset_closure (subset_convexHull ℝ _ ⟨m,h,rfl⟩)

omit [CompleteSpace H] in
theorem closedTail_subset {x : ℕ → H} {n : ℕ} {K : Set H}
    (hc : IsClosed K) (hv : Convex ℝ K) (h : ∀ m ≥ n, x m ∈ K) :
    closedTail x n ⊆ K := by
  apply closure_minimal _ hc
  apply convexHull_min _ hv
  rintro _ ⟨m,hm,rfl⟩
  exact h m hm

theorem exists_common_closedTail (x : ℕ → H) {B : ℝ}
    (hb : ∀ n, ‖x n‖ ≤ B) :
    ∃ z, ∀ n, z ∈ closedTail x n := by
  apply exists_mem_nested (C:=closedTail x) (fun _ => isClosed_closure)
    (fun _ => (convex_convexHull ℝ _).closure) _
    (fun n => ⟨x n,tail_mem x le_rfl,hb n⟩)
  intro n m h
  exact closure_mono (convexHull_mono (image_mono (Ici_subset_Ici.2 h)))


omit [CompleteSpace H] in
/-- A common tail point retains any continuous convex-sublevel upper
bound that has a convergent majorizing sequence on the original terms. -/
theorem upper_of_mem_all_tail {x : ℕ → H} {z : H}
    (hz : ∀ n, z ∈ closedTail x n) {f : H → ℝ} (hf : Continuous f)
    (hconv : ∀ c : ℝ, Convex ℝ {u | f u ≤ c}) {b : ℕ → ℝ} {L : ℝ}
    (hb : Tendsto b atTop (𝓝 L)) (hfx : ∀ n, f (x n) ≤ b n) :
    f z ≤ L := by
  by_contra! h
  let c := (L+f z)/2
  have hc₁ : L < c := by dsimp [c]; linarith
  have hc₂ : c < f z := by dsimp [c]; linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hb.eventually (Iio_mem_nhds hc₁))
  have hh : z ∈ {u | f u ≤ c} :=
    closedTail_subset (isClosed_le hf continuous_const) (hconv c)
      (fun m hm => (hfx m).trans (hM m hm).le) (hz M)
  exact (not_le_of_gt hc₂) hh


omit [CompleteSpace H] in
theorem image_of_mem_all_tail {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℕ → H} {z : H} (hz : ∀ n, z ∈ closedTail x n)
    (P : H →L[ℝ] V) {u : V} (hP : Tendsto (fun n => P (x n)) atTop (𝓝 u)) :
    P z = u := by
  have hT : Tendsto (fun n => ‖P (x n)-u‖) atTop (𝓝 0) := by
    simpa using (hP.sub_const u).norm
  have hN : ‖P z-u‖ ≤ 0 :=
    upper_of_mem_all_tail hz (P.continuous.sub continuous_const).norm
      (fun c => by
        have hc := (convex_closedBall u c).linear_preimage P.toLinearMap
        convert hc using 1
        ext v
        change ‖P v-u‖ ≤ c ↔ dist (P v) u ≤ c
        rw [dist_eq_norm])
      hT (fun _ => le_rfl)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hN)

end MaYang.HilbertConvexTail
