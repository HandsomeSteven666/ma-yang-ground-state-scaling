import MaYang.CartesianContactSum
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The original Cartesian weak derivative equations form a closed graph
in the L² state/derivative variables. -/

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff
namespace MaYang.CartesianWeakGraph
open ManyBodyCoordinates CartesianWeak

noncomputable abbrev Ltwo (n : ℕ) := Lp ℂ 2 (volume : Measure (Cartesian n))

private structure Test (n : ℕ) where
  f : Cartesian n → ℝ
  hd : ContDiff ℝ 1 f
  hc : HasCompactSupport f

private theorem compactMemLp {n : ℕ} {f : Cartesian n → ℝ}
    (hc : Continuous f) (hs : HasCompactSupport f) : MemLp f 2 volume := by
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  apply (hc.pow 2).integrable_of_hasCompactSupport
  exact hs.comp_left (g := fun x => x^2) (by simp)

private theorem Test.memF {n : ℕ} (t : Test n) : MemLp t.f 2 volume :=
  compactMemLp t.hd.continuous t.hc

private theorem Test.memD {n : ℕ} (t : Test n) (v : Cartesian n) :
    MemLp (fun x => fderiv ℝ t.f x v) 2 volume :=
  compactMemLp ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    (t.hd.continuous_fderiv (by norm_num))) (t.hc.fderiv_apply ℝ v)

theorem directional_graph_closed {n : ℕ} (v : Cartesian n) :
    IsClosed {p : Ltwo n × Ltwo n | IsDirectionalWeak v p.1 p.2} := by
  let S : Test n → Set (Ltwo n × Ltwo n) := fun t =>
    {p | WeakContact.testPairing t.memF p.2 + WeakContact.testPairing (t.memD v) p.1 = 0}
  have hS (t : Test n) : IsClosed (S t) :=
    isClosed_eq (((WeakContact.testPairing t.memF).continuous.comp continuous_snd).add
      ((WeakContact.testPairing (t.memD v)).continuous.comp continuous_fst)) continuous_const
  convert isClosed_iInter hS using 1
  ext p
  simp only [mem_setOf_eq, mem_iInter, S, WeakContact.testPairing_apply]
  exact ⟨fun h t => h t.f t.hd t.hc, fun h f hd hc => h ⟨f,hd,hc⟩⟩

theorem partials_graph_closed (n : ℕ) :
    IsClosed {p : Ltwo n × (Fin n → Ltwo n) |
      ∀ k, IsDirectionalWeak (Pi.single k 1) p.1 (p.2 k)} := by
  let F (k : Fin n) : Ltwo n × (Fin n → Ltwo n) → Ltwo n × Ltwo n :=
    fun p => (p.1, p.2 k)
  have hF (k : Fin n) : Continuous (F k) :=
    continuous_fst.prodMk ((continuous_apply k).comp continuous_snd)
  have h (k : Fin n) := (directional_graph_closed (Pi.single k (1:ℝ))).preimage (hF k)
  convert isClosed_iInter h using 1
  ext p
  simp [F]

/-- The graph of a pointwise real multiplier is closed, including for the
unbounded coordinate weights of the physical harmonic trap. -/
theorem multiplier_graph_closed {n : ℕ} (b : Cartesian n → ℝ) :
    IsClosed {p : Ltwo n × Ltwo n | p.2 =ᵐ[volume] fun x => b x • p.1 x} := by
  apply IsSeqClosed.isClosed
  intro f p hf hlim
  have hla : Tendsto (fun k => (f k).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlim
  have hlb : Tendsto (fun k => (f k).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hlim
  have ha := tendstoInMeasure_of_tendsto_Lp hla
  have hb := tendstoInMeasure_of_tendsto_Lp hlb
  obtain ⟨i, hi, hai⟩ := ha.exists_seq_tendsto_ae
  obtain ⟨j, hj, hbj⟩ := (hb.comp hi.tendsto_atTop).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂(volume : Measure (Cartesian n)), ∀ k, (f k).2 x = b x • (f k).1 x :=
    ae_all_iff.2 hf
  change ∀ᵐ x ∂(volume : Measure (Cartesian n)), p.2 x = b x • p.1 x
  filter_upwards [hai,hbj,he] with x hx hy he'
  have hmul : Tendsto (fun k => b x • (f (i (j k))).1 x) atTop (𝓝 (b x • p.1 x)) :=
    (continuous_const_smul (b x)).continuousAt.tendsto.comp (hx.comp hj.tendsto_atTop)
  have heq : (fun k => (f (i (j k))).2 x) = (fun k => b x • (f (i (j k))).1 x) :=
    funext (fun k => he' (i (j k)))
  rw [← heq] at hmul
  exact tendsto_nhds_unique hy hmul

/-- Joint trapped Sobolev graph in the original Cartesian coordinates. -/
def trappedGraph (n : ℕ) : Set (Ltwo n × (Fin n → Ltwo n) × (Fin n → Ltwo n)) :=
  {p | (∀ k, IsDirectionalWeak (Pi.single k 1) p.1 (p.2.1 k)) ∧
       (∀ k, p.2.2 k =ᵐ[volume] fun x => x k • p.1 x)}

theorem trapped_graph_closed (n : ℕ) : IsClosed (trappedGraph n) := by
  have hpart := (partials_graph_closed n).preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd) :
      Continuous (fun p : Ltwo n × (Fin n → Ltwo n) × (Fin n → Ltwo n) => (p.1, p.2.1)))
  let F (k : Fin n) : Ltwo n × (Fin n → Ltwo n) × (Fin n → Ltwo n) → Ltwo n × Ltwo n :=
    fun p => (p.1, p.2.2 k)
  have hF (k : Fin n) : Continuous (F k) :=
    continuous_fst.prodMk ((continuous_apply k).comp (continuous_snd.comp continuous_snd))
  have ht (k : Fin n) := (multiplier_graph_closed (fun x : Cartesian n => x k)).preimage (hF k)
  convert hpart.inter (isClosed_iInter ht) using 1
  ext p
  simp [F,trappedGraph]

theorem trapped_graph_complete (n : ℕ) : CompleteSpace (trappedGraph n) :=
  (trapped_graph_closed n).completeSpace_coe

end MaYang.CartesianWeakGraph
