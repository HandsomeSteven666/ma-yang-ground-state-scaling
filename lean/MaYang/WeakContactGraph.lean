import MaYang.WeakContactDomain

/-! The relative weak derivative graph is closed in the product L²
topology, by continuity of all its compact-test identities. -/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MaYang.WeakContact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section Pairing
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [CompleteSpace H] in
private theorem l2_energy (u : (Lp H 2 μ)) : ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

noncomputable def testPairing {k : X → ℝ} (hk : MemLp k 2 μ) : (Lp H 2 μ) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ x, k x • u x ∂μ
      map_add' := fun u v => by
        rw [integral_congr_ae ((Lp.coeFn_add u v).mono (fun x hx => congrArg (k x • ·) hx))]
        simp_rw [Pi.add_apply, smul_add]
        exact integral_add (kernel_pairing_integrable hk (Lp.memLp u)) (kernel_pairing_integrable hk (Lp.memLp v))
      map_smul' := fun r u => by
        rw [integral_congr_ae ((Lp.coeFn_smul r u).mono (fun x hx => congrArg (k x • ·) hx))]
        simp_rw [Pi.smul_apply, smul_comm (k _) r, integral_smul, RingHom.id_apply] }
    (Real.sqrt (∫ x, k x^2 ∂μ))
    (fun u => by
      have hk' : 0 ≤ ∫ x, k x^2 ∂μ := integral_nonneg (fun x => sq_nonneg (k x))
      have h := kernel_pairing_sq hk (Lp.memLp u)
      rw [← l2_energy u] at h
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      change ‖∫ x, k x • u x ∂μ‖^2 ≤ (Real.sqrt (∫ x, k x^2 ∂μ) * ‖u‖)^2
      rwa [mul_pow,Real.sq_sqrt hk'])

omit [CompleteSpace H] in
theorem testPairing_apply {k : X → ℝ} (hk : MemLp k 2 μ) (u : (Lp H 2 μ)) :
    testPairing hk u = ∫ x, k x • u x ∂μ := rfl

end Pairing

local notation "Ltwo" => Lp H 2 (volume : Measure ℝ)

private structure CompactTest where
  f : ℝ → ℝ
  d : ℝ → ℝ
  hd : ∀ x, HasDerivAt f (d x) x
  hc : Continuous d
  hcs : HasCompactSupport f

private theorem cs_memLp {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 volume := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  have hs : HasCompactSupport (fun x : ℝ => f x^2) := by
    apply hc.mono'
    intro x hx
    apply subset_closure
    by_contra h
    exact hx (by simp [not_not.mp h])
  exact (hf.pow 2).integrable_of_hasCompactSupport hs

private theorem CompactTest.memF (t : CompactTest) : MemLp t.f 2 volume :=
  cs_memLp (continuous_iff_continuousAt.mpr (fun x => (t.hd x).continuousAt)) t.hcs

private theorem CompactTest.memD (t : CompactTest) : MemLp t.d 2 volume := by
  apply cs_memLp t.hc
  have h : t.d = deriv t.f := funext fun x => (t.hd x).deriv.symm
  exact h ▸ t.hcs.mono' support_deriv_subset

theorem weak_derivative_graph_closed :
    IsClosed {p : Ltwo × Ltwo | IsWeakDerivative (⇑p.1) (⇑p.2)} := by
  let S : CompactTest → Set (Ltwo × Ltwo) := fun t =>
    {p | testPairing t.memF p.2 + testPairing t.memD p.1 = 0}
  have hS (t : CompactTest) : IsClosed (S t) :=
    isClosed_eq (((testPairing t.memF).continuous.comp continuous_snd).add
      ((testPairing t.memD).continuous.comp continuous_fst)) continuous_const
  convert isClosed_iInter hS using 1
  ext p
  simp only [mem_setOf_eq, mem_iInter, S, testPairing_apply]
  exact ⟨fun h t => h t.f t.d t.hd t.hc t.hcs, fun h f d hd hc hs => h ⟨f,d,hd,hc,hs⟩⟩

end MaYang.WeakContact
