import MaYang.ModulusGraph

/-! Contact energy does not change at the genuine signed-modulus graph limit. -/
open Filter MeasureTheory
open scoped ContDiff Topology BigOperators
namespace MaYang.ModulusEnergy
open ManyBodyCoordinates PhysicalSpin RegularizedModulus ModulusBulk ModulusKinetic
 ModulusGraph SmoothTrappedTrial CartesianWeakGraph CartesianFormComplete TrappedGraphLinear
 CartesianContactSum CartesianTraceLinear

variable {n : ℕ}

theorem traceLinear_norm_le {p : Pair n} (hp : p ∈ PairAccounting.pairIndices (Fin (n+2)))
    (u : trappedSubmodule (n+2)) : ‖traceLinear p u‖ ≤ ‖u‖ := by
  let d : Ltwo (n+2) := (1/2:ℝ) • (u.val.2.1 p.1 - u.val.2.1 p.2)
  have he : mass (fun x => (1/2:ℝ) • (u.val.2.1 p.1 x - u.val.2.1 p.2 x)) = ‖d‖^2 := by
    rw [← mass_lp d]
    unfold mass
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (1/2:ℝ) (u.val.2.1 p.1 - u.val.2.1 p.2),
      Lp.coeFn_sub (u.val.2.1 p.1) (u.val.2.1 p.2)] with x h₁ h₂
    rw [show d x = (1/2:ℝ) • (u.val.2.1 p.1 - u.val.2.1 p.2) x from h₁]
    rw [h₂]
    rfl
  have hh := pairContact_bound (Lp.memLp u.val.1) (fun i => Lp.memLp (u.val.2.1 i))
    u.property.1 (l := 1) one_pos hp
  rw [← traceLinear_norm_sq p u,he,mass_lp] at hh
  have hu₀ : ‖u.val.1‖ ≤ ‖u‖ := norm_fst_le u.val
  have hu₁ (i : Fin (n+2)) : ‖u.val.2.1 i‖ ≤ ‖u‖ :=
    ((norm_le_pi_norm u.val.2.1 i).trans (norm_fst_le u.val.2)).trans (norm_snd_le u.val)
  have hd : ‖d‖ ≤ ‖u‖ := by
    unfold d
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    linarith [norm_sub_le (u.val.2.1 p.1) (u.val.2.1 p.2), hu₁ p.1, hu₁ p.2]
  have H : ‖traceLinear p u‖^2 ≤ ‖u‖^2 := by
    nlinarith only [hh,pow_le_pow_left₀ (norm_nonneg _) hd 2,
      pow_le_pow_left₀ (norm_nonneg _) hu₀ 2]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H

theorem traceLinear_continuous {p : Pair n} (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    Continuous (traceLinear p) := by
  exact ((traceLinear p).mkContinuous 1 (fun u => by simpa using traceLinear_norm_le hp u)).continuous

variable {Φ : Configuration (n+2) → Cartesian (n+2) → ℝ}
  {f : Configuration (n+2) → Cartesian (n+2) → ℂ}

theorem graph_limit_contact_norm_sq {a δ : ℕ → ℝ} {q : trappedSubmodule (n+2)}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0))
    (hd : ∀ k, 0 < δ k) (htd : Tendsto δ atTop (𝓝 0))
    (σ : Configuration (n+2)) (hΦ : Continuous (Φ σ))
    (hf : SpinSmoothDensity.pointAntisym f)
    (hc : ContDiff ℝ 1 (f σ)) (hs : HasCompactSupport (f σ))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j)
    (hQ : Tendsto (fun k => fromSmooth (packet_contDiff (ha k) (hd k) σ hΦ hc hnodes)
      (packet_compact (a k) (hd k).le σ hs)) atTop (𝓝 q))
    (p : Pair n) (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    ‖traceLinear p q‖^2 = ‖traceLinear p (fromSmooth hc hs)‖^2 := by
  have h1 := ((traceLinear_continuous hp).continuousAt.tendsto.comp hQ).norm.pow 2
  have h2 := ModulusContact.physical_trace_energy_tendsto ha hta hd htd σ hΦ hf hc hs hnodes p hp
  dsimp only at h2
  simp_rw [← lp_norm_sq_eq_integral] at h2
  exact tendsto_nhds_unique h1 h2


set_option maxHeartbeats 1200000 in
/-- Taking the nodal-seed signed modulus does not increase the original
contact-interaction form, including at attractive (negative) coupling. -/
theorem exists_graph_signed_modulus_energy_le {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0))
    (hd : ∀ k, 0 < δ k) (htd : Tendsto δ atTop (𝓝 0))
    (σ : Configuration (n+2)) (hΦ : Continuous (Φ σ))
    (hf : SpinSmoothDensity.pointAntisym f)
    (hc : ContDiff ℝ 1 (f σ)) (hs : HasCompactSupport (f σ))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j) :
    ∃ q : trappedSubmodule (n+2),
      (⇑(stateLinear (n+2) q) =ᵐ[volume] signedLimit Φ f σ) ∧
      mass q.val.1 = mass (fromSmooth hc hs).val.1 ∧
      contacts q.val.1 (fun i => ⇑(q.val.2.1 i)) =
        contacts (fromSmooth hc hs).val.1 (fun i => ⇑((fromSmooth hc hs).val.2.1 i)) ∧
      ∀ c : ℝ, form c q.val.1 (fun i => ⇑(q.val.2.1 i)) ≤
        form c (fromSmooth hc hs).val.1 (fun i => ⇑((fromSmooth hc hs).val.2.1 i)) := by
  obtain ⟨q,hQ,hM,hG,_⟩ := signed_modulus_exists_graph_limit ha hta hd htd σ hΦ hc hs hf hnodes
  obtain ⟨hm,hv,hk⟩ := graph_limit_mass_trap_kinetic σ hc hs hnodes hM hG
  have hC : contacts q.val.1 (fun i => ⇑(q.val.2.1 i)) =
      contacts (fromSmooth hc hs).val.1 (fun i => ⇑((fromSmooth hc hs).val.2.1 i)) := by
    unfold contacts
    apply Finset.sum_congr rfl
    intro p hp
    rw [← traceLinear_norm_sq p q, ← traceLinear_norm_sq p (fromSmooth hc hs)]
    exact graph_limit_contact_norm_sq ha hta hd htd σ hΦ hf hc hs hnodes hQ p hp
  refine ⟨q,hM,?_,hC,?_⟩
  · rw [mass_lp,mass_lp]
    exact hm
  · intro c
    unfold form
    rw [hC,kinetic_graph q.val,kinetic_graph (fromSmooth hc hs).val,
      trap_graph q.property,trap_graph (fromSmooth hc hs).property]
    have he : (∑ i, ‖q.val.2.2 i‖^2) = ∑ i, ‖(fromSmooth hc hs).val.2.2 i‖^2 :=
      Finset.sum_congr rfl (fun i _ => hv i)
    have hle : (∑ i, ‖q.val.2.1 i‖^2) ≤ ∑ i, ‖(fromSmooth hc hs).val.2.1 i‖^2 :=
      Finset.sum_le_sum fun i _ => hk i
    rw [he]
    linarith

end MaYang.ModulusEnergy
