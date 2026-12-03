import MaYang.RepulsiveLimit

/-! A physical exchange of equal-spin labels annihilates its exact
Cartesian coincidence trace on the weak graph. -/

open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace MaYang.SameSpinTrace
open ManyBodyCoordinates CartesianWeak CartesianWeakGraph WeakContact SpectatorProjection
open CartesianContactSum CartesianTraceLinear PhysicalSpin PhysicalLadderEnergy
open FermionicSector GatedRayleigh SlaterCutoff

private theorem traceAtScale_odd_bound {l : ℝ} (hl : 0 < l) {u g : ℝ → ℂ}
    (hu : (fun r => u (-r)) =ᵐ[volume] fun r => -u r) (hg : MemLp g 2 volume) :
    ‖traceAtScale l u g‖^2 ≤ (1/l) * ((∫ r, ‖g r‖^2) / 4) := by
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hb : (∫ r, evenKernel l r • u (-r)) = ∫ r, evenKernel l r • u r := by
    rw [← hn.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun r => evenKernel l r • u r)]
    simp [evenKernel]
  have hc : (∫ r, evenKernel l r • u (-r)) = -(∫ r, evenKernel l r • u r) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hu] with r hr
    change u (-r) = -u r at hr
    change evenKernel l r • u (-r) = -(evenKernel l r • u r)
    rw [hr, smul_neg]
  have hz : (∫ r, evenKernel l r • u r) = 0 := by
    have h := hc.symm.trans hb
    linear_combination -(1/2:ℂ) * h
  have hG := kernel_pairing_sq (odd_memLp hl) hg
  rw [odd_mass hl] at hG
  rw [traceAtScale,hz,smul_zero,zero_sub,norm_smul,norm_neg,mul_pow,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  exact (mul_le_mul_of_nonneg_left hG (sq_nonneg (1/2 : ℝ))).trans (by ring_nf; exact le_rfl)

theorem cartesian_trace_odd_zero {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    {u g : Cartesian (n+2) → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : IsDirectionalWeak (relativeDirection i j) u g)
    (ho : ∀ᵐ w : Cartesian n × ℝ ∂volume,
      (fun r : ℝ => u ((toRelative i j).symm (w,-r))) =ᵐ[volume]
        fun r => -u ((toRelative i j).symm (w,r))) :
    cartesianTrace i j u g =ᵐ[volume] 0 := by
  let G := g ∘ (toRelative i j).symm
  have hG : MemLp G 2 ((volume : Measure (Cartesian n × ℝ)).prod volume) :=
    hg.comp_measurePreserving (fromRelative_volume i j)
  have hG' := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have hs (k : ℕ) : cartesianTrace i j u g =ᵐ[volume]
      fiberTrace (radius k) (u ∘ (toRelative i j).symm) G :=
    cartesian_fiberTrace_scale_ae i j zero_lt_one (radius_pos k) hu hg hw
  have hsa := ae_all_iff.mpr hs
  filter_upwards [hsa,ho,hG'.prod_right_ae,hG.aestronglyMeasurable.prodMk_left]
    with w hscale hodd hGi hGm
  have hmem : MemLp (fun r => G (w,r)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hGm).2 hGi
  have hineq (k : ℕ) : ‖cartesianTrace i j u g w‖^2 ≤
      (radius k)⁻¹ * ((∫ r, ‖G (w,r)‖^2) / 4) := by
    rw [hscale k, fiberTrace]
    simpa only [Function.comp_apply,one_div] using
      traceAtScale_odd_bound (radius_pos k) hodd hmem
  have hh := radius_inverse_tendsto.mul_const ((∫ r, ‖G (w,r)‖^2) / 4)
  rw [zero_mul] at hh
  have hf := ge_of_tendsto hh (Eventually.of_forall hineq)
  have hn : ‖cartesianTrace i j u g w‖ = 0 := by
    nlinarith [norm_nonneg (cartesianTrace i j u g w)]
  exact norm_eq_zero.mp hn

private theorem swap_relative_coordinates {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (w : Cartesian n × ℝ) (r : ℝ) :
    (fun a => (toRelative i j).symm (w,r) ((Equiv.swap i (i.succAbove j)).symm a)) =
      (toRelative i j).symm (w,-r) := by
  funext a
  induction a using i.succAboveCases with
  | x =>
      simp [Equiv.swap_apply_left]
      ring
  | p b =>
      induction b using j.succAboveCases with
      | x =>
          simp [Equiv.swap_apply_right]
          ring
      | p c =>
          have h₁ := Fin.succAbove_ne i (j.succAbove c)
          have h₂ : i.succAbove (j.succAbove c) ≠ i.succAbove j :=
            fun h => Fin.succAbove_ne j c (Fin.succAbove_right_injective h)
          simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private theorem comp_swap_configuration {N : ℕ} (σ : Configuration N)
    (i k : Fin N) (h : σ i = σ k) :
    σ ∘ (Equiv.swap i k).symm = σ := by
  funext a
  by_cases h₁ : a=i
  · subst a; simp [h]
  by_cases h₂ : a=k
  · subst a; simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private theorem swap_same_spin_odd {n : ℕ} {u : Configuration (n+2) → Ltwo (n+2)}
    (ha : u ∈ antisymmetric) (σ : Configuration (n+2)) (i : Fin (n+2)) (j : Fin (n+1))
    (hσ : σ i = σ (i.succAbove j)) :
    ∀ᵐ w : Cartesian n × ℝ ∂volume,
      (fun r : ℝ => u σ ((toRelative i j).symm (w,-r))) =ᵐ[volume]
        fun r => -u σ ((toRelative i j).symm (w,r)) := by
  let τ := Equiv.swap i (i.succAbove j)
  have hsign : exchangeSign τ = -1 := by
    unfold exchangeSign τ
    rw [Equiv.Perm.sign_swap (Fin.ne_succAbove i j)]
    norm_num
  have ha' : exchange τ u σ = (-1 : ℝ) • u σ := by
    rw [show exchange τ u = exchangeSign τ • u from ha τ, Pi.smul_apply, hsign]
  have hx := exchange_apply_ae τ u σ
  rw [ha',show σ ∘ τ.symm = σ from comp_swap_configuration σ i _ hσ] at hx
  have h1 := (Lp.coeFn_smul (-1 : ℝ) (u σ)).symm.trans hx
  have h2 : (fun x : Cartesian (n+2) => u σ (fun a => x (τ.symm a))) =ᵐ[volume]
      fun x => -u σ x := by
    filter_upwards [h1.symm] with x hx
    simpa only [Pi.smul_apply,neg_one_smul] using hx
  have h3 := (fromRelative_volume i j).quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with w h
  filter_upwards [h] with r hr
  change u σ (fun a => (toRelative i j).symm (w,r) (τ.symm a)) = _ at hr
  rwa [swap_relative_coordinates i j w r] at hr

theorem same_spin_cartesian_trace_zero {n : ℕ} (p : Configuration (n+2) → D n)
    (hp : states p ∈ antisymmetric) (σ : Configuration (n+2)) (i : Fin (n+2))
    (j : Fin (n+1)) (hσ : σ i = σ (i.succAbove j)) :
    cartesianTrace i j (p σ).val.1
      (fun x => (1/2:ℝ) • ((p σ).val.2.1 i x - (p σ).val.2.1 (i.succAbove j) x))
      =ᵐ[volume] 0 := by
  let u := (p σ).val.1
  let g (k : Fin (n+2)) := (p σ).val.2.1 k
  have hu := Lp.memLp u
  have hg (k : Fin (n+2)) := Lp.memLp (g k)
  apply cartesian_trace_odd_zero i j hu (((hg i).sub (hg (i.succAbove j))).const_smul _)
    (relative_from_partials i j hu hg (p σ).property.1)
  exact swap_same_spin_odd hp σ i j hσ

theorem same_spin_traceLinear_zero {n : ℕ} (p : Configuration (n+2) → D n)
    (hp : states p ∈ antisymmetric) (σ : Configuration (n+2)) (q : Pair n)
    (hq : q ∈ PairAccounting.pairIndices (Fin (n+2))) (he : σ q.1 = σ q.2) :
    traceLinear q (p σ) = 0 := by
  have hz := same_spin_cartesian_trace_zero p hp σ q.1 (secondIndex q)
    (by rw [secondIndex_spec hq]; exact he)
  rw [secondIndex_spec hq] at hz
  apply Lp.ext
  exact (traceLinear_eq_cartesian_ae q (p σ)).trans
    (hz.trans (Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian n × ℝ))).symm)

theorem penalty_opposite_spin {n : ℕ} (p : Configuration (n+2) → D n)
    (hp : states p ∈ antisymmetric) :
    RepulsivePenalty.penalty p =
      (∑ σ, ∑ q ∈ (PairAccounting.pairIndices (Fin (n+2))).filter (fun q => σ q.1 ≠ σ q.2),
        ‖traceLinear q (p σ)‖^2) / totalMass p := by
  unfold RepulsivePenalty.penalty
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases he : σ q.1 = σ q.2
  · simp [he,same_spin_traceLinear_zero p hp σ q hq he]
  · simp [he]

end MaYang.SameSpinTrace
