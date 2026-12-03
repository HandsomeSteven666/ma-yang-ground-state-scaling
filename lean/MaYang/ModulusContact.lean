import MaYang.RegularizedModulus
import MaYang.SameSpinGateError
import MaYang.HermiteNodal

/-! The cutoffs leave the exact Cartesian contact norm unchanged in the
limit, including contacts between opposite spins. -/
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace MaYang.ModulusContact
open ManyBodyCoordinates CartesianContactSum PhysicalSpin SpectatorProjection
  TrappedGraphLinear SmoothTrappedTrial CartesianTraceLinear HermiteNodal RegularizedModulus

variable {n : ℕ}

theorem no_same_spin_collision_ae_on_unlike_wall
    (σ : Configuration (n+2)) (i : Fin (n+2)) (j : Fin (n+1))
    (h : σ i ≠ σ (i.succAbove j)) :
    ∀ᵐ w : Cartesian n × ℝ ∂volume,
      ∀ a b, a ≠ b → σ a = σ b →
        ((toRelative i j).symm (w,0)) a ≠ ((toRelative i j).symm (w,0)) b := by
  let E : Cartesian (n+1) ≃ᵐ Cartesian n × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).trans
      MeasurableEquiv.prodComm
  have hv₁ := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  have hv₂ : MeasurePreserving (Prod.swap : ℝ × Cartesian n → Cartesian n × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure (Cartesian n)))
      ((volume : Measure (Cartesian n)).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  have hv : MeasurePreserving E volume volume := hv₂.comp hv₁
  have hs (z : Cartesian (n+1)) : i.insertNth (z j) z = (toRelative i j).symm (E z,0) := by
    funext t
    refine i.succAboveCases ?_ (fun l => ?_) t
    · rw [Fin.insertNth_apply_same, fromRelative_first]
      simp [E]; rfl
    · rw [Fin.insertNth_apply_succAbove]
      refine j.succAboveCases ?_ (fun q => ?_) l
      · rw [fromRelative_second]
        simp [E]; rfl
      · rw [fromRelative_spectator]
        simp [E]; rfl
  have hh := (hv.symm E).quasiMeasurePreserving.ae
    (ae_injective_coordinates (I := Fin (n+1)))
  change ∀ᵐ w : Cartesian n × ℝ ∂volume, Function.Injective (E.symm w) at hh
  filter_upwards [hh] with w hw
  intro a b hab hσ he
  rw [← E.apply_symm_apply w, ← hs] at he
  simp only [wallLabel_eq] at he
  rcases wallLabel_collision i j _ _ (hw he) with he | he | he
  · exact hab he
  · exact h ((congrArg σ he.1).symm.trans (hσ.trans (congrArg σ he.2)))
  · exact h ((congrArg σ he.1).symm.trans (hσ.symm.trans (congrArg σ he.2)))

theorem seedSign_abs_of_ne {x : ℝ} (hx : x ≠ 0) : |SameSpinGate.seedSign x| = 1 := by
  unfold SameSpinGate.seedSign
  obtain h | h := lt_or_gt_of_ne hx
  · simp [h, not_lt.mpr h.le]
  · simp [h]

theorem packet_normSq_tendsto_at_open {Φ : Configuration (n+2) → Cartesian (n+2) → ℝ}
    {f : Configuration (n+2) → Cartesian (n+2) → ℂ} {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0)) (htδ : Tendsto δ atTop (𝓝 0))
    (σ : Configuration (n+2)) (x : Cartesian (n+2))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j)
    (hx : ∀ i j, i ≠ j → σ i = σ j → x i ≠ x j) :
    Tendsto (fun k => ‖packet Φ f (a k) (δ k) σ x‖^2) atTop (𝓝 (‖f σ x‖^2)) := by
  have hΦ : Φ σ x ≠ 0 := by
    intro h
    obtain ⟨i,j,hij,he,hx'⟩ := hnodes x h
    exact hx i j hij he hx'
  have H := (packet_tendsto (Φ := Φ) (f := f) ha hta htδ σ x hx).norm.pow 2
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_mul, seedSign_abs_of_ne hΦ,
    one_mul, abs_of_nonneg (norm_nonneg _)] using H

theorem same_spin_ordered_weak_trace_zero
    {f : Configuration (n+2) → Cartesian (n+2) → ℂ}
    (hf : SpinSmoothDensity.pointAntisym f) (σ : Configuration (n+2))
    (hc : ContDiff ℝ 1 (f σ)) (hs : HasCompactSupport (f σ))
    (i : Fin (n+2)) (j : Fin (n+1)) (h : σ i = σ (i.succAbove j)) :
    cartesianTrace i j (fromSmooth hc hs).val.1
      (fun x => (1/2:ℝ) • ((fromSmooth hc hs).val.2.1 i x -
        (fromSmooth hc hs).val.2.1 (i.succAbove j) x)) =ᵐ[volume] 0 := by
  apply fromSmooth_ordered_trace_zero hc hs i j
  exact SpinSmoothDensity.point_same_spin_wall_zero hf σ i (i.succAbove j)
    (Fin.succAbove_ne i j).symm h


/-- The integral is taken using the genuine weak trace, not a choice of
pointwise representatives for arbitrary L² states. -/
theorem physical_trace_energy_tendsto
    {Φ : Configuration (n+2) → Cartesian (n+2) → ℝ}
    {f : Configuration (n+2) → Cartesian (n+2) → ℂ} {a δ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hta : Tendsto a atTop (𝓝 0))
    (hd : ∀ k, 0 < δ k) (htd : Tendsto δ atTop (𝓝 0))
    (σ : Configuration (n+2)) (hΦ : Continuous (Φ σ))
    (hf : SpinSmoothDensity.pointAntisym f)
    (hc : ContDiff ℝ 1 (f σ)) (hs : HasCompactSupport (f σ))
    (hnodes : ∀ y, Φ σ y = 0 → ∃ i j, i ≠ j ∧ σ i = σ j ∧ y i = y j)
    (p : Pair n) (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    let U k := fromSmooth (packet_contDiff (ha k) (hd k) σ hΦ hc hnodes)
      (packet_compact (a k) (hd k).le σ hs)
    Tendsto (fun k => ∫ w, ‖traceLinear p (U k) w‖^2) atTop
      (𝓝 (∫ w, ‖traceLinear p (fromSmooth hc hs) w‖^2)) := by
  dsimp only
  let i := p.1
  let j := secondIndex p
  let wall (w : Cartesian n × ℝ) := (toRelative i j).symm (w,0)
  have hji : i.succAbove j = p.2 := secondIndex_spec hp
  have he := fromSmooth_trace_eval_ae hc hs p hp
  have he' (k : ℕ) := fromSmooth_trace_eval_ae
    (packet_contDiff (ha k) (hd k) σ hΦ hc hnodes)
    (packet_compact (a k) (hd k).le σ hs) p hp
  have hex (k : ℕ) := integral_congr_ae ((he' k).mono
    (fun w hw => congrArg (fun z : ℂ => ‖z‖^2) hw))
  have hex₀ := integral_congr_ae (he.mono
    (fun w hw => congrArg (fun z : ℂ => ‖z‖^2) hw))
  simp_rw [hex,hex₀]
  have hwMeas : Measurable wall :=
    (toRelative i j).symm.measurable.comp (measurable_id.prodMk measurable_const)
  apply tendsto_integral_of_dominated_convergence (bound := fun w => ‖f σ (wall w)‖^2)
  · intro k
    exact (((packet_contDiff (ha k) (hd k) σ hΦ hc hnodes).continuous.measurable.comp
      hwMeas).norm.pow_const 2).aestronglyMeasurable
  · exact ((Lp.memLp (traceLinear p (fromSmooth hc hs))).integrable_norm_pow
      (by norm_num : (2:ℕ) ≠ 0)).congr (he.mono fun _ hw => congrArg (fun z : ℂ => ‖z‖^2) hw)
  · intro k
    exact Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (packet_norm_le Φ f _ (hd k).le σ _) 2
  · by_cases hσ : σ i = σ (i.succAbove j)
    · exact Eventually.of_forall fun w => by
        have hw : (wall w) i = (wall w) (i.succAbove j) := by
          simp only [wall,fromRelative_first,fromRelative_second,zero_div,add_zero,sub_zero]
        have hz := SpinSmoothDensity.point_same_spin_wall_zero hf σ i (i.succAbove j)
          (Fin.succAbove_ne i j).symm hσ (wall w) hw
        have hz' (k : ℕ) : packet Φ f (a k) (δ k) σ (wall w) = 0 := by
          apply norm_eq_zero.mp
          exact le_antisymm ((packet_norm_le Φ f _ (hd k).le σ (wall w)).trans
            (by rw [hz,norm_zero])) (norm_nonneg _)
        change Tendsto (fun k => ‖packet Φ f (a k) (δ k) σ (wall w)‖^2) atTop (𝓝 (‖f σ (wall w)‖^2))
        simp only [hz,hz',norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact tendsto_const_nhds
    · exact (no_same_spin_collision_ae_on_unlike_wall σ i j hσ).mono fun w hw =>
        packet_normSq_tendsto_at_open ha hta htd σ (wall w) hnodes hw

end MaYang.ModulusContact

