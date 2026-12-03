import MaYang.NeumannGatedLower

/-! The explicit finite Neumann box eigenstate attains its filling energy. -/

open Filter Set MeasureTheory
open scoped Interval BigOperators
namespace MaYang.NeumannBoxTrial
open ManyBodyCoordinates NeumannCosineSeed NeumannGatedLower

private theorem box_first_second_cancel {m : ℕ}
    {L : ℝ} (hL : 0 < L) (i : Fin (m+1)) :
    (∫ x, second L x i * seed L x + (first L x i)^2 ∂boxVolume L (m+1)) = 0 := by
  let F (x : Cartesian (m+1)) := second L x i * seed L x + (first L x i)^2
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm
  let ν : Measure ℝ := volume.restrict (Icc 0 L)
  let M := boxVolume L m
  letI : SigmaFinite M := by dsimp [M,boxVolume]; infer_instance
  have mp : MeasurePreserving E (ν.prod M) (boxVolume L (m+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => ν) i).symm
  have cF : Continuous F := ((continuous_second L i).mul (continuous_seed L)).add
    ((continuous_first L i).pow 2)
  have hF := (mp.integrable_comp_emb E.measurableEmbedding).2
    (boxVolume_integrable_of_continuous cF)
  change (∫ x, F x ∂boxVolume L (m+1)) = 0
  rw [← mp.integral_comp E.measurableEmbedding F]
  change (∫ z, (F ∘ E) z ∂ν.prod M) = 0
  rw [integral_prod_symm _ hF]
  have hz (z : Cartesian m) : (∫ t : ℝ, (F ∘ E) (t,z) ∂ν) = 0 := by
    let x (t : ℝ) := i.insertNth (α := fun _ => ℝ) t z
    let g (t : ℝ) := seed L (x t)
    let p (t : ℝ) := first L (x t) i
    let q (t : ℝ) := second L (x t) i
    have hg (t : ℝ) : HasDerivAt g (p t) t := by
      simpa only [g,p,x,RankShiftPartition.update_insertNth] using
        hasDerivAt_seed_slice L (i.insertNth 0 z) i t
    have hp (t : ℝ) : HasDerivAt p (q t) t := by
      simpa only [p,q,x,RankShiftPartition.update_insertNth] using
        hasDerivAt_first_slice L (i.insertNth 0 z) i t
    have hd (t : ℝ) : HasDerivAt (fun s => p s*g s) (F (x t)) t := by
      simpa [F,p,q,g,pow_two,add_comm] using (hp t).mul (hg t)
    have cx : Continuous x :=
      continuous_iff_continuousAt.mpr (fun t => (HardCoreDrift.insertNth_hasDerivAt i z t).continuousAt)
    have hb₀ : p 0=0 := first_zero_on_exterior hL _ _ (Or.inl (by simp [x]))
    have hb₁ : p L=0 := first_zero_on_exterior hL _ _ (Or.inr (by simp [x]))
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((cF.comp cx).intervalIntegrable (μ := volume) 0 L)
    rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] at H
    simp only [hb₀,hb₁,zero_mul,sub_self] at H
    exact H
  rw [integral_congr_ae (Filter.Eventually.of_forall hz)]
  simp

/-- The integrated kinetic energy of the unnormalized Neumann determinant
is exactly its discrete filling cost times its norm squared. -/
theorem box_seed_energy {n : ℕ} {L : ℝ} (hL : 0 < L) :
    (1/2:ℝ)*(∑ i : Fin n, ∫ x, (first L x i)^2 ∂boxVolume L n) =
      NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) n *
        ∫ x, (seed L x)^2 ∂boxVolume L n := by
  cases n with
  | zero => simp [NeumannGrandPotential.neumannCost]
  | succ m =>
    let E := NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) (m+1)
    have A (i : Fin (m+1)) := boxVolume_integrable_of_continuous (L := L)
      ((continuous_second L i).mul (continuous_seed L))
    have B (i : Fin (m+1)) := boxVolume_integrable_of_continuous (L := L)
      ((continuous_first L i).pow 2)
    have hz (i : Fin (m+1)) :
        (∫ x, (first L x i)^2 ∂boxVolume L (m+1)) =
          -∫ x, second L x i * seed L x ∂boxVolume L (m+1) := by
      have H := box_first_second_cancel hL i
      rw [integral_add (A i) (B i)] at H
      linarith only [H]
    change 1/2 * (∑ i : Fin (m+1), ∫ x, (first L x i)^2 ∂boxVolume L (m+1)) = _
    simp_rw [hz, Finset.sum_neg_distrib, ← integral_finset_sum _ (fun i _ => A i),
      ← Finset.sum_mul, seed_laplacian]
    change 1/2 * (-(∫ x, -2*E*seed L x*seed L x ∂boxVolume L (m+1))) = E * _
    simp_rw [show ∀ y : ℝ, -2*E*y*y = (-2*E) * y^2 by intro y; ring]
    rw [integral_const_mul]
    ring

/-- The same explicit trial has positive mass for every positive box length. -/
theorem box_seed_mass_pos {n : ℕ} {L : ℝ} (hL : 0 < L) :
    0 < ∫ x, (seed L x)^2 ∂boxVolume L n := by
  let f (x : Cartesian n) := (seed L x)^2
  have cf : Continuous f := (continuous_seed L).pow 2
  change 0 < ∫ x, f x ∂boxVolume L n
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    (boxVolume_integrable_of_continuous cf)).2
  let U : Set (Cartesian n) := (Set.univ : Set (Fin n)).pi (fun _ => Ioo 0 L)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  let V := U ∩ Function.support f
  have hV : IsOpen V := hU.inter cf.isOpen_support
  let x (i : Fin n) : ℝ := L * ((i.val:ℝ)+1) / ((n:ℝ)+1)
  have hx (i : Fin n) : x i ∈ Ioo 0 L := by
    refine ⟨by dsimp [x]; positivity, ?_⟩
    have h : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    exact (div_lt_iff₀ (by positivity)).2 (mul_lt_mul_of_pos_left (by linarith) hL)
  have hi : Function.Injective x := by
    intro i j h
    apply Fin.ext
    have hN : (n:ℝ)+1 ≠ 0 := by positivity
    have h' := (mul_right_inj' hL.ne').mp ((div_left_inj' hN).mp h)
    exact_mod_cast (add_right_cancel h' : (i.val:ℝ)=(j.val:ℝ))
  have hVne : V.Nonempty := ⟨x, (fun j _ => hx j), pow_ne_zero _ (seed_ne_zero hL x
    (fun j => Ioo_subset_Icc_self (hx j)) hi)⟩
  have hVC : V ⊆ ((Set.univ : Set (Fin n)).pi (fun _ => Icc 0 L)) :=
    fun _x hz j hj => Ioo_subset_Icc_self (hz.1 j hj)
  have hvol : 0 < (volume : Measure (Cartesian n)) V := hV.measure_pos _ hVne
  have hpos : 0 < boxVolume L n V := by
    rw [boxVolume_eq_restrict, Measure.restrict_apply hV.measurableSet,
      inter_eq_left.mpr hVC]
    exact hvol
  exact hpos.trans_le (measure_mono inter_subset_right)

end MaYang.NeumannBoxTrial
