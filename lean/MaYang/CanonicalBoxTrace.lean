import MaYang.CanonicalUnitTrace
import MaYang.NeumannGatedLower

/-! Lift the unrestricted exterior-face trace estimate to genuine box pairs. -/
open Set MeasureTheory Filter Function
open scoped BigOperators ContDiff
namespace MaYang.CanonicalBoxTrace
open ManyBodyCoordinates CartesianContactSum WallPermutation CanonicalIntervalMeasures
  CanonicalBoxScaling RankShiftSmoothIntegrable CanonicalUnitTrace NeumannGatedLower PairAccounting

variable {n : ℕ}
local notation "ν" => (volume.restrict (Icc (0:ℝ) 1) : Measure ℝ)

noncomputable def partnerInsert (p : Pair n) : (Cartesian n × ℝ) ≃ᵐ Cartesian (n+1) :=
  (MeasurableEquiv.prodComm : (Cartesian n × ℝ) ≃ᵐ (ℝ × Cartesian n)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (secondIndex p)).symm

theorem partnerInsert_apply (p : Pair n) (w : Cartesian n × ℝ) :
    partnerInsert p w = (secondIndex p).insertNth w.2 w.1 := rfl

theorem partnerInsert_measure (p : Pair n) :
    MeasurePreserving (partnerInsert p) ((boxVolume 1 n).prod ν) (boxVolume 1 (n+1)) := by
  unfold partnerInsert
  letI : SigmaFinite (boxVolume 1 n) := by unfold boxVolume; infer_instance
  have h : MeasurePreserving (MeasurableEquiv.prodComm : (Cartesian n × ℝ) ≃ᵐ _)
      ((boxVolume 1 n).prod ν) ((ν).prod (boxVolume 1 n)) :=
    ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
  exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) (secondIndex p)).symm).comp h

theorem pin_eq_insert (p : Pair n) (w : Cartesian n × ℝ) :
    p.1.insertNth (partnerInsert p w (secondIndex p)) (partnerInsert p w) = wallPoint p w := by
  rw [partnerInsert_apply, Fin.insertNth_apply_same]
  funext i
  induction i using p.1.succAboveCases with
  | x => simp [wallPoint_first]
  | p i =>
    induction i using (secondIndex p).succAboveCases with
    | x => simp [wallPoint, fromRelative_second]
    | p j => simpa only [Fin.insertNth_apply_succAbove] using (wallPoint_spectator p w j).symm

theorem contact_eq_partner_integral {p : Pair n} (hp : p.2 ≠ p.1)
    (u : Cartesian (n+2) → ℂ) :
    wallIntegral 0 1 p (fun w => ‖u (wallPoint p w)‖^2) =
      ∫ z, ‖u (p.1.insertNth (z (secondIndex p)) z)‖^2 ∂boxVolume 1 (n+1) := by
  unfold wallIntegral
  simp only [zero_add]
  rw [wall_measure _ hp, Set.inter_self]
  have hm := (partnerInsert_measure p).integral_comp (partnerInsert p).measurableEmbedding
    (fun z => ‖u (p.1.insertNth (z (secondIndex p)) z)‖^2)
  change (∫ w, ‖u (wallPoint p w)‖^2 ∂(boxVolume 1 n).prod ν) = _
  simpa only [Function.comp_apply,pin_eq_insert] using hm

theorem pair_unit_trace {p : Pair n} (hp : p.2 ≠ p.1) {u : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) (η : ℝ) (hη : 0 < η) :
    wallIntegral 0 1 p (fun w => ‖u (wallPoint p w)‖^2) ≤
      (1+η⁻¹) * boxMass 0 1 u +
        η * boxIntegral 0 1 (fun x => ‖partialAt u p.1 x‖^2) := by
  let i := p.1
  let M := boxVolume 1 (n+1)
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) i).symm
  let Z (x : Cartesian (n+2)) := ‖u x‖^2
  let P (x : Cartesian (n+2)) := partialAt u i x
  let K (x : Cartesian (n+2)) := ‖P x‖^2
  let Y (z : Cartesian (n+1)) := ‖u (i.insertNth (z (secondIndex p)) z)‖^2
  letI : SigmaFinite M := by dsimp [M,boxVolume]; infer_instance
  have hE : MeasurePreserving E ((ν).prod M) (boxVolume 1 (n+2)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => ν) i).symm
  have cZ : Continuous Z := hu.continuous.norm.pow 2
  have cP : Continuous P :=
    (hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  have cK : Continuous K := cP.norm.pow 2
  have cY : Continuous Y := by
    unfold Y
    apply (hu.continuous.comp ?_).norm.pow
    apply continuous_pi
    intro k
    induction k using i.succAboveCases with
    | x => simpa only [Fin.insertNth_apply_same] using continuous_apply (secondIndex p)
    | p j => simpa only [Fin.insertNth_apply_succAbove] using
        (continuous_apply j : Continuous (fun z : Cartesian (n+1) => z j))
  have IZ := (hE.integrable_comp_emb E.measurableEmbedding).2 (boxVolume_integrable_of_continuous cZ)
  have IK := (hE.integrable_comp_emb E.measurableEmbedding).2 (boxVolume_integrable_of_continuous cK)
  have IY : Integrable Y M := boxVolume_integrable_of_continuous cY
  have hz : ∀ᵐ z : Cartesian (n+1) ∂M, z (secondIndex p) ∈ Icc (0:ℝ) 1 := by
    change ∀ᵐ z : Cartesian (n+1) ∂boxVolume 1 (n+1), _
    rw [boxVolume_eq_restrict]
    filter_upwards [ae_restrict_mem (μ := volume)
      (MeasurableSet.univ_pi (fun _ : Fin (n+1) => measurableSet_Icc (a:=0) (b:=1)))] with z h
    exact h _ (Set.mem_univ _)
  have hi : ∀ᵐ z ∂M, Y z ≤ (1+η⁻¹) * (∫ t : ℝ, (Z ∘ E) (t,z) ∂ν) +
      η * (∫ t : ℝ, (K ∘ E) (t,z) ∂ν) := by
    filter_upwards [hz] with z h
    let x (t : ℝ) := i.insertNth (α := fun _ => ℝ) t z
    have cx : Continuous x := continuous_iff_continuousAt.mpr fun t =>
      (HardCoreDrift.insertNth_hasDerivAt i z t).continuousAt
    have hd (t : ℝ) : HasDerivAt (u ∘ x) (P (x t)) t :=
      (hu.differentiable le_rfl (x t)).hasFDerivAt.comp_hasDerivAt t
        (HardCoreDrift.insertNth_hasDerivAt i z t)
    simpa only [Y,Z,K,x,Function.comp_apply,E,MeasurableEquiv.piFinSuccAbove_symm_apply] using
      trace_at_unit hd (cP.comp cx) h η hη
  have H := integral_mono_ae IY ((IZ.integral_prod_right.const_mul _).add
           (IK.integral_prod_right.const_mul _)) hi
  simp only [Pi.add_apply] at H
  rw [integral_add (IZ.integral_prod_right.const_mul _) (IK.integral_prod_right.const_mul _),
    integral_const_mul, integral_const_mul, ← integral_prod_symm _ IZ, ← integral_prod_symm _ IK] at H
  simp only [Function.comp_apply] at H
  rw [hE.integral_comp E.measurableEmbedding Z, hE.integral_comp E.measurableEmbedding K] at H
  rw [contact_eq_partner_integral hp, boxMass, boxIntegral, boxIntegral]
  change (∫ z, Y z ∂M) ≤ (1+η⁻¹) * (∫ x in _, Z x) + η*(∫ x in _, K x)
  simp only [zero_add]
  simpa only [intervalBox,boxVolume_eq_restrict] using H

end MaYang.CanonicalBoxTrace
