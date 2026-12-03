import MaYang.ConstantModeProjection
import MaYang.CartesianWeakGraph
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Transport a genuine normalized orbital projection to any labeled
coordinate of the original Cartesian Hilbert space. -/
open MeasureTheory Filter
open scoped InnerProductSpace
namespace MaYang.CoordinateOccupation
open CartesianWeakGraph ManyBodyCoordinates ConstantModeProjection

variable {m : ℕ}

noncomputable def joinCoordinate (i : Fin (m+1)) :
    (Cartesian m × ℝ) ≃ᵐ Cartesian (m+1) :=
  (MeasurableEquiv.prodComm : Cartesian m × ℝ ≃ᵐ ℝ × Cartesian m).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm

theorem joinCoordinate_apply (i : Fin (m+1)) (w : Cartesian m) (r : ℝ) :
    joinCoordinate i (w,r) = i.insertNth r w := rfl

theorem joinCoordinate_volume (i : Fin (m+1)) : MeasurePreserving (joinCoordinate i) :=
  (MeasurePreserving.symm (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i)).comp
    ⟨MeasurableEquiv.prodComm.measurable,Measure.prod_swap⟩

noncomputable def toCoordinate (i : Fin (m+1)) :
    Ltwo (m+1) →ₗᵢ[ℝ] ProductL2 (volume : Measure (Cartesian m)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (joinCoordinate i) (joinCoordinate_volume i)

noncomputable def fromCoordinate (i : Fin (m+1)) :
    ProductL2 (volume : Measure (Cartesian m)) →ₗᵢ[ℝ] Ltwo (m+1) :=
  Lp.compMeasurePreservingₗᵢ ℝ (joinCoordinate i).symm ((joinCoordinate_volume i).symm _)

theorem toCoordinate_ae (i : Fin (m+1)) (u : Ltwo (m+1)) :
    (⇑(toCoordinate i u)) =ᵐ[volume] fun p => u (joinCoordinate i p) :=
  Lp.coeFn_compMeasurePreserving u (joinCoordinate_volume i)

theorem fromCoordinate_ae (i : Fin (m+1)) (u : ProductL2 (volume : Measure (Cartesian m))) :
    (⇑(fromCoordinate i u)) =ᵐ[volume] fun x => u ((joinCoordinate i).symm x) :=
  Lp.coeFn_compMeasurePreserving u ((joinCoordinate_volume i).symm _)

@[simp] theorem toCoordinate_fromCoordinate (i : Fin (m+1))
    (u : ProductL2 (volume : Measure (Cartesian m))) : toCoordinate i (fromCoordinate i u) = u := by
  apply Lp.ext
  filter_upwards [toCoordinate_ae i (fromCoordinate i u),
    (joinCoordinate_volume i).quasiMeasurePreserving.ae_eq_comp (fromCoordinate_ae i u)]
    with p hp hq
  simpa only [Function.comp_apply,MeasurableEquiv.symm_apply_apply] using hp.trans hq

@[simp] theorem fromCoordinate_toCoordinate (i : Fin (m+1))
    (u : Ltwo (m+1)) : fromCoordinate i (toCoordinate i u) = u := by
  apply Lp.ext
  filter_upwards [fromCoordinate_ae i (toCoordinate i u),
    ((joinCoordinate_volume i).symm _).quasiMeasurePreserving.ae_eq_comp (toCoordinate_ae i u)]
    with p hp hq
  simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply] using hp.trans hq

noncomputable def coordinateProj (i : Fin (m+1)) {η : ℝ → ℝ} (hη : MemLp η 2 volume)
    (h1 : (∫ r, η r^2)=1) : Ltwo (m+1) →L[ℝ] Ltwo (m+1) :=
  (fromCoordinate i).toContinuousLinearMap.comp
    ((projCLM hη h1).comp (toCoordinate i).toContinuousLinearMap)

theorem coordinateProj_apply (i : Fin (m+1)) {η : ℝ → ℝ} (hη : MemLp η 2 volume)
    (h1 : (∫ r, η r^2)=1) (u : Ltwo (m+1)) :
    coordinateProj i hη h1 u = fromCoordinate i (projVector hη (toCoordinate i u)) := rfl

theorem coordinateProj_idempotent (i : Fin (m+1)) {η : ℝ → ℝ} (hη : MemLp η 2 volume)
    (h1 : (∫ r, η r^2)=1) (u : Ltwo (m+1)) :
    coordinateProj i hη h1 (coordinateProj i hη h1 u) = coordinateProj i hη h1 u := by
  simp only [coordinateProj_apply,toCoordinate_fromCoordinate,projVector_idempotent hη h1]

theorem coordinateProj_ae (i : Fin (m+1)) {η : ℝ → ℝ} (hη : MemLp η 2 volume)
    (h1 : (∫ r, η r^2)=1) (u : Ltwo (m+1)) :
    (⇑(coordinateProj i hη h1 u)) =ᵐ[volume]
      fun x => productMode η (SpectatorProjection.sectionPairing η (toCoordinate i u))
        ((joinCoordinate i).symm x) := by
  rw [coordinateProj_apply]
  exact (fromCoordinate_ae i _).trans
    (((joinCoordinate_volume i).symm _).quasiMeasurePreserving.ae_eq_comp (projVector_ae hη _))

theorem joinCoordinate_symm_apply (i : Fin (m+1)) (x : Cartesian (m+1)) :
    (joinCoordinate i).symm x = (fun j => x (i.succAbove j),x i) := rfl

theorem joinCoordinate_update (i : Fin (m+1)) (x : Cartesian (m+1)) (r : ℝ) :
    joinCoordinate i (((joinCoordinate i).symm x).1,r) = Function.update x i r := by
  classical
  rw [joinCoordinate_symm_apply,joinCoordinate_apply]
  funext k
  by_cases h : k=i
  · subst k; simp
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    simp [Function.update_of_ne (Fin.succAbove_ne i j)]

theorem ae_coordinate_update (i : Fin (m+1)) {P : Cartesian (m+1) → Prop}
    (h : ∀ᵐ x ∂(volume : Measure (Cartesian (m+1))), P x) :
    ∀ᵐ x ∂(volume : Measure (Cartesian (m+1))), ∀ᵐ r ∂(volume : Measure ℝ),
      P (Function.update x i r) := by
  have hprod := Measure.ae_ae_of_ae_prod ((joinCoordinate_volume i).quasiMeasurePreserving.ae h)
  have hfst := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae hprod
  have hfull := ((joinCoordinate_volume i).symm _).quasiMeasurePreserving.ae hfst
  filter_upwards [hfull] with x hx
  simpa only [joinCoordinate_update] using hx

/-- The coordinate projection reads as the actual position-space
rank-one integral. The equality is for the physical L² representative. -/
theorem coordinateProj_direct_ae (i : Fin (m+1)) {η : ℝ → ℝ} (hη : MemLp η 2 volume)
    (h1 : (∫ r, η r^2)=1) (u : Ltwo (m+1)) :
    (⇑(coordinateProj i hη h1 u)) =ᵐ[volume]
      (fun x => η (x i) • (∫ r, η r • u (Function.update x i r))) := by
  classical
  have hP := sectionPairing_congr_ae (η:=η) (toCoordinate_ae i u)
  have hf := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae_eq_comp hP
  have he := ((joinCoordinate_volume i).symm _).quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [coordinateProj_ae i hη h1 u,he] with x hx hy
  rw [hx,productMode]
  simp only [Function.comp_apply] at hy
  rw [hy,show ((joinCoordinate i).symm x).2 = x i by rw [joinCoordinate_symm_apply]]
  unfold SpectatorProjection.sectionPairing
  simp only [joinCoordinate_update]

noncomputable def toCoordinateComplex (i : Fin (m+1)) :
    Ltwo (m+1) →ₗᵢ[ℂ] ProductL2 (volume : Measure (Cartesian m)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (joinCoordinate i) (joinCoordinate_volume i)

theorem toCoordinate_inner (i : Fin (m+1)) (u v : Ltwo (m+1)) :
    ⟪toCoordinate i u,toCoordinate i v⟫_ℂ = ⟪u,v⟫_ℂ :=
  (toCoordinateComplex i).inner_map_map u v

theorem coordinateProj_selfAdjoint (i : Fin (m+1)) {η : ℝ → ℝ} (hη : MemLp η 2 volume)
    (h1 : (∫ r, η r^2)=1) (u v : Ltwo (m+1)) :
    ⟪coordinateProj i hη h1 u,v⟫_ℂ = ⟪u,coordinateProj i hη h1 v⟫_ℂ := by
  calc
    _ = ⟪toCoordinate i (coordinateProj i hη h1 u),toCoordinate i v⟫_ℂ :=
      (toCoordinate_inner i _ _).symm
    _ = ⟪toCoordinate i u,toCoordinate i (coordinateProj i hη h1 v)⟫_ℂ := by
      simp only [coordinateProj_apply,toCoordinate_fromCoordinate]
      exact projVector_selfAdjoint hη _ _
    _ = _ := toCoordinate_inner i _ _

theorem coordinateProj_norm_sq (i : Fin (m+1)) {η : ℝ → ℝ} (hη : MemLp η 2 volume)
    (h1 : (∫ r, η r^2)=1) (u : Ltwo (m+1)) :
    ‖coordinateProj i hη h1 u‖^2 =
      ∫ w : Cartesian m, ‖∫ r, η r • u (i.insertNth r w)‖^2 := by
  rw [coordinateProj_apply,(fromCoordinate i).norm_map,projVector_norm_sq,h1,one_mul]
  have hP := sectionPairing_congr_ae (η:=η) (toCoordinate_ae i u)
  apply integral_congr_ae
  filter_upwards [hP] with w hw
  rw [hw]
  rfl

theorem coordinateProj_norm_sq_of_ae (i : Fin (m+1)) {η : ℝ → ℝ} (hη : MemLp η 2 volume)
    (h1 : (∫ r, η r^2)=1) (u : Ltwo (m+1)) {v : Cartesian (m+1) → ℂ}
    (hv : ⇑u =ᵐ[volume] v) :
    ‖coordinateProj i hη h1 u‖^2 =
      ∫ w : Cartesian m, ‖∫ r, η r • v (i.insertNth r w)‖^2 := by
  rw [coordinateProj_norm_sq i hη h1 u]
  have h := (joinCoordinate_volume i).quasiMeasurePreserving.ae_eq_comp hv
  have hP := sectionPairing_congr_ae (η:=η) h
  apply integral_congr_ae
  filter_upwards [hP] with w hw
  exact congrArg (fun z : ℂ => ‖z‖^2) hw

end MaYang.CoordinateOccupation
