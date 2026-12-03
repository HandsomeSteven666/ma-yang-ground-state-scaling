import MaYang.ContactMeasure
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Split out any two labeled coordinates. The actual change of variables
preserves Lebesgue volume and keeps every other coordinate untouched. -/

open MeasureTheory

namespace MaYang.ManyBodyCoordinates

abbrev Cartesian (n : ℕ) := Fin n → ℝ

private theorem volume_prodCongr {A B C D : Type*} [MeasureSpace A] [MeasureSpace B]
    [MeasureSpace C] [MeasureSpace D] [SFinite (volume : Measure A)]
    [SFinite (volume : Measure B)] (e : A ≃ᵐ C) (f : B ≃ᵐ D)
    (he : MeasurePreserving e) (hf : MeasurePreserving f) :
    MeasurePreserving (e.prodCongr f) := by
  refine ⟨(e.prodCongr f).measurable,?_⟩
  change Measure.map (Prod.map e f) (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map volume volume he.measurable hf.measurable, he.map_eq,hf.map_eq]

private theorem volume_prodComm (A B : Type*) [MeasureSpace A] [MeasureSpace B]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)] :
    MeasurePreserving (MeasurableEquiv.prodComm : A × B ≃ᵐ B × A) :=
  ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩

noncomputable def toRelative {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    Cartesian (n+2) ≃ᵐ (Cartesian n × ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).trans
    (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j)).trans
      (MeasurableEquiv.prodAssoc.symm.trans
        (MeasurableEquiv.prodComm.trans
          (((MeasurableEquiv.refl (Cartesian n)).prodCongr ContactCoordinates.centerRelativeEquiv).trans
            MeasurableEquiv.prodAssoc.symm))))

theorem toRelative_volume {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    MeasurePreserving (toRelative i j) := by
  have hf := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hg := volume_preserving_piFinSuccAbove (fun _ => ℝ) j
  have hi : MeasurePreserving (MeasurableEquiv.refl ℝ) := MeasurePreserving.id volume
  have hs : MeasurePreserving (MeasurableEquiv.refl (Cartesian n)) := MeasurePreserving.id volume
  have ha : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × Cartesian n ≃ᵐ _) :=
    volume_preserving_prodAssoc
  have hb : MeasurePreserving (MeasurableEquiv.prodAssoc : (Cartesian n × ℝ) × ℝ ≃ᵐ _) :=
    volume_preserving_prodAssoc
  exact (MeasurePreserving.symm _ hb).comp
    ((volume_prodCongr _ _ hs ContactCoordinates.centerRelative_measurePreserving).comp
      ((volume_prodComm (ℝ × ℝ) (Cartesian n)).comp
        ((MeasurePreserving.symm _ ha).comp ((volume_prodCongr _ _ hi hg).comp hf))))

theorem fromRelative_volume {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    MeasurePreserving (toRelative i j).symm :=
  MeasurePreserving.symm _ (toRelative_volume i j)

theorem toRelative_apply {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) (x : Cartesian (n+2)) :
    toRelative i j x =
      ((fun k => x (i.succAbove (j.succAbove k)),
        (x i + x (i.succAbove j))/2), x i - x (i.succAbove j)) :=
  rfl

private noncomputable def fromRelativeRaw {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (p : (Cartesian n × ℝ) × ℝ) : Cartesian (n+2) :=
  Fin.insertNth i (p.1.2 + p.2 / 2) (Fin.insertNth j (p.1.2 - p.2 / 2) p.1.1)

private theorem fromRelative_eq {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (p : (Cartesian n × ℝ) × ℝ) :
    (toRelative i j).symm p = fromRelativeRaw i j p := by
  apply (toRelative i j).injective
  rw [MeasurableEquiv.apply_symm_apply, toRelative_apply]
  apply Prod.ext
  · apply Prod.ext
    · funext k; simp [fromRelativeRaw]
    · simp [fromRelativeRaw]
  · simp [fromRelativeRaw]

@[simp] theorem fromRelative_first {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (p : (Cartesian n × ℝ) × ℝ) :
    (toRelative i j).symm p i = p.1.2 + p.2 / 2 := by
  simp [fromRelative_eq, fromRelativeRaw]

@[simp] theorem fromRelative_second {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (p : (Cartesian n × ℝ) × ℝ) :
    (toRelative i j).symm p (i.succAbove j) = p.1.2 - p.2 / 2 := by
  simp [fromRelative_eq, fromRelativeRaw]

@[simp] theorem fromRelative_spectator {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (p : (Cartesian n × ℝ) × ℝ) (k : Fin n) :
    (toRelative i j).symm p (i.succAbove (j.succAbove k)) = p.1.1 k := by
  simp [fromRelative_eq, fromRelativeRaw]


theorem fromRelative_continuous {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    Continuous ((toRelative i j).symm : ((Cartesian n × ℝ) × ℝ) → Cartesian (n+2)) := by
  apply continuous_pi
  intro k
  induction k using i.succAboveCases with
  | x => simpa only [fromRelative_first] using
      (continuous_snd.comp continuous_fst).add (continuous_snd.div_const (2 : ℝ))
  | p k =>
    induction k using j.succAboveCases with
    | x => simpa only [fromRelative_second] using
        (continuous_snd.comp continuous_fst).sub (continuous_snd.div_const (2 : ℝ))
    | p k => simpa only [fromRelative_spectator] using
        (continuous_apply k).comp (continuous_fst.comp continuous_fst)

noncomputable def relativeDirection {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    Cartesian (n+2) := (1/2 : ℝ) • (Pi.single i 1 - Pi.single (i.succAbove j) 1)

theorem fromRelative_slice_deriv {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (w : Cartesian n × ℝ) (r : ℝ) :
    HasDerivAt (fun t => (toRelative i j).symm (w,t)) (relativeDirection i j) r := by
  apply hasDerivAt_pi.2
  intro k
  have h := (hasDerivAt_id' r).div_const 2
  have hji : i.succAbove j ≠ i := Fin.succAbove_ne i j
  induction k using i.succAboveCases with
  | x =>
    have hd : HasDerivAt (fun t : ℝ => w.2 + t/2) (0 + 1/2) r :=
      HasDerivAt.add (hasDerivAt_const r w.2) h
    simpa [relativeDirection,hji.symm] using hd
  | p k =>
    have hki : i.succAbove k ≠ i := Fin.succAbove_ne i k
    induction k using j.succAboveCases with
    | x =>
      have hd : HasDerivAt (fun t : ℝ => w.2 - t/2) (0 - 1/2) r :=
        HasDerivAt.sub (hasDerivAt_const r w.2) h
      simpa [relativeDirection,hji] using hd
    | p k =>
      have hk : i.succAbove (j.succAbove k) ≠ i.succAbove j :=
        fun hh => (Fin.succAbove_ne j k) (Fin.succAbove_right_injective hh)
      simpa [relativeDirection,hki,hk] using (hasDerivAt_const r (w.1 k))
noncomputable def toRelativeHomeomorph {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    Cartesian (n+2) ≃ₜ (Cartesian n × ℝ) × ℝ where
  toEquiv := (toRelative i j).toEquiv
  continuous_toFun := by
    change Continuous (fun x => toRelative i j x)
    simp_rw [toRelative_apply]
    have hs : Continuous (fun x : Cartesian (n+2) => fun k : Fin n =>
        x (i.succAbove (j.succAbove k))) :=
      continuous_pi fun k => continuous_apply (i.succAbove (j.succAbove k))
    have h1 : Continuous (fun x : Cartesian (n+2) => x i) := continuous_apply i
    have h2 : Continuous (fun x : Cartesian (n+2) => x (i.succAbove j)) := continuous_apply _
    exact (hs.prodMk ((h1.add h2).div_const 2)).prodMk (h1.sub h2)
  continuous_invFun := fromRelative_continuous i j

end MaYang.ManyBodyCoordinates
