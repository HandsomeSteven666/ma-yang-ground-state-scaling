import MaYang.HermiteL2
import MaYang.CollisionWalls
import MaYang.CartesianContactSum
import Mathlib.LinearAlgebra.Vandermonde

/-! Exact nodes of the contiguous free oscillator Slater determinant.
This does not assert a nodal formula for an interacting state. -/
open scoped BigOperators Polynomial
open Polynomial MeasureTheory

namespace MaYang.HermiteNodal

noncomputable def slater {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n => HermiteL2.normalized j (x i)).det

noncomputable def gaussian {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i, Real.exp (-(x i ^ 2 / 2))

noncomputable def normalization (n : ℕ) : ℝ :=
  ∏ j : Fin n, ‖HermiteL2.modeL2 j‖⁻¹

noncomputable def scaled {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.sqrt 2 * x i

theorem gaussian_pos {n : ℕ} (x : Fin n → ℝ) : 0 < gaussian x :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

theorem normalization_pos (n : ℕ) : 0 < normalization n :=
  Finset.prod_pos fun j _ => inv_pos.mpr (norm_pos_iff.mpr (HermiteL2.modeL2_ne_zero j))

/-- The exact real-valued normalized modes used by the physical oscillator
implementation, with no unidentified multiplicative sign. -/
theorem slater_factor {n : ℕ} (x : Fin n → ℝ) :
    slater x = gaussian x * (Matrix.vandermonde (scaled x)).det * normalization n := by
  let p (j : Fin n) : ℝ[X] := (hermite j).map (Int.castRingHom ℝ)
  let v := scaled x
  have hm (j : Fin n) : (p j).Monic := (hermite_monic j).map _
  have hd (j : Fin n) : (p j).natDegree = j := by
    rw [(hermite_monic j).natDegree_map _, natDegree_eq_of_degree_eq_some (degree_hermite j)]
  have ha (i j : Fin n) : (p j).eval (v i) = aeval (Real.sqrt 2 * x i) (hermite j) := by
    rw [eval_map]
    rfl
  let G := Matrix.diagonal (fun i : Fin n => Real.exp (-(x i ^ 2 / 2)))
  let C := Matrix.diagonal (fun j : Fin n => ‖HermiteL2.modeL2 j‖⁻¹)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => (p j).eval (v i))
  have hA : Matrix.of (fun i j : Fin n => HermiteL2.normalized j (x i)) = G * A * C := by
    ext i j
    simp only [G, A, C, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, ha,
      HermiteL2.normalized, HermitePolynomial.mode_explicit]
    ring
  unfold slater gaussian normalization
  rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v p hd hm]

theorem slater_ne_zero_iff {n : ℕ} (x : Fin n → ℝ) :
    slater x ≠ 0 ↔ Function.Injective x := by
  rw [slater_factor, mul_ne_zero_iff, mul_ne_zero_iff, Matrix.det_vandermonde_ne_zero_iff]
  constructor
  · rintro ⟨⟨_, hv⟩, _⟩
    intro i j h
    exact hv (congrArg (fun t : ℝ => Real.sqrt 2 * t) h)
  · intro hx
    refine ⟨⟨(gaussian_pos x).ne', ?_⟩, (normalization_pos n).ne'⟩
    intro i j h
    have hp : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact hx ((mul_right_inj' hp.ne').mp h)
-- The collision walls are precisely the pointwise nodal set.
theorem slater_zero_iff {n : ℕ} (x : Fin n → ℝ) :
    slater x = 0 ↔ ∃ i j : Fin n, i ≠ j ∧ x i = x j := by
  classical
  simpa only [Function.Injective, not_forall, _root_.not_imp, not_ne_iff, exists_prop, and_comm] using
    (not_congr (slater_ne_zero_iff x))

theorem slater_ae_ne_zero (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂volume, slater x ≠ 0 :=
  (ae_injective_coordinates (I := Fin n)).mono fun x hx => (slater_ne_zero_iff x).mpr hx


/-- Product of contiguous Slater determinants for the two chosen spin blocks. -/
noncomputable def spinSlater {m k N : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N)
    (x : Fin N → ℝ) : ℝ :=
  slater (fun i => x (e (.inl i))) * slater (fun j => x (e (.inr j)))

theorem spinSlater_ne_zero_iff {m k N : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N)
    (x : Fin N → ℝ) :
    spinSlater e x ≠ 0 ↔
      Function.Injective (fun i : Fin m => x (e (.inl i))) ∧
      Function.Injective (fun j : Fin k => x (e (.inr j))) := by
  simp only [spinSlater, mul_ne_zero_iff, slater_ne_zero_iff]

theorem spinSlater_ae_ne_zero {m k N : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N) :
    ∀ᵐ x : Fin N → ℝ ∂volume, spinSlater e x ≠ 0 :=
  (ae_injective_coordinates (I := Fin N)).mono fun x hx =>
    (spinSlater_ne_zero_iff e x).mpr
      ⟨hx.comp (e.injective.comp Sum.inl_injective), hx.comp (e.injective.comp Sum.inr_injective)⟩

/-- The ambient label map of the actual wall parameterization identifies
exactly the two colliding coordinates; all spectator labels remain distinct. -/
def wallLabel {n : ℕ} (a : Fin (n+2)) (b : Fin (n+1)) (i : Fin (n+2)) : Fin (n+1) :=
  a.succAboveCases b id i

theorem wallLabel_eq {n : ℕ} (a : Fin (n+2)) (b : Fin (n+1))
    (z : Fin (n+1) → ℝ) (i : Fin (n+2)) :
    a.insertNth (α := fun _ => ℝ) (z b) z i = z (wallLabel a b i) := by
  refine a.succAboveCases ?_ (fun j => ?_) i
  · simp [wallLabel]
  · simp [wallLabel]

theorem wallLabel_collision {n : ℕ} (a : Fin (n+2)) (b : Fin (n+1))
    (i j : Fin (n+2)) (h : wallLabel a b i = wallLabel a b j) :
    i = j ∨ (i = a ∧ j = a.succAbove b) ∨ (j = a ∧ i = a.succAbove b) := by
  revert h
  refine a.succAboveCases ?_ (fun u => ?_) i
  · refine a.succAboveCases ?_ (fun v => ?_) j
    · exact fun _ => Or.inl rfl
    · intro h
      have he : b = v := by simpa [wallLabel] using h
      subst v
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · refine a.succAboveCases ?_ (fun v => ?_) j
    · intro h
      have he : u = b := by simpa [wallLabel] using h
      subst u
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · intro h
      have he : u = v := by simpa [wallLabel] using h
      exact Or.inl (congrArg a.succAbove he)

/-- The product determinant has no extra nodal set of positive measure
on an unlike-spin contact, with precisely the original Lebesgue wall
parameters (one shared coordinate and the remaining spectators). -/
theorem spinSlater_ae_ne_zero_cross_wall {m k n : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin (n+2)) (i : Fin m) (j : Fin k) :
    let a := e (.inl i)
    let b := CartesianContactSum.secondIndex (a, e (.inr j))
    ∀ᵐ z : Fin (n+1) → ℝ ∂volume, spinSlater e (a.insertNth (z b) z) ≠ 0 := by
  dsimp only
  let a := e (.inl i)
  let c := e (.inr j)
  let b := CartesianContactSum.secondIndex (a,c)
  change ∀ᵐ z : Fin (n+1) → ℝ ∂volume, spinSlater e (a.insertNth (z b) z) ≠ 0
  have hac : a ≠ c := fun h => Sum.inl_ne_inr (e.injective h)
  have hb : a.succAbove b = c := CartesianContactSum.secondIndex_spec_of_ne hac.symm
  refine (ae_injective_coordinates (I := Fin (n+1))).mono fun z hz => ?_
  apply (spinSlater_ne_zero_iff e _).mpr
  constructor
  · intro u v hv
    simp only [wallLabel_eq] at hv
    rcases wallLabel_collision a b _ _ (hz hv) with h | h | h
    · exact Sum.inl.inj (e.injective h)
    · exact (Sum.inl_ne_inr (e.injective (h.2.trans hb))).elim
    · exact (Sum.inl_ne_inr (e.injective (h.2.trans hb))).elim
  · intro u v hv
    simp only [wallLabel_eq] at hv
    rcases wallLabel_collision a b _ _ (hz hv) with h | h | h
    · exact Sum.inr.inj (e.injective h)
    · exact (Sum.inr_ne_inl (e.injective h.1)).elim
    · exact (Sum.inr_ne_inl (e.injective h.1)).elim


/-- The very same almost-everywhere nonvanishing after changing to the
relative-coordinate chart used to define the weak physical trace. -/
theorem spinSlater_ae_ne_zero_relative_wall {m k n : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin (n+2)) (i : Fin m) (j : Fin k) :
    let a := e (.inl i)
    let b := CartesianContactSum.secondIndex (a, e (.inr j))
    ∀ᵐ w : ManyBodyCoordinates.Cartesian n × ℝ ∂volume,
      spinSlater e ((ManyBodyCoordinates.toRelative a b).symm (w,0)) ≠ 0 := by
  open ManyBodyCoordinates in
  let a := e (.inl i)
  let b := CartesianContactSum.secondIndex (a, e (.inr j))
  let E : Cartesian (n+1) ≃ᵐ Cartesian n × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) b).trans
      MeasurableEquiv.prodComm
  have hv₁ := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) b
  have hv₂ : MeasurePreserving (Prod.swap : ℝ × Cartesian n → Cartesian n × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure (Cartesian n)))
      ((volume : Measure (Cartesian n)).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  have hv : MeasurePreserving E volume volume := hv₂.comp hv₁
  have hs (z : Cartesian (n+1)) :
      a.insertNth (z b) z = (toRelative a b).symm (E z,0) := by
    funext t
    refine a.succAboveCases ?_ (fun l => ?_) t
    · rw [Fin.insertNth_apply_same, fromRelative_first]
      simp [E]; rfl
    · rw [Fin.insertNth_apply_succAbove]
      refine b.succAboveCases ?_ (fun q => ?_) l
      · rw [fromRelative_second]
        simp [E]; rfl
      · rw [fromRelative_spectator]
        simp [E]; rfl
  have h := spinSlater_ae_ne_zero_cross_wall e i j
  change ∀ᵐ z : Cartesian (n+1) ∂volume, spinSlater e (a.insertNth (z b) z) ≠ 0 at h
  have hh := (hv.symm E).quasiMeasurePreserving.ae h
  change ∀ᵐ w : Cartesian n × ℝ ∂volume,
    spinSlater e (a.insertNth ((E.symm w) b) (E.symm w)) ≠ 0 at hh
  dsimp only
  filter_upwards [hh] with w hw
  rw [hs (E.symm w), E.apply_symm_apply] at hw
  exact hw

end MaYang.HermiteNodal
