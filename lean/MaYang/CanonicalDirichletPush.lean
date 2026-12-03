import MaYang.CanonicalBoxVariational

/-! Transport a unit Dirichlet trial to a physical interval, including its
genuine positive mass and support strictly inside the cell. -/
open Set Function
open scoped ContDiff
namespace MaYang.CanonicalDirichletPush
open ManyBodyCoordinates CanonicalIntervalMeasures CanonicalBoxAffine CanonicalBoxScaling
  CanonicalBoxLowerLift CanonicalBoxVariational PhysicalSpin FermionicSector

variable {d n : ℕ}

noncomputable def push (a L : ℝ) (u : Cartesian d → ℂ) : Cartesian d → ℂ :=
  u ∘ fun x i => (x i - a) / L

theorem smooth_push (a L : ℝ) {u : Cartesian d → ℂ} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (push a L u) := by
  apply hu.comp
  apply contDiff_pi.mpr
  intro i
  exact (((contDiff_pi.mp contDiff_id) i).sub contDiff_const).div_const L

theorem push_pull (a L : ℝ) (hL : 0 < L) (u : Cartesian d → ℂ) :
    push a L u ∘ affBox a L hL d = u := by
  funext x
  change u (fun i => ((affBox a L hL d x i) - a) / L) = u x
  congr 1
  funext i
  rw [affBox_apply, affine_apply, add_sub_cancel_right, mul_div_cancel_left₀ _ hL.ne']

theorem push_eq_inverse (a L : ℝ) (hL : 0 < L) (u : Cartesian d → ℂ) :
    push a L u = u ∘ (affBox a L hL d).symm := by
  funext x
  have h := congrFun (push_pull a L hL u) ((affBox a L hL d).symm x)
  simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using h

theorem antisym_push (a L : ℝ) {s : Configuration d} {u : Cartesian d → ℂ}
    (hu : blockAntisym s u) : blockAntisym s (push a L u) := by
  intro i j hij hs x
  have he : (fun k => ((permCoordinates (Equiv.swap i j) x) k-a)/L) =
      permCoordinates (Equiv.swap i j) (fun k => (x k-a)/L) := by
    funext k
    simp only [permCoordinates_apply]
  simpa only [push,Function.comp_apply,he] using hu i j hij hs (fun k => (x k-a)/L)

theorem support_push (a L : ℝ) (hL : 0 < L) (u : Cartesian d → ℂ) :
    support (push a L u) = affBox a L hL d '' support u := by
  rw [push_eq_inverse a L hL]
  ext x
  constructor
  · intro hx
    exact ⟨(affBox a L hL d).symm x,hx,MeasurableEquiv.apply_symm_apply _ _⟩
  · rintro ⟨y,hy,rfl⟩
    simpa only [mem_support,Function.comp_apply,MeasurableEquiv.symm_apply_apply] using hy

theorem compact_push (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hu : HasCompactSupport u) : HasCompactSupport (push a L u) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hu.image (continuous_iff_continuousAt.mpr (fun x : Cartesian d => (affBox_derivative a L hL x).continuousAt)))
  rw [support_push a L hL]
  exact image_mono subset_closure

theorem interior_push (a L : ℝ) (hL : 0 < L) {u : Cartesian d → ℂ}
    (hc : HasCompactSupport u)
    (hu : tsupport u ⊆ intervalBox (fun _ : Fin d => Ioo (0:ℝ) 1)) :
    tsupport (push a L u) ⊆ intervalBox (fun _ : Fin d => Ioo a (a+L)) := by
  have hclosed : IsClosed ((affBox a L hL d) '' tsupport u) :=
    (hc.image (continuous_iff_continuousAt.mpr (fun x : Cartesian d => (affBox_derivative a L hL x).continuousAt))).isClosed
  have hsub : tsupport (push a L u) ⊆ (affBox a L hL d) '' tsupport u := closure_minimal (by
    rw [support_push a L hL]
    exact image_mono subset_closure) hclosed
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hsub hx
  intro i hi
  obtain ⟨hl,hr⟩ := hu hy i hi
  rw [affBox_apply,affine_apply]
  exact ⟨by linarith [mul_pos hL hl],
    by linarith [(mul_lt_mul_of_pos_left hr hL)]⟩

theorem mass_push (a L : ℝ) (hL : 0 < L) (u : Cartesian d → ℂ) :
    boxMass a L (push a L u) = L^d * boxMass 0 1 u := by
  have h := mass_pull a L hL (push a L u)
  rw [push_pull a L hL] at h
  rw [h]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hL.ne', one_pow, one_mul]

theorem energy_push (a L c : ℝ) (hL : 0 < L) {u : Cartesian (n+2) → ℂ}
    (hu : ContDiff ℝ 1 u) :
    boxEnergy a L c (push a L u) = L^n * boxEnergy 0 1 (L*c) u := by
  have h := energy_pull a L c hL ((smooth_push a L hu).differentiable le_rfl)
  rw [push_pull a L hL] at h
  have ht (k : ℕ) : L^k * L⁻¹^k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hL.ne', one_pow]
  rw [h, pow_add (L⁻¹) n 2]
  calc
    _ = ((L^n * L⁻¹^n) * (L^2 * L⁻¹^2)) * boxEnergy a L c (push a L u) := by
      rw [ht,ht,one_mul,one_mul]
    _ = _ := by ring

theorem physical_trial_approx (a L c : ℝ) (hL : 0 < L)
    (s : Configuration (n+2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Cartesian (n+2) → ℂ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      tsupport u ⊆ intervalBox (fun _ : Fin (n+2) => Ioo a (a+L)) ∧
      blockAntisym s u ∧ 0 < boxMass a L u ∧
      boxEnergy a L c u < ((dirichletUnit (L*c) s + ε) / L^2) * boxMass a L u := by
  obtain ⟨v,hd,hc,hi,hs,hm,he⟩ := trial_approx_dirichlet (L*c) s hε
  refine ⟨push a L v,smooth_push a L hd,compact_push a L hL hc,interior_push a L hL hc hi,
    antisym_push a L hs,?_,?_⟩
  · rw [mass_push a L hL]
    positivity
  · rw [energy_push a L c hL hd,mass_push a L hL,pow_add]
    have hid : (dirichletUnit (L*c) s + ε) / L^2 * (L^n * L^2 * boxMass 0 1 v) =
        L^n * ((dirichletUnit (L*c) s + ε) * boxMass 0 1 v) := by
      field_simp [hL.ne']
      ring
    rw [hid]
    exact mul_lt_mul_of_pos_left he (pow_pos hL _)

end MaYang.CanonicalDirichletPush
