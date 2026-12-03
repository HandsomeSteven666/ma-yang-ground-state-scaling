import MaYang.OscillatorBessel
import MaYang.OscillatorFreeLower

/-! The oscillator product modes themselves belong to the original weak
trapped graph; compact support is required only of the weak test function. -/
open MeasureTheory Filter
open scoped ContDiff BigOperators
namespace MaYang.OscillatorModeGraph
open ManyBodyCoordinates CartesianWeak CartesianWeakGraph TrappedGraphLinear
open SmoothTrappedTrial HermiteProduct HermiteTensorComplete OscillatorModeForm OscillatorBessel
variable {N : ℕ}

theorem modeWeak (a : Fin N → ℕ) (k : Fin N) :
    IsDirectionalWeak (Pi.single k 1) (fun x => (productMode a x : ℂ))
      (fun x => (partialMode a k x : ℂ)) := by
  intro φ hφ hc
  let v : Cartesian N := Pi.single k 1
  let u : Cartesian N → ℂ := fun x => (productMode a x : ℂ)
  have hu : Differentiable ℝ u :=
    Complex.ofRealCLM.differentiable.comp (productMode_differentiable a)
  have he (x : Cartesian N) : fderiv ℝ u x v = (partialMode a k x : ℂ) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp x ((productMode_differentiable a x).hasFDerivAt)
    change HasFDerivAt u _ x at h
    rw [h.fderiv]
    change ((fderiv ℝ (productMode a) x v : ℝ) : ℂ) = _
    rw [productMode_fderiv_apply]
  have hu' : Continuous (fun x => fderiv ℝ u x v) := by
    simp_rw [he]
    exact Complex.ofRealCLM.continuous.comp (partialMode_contDiff a k).continuous
  have hφ' : Continuous (fun x => fderiv ℝ φ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by norm_num))
  have hi : (∫ x, φ x • fderiv ℝ u x v) = -∫ x, fderiv ℝ φ x v • u x :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((hφ'.smul hu.continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).smul_right))
      ((hφ.continuous.smul hu').integrable_of_hasCompactSupport hc.smul_right)
      ((hφ.continuous.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_right)
      (hφ.differentiable (by norm_num)) hu
  simp_rw [he] at hi
  change (∫ x, φ x • (partialMode a k x : ℂ)) + (∫ x, fderiv ℝ φ x v • u x) = 0
  rw [hi, neg_add_cancel]

noncomputable def graphMode (a : Fin N → ℕ) : trappedSubmodule N := by
  refine ⟨(complexMode a, (fun k => ofRealLtwo (partialMode_memLp a k)),
    (fun k => ofRealLtwo (product_x_memLp a k))), ?_, ?_⟩
  · intro k
    exact weak_congr (complexMode_ae a).symm
      (Complex.ofRealCLM.comp_memLp' (partialMode_memLp a k)).coeFn_toLp.symm (modeWeak a k)
  · intro k
    filter_upwards [(Complex.ofRealCLM.comp_memLp' (product_x_memLp a k)).coeFn_toLp,
      complexMode_ae a] with x h1 h2
    rw [show (ofRealLtwo (product_x_memLp a k)) x = ((x k * productMode a x : ℝ) : ℂ) from h1,
      h2, Complex.real_smul, Complex.ofReal_mul]

@[simp] theorem graphMode_state (a : Fin N → ℕ) :
    (graphMode a).val.1 = complexMode a := rfl

@[simp] theorem graphMode_slots (a : Fin N → ℕ) :
    energySlots (graphMode a) = modeSlots a := rfl

theorem graphMode_norm (a : Fin N → ℕ) :
    ‖energySlots (graphMode a)‖^2 = 2*level a := by
  classical
  have H := modeSlots_inner_mode a a
  rw [if_pos rfl, ← graphMode_slots a, inner_self_eq_norm_sq_to_K] at H
  change ((‖energySlots (graphMode a)‖ : ℝ) : ℂ)^2 = 2*(level a : ℂ) at H
  rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul] at H
  exact Complex.ofReal_injective H


noncomputable def slotsLinear (N : ℕ) : trappedSubmodule N →ₗ[ℝ] Slots N where
  toFun := energySlots
  map_add' p q := by
    apply (WithLp.equiv 2 _).injective
    ext (i | i) : 1 <;> rfl
  map_smul' c p := by
    apply (WithLp.equiv 2 _).injective
    ext (i | i) : 1 <;> rfl

theorem sum_graphMode_energy {I : Type*} (s : Finset I) (a : I → Fin N → ℕ)
    (c : I → ℝ) (L : ℝ) (hL : ∀ i ∈ s, level (a i) = L) :
    let u := ∑ i ∈ s, c i • graphMode (a i)
    ‖energySlots u‖^2 = 2*L * ‖u.val.1‖^2 := by
  dsimp only
  let u := ∑ i ∈ s, c i • graphMode (a i)
  change ‖energySlots u‖^2 = 2*L * ‖u.val.1‖^2
  have hslots : energySlots u = ∑ i ∈ s, c i • modeSlots (a i) := by
    change slotsLinear N (∑ i ∈ s, c i • graphMode (a i)) = _
    rw [map_sum]
    simp only [map_smul, slotsLinear, LinearMap.coe_mk, AddHom.coe_mk, graphMode_slots]
  have hstate : u.val.1 = ∑ i ∈ s, c i • complexMode (a i) := by
    change stateLinear N (∑ i ∈ s, c i • graphMode (a i)) = _
    rw [map_sum]
    rfl
  have H : @inner ℂ (Slots N) _ (energySlots u) (energySlots u) =
      (2*(L:ℂ)) * @inner ℂ (Ltwo N) _ u.val.1 u.val.1 := by
    calc
      _ = @inner ℂ (Slots N) _ (∑ i ∈ s, c i • modeSlots (a i)) (energySlots u) :=
        congrArg (fun w => @inner ℂ (Slots N) _ w (energySlots u)) hslots
      _ = (2*(L:ℂ)) * @inner ℂ (Ltwo N) _ (∑ i ∈ s, c i • complexMode (a i)) u.val.1 := by
        rw [sum_inner,sum_inner,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,modeSlots_inner_energy,hL i hi]
        ring
      _ = _ := congrArg (fun w => (2*(L:ℂ)) * @inner ℂ (Ltwo N) _ w u.val.1) hstate.symm
  simp only [inner_self_eq_norm_sq_to_K] at H
  change ((‖energySlots u‖ : ℝ) : ℂ)^2 =
    (2*(L:ℂ))*((‖u.val.1‖ : ℝ) : ℂ)^2 at H
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul] at H
  exact Complex.ofReal_injective H


open PhysicalSpin HardCoreGraph RepulsivePenalty GatedRayleigh PhysicalLadderEnergy FermionicSector

/-- A nonzero spinor expanded in a single oscillator energy level has
exactly that Rayleigh quotient at zero coupling. The spin equations are
separate from this quadratic-form calculation. -/
theorem spinor_sum_rayleigh_zero {n : ℕ} {I : Type*} (s : Finset I)
    (a : I → Fin (n+2) → ℕ) (c : Configuration (n+2) → I → ℝ)
    (L : ℝ) (hL : ∀ i ∈ s, level (a i) = L)
    (hm : 0 < totalMass (fun σ => ∑ i ∈ s, c σ i • graphMode (a i))) :
    rayleigh 0 (fun σ => ∑ i ∈ s, c σ i • graphMode (a i)) = L := by
  let u : Configuration (n+2) → trappedSubmodule (n+2) :=
    fun σ => ∑ i ∈ s, c σ i • graphMode (a i)
  change rayleigh 0 u = L
  have H := Finset.sum_congr (show (Finset.univ : Finset (Configuration (n+2))) = Finset.univ from rfl)
    (fun σ _ => sum_graphMode_energy s a (c σ) L hL)
  change (∑ σ, ‖energySlots (u σ)‖^2) = ∑ σ, (2*L)*‖(u σ).val.1‖^2 at H
  simp_rw [energySlots_norm, Finset.sum_add_distrib, ← Finset.mul_sum] at H
  rw [rayleigh_eq_oscillator_penalty 0 u hm,zero_mul,add_zero,oscillator,div_eq_iff hm.ne']
  rw [kinetic_eq_norm, trap_eq_norm]
  change _ = (2*L)*totalMass u at H
  have he : (∑ σ, ∑ i, ‖derivativeLinear i (u σ)‖^2) +
      (∑ σ, ∑ i, ‖multiplierLinear i (u σ)‖^2) =
      (∑ σ, ∑ i, ‖(u σ).val.2.1 i‖^2) + (∑ σ, ∑ i, ‖(u σ).val.2.2 i‖^2) := rfl
  linarith

end MaYang.OscillatorModeGraph
