import MaYang.OscillatorModeForm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Variational Bessel bound in the actual kinetic-plus-trap energy slots. -/
open MeasureTheory Filter
open scoped BigOperators
namespace MaYang.OscillatorBessel
open ManyBodyCoordinates CartesianWeakGraph TrappedGraphLinear
open HermiteProduct HermiteTensorComplete OscillatorModeForm
variable {N : ℕ}

noncomputable def level (a : Fin N → ℕ) : ℝ := ∑ i, ((a i : ℝ)+1/2)

theorem level_pos [Nonempty (Fin N)] (a : Fin N → ℕ) : 0 < level a := by
  unfold level
  exact Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty

noncomputable abbrev Slots (N : ℕ) :=
  PiLp 2 (fun _ : Fin N ⊕ Fin N => Ltwo N)

noncomputable def energySlots (p : trappedSubmodule N) : Slots N :=
  (WithLp.equiv 2 _).symm (fun k => match k with
    | .inl i => p.val.2.1 i
    | .inr i => p.val.2.2 i)

noncomputable def modeSlots (a : Fin N → ℕ) : Slots N :=
  (WithLp.equiv 2 _).symm (fun k => match k with
    | .inl i => ofRealLtwo (partialMode_memLp a i)
    | .inr i => ofRealLtwo (product_x_memLp a i))

theorem energySlots_norm (p : trappedSubmodule N) :
    ‖energySlots p‖^2 = (∑ i, ‖p.val.2.1 i‖^2) + (∑ i, ‖p.val.2.2 i‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  rfl

theorem modeSlots_inner_energy (a : Fin N → ℕ) (p : trappedSubmodule N) :
    @inner ℂ (Slots N) _ (modeSlots a) (energySlots p) =
      (2 * (level a : ℂ)) * @inner ℂ (Ltwo N) _ (complexMode a) p.val.1 := by
  classical
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  have he (k : Fin N) := coordinateForm_eq_eigen a k p
  simp only [coordinateForm, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_natCast] at he
  have h (k : Fin N) :
      @inner ℂ (Ltwo N) _ (ofRealLtwo (partialMode_memLp a k)) (p.val.2.1 k) +
      @inner ℂ (Ltwo N) _ (ofRealLtwo (product_x_memLp a k)) (p.val.2.2 k) =
      (2 * (((a k : ℝ)+1/2 : ℝ) : ℂ)) *
        @inner ℂ (Ltwo N) _ (complexMode a) p.val.1 := by
    norm_num [Complex.ofReal_div] at he ⊢
    linear_combination 2 * he k
  change (∑ i, @inner ℂ (Ltwo N) _ (ofRealLtwo (partialMode_memLp a i)) (p.val.2.1 i)) +
      (∑ i, @inner ℂ (Ltwo N) _ (ofRealLtwo (product_x_memLp a i)) (p.val.2.2 i)) = _
  rw [← Finset.sum_add_distrib]
  simp_rw [h, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, level, Complex.ofReal_sum]

private theorem ofRealLtwo_inner_ofReal {f g : Cartesian N → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    @inner ℂ (Ltwo N) _ (ofRealLtwo hf) (ofRealLtwo hg) = ((∫ x, f x * g x : ℝ) : ℂ) := by
  rw [ofRealLtwo_inner, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(Complex.ofRealCLM.comp_memLp' hg).coeFn_toLp] with x hx
  change (ofRealLtwo hg) x = (g x : ℂ) at hx
  rw [hx,Complex.real_smul,Complex.ofReal_mul]

theorem modeSlots_inner_mode (a b : Fin N → ℕ) [Decidable (a=b)] :
    @inner ℂ (Slots N) _ (modeSlots a) (modeSlots b) =
      if a=b then 2*(level b : ℂ) else 0 := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  change (∑ i, @inner ℂ (Ltwo N) _ (ofRealLtwo (partialMode_memLp a i))
      (ofRealLtwo (partialMode_memLp b i))) +
      (∑ i, @inner ℂ (Ltwo N) _ (ofRealLtwo (product_x_memLp a i))
      (ofRealLtwo (product_x_memLp b i))) = _
  simp_rw [ofRealLtwo_inner_ofReal, ← Complex.ofReal_sum, ← Complex.ofReal_add]
  have h := product_form_energy a b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  split_ifs with hab
  · simp only [hab,if_pos rfl, mul_one] at h
    subst a
    simp at h
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1
    unfold level
    linarith
  · simp only [if_neg hab,mul_zero] at h
    rw [← Complex.ofReal_zero]
    congr 1
    linarith

noncomputable def normalizedSlots (a : Fin N → ℕ) : Slots N :=
  ((Real.sqrt (2*level a))⁻¹ : ℝ) • modeSlots a

theorem normalizedSlots_orthonormal [Nonempty (Fin N)] :
    Orthonormal ℂ (@normalizedSlots N) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  by_cases h : a=b
  · subst b
    let D := Real.sqrt (2*level a)
    have hp : 0 < 2*level a := by linarith [level_pos a]
    have hs : D ≠ 0 := Real.sqrt_ne_zero'.mpr hp
    have hD : D^2 = 2*level a := Real.sq_sqrt hp.le
    have hn : normalizedSlots a = ((D)⁻¹ : ℝ) • modeSlots a := rfl
    rw [if_pos rfl,hn,← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, modeSlots_inner_mode, if_pos rfl]
    exact_mod_cast (show D⁻¹ * (D⁻¹ * (2*level a)) = 1 by
      rw [← hD]
      field_simp
      ring)
  · rw [if_neg h]
    simp only [normalizedSlots, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, modeSlots_inner_mode, if_neg h, mul_zero]

theorem normalizedSlots_inner_norm_sq [Nonempty (Fin N)]
    (a : Fin N → ℕ) (p : trappedSubmodule N) :
    ‖@inner ℂ (Slots N) _ (normalizedSlots a) (energySlots p)‖^2 =
      (2*level a)*‖@inner ℂ (Ltwo N) _ (complexMode a) p.val.1‖^2 := by
  let D := Real.sqrt (2*level a)
  have hp : 0 < 2*level a := by linarith [level_pos a]
  have hs : D ≠ 0 := Real.sqrt_ne_zero'.mpr hp
  have hD : D^2 = 2*level a := Real.sq_sqrt hp.le
  have hn : normalizedSlots a = ((D)⁻¹ : ℝ) • modeSlots a := rfl
  rw [hn, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, modeSlots_inner_energy]
  simp only [norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← hD, ← mul_assoc]
  congr 1
  field_simp
  nlinarith [congrArg (fun v : ℝ => v^2) hD]

theorem energySlots_summable [Nonempty (Fin N)] (p : trappedSubmodule N) :
    Summable (fun a : Fin N → ℕ => (2*level a)*
      ‖@inner ℂ (Ltwo N) _ (complexMode a) p.val.1‖^2) := by
  simpa only [normalizedSlots_inner_norm_sq] using
    normalizedSlots_orthonormal.inner_products_summable (energySlots p)

theorem energySlots_tsum_le [Nonempty (Fin N)] (p : trappedSubmodule N) :
    (∑' a : Fin N → ℕ, (2 * level a) *
        ‖@inner ℂ (Ltwo N) _ (complexMode a) p.val.1‖^2) ≤ ‖energySlots p‖^2 := by
  have h := normalizedSlots_orthonormal.tsum_inner_products_le (energySlots p)
  simpa only [normalizedSlots_inner_norm_sq] using h

end MaYang.OscillatorBessel
