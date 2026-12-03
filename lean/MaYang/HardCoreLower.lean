import MaYang.HardCoreDrift

/-! Ground-state transform for compact oscillator tests away from collisions. -/
open scoped BigOperators
open MeasureTheory Set
set_option maxHeartbeats 1800000
namespace MaYang.HardCoreDrift
open ManyBodyCoordinates

variable {m : ℕ}

private theorem driftDiag_contDiffAt {N : ℕ} (x : Cartesian N)
    (hx : Function.Injective x) (i : Fin N) :
    ContDiffAt ℝ 1 (fun y => driftDiag y i) x := by
  unfold driftDiag
  refine contDiffAt_const.add (ContDiffAt.sum ?_)
  intro j _
  by_cases h : i = j
  · subst j
    simpa only [invGap_diag, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : Cartesian N => (0:ℝ)) x)
  · exact ((((contDiff_apply ℝ ℝ i).contDiffAt).sub (contDiff_apply ℝ ℝ j).contDiffAt).inv
      (sub_ne_zero.mpr (fun he => h (hx he)))).pow 2

private theorem driftDiag_mul_continuous {N : ℕ} {u : Cartesian N → ℝ}
    (hu : Continuous u) (hs : ∀ x ∈ tsupport u, Function.Injective x) (i : Fin N) :
    Continuous (fun x => driftDiag x i * u x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact (driftDiag_contDiffAt x (hs x hx) i).continuousAt.mul hu.continuousAt
  · have he : u =ᶠ[nhds x] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact by_contra (fun hn => hy (subset_closure hn))
    have hz : (fun y => driftDiag y i * u y) =ᶠ[nhds x] fun _ => (0:ℝ) := by
      filter_upwards [he] with y hy
      simp only [hy, Pi.zero_apply, mul_zero]
    exact (continuousAt_const : ContinuousAt (fun _ : Cartesian N => (0:ℝ)) x).congr_of_eventuallyEq hz

/-- Exact scalar test-function factorization of the hard-core oscillator excess. -/
theorem integrated_drift_squares {u : Cartesian (m+1) → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : ∀ x ∈ tsupport u, Function.Injective x) :
    (∫ x, ∑ i, (fderiv ℝ u x (Pi.single i 1) + drift x i * u x)^2) =
    ∫ x, ((∑ i, (fderiv ℝ u x (Pi.single i 1))^2) +
      (∑ i, (x i)^2) * (u x)^2 - ((m+1 : ℕ) : ℝ)^2 * (u x)^2) := by
  let S : Cartesian (m+1) → ℝ := fun x => u x * u x
  let d (i : Fin (m+1)) (x : Cartesian (m+1)) : ℝ := fderiv ℝ u x (Pi.single i 1)
  let c (i : Fin (m+1)) (x : Cartesian (m+1)) : ℝ :=
    driftDiag x i * S x + drift x i * fderiv ℝ S x (Pi.single i 1)
  let q (x : Cartesian (m+1)) : ℝ :=
    (∑ i, d i x ^ 2) + (∑ i, (x i)^2) * S x - ((m+1 : ℕ) : ℝ)^2 * S x
  have hSc : HasCompactSupport S := hc.mul_left
  have hSs : ∀ x ∈ tsupport S, Function.Injective x := by
    intro x hx
    apply hs x
    apply (closure_mono ?_) hx
    intro y hy
    change S y ≠ 0 at hy
    change u y ≠ 0
    exact fun h0 => hy (by simp [S,h0])
  have hdc (i : Fin (m+1)) : Continuous (d i) :=
    (hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  have hds (i : Fin (m+1)) : HasCompactSupport (d i) := hc.fderiv_apply ℝ _
  have hScd : ContDiff ℝ 1 S := hu.mul hu
  have hcross (i : Fin (m+1)) (x : Cartesian (m+1)) :
      c i x = (driftDiag x i * u x) * u x + 2 * (drift x i * u x) * d i x := by
    have hF : fderiv ℝ S x (Pi.single i 1) = u x * d i x + u x * d i x := by
      dsimp [S,d]
      rw [fderiv_mul (hu.differentiable le_rfl x) (hu.differentiable le_rfl x)]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply, smul_eq_mul]
    change driftDiag x i * S x + drift x i * fderiv ℝ S x (Pi.single i 1) = _
    rw [hF]
    dsimp only [S]
    ring
  have hic (i : Fin (m+1)) : Integrable (c i) := by
    have e : c i = fun x => (driftDiag x i * u x) * u x + 2 * (drift x i * u x) * d i x :=
      funext (hcross i)
    rw [e]
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((driftDiag_mul_continuous hu.continuous hs i).mul hu.continuous).add
        ((continuous_const.mul (drift_mul_smooth_of_support hu hs i).continuous).mul (hdc i))
    · exact (HasCompactSupport.mul_left hc).add (HasCompactSupport.mul_left (hds i))
  have hia : Integrable (fun x => ∑ i, d i x ^ 2) := by
    exact integrable_finset_sum _ fun i _ => (hdc i |>.pow 2).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using (hds i).mul_left (f := d i))
  have hib : Integrable (fun x => (∑ i, (x i)^2) * S x) :=
    ((continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2).mul
      hScd.continuous).integrable_of_hasCompactSupport hSc.mul_left
  have hie : Integrable (fun x => ((m+1 : ℕ) : ℝ)^2 * S x) :=
    (continuous_const.mul hScd.continuous).integrable_of_hasCompactSupport hSc.mul_left
  have hiq : Integrable q := (hia.add hib).sub hie
  have hq (x : Cartesian (m+1)) : q x = (∑ i, d i x ^ 2) + (∑ i, (x i)^2) * (u x)^2 - ((m+1 : ℕ) : ℝ)^2 * (u x)^2 := by
    dsimp only [q,S]; ring
  change (∫ x, ∑ i, (d i x + drift x i * u x)^2) =
    ∫ x, ((∑ i, d i x ^ 2) + (∑ i, (x i)^2) * (u x)^2 - ((m+1 : ℕ) : ℝ)^2 * (u x)^2)
  simp only [← hq]
  calc
    _ = ∫ x, q x + ∑ i, c i x := by
      apply integral_congr_ae
      filter_upwards [MaYang.ae_injective_coordinates (I := Fin (m+1))] with x hx
      have hh := drift_square_identity x hx
      calc
        (∑ i, (d i x + drift x i * u x)^2) =
            (∑ i, (d i x)^2) + ((∑ i, ((drift x i)^2 - driftDiag x i)) * (u x)^2
              + ∑ i, c i x) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [hcross]
            ring
        _ = _ := by rw [hh]; dsimp only [q,S]; ring
    _ = _ := by
      rw [integral_add hiq (integrable_finset_sum _ fun i _ => hic i),
        integral_finset_sum _ (fun i _ => hic i)]
      simp only [show ∀ i, (∫ x, c i x) = 0 from
          fun i => integral_drift_product_rule i hScd hSc hSs,Finset.sum_const_zero,add_zero]

/-- N²/2 bound on smooth real compact tests supported away from coincidence walls. -/
theorem smooth_real_hardCore_lower {u : Cartesian (m+1) → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : ∀ x ∈ tsupport u, Function.Injective x) :
    0 ≤ ∫ x, ((∑ i, (fderiv ℝ u x (Pi.single i 1))^2) +
      (∑ i, (x i)^2) * (u x)^2 - ((m+1 : ℕ) : ℝ)^2 * (u x)^2) := by
  rw [← integrated_drift_squares hu hc hs]
  exact integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Squared norm splits into the original two real components. -/
private theorem sq_norm_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem tsupport_clm_subset {E F G : Type*}
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (u : E → F) : tsupport (fun x => L (u x)) ⊆ tsupport u :=
  closure_mono (fun x h => fun hz => h (show L (u x) = 0 by rw [hz, map_zero]))

private theorem component_fderiv {N : ℕ} (L : ℂ →L[ℝ] ℝ)
    {u : Cartesian N → ℂ} (hu : ContDiff ℝ 1 u) (x v : Cartesian N) :
    fderiv ℝ (fun y => L (u y)) x v = L (fderiv ℝ u x v) := by
  exact congrArg (fun A : Cartesian N →L[ℝ] ℝ => A v)
    (L.hasFDerivAt.comp x (hu.differentiable le_rfl x).hasFDerivAt).fderiv

/-- The oscillator excess density in the complex spatial component. -/
noncomputable def hardCoreExcess {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Cartesian N → F) (x : Cartesian N) : ℝ :=
  (∑ i, ‖fderiv ℝ u x (Pi.single i 1)‖ ^ 2) +
    ((∑ i, (x i)^2) - (N : ℝ)^2) * ‖u x‖ ^ 2

/-- The oscillator excess density is integrable for every compact C¹ test. -/
theorem hardCoreExcess_integrable {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Cartesian N → F}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) : Integrable (hardCoreExcess u) := by
  apply Integrable.add
  · apply integrable_finset_sum
    intro i _
    have hd := (hu.continuous_fderiv_apply le_rfl).comp
      (continuous_id.prodMk (continuous_const (y := Pi.single i 1)))
    have hs := hc.fderiv_apply ℝ (Pi.single i 1)
    exact (hd.norm.pow 2).integrable_of_hasCompactSupport
      (hs.comp_left (g := fun z : F => ‖z‖ ^ 2) (by simp))
  · exact (((continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2).sub
      continuous_const).mul (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun z : F => ‖z‖ ^ 2) (by simp)).mul_left

/-- Sharp hard-core lower bound on compact C¹ complex wall-avoiding tests. -/
theorem smooth_complex_hardCore_lower {u : Cartesian (m+1) → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : ∀ x ∈ tsupport u, Function.Injective x) :
    0 ≤ ∫ x, hardCoreExcess u x := by
  let R : Cartesian (m+1) → ℝ := fun x => (u x).re
  let I : Cartesian (m+1) → ℝ := fun x => (u x).im
  have hR : ContDiff ℝ 1 R := Complex.reCLM.contDiff.comp hu
  have hI : ContDiff ℝ 1 I := Complex.imCLM.contDiff.comp hu
  have hRS : tsupport R ⊆ tsupport u := tsupport_clm_subset Complex.reCLM u
  have hIS : tsupport I ⊆ tsupport u := tsupport_clm_subset Complex.imCLM u
  have hRc : HasCompactSupport R := hc.of_isClosed_subset isClosed_closure hRS
  have hIc : HasCompactSupport I := hc.of_isClosed_subset isClosed_closure hIS
  have hReal {w : Cartesian (m+1) → ℝ} (hw : ContDiff ℝ 1 w)
      (hwc : HasCompactSupport w) (hws : ∀ x ∈ tsupport w, Function.Injective x) :
      0 ≤ ∫ x, hardCoreExcess w x := by
    have he : (∫ x, hardCoreExcess w x) =
        ∫ x, ((∑ i, (fderiv ℝ w x (Pi.single i 1))^2) +
          (∑ i, (x i)^2) * (w x)^2 - ((m+1 : ℕ) : ℝ)^2 * (w x)^2) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [hardCoreExcess, Real.norm_eq_abs, sq_abs]
      ring
    rw [he]
    exact smooth_real_hardCore_lower hw hwc hws
  have he (x : Cartesian (m+1)) :
      hardCoreExcess u x = hardCoreExcess R x + hardCoreExcess I x := by
    have hr (i : Fin (m+1)) :
        fderiv ℝ R x (Pi.single i 1) = (fderiv ℝ u x (Pi.single i 1)).re :=
      component_fderiv Complex.reCLM hu x _
    have hi (i : Fin (m+1)) :
        fderiv ℝ I x (Pi.single i 1) = (fderiv ℝ u x (Pi.single i 1)).im :=
      component_fderiv Complex.imCLM hu x _
    simp only [hardCoreExcess, hr, hi, R, I, Real.norm_eq_abs, sq_abs, sq_norm_complex,
      Finset.sum_add_distrib]
    ring
  simp_rw [he]
  rw [integral_add (hardCoreExcess_integrable hR hRc) (hardCoreExcess_integrable hI hIc)]
  exact add_nonneg (hReal hR hRc (fun x hx => hs x (hRS hx)))
    (hReal hI hIc (fun x hx => hs x (hIS hx)))

/-- The same sharp lower bound summed over the actual finite spin labels. -/
theorem smooth_spin_hardCore_lower {u : (Fin (m+1) → Bool) → Cartesian (m+1) → ℂ}
    (hu : ∀ σ, ContDiff ℝ 1 (u σ)) (hc : ∀ σ, HasCompactSupport (u σ))
    (hs : ∀ σ x, x ∈ tsupport (u σ) → Function.Injective x) :
    0 ≤ ∫ x, ∑ σ, hardCoreExcess (u σ) x := by
  rw [integral_finset_sum _ (fun σ _ => hardCoreExcess_integrable (hu σ) (hc σ))]
  exact Finset.sum_nonneg fun σ _ => smooth_complex_hardCore_lower (hu σ) (hc σ) (hs σ)

end MaYang.HardCoreDrift
