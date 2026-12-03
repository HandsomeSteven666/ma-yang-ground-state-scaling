import MaYang.IntervalOrbital
import MaYang.RankShiftSmoothIntegrable

/-! Integrate the exact one-site bound over the other majority coordinates. -/
open MeasureTheory Filter Set
open scoped Interval
namespace MaYang.AttractiveSite
open ManyBodyCoordinates CartesianWeakGraph CoordinateOccupation
open RankShiftSmoothIntegrable IntervalOrbital SpectatorProjection ConstantModeProjection
variable {m : ℕ}

theorem fixed_wall_integrable {u : Cartesian (m+1) → ℂ} (hu : Continuous u)
    (hc : HasCompactSupport u) (i : Fin (m+1)) (c : ℝ) :
    Integrable (fun w : Cartesian m => ‖u (i.insertNth c w)‖^2) := by
  let P : Cartesian (m+1) → Cartesian m := fun x => i.removeNth x
  have hP : Continuous P := continuous_pi fun k => continuous_apply (i.succAbove k)
  let E : Cartesian m → Cartesian (m+1) := fun z => i.insertNth c z
  have hE : Continuous E := by
    apply continuous_pi
    intro k
    refine i.succAboveCases ?_ (fun l => ?_) k
    · simpa [E] using (continuous_const : Continuous (fun _ : Cartesian m => c))
    · simpa [E] using (continuous_apply l : Continuous (fun z : Cartesian m => z l))
  have H := hc.image hP
  have hsup : HasCompactSupport (fun z => ‖u (E z)‖^2) := by
    apply H.of_isClosed_subset isClosed_closure
    apply closure_minimal _ H.isClosed
    intro z hz
    have hn : u (E z) ≠ 0 := fun h => hz (by simp [h])
    exact ⟨E z,subset_closure hn,by simp [E,P]⟩
  exact ((hu.comp hE).norm.pow 2).integrable_of_hasCompactSupport hsup

theorem smooth_site_lower {u : Cartesian (m+1) → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (v : Ltwo (m+1)) (hv : ⇑v =ᵐ[volume] u)
    (i : Fin (m+1)) (c : ℝ) {d a α : ℝ}
    (hD : 0<d) (hA : 0<a) (hα : 0<α) (hcap : d≤3*α/(2*a)) :
    (α/2)*(∫ w : Cartesian m, ∫ r in (c-d)..(c+d), ‖partialAt u i (i.insertNth r w)‖^2) -
      a*(∫ w : Cartesian m, ‖u (i.insertNth c w)‖^2) ≥
      -(a/(2*d*(1-a*d/(3*α)))) *
        ‖coordinateProj i (orbital_memLp c d) (orbital_norm c d hD) v‖^2 := by
  let J := joinCoordinate i
  let B (p : Cartesian m × ℝ) : ℝ := ‖partialAt u i (i.insertNth p.2 p.1)‖^2
  let G (w : Cartesian m) : ℝ := ∫ r in (c-d)..(c+d), B (w,r)
  let W (w : Cartesian m) : ℝ := ‖u (i.insertNth c w)‖^2
  let L (w : Cartesian m) : ℝ := ‖∫ r, orbital c d r • u (i.insertNth r w)‖^2
  let coef := a/(2*d*(1-a*d/(3*α)))
  have hDeri : Continuous (partialAt u i) :=
    (hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  have hK : Integrable (fun z => ‖partialAt u i z‖^2) := by
    exact (hDeri.norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp))
  have hB : Integrable B (volume.prod volume) :=
    ((joinCoordinate_volume i).integrable_comp_emb J.measurableEmbedding).2 hK
  have hG : Integrable G := by
    have hS : MeasurableSet {p : Cartesian m × ℝ | p.2∈Ioc (c-d) (c+d)} :=
      measurable_snd measurableSet_Ioc
    have hI : Integrable (fun w : Cartesian m => ∫ r : ℝ,
        Set.indicator {p : Cartesian m × ℝ | p.2∈Ioc (c-d) (c+d)} B (w,r)) :=
      (hB.indicator hS).integral_prod_left
    refine hI.congr ?_
    filter_upwards with w
    unfold G
    rw [intervalIntegral.integral_of_le (by linarith),← integral_indicator measurableSet_Ioc]
    rfl
  have hW : Integrable W := fixed_wall_integrable hu.continuous hc i c
  have hL : Integrable L := by
    have hP := sectionPairing_congr_ae (η:=orbital c d)
      ((toCoordinate_ae i v).trans ((joinCoordinate_volume i).quasiMeasurePreserving.ae_eq_comp hv))
    apply ((sectionPairing_memLp (orbital_memLp c d) (Lp.memLp (toCoordinate i v))).integrable_norm_pow
      (by norm_num : (2:ℕ) ≠ 0)).congr
    filter_upwards [hP] with w hw
    exact congrArg (fun z : ℂ => ‖z‖^2) hw
  have hineq (w : Cartesian m) : -coef*L w ≤ (α/2)*G w-a*W w := by
    have hder (r : ℝ) : HasDerivAt (fun y => u (i.insertNth y w))
        (partialAt u i (i.insertNth r w)) r :=
      ((hu.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt r
        (HardCoreDrift.insertNth_hasDerivAt i w r))
    have hC : Continuous (fun r : ℝ => (i.insertNth r w : Cartesian (m+1))) :=
      continuous_iff_continuousAt.2 fun r => (HardCoreDrift.insertNth_hasDerivAt i w r).continuousAt
    exact local_at_center hder (hDeri.comp hC) c hD hA hα hcap
  have hi := integral_mono ((hL.const_mul (-coef)))
    ((hG.const_mul (α/2)).sub (hW.const_mul a)) hineq
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hG.const_mul _) (hW.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at hi
  rw [coordinateProj_norm_sq_of_ae i (orbital_memLp c d) (orbital_norm c d hD) v hv]
  exact hi

end MaYang.AttractiveSite
