import MaYang.NeumannBoxTransform
import MaYang.RankShiftSmoothIntegrable

/-! The closed-cube free kinetic lower bound for smooth collision-gated states.
Exterior faces carry no Dirichlet condition. -/

open Filter Set MeasureTheory
open scoped BigOperators Topology Interval

namespace MaYang.NeumannGatedLower
open ManyBodyCoordinates NeumannCosineSeed RankShiftSmoothIntegrable

noncomputable def boxVolume (L : ℝ) (n : ℕ) : Measure (Cartesian n) :=
  Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 L))

theorem boxVolume_eq_restrict (L : ℝ) (n : ℕ) :
    boxVolume L n = volume.restrict ((Set.univ : Set (Fin n)).pi (fun _ => Icc 0 L)) := by
  rw [boxVolume, volume_pi]
  exact (Measure.restrict_pi_pi _ _).symm

private noncomputable def coreA {n : ℕ} (L : ℝ) (u : Cartesian n → ℂ)
    (i : Fin n) (x : Cartesian n) : ℝ :=
  (-second L x i / seed L x) * ‖u x‖^2

theorem boxVolume_integrable_of_continuous {n : ℕ} {L : ℝ} {f : Cartesian n → ℝ}
    (hf : Continuous f) : Integrable f (boxVolume L n) := by
  rw [boxVolume_eq_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc))

private theorem coreA_integrable {n : ℕ} {L : ℝ}
    {u : Cartesian n → ℂ} (hu : Continuous u)
    (hgate : ∀ x : Cartesian n, (∀ j, x j ∈ Icc 0 L) → seed L x=0 →
      u =ᶠ[𝓝 x] fun _ => 0) (i : Fin n) :
    Integrable (coreA L u i) (boxVolume L n) := by
  let A := coreA L u i
  let c : Set (Cartesian n) := (Set.univ : Set (Fin n)).pi (fun _ => Icc 0 L)
  have hc : IsCompact c := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hcA : ContinuousOn A c := by
    intro x hx
    by_cases h : seed L x = 0
    · have h0 := hgate x (fun j => hx j (Set.mem_univ j)) h
      have he : A =ᶠ[𝓝 x] fun _ => 0 := h0.mono (fun z hz => by simp [A,coreA,hz])
      exact (continuousAt_const.congr he.symm).continuousWithinAt
    · have H : ContinuousAt A x := ((continuous_second L i).continuousAt.neg.div
        (continuous_seed L).continuousAt h).mul (hu.continuousAt.norm.pow 2)
      exact H.continuousWithinAt
  rw [boxVolume_eq_restrict]
  exact hcA.integrableOn_compact hc

private theorem box_coordinate_lower {m : ℕ} {L : ℝ} (hL : 0 < L)
    {u : Cartesian (m+1) → ℂ} (hu : ContDiff ℝ 1 u)
    (hgate : ∀ x : Cartesian (m+1), (∀ j, x j ∈ Icc 0 L) → seed L x=0 →
      u =ᶠ[𝓝 x] fun _ => 0)
    (i : Fin (m+1)) :
    (∫ x, coreA L u i x ∂boxVolume L (m+1)) ≤
      ∫ x, ‖partialAt u i x‖^2 ∂boxVolume L (m+1) := by
  let A := coreA L u i
  let K := fun x => ‖partialAt u i x‖^2
  have cP : Continuous (partialAt u i) :=
    (hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  have hcK : Continuous K := cP.norm.pow 2
  have hA0 : Integrable A (boxVolume L (m+1)) := coreA_integrable hu.continuous hgate i
  have hK0 : Integrable K (boxVolume L (m+1)) := boxVolume_integrable_of_continuous hcK
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm
  let ν : Measure ℝ := volume.restrict (Icc 0 L)
  let M := boxVolume L m
  letI : SigmaFinite M := by dsimp [M,boxVolume]; infer_instance
  have mp : MeasurePreserving E (ν.prod M) (boxVolume L (m+1)) := by
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => ν) i).symm
  have hA := (mp.integrable_comp_emb E.measurableEmbedding).2 hA0
  have hK := (mp.integrable_comp_emb E.measurableEmbedding).2 hK0
  have hZ : ∀ᵐ z : Cartesian m ∂M, ∀ j, z j ∈ Icc 0 L := by
    change ∀ᵐ z : Cartesian m ∂boxVolume L m, ∀ j, z j ∈ Icc 0 L
    rw [boxVolume_eq_restrict]
    filter_upwards [ae_restrict_mem (μ := volume)
      (MeasurableSet.univ_pi (fun _ : Fin m => measurableSet_Icc (a:=0) (b:=L)))] with z hz
    exact fun j => hz j (Set.mem_univ j)
  have hpw : ∀ᵐ z : Cartesian m ∂M,
      (∫ t : ℝ, (A ∘ E) (t,z) ∂ν) ≤ ∫ t : ℝ, (K ∘ E) (t,z) ∂ν := by
    filter_upwards [hZ] with z hz
    let x (t : ℝ) := i.insertNth (α := fun _ => ℝ) t z
    let g (t : ℝ) := seed L (x t)
    let p (t : ℝ) := first L (x t) i
    let q (t : ℝ) := second L (x t) i
    let v (t : ℝ) := u (x t)
    let v' (t : ℝ) := partialAt u i (x t)
    have cx : Continuous x :=
      continuous_iff_continuousAt.mpr (fun t => (HardCoreDrift.insertNth_hasDerivAt i z t).continuousAt)
    have hg (t : ℝ) : HasDerivAt g (p t) t := by
      simpa only [g,p,x,RankShiftPartition.update_insertNth] using
        hasDerivAt_seed_slice L (i.insertNth 0 z) i t
    have hp (t : ℝ) : HasDerivAt p (q t) t := by
      simpa only [p,q,x,RankShiftPartition.update_insertNth] using
        hasDerivAt_first_slice L (i.insertNth 0 z) i t
    have hv (t : ℝ) : HasDerivAt v (v' t) t :=
      ((hu.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t
        (HardCoreDrift.insertNth_hasDerivAt i z t))
    have hgg (t : ℝ) (ht : t ∈ Icc 0 L) (h : g t = 0) :
        v =ᶠ[𝓝 t] fun _ => 0 := by
      have hbox (j : Fin (m+1)) : x t j ∈ Icc 0 L := by
        refine i.succAboveCases ?_ (fun k => ?_) j
        · simpa [x] using ht
        · simpa [x] using hz k
      exact (cx.continuousAt.eventually (hgate (x t) hbox h))
    have h0 : p 0=0 := first_zero_on_exterior hL _ _ (Or.inl (by simp [x]))
    have h1 : p L=0 := first_zero_on_exterior hL _ _ (Or.inr (by simp [x]))
    have H := NeumannBoxTransform.slice_kinetic_lower hL.le hg hp
      ((continuous_second L i).comp cx) hv (cP.comp cx) hgg h0 h1
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at H
    simpa only [ν, A, K, Function.comp_apply, E, MeasurableEquiv.piFinSuccAbove_symm_apply,
      x, g, q, v, v', coreA] using H
  have H := integral_mono_ae hA.integral_prod_right hK.integral_prod_right hpw
  rw [← integral_prod_symm _ hA, ← integral_prod_symm _ hK] at H
  simp only [Function.comp_apply] at H
  rw [mp.integral_comp E.measurableEmbedding A,mp.integral_comp E.measurableEmbedding K] at H
  exact H


/-- A smooth state cut off near all coincidences obeys the exact Neumann
filling lower bound on the closed box, without any exterior boundary conditions. -/
theorem gated_kinetic_lower {n : ℕ} {L : ℝ} (hL : 0 < L)
    {u : Cartesian n → ℂ} (hu : ContDiff ℝ 1 u)
    (hgate : ∀ x : Cartesian n, (∀ j, x j ∈ Icc 0 L) → seed L x=0 →
      u =ᶠ[𝓝 x] fun _ => 0) :
    NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) n *
      (∫ x, ‖u x‖^2 ∂boxVolume L n) ≤
      (1/2:ℝ) * (∑ i, ∫ x, ‖partialAt u i x‖^2 ∂boxVolume L n) := by
  cases n with
  | zero => simp [NeumannGrandPotential.neumannCost]
  | succ m =>
      let E := NeumannGrandPotential.neumannCost (NeumannGrandPotential.boxCoeff L) (m+1)
      have hA (i : Fin (m+1)) := coreA_integrable hu.continuous hgate i
      have hx : ∀ᵐ x : Cartesian (m+1) ∂boxVolume L (m+1), ∀ j, x j ∈ Icc 0 L := by
        rw [boxVolume_eq_restrict]
        filter_upwards [ae_restrict_mem (μ := volume)
          (MeasurableSet.univ_pi (fun _ : Fin (m+1) => measurableSet_Icc (a:=0) (b:=L)))] with z hz
        exact fun j => hz j (Set.mem_univ j)
      have he : (fun x : Cartesian (m+1) => ∑ i, coreA L u i x) =ᵐ[boxVolume L (m+1)]
          (fun x => (2*E) * ‖u x‖^2) := by
        filter_upwards [hx] with x hbox
        by_cases h : seed L x = 0
        · have hz : u x = 0 := (hgate x hbox h).eq_of_nhds
          simp [coreA,hz]
        · simp only [coreA, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_neg_distrib,
            seed_laplacian]
          rw [show -(-2 * E * seed L x) = (2*E) * seed L x by ring,
            mul_div_cancel_right₀ _ h]
      have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m+1))))
        (fun (i : Fin (m+1)) _ => box_coordinate_lower hL hu hgate i)
      rw [← integral_finset_sum _ (fun i _ => hA i), integral_congr_ae he, integral_const_mul] at H
      change E * (∫ x, ‖u x‖^2 ∂boxVolume L (m+1)) ≤ _
      linarith only [H]

end MaYang.NeumannGatedLower
