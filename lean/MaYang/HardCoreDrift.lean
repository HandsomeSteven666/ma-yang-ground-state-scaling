import MaYang.SlaterCutoff

/-! Exact finite algebra for the hard-core oscillator drift away from the walls. -/
open scoped BigOperators
namespace MaYang.HardCoreDrift
open ManyBodyCoordinates
variable {N : ℕ}

noncomputable def invGap (x : Cartesian N) (i j : Fin N) : ℝ := (x i - x j)⁻¹

noncomputable def logGap (x : Cartesian N) (i : Fin N) : ℝ := ∑ j, invGap x i j

noncomputable def drift (x : Cartesian N) (i : Fin N) : ℝ := x i - logGap x i

noncomputable def driftDiag (x : Cartesian N) (i : Fin N) : ℝ :=
  1 + ∑ j, (invGap x i j)^2

@[simp] theorem invGap_diag (x : Cartesian N) (i : Fin N) : invGap x i i = 0 := by
  simp [invGap]

theorem invGap_anti (x : Cartesian N) (i j : Fin N) : invGap x j i = -invGap x i j := by
  rw [invGap,invGap,show x j-x i = -(x i-x j) by ring,inv_neg]

theorem weighted_pair (x : Cartesian N) (hx : Function.Injective x) (i j : Fin N) :
    x i * invGap x i j + x j * invGap x j i = if i = j then 0 else 1 := by
  classical
  by_cases h : i = j
  · subst j; simp
  · rw [if_neg h,invGap_anti x i j]
    have hn : x i-x j ≠ 0 := sub_ne_zero.mpr (fun he => h (hx he))
    calc
      _ = (x i-x j) * invGap x i j := by ring
      _ = 1 := by exact mul_inv_cancel₀ hn

theorem weighted_logGap (x : Cartesian N) (hx : Function.Injective x) :
    2 * (∑ i, x i * logGap x i) = (N:ℝ)^2 - N := by
  classical
  have hs : (∑ i, ∑ j, x j * invGap x j i) = ∑ i, ∑ j, x i * invGap x i j :=
    Finset.sum_comm
  have he : (∑ i, x i * logGap x i) = ∑ i, ∑ j, x i * invGap x i j := by
    simp only [logGap, Finset.mul_sum]
  have hh : 2 * (∑ i, ∑ j, x i * invGap x i j) =
      ∑ i, ∑ j, (x i * invGap x i j + x j * invGap x j i) := by
    simp only [Finset.sum_add_distrib,hs,two_mul]
  rw [he,hh]
  simp_rw [weighted_pair x hx]
  have hi (i : Fin N) : (∑ j : Fin N, if i = j then (0:ℝ) else 1) = N - 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have h : (∑ j ∈ (Finset.univ : Finset (Fin N)).erase i, if i=j then (0:ℝ) else 1) =
        ∑ _j ∈ (Finset.univ : Finset (Fin N)).erase i, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact if_neg (Finset.ne_of_mem_erase hj).symm
    rw [h]
    have hn : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
    simp [Finset.card_erase_of_mem (Finset.mem_univ i),Nat.cast_sub hn]
  simp_rw [hi]
  simp
  ring

noncomputable def cross (x : Cartesian N) (i j k : Fin N) : ℝ :=
  if j = k then 0 else invGap x i j * invGap x i k

theorem cross_cycle (x : Cartesian N) (hx : Function.Injective x) (i j k : Fin N) :
    cross x i j k + cross x j k i + cross x k i j = 0 := by
  classical
  by_cases hij : i = j
  · subst j; simp [cross]
  by_cases hjk : j = k
  · subst k; simp [cross,hij]
  by_cases hki : k = i
  · subst k; simp [cross,hij]
  have a : x i-x j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hx h))
  have b : x j-x k ≠ 0 := sub_ne_zero.mpr (fun h => hjk (hx h))
  have c : x k-x i ≠ 0 := sub_ne_zero.mpr (fun h => hki (hx h))
  rw [cross,if_neg hjk,cross,if_neg hki,cross,if_neg hij]
  rw [invGap_anti x k i,invGap_anti x i j,invGap_anti x j k]
  unfold invGap
  field_simp
  ring

theorem cross_sum_zero (x : Cartesian N) (hx : Function.Injective x) :
    (∑ i, ∑ j, ∑ k, cross x i j k) = 0 := by
  classical
  let S := ∑ i, ∑ j, ∑ k, cross x i j k
  have h₁ : (∑ i, ∑ j, ∑ k, cross x j k i) = S := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_comm
  have h₂ : (∑ i, ∑ j, ∑ k, cross x k i j) = S := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))
      (f := fun j k => cross x k _ j)]
    exact Finset.sum_comm
  have hh : S + S + S = 0 := by
    calc
      _ = S + (∑ i, ∑ j, ∑ k, cross x j k i) + (∑ i, ∑ j, ∑ k, cross x k i j) := by rw [h₁,h₂]
      _ = ∑ i, ∑ j, ∑ k, (cross x i j k + cross x j k i + cross x k i j) := by
        simp only [S,Finset.sum_add_distrib]
      _ = 0 := by simp_rw [cross_cycle x hx,Finset.sum_const_zero]
  linarith


theorem logGap_sq (x : Cartesian N) (hx : Function.Injective x) :
    (∑ i, (logGap x i)^2) = ∑ i, ∑ j, (invGap x i j)^2 := by
  classical
  have ih (i j : Fin N) :
      (∑ k, invGap x i j * invGap x i k) =
        (invGap x i j)^2 + ∑ k, cross x i j k := by
    have eq (k : Fin N) : invGap x i j * invGap x i k =
        (if k=j then (invGap x i j)^2 else 0) + cross x i j k := by
      by_cases h : k=j
      · subst k; simp [cross,pow_two]
      · simp [cross,h,Ne.symm h]
    simp_rw [eq]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq' Finset.univ j]
    simp
  have h (i : Fin N) : (logGap x i)^2 =
      (∑ j, (invGap x i j)^2) + ∑ j, ∑ k, cross x i j k := by
    unfold logGap
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum,ih,Finset.sum_add_distrib]
  simp_rw [h,Finset.sum_add_distrib,cross_sum_zero x hx,add_zero]

theorem drift_square_identity (x : Cartesian N) (hx : Function.Injective x) :
    (∑ i, ((drift x i)^2 - driftDiag x i)) = (∑ i, x i ^ 2) - (N:ℝ)^2 := by
  have h (i : Fin N) : (drift x i)^2 - driftDiag x i =
      x i ^ 2 - 2 * (x i * logGap x i) + (logGap x i)^2 -
      (1 + ∑ j, (invGap x i j)^2) := by unfold drift driftDiag; ring
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [← Finset.mul_sum,weighted_logGap x hx,logGap_sq x hx]
  simp
  ring

open scoped ContDiff Topology

theorem drift_coordinate_derivative (x : Cartesian N) (hx : Function.Injective x) (i : Fin N) :
    HasDerivAt (fun t : ℝ => drift (Function.update x i t) i) (driftDiag x i) (x i) := by
  classical
  have hh (j : Fin N) :
      HasDerivAt (fun t : ℝ => invGap (Function.update x i t) i j)
        (-(invGap x i j)^2) (x i) := by
    by_cases h : i=j
    · subst j
      simpa using (hasDerivAt_const (x i) (0:ℝ))
    · have hh := ((hasDerivAt_id (x i)).sub_const (x j)).inv
          (sub_ne_zero.mpr (fun e => h (hx e)))
      convert hh using 1
      · funext t
        simp [invGap,Function.update_of_ne (Ne.symm h),id_def]
      · simp [invGap,div_eq_mul_inv,inv_pow,id_def]
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun j _ => hh j)
  have hm := (hasDerivAt_id (x i)).sub hsum
  convert hm using 1
  · ext t
    simp [drift,logGap,id_def]
  · dsimp [driftDiag]
    simp [Finset.sum_neg_distrib,sub_neg_eq_add]


theorem drift_contDiffAt (x : Cartesian N) (hx : Function.Injective x) (i : Fin N) :
    ContDiffAt ℝ 1 (fun y => drift y i) x := by
  classical
  unfold drift logGap
  refine ((contDiff_apply ℝ ℝ i).contDiffAt).sub (ContDiffAt.sum ?_)
  intro j _
  by_cases h : i=j
  · subst j
    simpa only [invGap_diag] using
      (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : Cartesian N => (0:ℝ)) x)
  · change ContDiffAt ℝ 1 (fun y => (y i - y j)⁻¹) x
    exact (((contDiff_apply ℝ ℝ i).sub (contDiff_apply ℝ ℝ j)).contDiffAt).inv
      (sub_ne_zero.mpr (fun he => h (hx he)))

theorem drift_fderiv_coordinate (x : Cartesian N) (hx : Function.Injective x) (i : Fin N) :
    fderiv ℝ (fun y => drift y i) x (Pi.single i 1) = driftDiag x i := by
  classical
  let A : ℝ → Cartesian N := fun t => Function.update x i t
  let L : ℝ →L[ℝ] Cartesian N :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (Pi.single i 1)
  have hform : A = fun t => L t + Function.update x i 0 := by
    ext t j
    by_cases h : j = i
    · subst j
      simp [A,L,Pi.smul_apply]
    · simp [A,L,Pi.smul_apply,Pi.single_eq_of_ne h,Function.update_of_ne h]
  have hA : HasDerivAt A (Pi.single i 1) (x i) := by
    rw [hform]
    simpa [L] using L.hasDerivAt.add_const (Function.update x i 0)
  have hX : A (x i) = x := Function.update_eq_self i x
  have hd : DifferentiableAt ℝ (fun y => drift y i) (A (x i)) := by
    rw [hX]
    exact (drift_contDiffAt x hx i).differentiableAt le_rfl
  have hC := hd.hasFDerivAt.comp_hasDerivAt (x i) hA
  have hE := (drift_coordinate_derivative x hx i).unique hC
  simpa [hX] using hE.symm

open MeasureTheory Set Filter

theorem drift_mul_smooth_of_support {f : Cartesian N → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : ∀ x ∈ tsupport f, Function.Injective x) (i : Fin N) :
    ContDiff ℝ 1 (fun x => drift x i * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (drift_contDiffAt x (hs x hx) i).mul hf.contDiffAt
  · have he : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact by_contra (fun hn => hy (subset_closure hn))
    have hz : (fun y => drift y i * f y) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [he] with y hy
      simp only [hy,Pi.zero_apply,mul_zero]
    exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : Cartesian N => (0:ℝ)) x).congr_of_eventuallyEq hz


theorem insertNth_hasDerivAt {m : ℕ} (i : Fin (m+1)) (z : Cartesian m) (t : ℝ) :
    HasDerivAt (fun u : ℝ => i.insertNth (α := fun _ => ℝ) u z) (Pi.single i 1) t := by
  classical
  let L : ℝ →L[ℝ] Cartesian (m+1) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (Pi.single i 1)
  have hform : (fun u : ℝ => i.insertNth (α := fun _ => ℝ) u z) =
      fun u => L u + i.insertNth 0 z := by
    funext u
    ext j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · simp [L,Pi.smul_apply]
    · simp [L,Pi.smul_apply,Pi.single_eq_of_ne (Fin.succAbove_ne i k)]
  rw [hform]
  simpa [L] using L.hasDerivAt.add_const (i.insertNth 0 z)

theorem integral_fderiv_coordinate_eq_zero {m : ℕ} (i : Fin (m+1))
    {f : Cartesian (m+1) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ x, fderiv ℝ f x (Pi.single i 1)) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i
  have hvol := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm
  change MeasurePreserving e.symm (volume.prod volume) volume at hvol
  let D : Cartesian (m+1) → ℝ := fun x => fderiv ℝ f x (Pi.single i 1)
  have hd : Continuous D :=
    (hf.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  have hD : Integrable (D ∘ e.symm) (volume.prod volume) :=
    (hvol.integrable_comp_emb e.symm.measurableEmbedding).2
      (hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _))
  have hF : Integrable (f ∘ e.symm) (volume.prod volume) :=
    (hvol.integrable_comp_emb e.symm.measurableEmbedding).2
      (hf.continuous.integrable_of_hasCompactSupport hc)
  change (∫ x, D x) = 0
  rw [← hvol.integral_comp e.symm.measurableEmbedding D]
  change (∫ x, (D ∘ e.symm) x ∂volume.prod volume) = 0
  rw [integral_prod_symm _ hD]
  have hz : (fun z : Cartesian m => ∫ t : ℝ, (D ∘ e.symm) (t,z)) =ᵐ[volume] (0 : Cartesian m → ℝ) := by
    filter_upwards [hD.prod_left_ae,hF.prod_left_ae] with z hDz hFz
    have hh (t : ℝ) : HasDerivAt (fun t : ℝ => (f ∘ e.symm) (t,z)) ((D ∘ e.symm) (t,z)) t := by
      simpa only [D,e,Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply]
        using ((hf.differentiable le_rfl (i.insertNth t z)).hasFDerivAt.comp_hasDerivAt t
          (insertNth_hasDerivAt i z t))
    exact integral_eq_zero_of_hasDerivAt_of_integrable hh hDz hFz
  rw [integral_congr_ae hz]
  simp


theorem drift_mul_compact {f : Cartesian N → ℝ} (hc : HasCompactSupport f) (i : Fin N) :
    HasCompactSupport (fun x => drift x i * f x) := by
  exact HasCompactSupport.mul_left (f := fun x => drift x i) hc

theorem integral_drift_product_rule {m : ℕ} (i : Fin (m+1))
    {f : Cartesian (m+1) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hs : ∀ x ∈ tsupport f, Function.Injective x) :
    (∫ x, (driftDiag x i * f x + drift x i * fderiv ℝ f x (Pi.single i 1))) = 0 := by
  have h := integral_fderiv_coordinate_eq_zero i (drift_mul_smooth_of_support hf hs i)
    (drift_mul_compact hc i)
  rw [← h]
  apply integral_congr_ae
  filter_upwards [MaYang.ae_injective_coordinates (I := Fin (m+1))] with x hx
  rw [fderiv_mul (drift_contDiffAt x hx i |>.differentiableAt le_rfl)
    (hf.differentiable le_rfl x),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,drift_fderiv_coordinate x hx i]
  ring

end MaYang.HardCoreDrift
