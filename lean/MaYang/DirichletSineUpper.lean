import MaYang.CanonicalPolarizedBulk
import MaYang.CanonicalBulkClosedConvex
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Smoothly gated Dirichlet sine-mode Slater determinant on the unit cube,
giving the sharp all-coupling Dirichlet upper bound and exact polarized bulk
constant `π² / 6`. -/

open Set MeasureTheory Filter Function
open scoped BigOperators ContDiff Topology Interval

namespace MaYang.DirichletSineUpper

open ManyBodyCoordinates PhysicalSpin FermionicSector CanonicalIntervalMeasures
  CanonicalBoxScaling CanonicalBoxVariational CanonicalBoxLowerLift
  CanonicalHomogeneousDirichlet CanonicalPolarizedBulk CanonicalClosedQuadrantBulk
  CanonicalBulkClosedConvex CanonicalBulkUniform PairAccounting WallPermutation
  RankShiftSmoothIntegrable

/-- Explicit C¹ ramp from 0 on (-∞, 0] to 1 on [1, ∞) with vanishing endpoint slopes. -/
noncomputable def ramp (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else (1 - Real.cos (Real.pi * t)) / 2

noncomputable def rampDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else (Real.pi / 2) * Real.sin (Real.pi * t)

theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := by
  unfold ramp
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · linarith [Real.cos_le_one (Real.pi * t)]

theorem ramp_le_one (t : ℝ) : ramp t ≤ 1 := by
  unfold ramp
  split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · linarith [Real.neg_one_le_cos (Real.pi * t)]

theorem ramp_eq_zero {t : ℝ} (ht : t ≤ 0) : ramp t = 0 := by
  simp [ramp, ht]

theorem ramp_eq_one {t : ℝ} (ht : 1 ≤ t) : ramp t = 1 := by
  unfold ramp
  rw [if_neg (by linarith), if_pos ht]

theorem rampDeriv_abs_le (t : ℝ) : |rampDeriv t| ≤ Real.pi / 2 := by
  unfold rampDeriv
  split_ifs
  · simp; positivity
  · simp; positivity
  · rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
    nlinarith [Real.abs_sin_le_one (Real.pi * t), Real.pi_pos]

theorem rampDeriv_continuous : Continuous rampDeriv := by
  let g : ℝ → ℝ := fun t => (Real.pi / 2) * Real.sin (Real.pi * t)
  have hg : Continuous g := by unfold g; fun_prop
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with h0 | rfl | h0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds h0] with s hs
    simp [rampDeriv, hs.le]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hgc⟩ := Metric.continuousAt_iff.mp hg.continuousAt ε hε
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), ?_⟩
    intro s hs
    have hs1 : dist s 0 < δ := hs.trans_le (min_le_left _ _)
    have hs2 : |s| < 1 / 2 := by simpa [Real.dist_eq] using hs.trans_le (min_le_right _ _)
    have hlt1 : ¬ 1 ≤ s := by linarith [(abs_lt.mp hs2).2]
    change dist (rampDeriv s) (rampDeriv 0) < ε
    have hr0 : rampDeriv 0 = 0 := by simp [rampDeriv]
    rw [hr0]
    by_cases hle : s ≤ 0
    · simpa [rampDeriv, hle] using hε
    · have hval : rampDeriv s = g s := by simp [rampDeriv, g, hle, hlt1]
      have hg0 : g 0 = 0 := by simp [g]
      rw [hval, ← hg0]
      exact hgc hs1
  · rcases lt_trichotomy t 1 with h1 | rfl | h1
    · refine hg.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds h0 h1] with s hs
      simp [rampDeriv, g, not_le.mpr hs.1, not_le.mpr hs.2]
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hgc⟩ := Metric.continuousAt_iff.mp hg.continuousAt ε hε
      refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), ?_⟩
      intro s hs
      have hs1 : dist s 1 < δ := hs.trans_le (min_le_left _ _)
      have hs2 : |s - 1| < 1 / 2 := by simpa [Real.dist_eq] using hs.trans_le (min_le_right _ _)
      have hpos : ¬ s ≤ 0 := by linarith [(abs_lt.mp hs2).1]
      change dist (rampDeriv s) (rampDeriv 1) < ε
      have hr1 : rampDeriv 1 = 0 := by simp [rampDeriv]
      rw [hr1]
      by_cases hge : 1 ≤ s
      · simpa [rampDeriv, hpos, hge] using hε
      · have hval : rampDeriv s = g s := by simp [rampDeriv, g, hpos, hge]
        have hg1 : g 1 = 0 := by simp [g]
        rw [hval, ← hg1]
        exact hgc hs1
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [lt_mem_nhds h1] with s hs
      have hpos : ¬ s ≤ 0 := by linarith
      simp [rampDeriv, hpos, hs.le]

private theorem hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hL : HasDerivWithinAt f f' (Iic x) x) (hR : HasDerivWithinAt f f' (Ici x) x) :
    HasDerivAt f f' x := by
  have hu := hL.union hR
  rw [Iic_union_Ici] at hu
  exact hasDerivWithinAt_univ.mp hu

theorem hasDerivAt_ramp (t : ℝ) : HasDerivAt ramp (rampDeriv t) t := by
  let f : ℝ → ℝ := fun s => (1 - Real.cos (Real.pi * s)) / 2
  let g : ℝ → ℝ := fun s => (Real.pi / 2) * Real.sin (Real.pi * s)
  have hf (s : ℝ) : HasDerivAt f (g s) s := by
    have h1 : HasDerivAt (fun x => Real.cos (Real.pi * x))
        (-Real.sin (Real.pi * s) * Real.pi) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul Real.pi).cos
    convert ((hasDerivAt_const s (1 : ℝ)).sub h1).div_const 2 using 1
    dsimp [g]
    ring
  rcases lt_trichotomy t 0 with h0 | rfl | h0
  · have hd : rampDeriv t = 0 := by simp [rampDeriv, h0.le]
    rw [hd]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h0] with s hs
    simp [ramp, hs.le]
  · have hd : rampDeriv 0 = 0 := by simp [rampDeriv]
    rw [hd]
    apply hasDerivAt_of_Iic_Ici
    · refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun s hs => ramp_eq_zero hs) (ramp_eq_zero le_rfl)
    · have hR : HasDerivWithinAt f (g 0) (Ici 0) 0 := (hf 0).hasDerivWithinAt
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0] at hR
      refine hR.congr_of_eventuallyEq ?_ (by simp [ramp, f])
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨Ico 0 1, Ico_mem_nhdsGE zero_lt_one, fun s hs => ?_⟩
      by_cases hs0 : s = 0
      · subst s; simp [ramp, f]
      · have hpos : ¬ s ≤ 0 := not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm hs0))
        simp [ramp, f, hpos, not_le.mpr hs.2]
  · rcases lt_trichotomy t 1 with h1 | rfl | h1
    · have hEq : ramp =ᶠ[𝓝 t] f := by
        filter_upwards [Ioo_mem_nhds h0 h1] with s hs
        simp [ramp, f, not_le.mpr hs.1, not_le.mpr hs.2]
      have hd : rampDeriv t = g t := by
        simp [rampDeriv, g, not_le.mpr h0, not_le.mpr h1]
      rw [hd]
      exact (hf t).congr_of_eventuallyEq hEq
    · have hr1 : rampDeriv 1 = 0 := by simp [rampDeriv]
      rw [hr1]
      apply hasDerivAt_of_Iic_Ici
      · have hF : HasDerivWithinAt f (g 1) (Iic 1) 1 := (hf 1).hasDerivWithinAt
        have hg1 : g 1 = 0 := by simp [g]
        rw [hg1] at hF
        refine hF.congr_of_eventuallyEq ?_ (by simp [ramp, f])
        rw [eventuallyEq_iff_exists_mem]
        refine ⟨Ioc 0 1, Ioc_mem_nhdsLE zero_lt_one, fun s hs => ?_⟩
        by_cases hs1 : s = 1
        · subst s; simp [ramp, f]
        · simp [ramp, f, not_le.mpr hs.1, not_le.mpr (lt_of_le_of_ne hs.2 hs1)]
      · refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
          (fun s hs => ramp_eq_one hs) (ramp_eq_one le_rfl)
    · have hpos : ¬ t ≤ 0 := by linarith
      have hd : rampDeriv t = 0 := by simp [rampDeriv, hpos, h1.le]
      rw [hd]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h1] with s hs
      exact ramp_eq_one hs.le

theorem contDiff_ramp : ContDiff ℝ 1 ramp :=
  contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_ramp t).differentiableAt, by
    have : deriv ramp = rampDeriv := funext fun t => (hasDerivAt_ramp t).deriv
    rw [this]
    exact rampDeriv_continuous⟩

/-- Smooth cutoff on (0, 1): 0 outside (ε, 1 - ε), 1 on [2ε, 1 - 2ε]. -/
noncomputable def cut (ε t : ℝ) : ℝ :=
  ramp ((t - ε) / ε) * ramp ((1 - ε - t) / ε)

noncomputable def cutDeriv (ε t : ℝ) : ℝ :=
  (rampDeriv ((t - ε) / ε) / ε) * ramp ((1 - ε - t) / ε) -
    ramp ((t - ε) / ε) * (rampDeriv ((1 - ε - t) / ε) / ε)

theorem hasDerivAt_cut (ε t : ℝ) :
    HasDerivAt (cut ε) (cutDeriv ε t) t := by
  have h1 : HasDerivAt (fun s => (s - ε) / ε) (1 / ε) t := by
    simpa using ((hasDerivAt_id' t).sub_const ε).div_const ε
  have h2 : HasDerivAt (fun s => (1 - ε - s) / ε) (-1 / ε) t := by
    have := ((hasDerivAt_const t (1 - ε)).sub (hasDerivAt_id' t)).div_const ε
    convert this using 1; ring
  have hr1 := (hasDerivAt_ramp ((t - ε) / ε)).comp t h1
  have hr2 := (hasDerivAt_ramp ((1 - ε - t) / ε)).comp t h2
  convert hr1.mul hr2 using 1
  dsimp [cutDeriv]
  ring

theorem contDiff_cut (ε : ℝ) : ContDiff ℝ 1 (cut ε) := by
  have h1 : ContDiff ℝ 1 (fun t => (t - ε) / ε) := (contDiff_id.sub contDiff_const).div_const ε
  have h2 : ContDiff ℝ 1 (fun t => (1 - ε - t) / ε) := (contDiff_const.sub contDiff_id).div_const ε
  exact (contDiff_ramp.comp h1).mul (contDiff_ramp.comp h2)

theorem cut_nonneg (ε t : ℝ) : 0 ≤ cut ε t :=
  mul_nonneg (ramp_nonneg _) (ramp_nonneg _)

theorem cut_le_one (ε t : ℝ) : cut ε t ≤ 1 :=
  mul_le_one₀ (ramp_le_one _) (ramp_nonneg _) (ramp_le_one _)

theorem cut_eq_zero_of_le {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε) : cut ε t = 0 := by
  have : (t - ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  simp [cut, ramp_eq_zero this]

theorem cut_eq_zero_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : 1 - ε ≤ t) : cut ε t = 0 := by
  have : (1 - ε - t) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  simp [cut, ramp_eq_zero this]

theorem cut_eq_one {ε t : ℝ} (hε : 0 < ε) (ht1 : 2 * ε ≤ t) (ht2 : t ≤ 1 - 2 * ε) :
    cut ε t = 1 := by
  have h1 : 1 ≤ (t - ε) / ε := (one_le_div hε).2 (by linarith)
  have h2 : 1 ≤ (1 - ε - t) / ε := (one_le_div hε).2 (by linarith)
  simp [cut, ramp_eq_one h1, ramp_eq_one h2]

theorem cutDeriv_eq_zero_of_mem {ε t : ℝ} (hε : 0 < ε) (ht1 : 2 * ε ≤ t) (ht2 : t ≤ 1 - 2 * ε) :
    cutDeriv ε t = 0 := by
  have h1 : 1 ≤ (t - ε) / ε := (one_le_div hε).2 (by linarith)
  have h2 : 1 ≤ (1 - ε - t) / ε := (one_le_div hε).2 (by linarith)
  have hr1 : rampDeriv ((t - ε) / ε) = 0 := by
    unfold rampDeriv
    rw [if_neg (by linarith), if_pos h1]
  have hr2 : rampDeriv ((1 - ε - t) / ε) = 0 := by
    unfold rampDeriv
    rw [if_neg (by linarith), if_pos h2]
  simp [cutDeriv, hr1, hr2]

theorem cutDeriv_abs_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |cutDeriv ε t| ≤ Real.pi / ε := by
  have h1 : |rampDeriv ((t - ε) / ε) / ε * ramp ((1 - ε - t) / ε)| ≤ (Real.pi / 2) / ε := by
    rw [abs_mul, abs_div, abs_of_pos hε, abs_of_nonneg (ramp_nonneg _)]
    calc
      |rampDeriv ((t - ε) / ε)| / ε * ramp ((1 - ε - t) / ε)
          ≤ (Real.pi / 2) / ε * 1 :=
        mul_le_mul (div_le_div_of_nonneg_right (rampDeriv_abs_le _) hε.le)
          (ramp_le_one _) (ramp_nonneg _) (by positivity)
      _ = (Real.pi / 2) / ε := mul_one _
  have h2 : |ramp ((t - ε) / ε) * (rampDeriv ((1 - ε - t) / ε) / ε)| ≤ (Real.pi / 2) / ε := by
    rw [abs_mul, abs_div, abs_of_pos hε, abs_of_nonneg (ramp_nonneg _)]
    calc
      ramp ((t - ε) / ε) * (|rampDeriv ((1 - ε - t) / ε)| / ε)
          ≤ 1 * ((Real.pi / 2) / ε) :=
        mul_le_mul (ramp_le_one _) (div_le_div_of_nonneg_right (rampDeriv_abs_le _) hε.le)
          (by positivity) zero_le_one
      _ = (Real.pi / 2) / ε := one_mul _
  have htri := abs_sub (rampDeriv ((t - ε) / ε) / ε * ramp ((1 - ε - t) / ε))
    (ramp ((t - ε) / ε) * (rampDeriv ((1 - ε - t) / ε) / ε))
  have hhalf : (Real.pi / 2) / ε + (Real.pi / 2) / ε = Real.pi / ε := by ring
  unfold cutDeriv
  linarith

theorem cut_tsupport {ε : ℝ} (hε : 0 < ε) :
    tsupport (cut ε) ⊆ Ioo 0 1 := by
  have hsub : support (cut ε) ⊆ Icc ε (1 - ε) := by
    intro t ht
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with hl | hr
    · exact ht (cut_eq_zero_of_le hε hl.le)
    · exact ht (cut_eq_zero_of_ge hε hr.le)
  have hcl : tsupport (cut ε) ⊆ Icc ε (1 - ε) := closure_minimal hsub isClosed_Icc
  intro t ht
  have hmem := hcl ht
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Ungated Dirichlet sine modes on (0, 1). -/
noncomputable def sineMode (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)

noncomputable def sineSlope (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * (((k + 1 : ℕ) : ℝ) * Real.pi) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t)

theorem hasDerivAt_sineMode (k : ℕ) (t : ℝ) :
    HasDerivAt (sineMode k) (sineSlope k t) t := by
  have h := (((hasDerivAt_id' t).const_mul (((k + 1 : ℕ) : ℝ) * Real.pi)).sin).const_mul (Real.sqrt 2)
  convert h using 1
  unfold sineSlope
  ring

/-- Gated smooth Dirichlet sine mode on (0, 1). -/
noncomputable def gatedMode (ε : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  cut ε t * sineMode k t

noncomputable def gatedSlope (ε : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  cutDeriv ε t * sineMode k t + cut ε t * sineSlope k t

theorem hasDerivAt_gatedMode (ε : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (gatedMode ε k) (gatedSlope ε k t) t :=
  (hasDerivAt_cut ε t).mul (hasDerivAt_sineMode k t)

theorem contDiff_gatedMode (ε : ℝ) (k : ℕ) :
    ContDiff ℝ 1 (gatedMode ε k) :=
  (contDiff_cut ε).mul (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private theorem int_cos_nat_mul_pi (m : ℕ) (hm : m ≠ 0) :
    (∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t)) = 0 := by
  have hpos : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm) Real.pi_ne_zero
  have h : (∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t)) =
      Real.sin ((m : ℝ) * Real.pi * 1) / ((m : ℝ) * Real.pi) -
      Real.sin ((m : ℝ) * Real.pi * 0) / ((m : ℝ) * Real.pi) := by
    have hf : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => Real.sin ((m : ℝ) * Real.pi * x) / ((m : ℝ) * Real.pi))
          (Real.cos ((m : ℝ) * Real.pi * t)) t := by
      intro t _
      have hd := (((hasDerivAt_id' t).const_mul ((m : ℝ) * Real.pi)).sin).div_const ((m : ℝ) * Real.pi)
      convert hd using 1
      field_simp [hpos]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hf
      ((by fun_prop : Continuous (fun t => Real.cos ((m : ℝ) * Real.pi * t))).intervalIntegrable 0 1)
  rw [h, mul_one, mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, zero_div, sub_self]

private theorem int_cos_sub_nat_mul_pi (a b : ℕ) (hab : a ≠ b) :
    (∫ t in (0 : ℝ)..1, Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi * t)) = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have he : ∀ t : ℝ, Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi * t) =
        Real.cos (((b - a : ℕ) : ℝ) * Real.pi * t) := by
      intro t
      rw [← Real.cos_neg]
      congr 1
      rw [Nat.cast_sub hlt.le]
      ring
    simp_rw [he]
    exact int_cos_nat_mul_pi (b - a) (by omega)
  · have he : ∀ t : ℝ, Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi * t) =
        Real.cos (((a - b : ℕ) : ℝ) * Real.pi * t) := by
      intro t
      congr 1
      rw [Nat.cast_sub hgt.le]
    simp_rw [he]
    exact int_cos_nat_mul_pi (a - b) (by omega)

theorem sineMode_ortho (j k : ℕ) :
    (∫ t in Icc (0 : ℝ) 1, sineMode j t * sineMode k t) = if j = k then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hprod : ∀ t : ℝ, sineMode j t * sineMode k t =
      Real.cos (((((j + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) * Real.pi * t)) -
      Real.cos (((((j + 1) + (k + 1) : ℕ) : ℝ) * Real.pi * t)) := by
    intro t
    unfold sineMode
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have htrig := Real.two_mul_sin_mul_sin (((j + 1 : ℕ) : ℝ) * Real.pi * t)
      (((k + 1 : ℕ) : ℝ) * Real.pi * t)
    have hstep1 : Real.sqrt 2 * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) *
        (Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)) =
        2 * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) *
          Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t) := by
      linear_combination
        (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) *
          Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)) * h2
    rw [hstep1, htrig]
    congr 1 <;> congr 1
    · ring
    · push_cast; ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  rw [int_cos_nat_mul_pi ((j + 1) + (k + 1)) (by omega), sub_zero]
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [if_neg hjk]
    exact int_cos_sub_nat_mul_pi (j + 1) (k + 1) (by omega)

theorem sineSlope_ortho (j k : ℕ) :
    (∫ t in Icc (0 : ℝ) 1, sineSlope j t * sineSlope k t) =
      if j = k then (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let ωj : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi
  let ωk : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
  have hprod : ∀ t : ℝ, sineSlope j t * sineSlope k t =
      (ωj * ωk) * (Real.cos (((((j + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) * Real.pi * t)) +
        Real.cos (((((j + 1) + (k + 1) : ℕ) : ℝ) * Real.pi * t))) := by
    intro t
    unfold sineSlope
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have htrig := Real.two_mul_cos_mul_cos (ωj * t) (ωk * t)
    have hstep1 : Real.sqrt 2 * ωj * Real.cos (ωj * t) * (Real.sqrt 2 * ωk * Real.cos (ωk * t)) =
        (ωj * ωk) * (2 * Real.cos (ωj * t) * Real.cos (ωk * t)) := by
      linear_combination (ωj * ωk * Real.cos (ωj * t) * Real.cos (ωk * t)) * h2
    rw [hstep1, htrig]
    congr 1; congr 1 <;> congr 1
    · dsimp [ωj, ωk]; ring
    · dsimp [ωj, ωk]; push_cast; ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    int_cos_nat_mul_pi ((j + 1) + (k + 1)) (by omega), add_zero]
  by_cases hjk : j = k
  · subst hjk
    simp [ωj, ωk, sq]
  · rw [if_neg hjk, int_cos_sub_nat_mul_pi (j + 1) (k + 1) (by omega), mul_zero]

private theorem abs_sin_le_abs' (x : ℝ) : |Real.sin x| ≤ |x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sin) (f' := Real.cos)
    (s := Set.univ) (C := 1) (fun y _ => (Real.hasDerivAt_sin y).hasDerivWithinAt)
    (fun y _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one y) convex_univ (mem_univ 0) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

private theorem abs_cos_nat_mul_pi (n : ℕ) : |Real.cos ((n : ℝ) * Real.pi)| = 1 := by
  have hsq := Real.sin_sq_add_cos_sq ((n : ℝ) * Real.pi)
  rw [Real.sin_nat_mul_pi, zero_pow (by decide), zero_add] at hsq
  have h1 : |Real.cos ((n : ℝ) * Real.pi)| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsq]; norm_num
  nlinarith [abs_nonneg (Real.cos ((n : ℝ) * Real.pi))]

private theorem abs_sin_bound_edge (k : ℕ) {ε t : ℝ}
    (ht : t ∈ Icc 0 (2 * ε) ∨ t ∈ Icc (1 - 2 * ε) 1) :
    |Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)| ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.pi * ε := by
  have hk : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := by positivity
  rcases ht with ⟨h0, h2⟩ | ⟨h1, h2⟩
  · calc
      |Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)|
          ≤ |((k + 1 : ℕ) : ℝ) * Real.pi * t| := abs_sin_le_abs' _
      _ = ((k + 1 : ℕ) : ℝ) * Real.pi * t := abs_of_nonneg (mul_nonneg hk h0)
      _ ≤ ((k + 1 : ℕ) : ℝ) * Real.pi * (2 * ε) := mul_le_mul_of_nonneg_left h2 hk
      _ = 2 * ((k + 1 : ℕ) : ℝ) * Real.pi * ε := by ring
  · have hsin : |Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)| =
        |Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * (1 - t))| := by
      have harg : ((k + 1 : ℕ) : ℝ) * Real.pi * (1 - t) =
          ((k + 1 : ℕ) : ℝ) * Real.pi - ((k + 1 : ℕ) : ℝ) * Real.pi * t := by ring
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, abs_neg, abs_mul,
        abs_cos_nat_mul_pi (k + 1), one_mul]
    rw [hsin]
    calc
      |Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * (1 - t))|
          ≤ |((k + 1 : ℕ) : ℝ) * Real.pi * (1 - t)| := abs_sin_le_abs' _
      _ = ((k + 1 : ℕ) : ℝ) * Real.pi * (1 - t) := abs_of_nonneg (mul_nonneg hk (by linarith))
      _ ≤ ((k + 1 : ℕ) : ℝ) * Real.pi * (2 * ε) := mul_le_mul_of_nonneg_left (by linarith) hk
      _ = 2 * ((k + 1 : ℕ) : ℝ) * Real.pi * ε := by ring

private theorem gatedSlope_uniform_bound (k : ℕ) {ε t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |gatedSlope ε k t| ≤ 3 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi ^ 2 := by
  have hs : |sineSlope k t| ≤ Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := by
    unfold sineSlope
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hc := Real.abs_cos_le_one (((k + 1 : ℕ) : ℝ) * Real.pi * t)
    have hfac : 0 ≤ Real.sqrt 2 * (((k + 1 : ℕ) : ℝ) * Real.pi) := by positivity
    calc
      Real.sqrt 2 * (((k + 1 : ℕ) : ℝ) * Real.pi) * |Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t)|
          ≤ Real.sqrt 2 * (((k + 1 : ℕ) : ℝ) * Real.pi) * 1 := mul_le_mul_of_nonneg_left hc hfac
      _ = Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := by ring
  have hcs : |cut ε t * sineSlope k t| ≤ Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := by
    rw [abs_mul, abs_of_nonneg (cut_nonneg ε t)]
    exact (mul_le_mul_of_nonneg_right (cut_le_one ε t) (abs_nonneg _)).trans (by simpa using hs)
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  by_cases hmid : 2 * ε ≤ t ∧ t ≤ 1 - 2 * ε
  · unfold gatedSlope
    rw [cutDeriv_eq_zero_of_mem hε hmid.1 hmid.2, zero_mul, zero_add]
    calc
      |cut ε t * sineSlope k t| ≤ Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := hcs
      _ ≤ Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi * (3 * Real.pi) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
      _ = 3 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi ^ 2 := by ring
  · have hedge : t ∈ Icc 0 (2 * ε) ∨ t ∈ Icc (1 - 2 * ε) 1 := by
      rw [not_and_or, not_le, not_le] at hmid
      rcases hmid with hl | hr
      · left; exact ⟨ht.1, hl.le⟩
      · right; exact ⟨hr.le, ht.2⟩
    have hsin := abs_sin_bound_edge k hedge
    have h1 : |cutDeriv ε t * sineMode k t| ≤
        2 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi ^ 2 := by
      unfold sineMode
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      calc
        |cutDeriv ε t| * (Real.sqrt 2 * |Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)|)
            ≤ (Real.pi / ε) * (Real.sqrt 2 * (2 * ((k + 1 : ℕ) : ℝ) * Real.pi * ε)) :=
          mul_le_mul (cutDeriv_abs_le hε t)
            (mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg 2))
            (by positivity) (by positivity)
        _ = 2 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi ^ 2 := by
          field_simp [hε.ne']; ring
    have h2 : |cut ε t * sineSlope k t| ≤ Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi ^ 2 := by
      calc
        |cut ε t * sineSlope k t| ≤ Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := hcs
        _ ≤ Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi * Real.pi :=
            le_mul_of_one_le_right (by positivity) hpi1
        _ = Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * Real.pi ^ 2 := by ring
    unfold gatedSlope
    exact (abs_add_le _ _).trans (by linarith)

private theorem tendsto_edge_integral {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ m : ℕ, Continuous (f m)) (hg : Continuous g)
    (heq : ∀ (m : ℕ) (t : ℝ), (2 : ℝ) / ((m : ℝ) + 9) ≤ t → t ≤ 1 - 2 / ((m : ℝ) + 9) → f m t = g t)
    (hbound : ∀ (m : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → |f m t - g t| ≤ M) :
    Tendsto (fun m => ∫ t in Icc (0 : ℝ) 1, f m t) atTop (𝓝 (∫ t in Icc (0 : ℝ) 1, g t)) := by
  have hdiff : ∀ m : ℕ, |∫ t in Icc (0 : ℝ) 1, (f m t - g t)| ≤ 4 * M / ((m : ℝ) + 9) := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 9)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hε4 : 2 * ε ≤ 1 - 2 * ε := by
      dsimp [ε]
      have hm : (9 : ℝ) ≤ (m : ℝ) + 9 := by linarith
      have : 4 * (1 / ((m : ℝ) + 9)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      linarith
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcont : Continuous (fun t => f m t - g t) := (hf m).sub hg
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * ε)) (hcont.intervalIntegrable (2 * ε) 1),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (2 * ε) (1 - 2 * ε)) (hcont.intervalIntegrable (1 - 2 * ε) 1)]
    have hmid : (∫ t in (2 * ε)..(1 - 2 * ε), (f m t - g t)) = 0 := by
      rw [intervalIntegral.integral_of_le hε4]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have h1 : 2 / ((m : ℝ) + 9) ≤ t := by
        have : 2 * ε ≤ t := ht.1.le
        simpa [ε, div_eq_mul_inv] using this
      have h2 : t ≤ 1 - 2 / ((m : ℝ) + 9) := by
        have : t ≤ 1 - 2 * ε := ht.2
        simpa [ε, div_eq_mul_inv] using this
      simp [heq m t h1 h2]
    rw [hmid, zero_add]
    have hL : |∫ t in (0 : ℝ)..(2 * ε), (f m t - g t)| ≤ M * |2 * ε - 0| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => f m t - g t)
          (a := 0) (b := 2 * ε) (C := M) fun t ht => by
            rw [uIoc_of_le (by linarith)] at ht
            simpa [Real.norm_eq_abs] using hbound m t ⟨ht.1.le, by linarith [ht.2, hε4]⟩
    have hR : |∫ t in (1 - 2 * ε)..1, (f m t - g t)| ≤ M * |1 - (1 - 2 * ε)| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => f m t - g t)
          (a := 1 - 2 * ε) (b := 1) (C := M) fun t ht => by
            rw [uIoc_of_le (by linarith)] at ht
            simpa [Real.norm_eq_abs] using hbound m t ⟨by linarith [ht.1, hε4], ht.2⟩
    have h2e : |2 * ε - 0| = 2 * ε := by rw [sub_zero, abs_of_pos (by linarith)]
    have h2e' : |1 - (1 - 2 * ε)| = 2 * ε := by
      rw [show (1 : ℝ) - (1 - 2 * ε) = 2 * ε by ring, abs_of_pos (by linarith)]
    rw [h2e] at hL
    rw [h2e'] at hR
    calc
      |((∫ t in (0 : ℝ)..(2 * ε), (f m t - g t)) + ∫ t in (1 - 2 * ε)..1, (f m t - g t))|
          ≤ |∫ t in (0 : ℝ)..(2 * ε), (f m t - g t)| +
            |∫ t in (1 - 2 * ε)..1, (f m t - g t)| := abs_add_le _ _
      _ ≤ M * (2 * ε) + M * (2 * ε) := add_le_add hL hR
      _ = 4 * M / ((m : ℝ) + 9) := by dsimp [ε]; ring
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have ht0 : Tendsto (fun m : ℕ => 4 * M / ((m : ℝ) + 9)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 9)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using h1.const_mul (4 * M)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) δ hδ
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq, ← integral_sub ((hf m).continuousOn.integrableOn_Icc)
    (hg.continuousOn.integrableOn_Icc)]
  have h1 := hdiff m
  have h2 := hN m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  exact h1.trans_lt h2

private noncomputable def epsSeq (m : ℕ) : ℝ := 1 / ((m : ℝ) + 9)

private theorem epsSeq_pos (m : ℕ) : 0 < epsSeq m := by unfold epsSeq; positivity

theorem tendsto_gatedMode_inner (j k : ℕ) :
    Tendsto (fun m => ∫ t in Icc (0 : ℝ) 1, gatedMode (epsSeq m) j t * gatedMode (epsSeq m) k t)
      atTop (𝓝 (if j = k then 1 else 0)) := by
  rw [← sineMode_ortho j k]
  refine tendsto_edge_integral (M := 4) (by norm_num) ?_ ?_ ?_ ?_
  · intro m
    exact ((contDiff_gatedMode (epsSeq m) j).continuous).mul
      ((contDiff_gatedMode (epsSeq m) k).continuous)
  · unfold sineMode; fun_prop
  · intro m t h1 h2
    have hc := cut_eq_one (epsSeq_pos m) (by simpa [epsSeq, div_eq_mul_inv] using h1)
      (by simpa [epsSeq, div_eq_mul_inv] using h2)
    simp [gatedMode, hc]
  · intro m t _
    have hsm (l : ℕ) : |sineMode l t| ≤ Real.sqrt 2 := by
      unfold sineMode
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      nlinarith [Real.abs_sin_le_one (((l + 1 : ℕ) : ℝ) * Real.pi * t), Real.sqrt_nonneg 2]
    have hgm (l : ℕ) : |gatedMode (epsSeq m) l t| ≤ Real.sqrt 2 := by
      unfold gatedMode
      rw [abs_mul, abs_of_nonneg (cut_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (cut_le_one _ _) (abs_nonneg _)).trans
        (by simpa using hsm l)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hA : |gatedMode (epsSeq m) j t * gatedMode (epsSeq m) k t| ≤ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hgm j) (hgm k) (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq h2
    have hB : |sineMode j t * sineMode k t| ≤ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hsm j) (hsm k) (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq h2
    exact (abs_sub _ _).trans (by linarith)

theorem tendsto_gatedSlope_inner (j k : ℕ) :
    Tendsto (fun m => ∫ t in Icc (0 : ℝ) 1, gatedSlope (epsSeq m) j t * gatedSlope (epsSeq m) k t)
      atTop (𝓝 (if j = k then (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2 else 0)) := by
  rw [← sineSlope_ortho j k]
  let C (l : ℕ) : ℝ := 3 * Real.sqrt 2 * ((l + 1 : ℕ) : ℝ) * Real.pi ^ 2
  refine tendsto_edge_integral (M := 2 * C j * C k) (by dsimp [C]; positivity) ?_ ?_ ?_ ?_
  · intro m
    have hc (l : ℕ) : Continuous (gatedSlope (epsSeq m) l) := by
      have : gatedSlope (epsSeq m) l = deriv (gatedMode (epsSeq m) l) :=
        funext fun t => (hasDerivAt_gatedMode (epsSeq m) l t).deriv.symm
      rw [this]
      exact (contDiff_one_iff_deriv.1 (contDiff_gatedMode (epsSeq m) l)).2
    exact (hc j).mul (hc k)
  · unfold sineSlope; fun_prop
  · intro m t h1 h2
    have ht1 : 2 * epsSeq m ≤ t := by simpa [epsSeq, div_eq_mul_inv] using h1
    have ht2 : t ≤ 1 - 2 * epsSeq m := by simpa [epsSeq, div_eq_mul_inv] using h2
    have hc := cut_eq_one (epsSeq_pos m) ht1 ht2
    have hd := cutDeriv_eq_zero_of_mem (epsSeq_pos m) ht1 ht2
    simp [gatedSlope, hc, hd]
  · intro m t ht
    have hss (l : ℕ) : |sineSlope l t| ≤ C l := by
      unfold sineSlope
      dsimp [C]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      calc
        Real.sqrt 2 * (((l + 1 : ℕ) : ℝ) * Real.pi) * |Real.cos (((l + 1 : ℕ) : ℝ) * Real.pi * t)|
            ≤ Real.sqrt 2 * (((l + 1 : ℕ) : ℝ) * Real.pi) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ ≤ Real.sqrt 2 * (((l + 1 : ℕ) : ℝ) * Real.pi) * (3 * Real.pi) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * Real.sqrt 2 * ((l + 1 : ℕ) : ℝ) * Real.pi ^ 2 := by ring
    have hgs (l : ℕ) : |gatedSlope (epsSeq m) l t| ≤ C l :=
      gatedSlope_uniform_bound l (epsSeq_pos m) ht
    have hA : |gatedSlope (epsSeq m) j t * gatedSlope (epsSeq m) k t| ≤ C j * C k := by
      rw [abs_mul]; exact mul_le_mul (hgs j) (hgs k) (abs_nonneg _) (by dsimp [C]; positivity)
    have hB : |sineSlope j t * sineSlope k t| ≤ C j * C k := by
      rw [abs_mul]; exact mul_le_mul (hss j) (hss k) (abs_nonneg _) (by dsimp [C]; positivity)
    exact (abs_sub _ _).trans (by linarith)

/-- Smooth gated Slater determinant of the first `d` Dirichlet sine modes on `(0, 1)^d`. -/
noncomputable def sineDetReal (d : ℕ) (ε : ℝ) (x : Cartesian d) : ℝ :=
  ∑ τ : Equiv.Perm (Fin d), exchangeSign τ * ∏ i : Fin d, gatedMode ε (τ i).val (x i)

noncomputable def sineDet (d : ℕ) (ε : ℝ) (x : Cartesian d) : ℂ :=
  ((sineDetReal d ε x : ℝ) : ℂ)

theorem sineDet_smooth (d : ℕ) (ε : ℝ) : ContDiff ℝ 1 (sineDet d ε) := by
  have hr : ContDiff ℝ 1 (sineDetReal d ε) := by
    unfold sineDetReal
    apply ContDiff.sum
    intro τ _
    apply ContDiff.mul contDiff_const
    apply contDiff_prod
    intro i _
    exact (contDiff_gatedMode ε (τ i).val).comp ((contDiff_pi.mp contDiff_id) i)
  exact Complex.ofRealCLM.contDiff.comp hr

theorem sineDet_support (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    support (sineDet d ε) ⊆ intervalBox (fun _ : Fin d => Icc ε (1 - ε)) := by
  intro x hx i _
  by_contra h
  apply hx
  suffices sineDetReal d ε x = 0 by simp [sineDet, this]
  unfold sineDetReal
  apply Finset.sum_eq_zero
  intro τ _
  have hcut : cut ε (x i) = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with hl | hr
    · exact cut_eq_zero_of_le hε hl.le
    · exact cut_eq_zero_of_ge hε hr.le
  have hprod : (∏ j : Fin d, gatedMode ε (τ j).val (x j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gatedMode, hcut])
  rw [hprod, mul_zero]

theorem sineDet_compact (d : ℕ) {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (sineDet d ε) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun _ => isCompact_Icc) (sineDet_support d hε)

theorem sineDet_interior (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    tsupport (sineDet d ε) ⊆ intervalBox (fun _ : Fin d => Ioo (0 : ℝ) 1) := by
  have hcl : tsupport (sineDet d ε) ⊆ intervalBox (fun _ : Fin d => Icc ε (1 - ε)) :=
    closure_minimal (sineDet_support d hε) (isClosed_set_pi fun _ _ => isClosed_Icc)
  intro x hx i hi
  have h := hcl hx i hi
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem sineDetReal_permute (d : ℕ) (ε : ℝ) (π : Equiv.Perm (Fin d)) (x : Cartesian d) :
    sineDetReal d ε (permCoordinates π x) = exchangeSign π * sineDetReal d ε x := by
  unfold sineDetReal
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight π)
  intro τ
  change exchangeSign τ * ∏ i : Fin d, gatedMode ε (τ i).val (permCoordinates π x i) =
    exchangeSign π * (exchangeSign (τ * π) * ∏ i : Fin d, gatedMode ε ((τ * π) i).val (x i))
  have hp : (∏ i : Fin d, gatedMode ε (τ i).val (permCoordinates π x i)) =
      ∏ i : Fin d, gatedMode ε ((τ * π) i).val (x i) := by
    apply Fintype.prod_equiv π.symm
    intro i
    rw [permCoordinates_apply]
    simp
  have hs : exchangeSign (τ * π) = exchangeSign τ * exchangeSign π := by
    unfold exchangeSign
    rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  have hsq : exchangeSign π ^ 2 = 1 := SlaterTrial.sign_sq π
  rw [hp, hs]
  linear_combination -(exchangeSign τ * ∏ i : Fin d, gatedMode ε ((τ * π) i).val (x i)) * hsq

theorem sineDet_antisym (d : ℕ) (ε : ℝ) (σ : Configuration d) :
    blockAntisym σ (sineDet d ε) := by
  intro i j hij _ x
  have hs : exchangeSign (Equiv.swap i j) = -1 := by
    simp [exchangeSign, Equiv.Perm.sign_swap hij]
  simp only [sineDet, sineDetReal_permute, hs, neg_one_mul, Complex.ofReal_neg]

theorem sineDet_zero_on_wall (d : ℕ) (ε : ℝ) {i j : Fin d} (hij : i ≠ j)
    (x : Cartesian d) (hx : x i = x j) : sineDet d ε x = 0 := by
  have he : permCoordinates (Equiv.swap i j) x = x := by
    funext k
    rw [permCoordinates_apply, Equiv.symm_swap]
    by_cases hi : k = i
    · subst k; simpa using hx.symm
    · by_cases hj : k = j
      · subst k; simpa using hx
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hs : exchangeSign (Equiv.swap i j) = -1 := by
    simp [exchangeSign, Equiv.Perm.sign_swap hij]
  have h := sineDetReal_permute d ε (Equiv.swap i j) x
  rw [he, hs] at h
  have h0 : sineDetReal d ε x = 0 := by linarith
  simp [sineDet, h0]

theorem sineDet_contact_zero (n : ℕ) (ε : ℝ) :
    boxContact 0 1 (sineDet (n + 2) ε) = 0 := by
  unfold boxContact
  apply Finset.sum_eq_zero
  intro p hp
  have hne : p.2 ≠ p.1 := ne_of_gt (Finset.mem_filter.mp hp).2
  unfold wallIntegral
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro w _
  have hw : wallPoint p w p.1 = wallPoint p w p.2 := by
    rw [wallPoint_first, wallPoint_second p hne]
  rw [sineDet_zero_on_wall (n + 2) ε hne.symm (wallPoint p w) hw]
  simp

private noncomputable def partialSineDetReal (d : ℕ) (ε : ℝ) (r : Fin d) (x : Cartesian d) : ℝ :=
  ∑ τ : Equiv.Perm (Fin d), exchangeSign τ *
    (gatedSlope ε (τ r).val (x r) *
      ∏ i ∈ Finset.univ.erase r, gatedMode ε (τ i).val (x i))

private theorem partialAt_sineDet (d : ℕ) (ε : ℝ) (r : Fin d) (x : Cartesian d) :
    partialAt (sineDet d ε) r x = ((partialSineDetReal d ε r x : ℝ) : ℂ) := by
  have hslice : HasDerivAt (fun t => sineDetReal d ε (Function.update x r t))
      (partialSineDetReal d ε r x) (x r) := by
    unfold sineDetReal partialSineDetReal
    have hterm (τ : Equiv.Perm (Fin d)) :
        HasDerivAt (fun t => exchangeSign τ *
            ∏ i : Fin d, gatedMode ε (τ i).val (Function.update x r t i))
          (exchangeSign τ * (gatedSlope ε (τ r).val (x r) *
            ∏ i ∈ Finset.univ.erase r, gatedMode ε (τ i).val (x i))) (x r) := by
      have hprod : (fun t => exchangeSign τ * ∏ i : Fin d, gatedMode ε (τ i).val (Function.update x r t i)) =
          fun t => exchangeSign τ * (gatedMode ε (τ r).val t *
            ∏ i ∈ Finset.univ.erase r, gatedMode ε (τ i).val (x i)) := by
        funext t
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hprod]
      exact ((hasDerivAt_gatedMode ε (τ r).val (x r)).mul_const _).const_mul _
    exact HasDerivAt.sum fun τ _ => hterm τ
  have hcslice : HasDerivAt (fun t => sineDet d ε (Function.update x r t))
      ((partialSineDetReal d ε r x : ℝ) : ℂ) (x r) :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x r) hslice
  let e_r : Cartesian d := Pi.single r (1 : ℝ)
  have hline : (fun t : ℝ => x + (t - x r) • e_r) =
      fun t => Function.update x r t := by
    funext t i
    by_cases hi : i = r
    · subst hi; simp [e_r]
    · simp [e_r, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  have hf : HasFDerivAt (sineDet d ε) (fderiv ℝ (sineDet d ε) x) (x + (x r - x r) • e_r) := by
    simpa using ((sineDet_smooth d ε).differentiable le_rfl x).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ => x + (t - x r) • e_r) e_r (x r) := by
    have h1 : HasDerivAt (fun t : ℝ => t - x r) 1 (x r) := (hasDerivAt_id' (x r)).sub_const (x r)
    simpa using (h1.smul_const e_r).const_add x
  have hcomp := hf.comp_hasDerivAt (x r) hg
  rw [hline] at hcomp
  have heq := hcomp.unique hcslice
  simpa [partialAt, e_r] using heq

private theorem boxIntegral_prod_eq_prod {d : ℕ} (f : Fin d → ℝ → ℝ) :
    (∫ x : Cartesian d in intervalBox (fun _ : Fin d => Icc (0 : ℝ) 1), ∏ i : Fin d, f i (x i)) =
      ∏ i : Fin d, ∫ t in Icc (0 : ℝ) 1, f i t := by
  have hind : (intervalBox (fun _ : Fin d => Icc (0 : ℝ) 1)).indicator
      (fun x : Cartesian d => ∏ i : Fin d, f i (x i)) =
      fun x : Cartesian d => ∏ i : Fin d, (Icc (0 : ℝ) 1).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ intervalBox (fun _ : Fin d => Icc (0 : ℝ) 1)
    · rw [Set.indicator_of_mem hx]
      apply Finset.prod_congr rfl
      intro i _
      exact (Set.indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [Set.indicator_of_not_mem hx]
      have hex : ∃ i : Fin d, x i ∉ Icc (0 : ℝ) 1 := by
        by_contra hall
        push_neg at hall
        exact hx fun i _ => hall i
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_not_mem hi _)).symm
  have hmeas : MeasurableSet (intervalBox (fun _ : Fin d => Icc (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [← integral_indicator hmeas, hind,
    MeasureTheory.integral_fintype_prod_eq_prod (Fin d) (fun i => (Icc (0 : ℝ) 1).indicator (f i))]
  apply Finset.prod_congr rfl
  intro i _
  exact integral_indicator measurableSet_Icc

theorem sineDet_mass_eq (d : ℕ) (ε : ℝ) :
    boxMass 0 1 (sineDet d ε) =
      ∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        exchangeSign τ * exchangeSign π *
          ∏ i : Fin d, ∫ t in Icc (0 : ℝ) 1, gatedMode ε (τ i).val t * gatedMode ε (π i).val t := by
  unfold boxMass boxIntegral
  simp only [zero_add, sineDet, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hexp : ∀ x : Cartesian d, (sineDetReal d ε x) ^ 2 =
      ∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        (exchangeSign τ * exchangeSign π) *
          ∏ i : Fin d, (gatedMode ε (τ i).val (x i) * gatedMode ε (π i).val (x i)) := by
    intro x
    unfold sineDetReal
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  have hint (τ π : Equiv.Perm (Fin d)) :
      IntegrableOn (fun x : Cartesian d =>
        (exchangeSign τ * exchangeSign π) *
          ∏ i : Fin d, (gatedMode ε (τ i).val (x i) * gatedMode ε (π i).val (x i)))
        (intervalBox fun _ : Fin d => Icc (0 : ℝ) 1) volume := by
    have hc : Continuous (fun x : Cartesian d =>
        (exchangeSign τ * exchangeSign π) *
          ∏ i : Fin d, (gatedMode ε (τ i).val (x i) * gatedMode ε (π i).val (x i))) := by
      apply continuous_const.mul
      apply continuous_finset_prod
      intro i _
      exact ((contDiff_gatedMode ε _).continuous.comp (continuous_apply i)).mul
        ((contDiff_gatedMode ε _).continuous.comp (continuous_apply i))
    exact hc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  rw [integral_finset_sum _ (fun τ _ => integrable_finset_sum _ (fun π _ => hint τ π))]
  apply Finset.sum_congr rfl
  intro τ _
  rw [integral_finset_sum _ (fun π _ => hint τ π)]
  apply Finset.sum_congr rfl
  intro π _
  rw [integral_const_mul]
  congr 1
  exact boxIntegral_prod_eq_prod (fun i t => gatedMode ε (τ i).val t * gatedMode ε (π i).val t)

theorem sineDet_kinetic_eq (d : ℕ) (ε : ℝ) :
    boxKinetic 0 1 (sineDet d ε) =
      (1 / 2 : ℝ) * ∑ r : Fin d, ∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        exchangeSign τ * exchangeSign π *
          ((∫ t in Icc (0 : ℝ) 1, gatedSlope ε (τ r).val t * gatedSlope ε (π r).val t) *
            ∏ i ∈ Finset.univ.erase r,
              ∫ t in Icc (0 : ℝ) 1, gatedMode ε (τ i).val t * gatedMode ε (π i).val t) := by
  unfold boxKinetic
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  unfold boxIntegral
  simp only [zero_add, partialAt_sineDet d ε r, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let factor (τ π : Equiv.Perm (Fin d)) (i : Fin d) (t : ℝ) : ℝ :=
    if i = r then gatedSlope ε (τ i).val t * gatedSlope ε (π i).val t
    else gatedMode ε (τ i).val t * gatedMode ε (π i).val t
  have hexp : ∀ x : Cartesian d, (partialSineDetReal d ε r x) ^ 2 =
      ∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        (exchangeSign τ * exchangeSign π) * ∏ i : Fin d, factor τ π i (x i) := by
    intro x
    unfold partialSineDetReal
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    have hprod : (∏ i : Fin d, factor τ π i (x i)) =
        (gatedSlope ε (τ r).val (x r) * gatedSlope ε (π r).val (x r)) *
          ∏ i ∈ Finset.univ.erase r, (gatedMode ε (τ i).val (x i) * gatedMode ε (π i).val (x i)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [factor, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp [Finset.ne_of_mem_erase hi]
    rw [hprod, Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  have hfc (τ π : Equiv.Perm (Fin d)) (i : Fin d) : Continuous (factor τ π i) := by
    dsimp [factor]
    split_ifs
    · have hc (l : ℕ) : Continuous (gatedSlope ε l) := by
        have : gatedSlope ε l = deriv (gatedMode ε l) :=
          funext fun t => (hasDerivAt_gatedMode ε l t).deriv.symm
        rw [this]
        exact (contDiff_one_iff_deriv.1 (contDiff_gatedMode ε l)).2
      exact (hc _).mul (hc _)
    · exact (contDiff_gatedMode ε _).continuous.mul (contDiff_gatedMode ε _).continuous
  have hint (τ π : Equiv.Perm (Fin d)) :
      IntegrableOn (fun x : Cartesian d =>
        (exchangeSign τ * exchangeSign π) * ∏ i : Fin d, factor τ π i (x i))
        (intervalBox fun _ : Fin d => Icc (0 : ℝ) 1) volume := by
    have hc : Continuous (fun x : Cartesian d =>
        (exchangeSign τ * exchangeSign π) * ∏ i : Fin d, factor τ π i (x i)) :=
      continuous_const.mul (continuous_finset_prod _ fun i _ => (hfc τ π i).comp (continuous_apply i))
    exact hc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  rw [integral_finset_sum _ (fun τ _ => integrable_finset_sum _ (fun π _ => hint τ π))]
  apply Finset.sum_congr rfl
  intro τ _
  rw [integral_finset_sum _ (fun π _ => hint τ π)]
  apply Finset.sum_congr rfl
  intro π _
  rw [integral_const_mul]
  congr 1
  rw [boxIntegral_prod_eq_prod (factor τ π), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  simp only [factor, ↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [Finset.ne_of_mem_erase hi]

theorem tendsto_sineDet_mass (d : ℕ) :
    Tendsto (fun m => boxMass 0 1 (sineDet d (epsSeq m))) atTop (𝓝 (d.factorial : ℝ)) := by
  have hEq : (fun m => boxMass 0 1 (sineDet d (epsSeq m))) =
      fun m => ∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        exchangeSign τ * exchangeSign π *
          ∏ i : Fin d, ∫ t in Icc (0 : ℝ) 1,
            gatedMode (epsSeq m) (τ i).val t * gatedMode (epsSeq m) (π i).val t :=
    funext fun m => sineDet_mass_eq d (epsSeq m)
  rw [hEq]
  have hlim : Tendsto (fun m => ∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        exchangeSign τ * exchangeSign π *
          ∏ i : Fin d, ∫ t in Icc (0 : ℝ) 1,
            gatedMode (epsSeq m) (τ i).val t * gatedMode (epsSeq m) (π i).val t)
      atTop (𝓝 (∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        exchangeSign τ * exchangeSign π *
          ∏ i : Fin d, (if (τ i).val = (π i).val then (1 : ℝ) else 0))) := by
    refine tendsto_finset_sum _ fun τ _ => tendsto_finset_sum _ fun π _ => ?_
    exact (tendsto_finset_prod _ fun i _ => tendsto_gatedMode_inner (τ i).val (π i).val).const_mul _
  convert hlim using 2
  have hval : (∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
      exchangeSign τ * exchangeSign π *
        ∏ i : Fin d, (if (τ i).val = (π i).val then (1 : ℝ) else 0)) =
      ∑ τ : Equiv.Perm (Fin d), (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.sum_eq_single τ]
    · simp only [↓reduceIte, Finset.prod_const_one, mul_one, ← sq, SlaterTrial.sign_sq, one_pow]
    · intro π _ hπ
      have hex : ∃ i : Fin d, (τ i).val ≠ (π i).val := by
        by_contra h
        push_neg at h
        exact hπ (Equiv.ext fun i => Fin.ext (h i)).symm
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
    · simp
  rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

theorem tendsto_sineDet_kinetic (d : ℕ) :
    Tendsto (fun m => boxKinetic 0 1 (sineDet d (epsSeq m))) atTop
      (𝓝 ((d.factorial : ℝ) * ((Real.pi ^ 2 / 2) * ∑ k ∈ Finset.range d, ((k + 1 : ℕ) : ℝ) ^ 2))) := by
  have hEq : (fun m => boxKinetic 0 1 (sineDet d (epsSeq m))) =
      fun m => (1 / 2 : ℝ) * ∑ r : Fin d, ∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        exchangeSign τ * exchangeSign π *
          ((∫ t in Icc (0 : ℝ) 1, gatedSlope (epsSeq m) (τ r).val t * gatedSlope (epsSeq m) (π r).val t) *
            ∏ i ∈ Finset.univ.erase r,
              ∫ t in Icc (0 : ℝ) 1, gatedMode (epsSeq m) (τ i).val t * gatedMode (epsSeq m) (π i).val t) :=
    funext fun m => sineDet_kinetic_eq d (epsSeq m)
  rw [hEq]
  have hlim : Tendsto (fun m => (1 / 2 : ℝ) * ∑ r : Fin d, ∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        exchangeSign τ * exchangeSign π *
          ((∫ t in Icc (0 : ℝ) 1, gatedSlope (epsSeq m) (τ r).val t * gatedSlope (epsSeq m) (π r).val t) *
            ∏ i ∈ Finset.univ.erase r,
              ∫ t in Icc (0 : ℝ) 1, gatedMode (epsSeq m) (τ i).val t * gatedMode (epsSeq m) (π i).val t))
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ r : Fin d, ∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        exchangeSign τ * exchangeSign π *
          ((if (τ r).val = (π r).val then (((π r).val + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 else 0) *
            ∏ i ∈ Finset.univ.erase r, (if (τ i).val = (π i).val then (1 : ℝ) else 0)))) := by
    apply Tendsto.const_mul
    refine tendsto_finset_sum _ fun r _ => tendsto_finset_sum _ fun τ _ =>
      tendsto_finset_sum _ fun π _ => ?_
    apply Tendsto.const_mul
    have hs := tendsto_gatedSlope_inner (τ r).val (π r).val
    simp_rw [mul_pow] at hs
    exact hs.mul (tendsto_finset_prod _ fun i _ => tendsto_gatedMode_inner (τ i).val (π i).val)
  convert hlim using 2
  have hinner (r : Fin d) :
      (∑ τ : Equiv.Perm (Fin d), ∑ π : Equiv.Perm (Fin d),
        exchangeSign τ * exchangeSign π *
          ((if (τ r).val = (π r).val then (((π r).val + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 else 0) *
            ∏ i ∈ Finset.univ.erase r, (if (τ i).val = (π i).val then (1 : ℝ) else 0))) =
      ∑ τ : Equiv.Perm (Fin d), (((τ r).val + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 := by
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.sum_eq_single τ]
    · simp only [↓reduceIte, Finset.prod_const_one, mul_one, ← mul_assoc, ← sq,
        SlaterTrial.sign_sq, one_mul]
    · intro π _ hπ
      have hex : ∃ i : Fin d, (τ i).val ≠ (π i).val := by
        by_contra hc
        push_neg at hc
        exact hπ (Equiv.ext fun i => Fin.ext (hc i)).symm
      obtain ⟨i, hi⟩ := hex
      by_cases hir : i = r
      · subst hir; simp [hi]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩) (if_neg hi),
          mul_zero, mul_zero]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hperm (τ : Equiv.Perm (Fin d)) :
      (∑ r : Fin d, (((τ r).val + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) =
      Real.pi ^ 2 * ∑ k ∈ Finset.range d, ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← Finset.sum_mul, mul_comm, Fintype.sum_equiv τ _ (fun k : Fin d => ((k.val + 1 : ℕ) : ℝ) ^ 2)
      (fun _ => rfl), Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2)]
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem dirichletUnit_le_sine (n : ℕ) (c : ℝ) (σ : Configuration (n + 2)) :
    dirichletUnit c σ ≤
      (Real.pi ^ 2 / 2) * ∑ k ∈ Finset.range (n + 2), ((k + 1 : ℕ) : ℝ) ^ 2 := by
  have hmass := tendsto_sineDet_mass (n + 2)
  have hkin := tendsto_sineDet_kinetic (n + 2)
  have hfac : (0 : ℝ) < ((n + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 2)
  have hquot : Tendsto (fun m => boxEnergy 0 1 c (sineDet (n + 2) (epsSeq m)) /
      boxMass 0 1 (sineDet (n + 2) (epsSeq m)))
      atTop (𝓝 ((Real.pi ^ 2 / 2) * ∑ k ∈ Finset.range (n + 2), ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    have hdiv := hkin.div hmass hfac.ne'
    rw [mul_div_cancel_left₀ _ hfac.ne'] at hdiv
    refine hdiv.congr fun m => ?_
    simp [boxEnergy, sineDet_contact_zero]
  apply ge_of_tendsto hquot
  filter_upwards [hmass.eventually (lt_mem_nhds hfac)] with m hm
  exact csInf_le (dirichletValues_bddBelow c σ)
    ⟨sineDet (n + 2) (epsSeq m), sineDet_smooth (n + 2) (epsSeq m),
      sineDet_compact (n + 2) (epsSeq_pos m),
      sineDet_interior (n + 2) (epsSeq_pos m),
      sineDet_antisym (n + 2) (epsSeq m) σ, hm, rfl⟩

/-- Sharp all-coupling Dirichlet finite-box upper bound (equation (2.3)). -/
theorem energy_le_dirichlet_sine {d : ℕ} (hd : 2 ≤ d) (a L c : ℝ) (hL : 0 < L)
    (σ : Configuration d) :
    energy a L c σ ≤
      (Real.pi ^ 2 / (2 * L ^ 2)) * ∑ k ∈ Finset.range d, ((k + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rw [energy_eq_unit a L c hL σ]
  have h := div_le_div_of_nonneg_right (dirichletUnit_le_sine n (L * c) σ) (sq_nonneg L)
  convert h using 1
  ring

private theorem sum_sq_formula (N : ℕ) :
    6 * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem polarizedConstant_le : polarizedConstant ≤ Real.pi ^ 2 / 6 := by
  have hlim : Tendsto (fun m : ℕ =>
      (Real.pi ^ 2 / (2 * (m : ℝ) ^ 2)) * (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) ^ 2) / (m : ℝ))
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have hinv : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) + (m : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    have h2 : Tendsto (fun m : ℕ => (2 : ℝ) + (m : ℝ)⁻¹) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hinv
    have hprod := (h1.mul h2).const_mul (Real.pi ^ 2 / 12)
    have hval : Real.pi ^ 2 / 12 * (1 * 2) = Real.pi ^ 2 / 6 := by ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq := sum_sq_formula m
    have hsum : ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) ^ 2 =
        (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by linarith
    rw [hsum]
    field_simp [hmpos]
    ring
  apply le_of_tendsto_of_tendsto polarized_diagonal_tendsto hlim
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact div_le_div_of_nonneg_right (energy_le_dirichlet_sine hm 0 (m : ℝ) 0 hmpos (pol m)) hmpos.le

/-- Exact value of the polarized bulk constant: `π² / 6`. -/
theorem polarizedConstant_eq : polarizedConstant = Real.pi ^ 2 / 6 :=
  le_antisymm polarizedConstant_le polarizedConstant_lower

/-- Exact cubic upper bound on the bulk energy density on the entire closed quadrant (eq. (3.3)). -/
theorem quadrantBulk_le_total_cube (c D U : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    quadrantBulk c D U ≤ (Real.pi ^ 2 / 6) * (D + U) ^ 3 := by
  by_cases hsum : D + U = 0
  · have hD0 : D = 0 := by linarith
    have hU0 : U = 0 := by linarith
    subst hD0; subst hU0
    simp [quadrantBulk]
  · have hpos : 0 < D + U := lt_of_le_of_ne (add_nonneg hD hU) (Ne.symm hsum)
    let α : ℝ := D / (D + U)
    let β : ℝ := U / (D + U)
    have hα : 0 ≤ α := div_nonneg hD hpos.le
    have hβ : 0 ≤ β := div_nonneg hU hpos.le
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hpos.ne']
    have hcomb : α • ((D + U, (0 : ℝ)) : ℝ × ℝ) + β • (((0 : ℝ), D + U) : ℝ × ℝ) = (D, U) := by
      ext <;> simp [α, β, div_mul_cancel₀ _ hpos.ne']
    have hconv := (quadrantBulk_convexOn c).2 (show (D + U, (0 : ℝ)) ∈ quadrant from ⟨hpos.le, le_rfl⟩)
      (show ((0 : ℝ), D + U) ∈ quadrant from ⟨le_rfl, hpos.le⟩) hα hβ hαβ
    rw [hcomb] at hconv
    have hax1 : quadrantBulk c (D + U) 0 = (D + U) ^ 3 * (Real.pi ^ 2 / 6) := by
      simp [quadrantBulk, hpos.ne', polarizedConstant_eq]
    have hax2 : quadrantBulk c 0 (D + U) = (D + U) ^ 3 * (Real.pi ^ 2 / 6) := by
      simp [quadrantBulk, polarizedConstant_eq]
    dsimp only at hconv
    rw [hax1, hax2] at hconv
    calc
      quadrantBulk c D U ≤ α * ((D + U) ^ 3 * (Real.pi ^ 2 / 6)) +
          β * ((D + U) ^ 3 * (Real.pi ^ 2 / 6)) := hconv
      _ = (α + β) * ((D + U) ^ 3 * (Real.pi ^ 2 / 6)) := by ring
      _ = (Real.pi ^ 2 / 6) * (D + U) ^ 3 := by rw [hαβ]; ring

end MaYang.DirichletSineUpper
