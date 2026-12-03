import MaYang.CanonicalBoxStability
import MaYang.NeumannBoxTrial
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! An explicit smooth, fully antisymmetric Dirichlet (hence also Neumann)
trial with positive mass in the actual unit cube, for every spin pattern. -/
open Set MeasureTheory Function
open scoped BigOperators ContDiff
namespace MaYang.CanonicalBoxTrial
open ManyBodyCoordinates CanonicalIntervalMeasures CanonicalBoxScaling
  CanonicalBoxStability CanonicalBoxLowerLift NeumannCosineSeed NeumannGatedLower
  PhysicalSpin FermionicSector

variable {d n : ℕ}
noncomputable def bump : ContDiffBump (1/2:ℝ) where
  rIn := 1/4
  rOut := 1/3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def gate (x : Cartesian d) : ℝ := ∏ i : Fin d, bump (x i)

noncomputable def trial (x : Cartesian d) : ℂ := ((gate x * seed 1 x : ℝ) : ℂ)

theorem trial_smooth : ContDiff ℝ 1 (trial : Cartesian d → ℂ) := by
  have hg : ContDiff ℝ 1 (gate : Cartesian d → ℝ) :=
    contDiff_prod (fun i _ => bump.contDiff.comp ((contDiff_pi.mp contDiff_id) i))
  have hs : ContDiff ℝ 1 (seed (n := d) 1) := by
    unfold seed
    simp only [Matrix.det_apply',Matrix.of_apply]
    apply ContDiff.sum
    intro i _
    apply ContDiff.mul contDiff_const
    apply contDiff_prod
    intro j _
    apply ContDiff.cos
    simpa only [div_one] using contDiff_const.mul (contDiff_const.mul
      ((contDiff_pi.mp contDiff_id) (i j)))
  exact Complex.ofRealCLM.contDiff.comp (hg.mul hs)

theorem trial_support : support (trial : Cartesian d → ℂ) ⊆
    intervalBox (fun _ : Fin d => Icc (1/6:ℝ) (5/6)) := by
  intro x hx i _
  have h : gate x * seed 1 x ≠ 0 := by
    intro hz
    exact hx (by simp [trial,hz])
  have hg : gate x ≠ 0 := fun hz => h (by simp [hz])
  have hi : bump (x i) ≠ 0 := by
    intro h₀
    exact hg (Finset.prod_eq_zero (Finset.mem_univ i) h₀)
  have hh : x i ∈ support bump := hi
  rw [bump.support_eq, Metric.mem_ball, Real.dist_eq] at hh
  have hh' : |x i - 1/2| < 1/3 := hh
  exact ⟨by linarith [neg_lt_of_abs_lt hh'], by linarith [lt_of_abs_lt hh']⟩

theorem trial_compact : HasCompactSupport (trial : Cartesian d → ℂ) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun _ => isCompact_Icc)) trial_support

theorem trial_interior : tsupport (trial : Cartesian d → ℂ) ⊆
    intervalBox (fun _ : Fin d => Ioo (0:ℝ) 1) := by
  have h : tsupport (trial : Cartesian d → ℂ) ⊆ intervalBox (fun _ : Fin d => Icc (1/6:ℝ) (5/6)) :=
    closure_minimal trial_support (isClosed_set_pi (fun _ _ => isClosed_Icc))
  intro x hx i hi
  have hh := h hx i hi
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem trial_antisym (s : Configuration d) : blockAntisym s trial := by
  intro i j hij _ x
  have he : permCoordinates (Equiv.swap i j) x = x ∘ (Equiv.swap i j).symm := by
    funext q
    exact permCoordinates_apply _ _ _
  have hg : gate (permCoordinates (Equiv.swap i j) x) = gate x := by
    rw [he]
    exact Equiv.prod_comp (Equiv.swap i j).symm (fun l => bump (x l))
  have hs : seed 1 (permCoordinates (Equiv.swap i j) x) = - seed 1 x := by
    rw [he,Equiv.symm_swap,seed_permute]
    simp [Equiv.Perm.sign_swap hij]
  simp [trial,hg,hs]

theorem trial_nonzero_in_unit : ∃ x : Cartesian d,
    x ∈ intervalBox (fun _ : Fin d => Ioo (0:ℝ) 1) ∧ trial x ≠ 0 := by
  let x : Cartesian d := fun i => (1/2:ℝ) + ((i.val:ℝ)+1)/(8*((d:ℝ)+1))
  have h (i : Fin d) : 0 < ((i.val:ℝ)+1)/(8*((d:ℝ)+1)) ∧
      ((i.val:ℝ)+1)/(8*((d:ℝ)+1)) ≤ 1/8 := by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : 0 < 8*((d:ℝ)+1))).2
      have h' : (i.val:ℝ) < (d:ℝ) := by exact_mod_cast i.isLt
      linarith
  have hx (i : Fin d) : x i ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [x]; linarith [(h i).1],
    by dsimp [x]; linarith [(h i).2]⟩
  have hg : gate x = 1 := by
    unfold gate
    apply Finset.prod_eq_one
    intro i _
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    have hxp : 0 ≤ x i - 1/2 := by dsimp [x]; linarith [(h i).1]
    rw [abs_of_nonneg hxp]
    change x i - 1/2 ≤ 1/4
    dsimp [x]
    linarith [(h i).2]
  have hinj : Injective x := by
    intro i j hij
    apply Fin.ext
    have hh : ((i.val:ℝ)+1)/(8*((d:ℝ)+1)) = ((j.val:ℝ)+1)/(8*((d:ℝ)+1)) :=
      add_left_cancel hij
    have he := (div_left_inj' (by positivity : 8*((d:ℝ)+1) ≠ 0)).mp hh
    exact_mod_cast (add_right_cancel he : (i.val:ℝ)=(j.val:ℝ))
  refine ⟨x,fun i _ => hx i,?_⟩
  rw [trial,hg,one_mul]
  exact_mod_cast seed_ne_zero (by norm_num : (0:ℝ)<1) x (fun i => Ioo_subset_Icc_self (hx i)) hinj

theorem trial_mass_pos : 0 < boxMass 0 1 (trial : Cartesian d → ℂ) := by
  let f : Cartesian d → ℝ := fun x => ‖trial x‖^2
  have hf : Continuous f := trial_smooth.continuous.norm.pow 2
  change 0 < ∫ x in intervalBox (fun _ : Fin d => Icc (0:ℝ) (0+1)), f x
  simp only [zero_add,intervalBox]
  rw [← boxVolume_eq_restrict]
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    (boxVolume_integrable_of_continuous hf)).2
  let U := intervalBox (fun _ : Fin d => Ioo (0:ℝ) 1)
  let V := U ∩ support f
  have ho : IsOpen U := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hv : IsOpen V := ho.inter hf.isOpen_support
  obtain ⟨x,hx,hf₀⟩ := trial_nonzero_in_unit (d := d)
  have hV : V.Nonempty := ⟨x,hx,pow_ne_zero _ (norm_ne_zero_iff.mpr hf₀)⟩
  have hVC : V ⊆ intervalBox (fun _ : Fin d => Icc (0:ℝ) 1) :=
    fun _ h i hi => Ioo_subset_Icc_self (h.1 i hi)
  have hvol : 0 < (volume : Measure (Cartesian d)) V := hv.measure_pos _ hV
  have hpos : 0 < boxVolume 1 d V := by
    simp only [intervalBox] at hVC
    rw [boxVolume_eq_restrict, Measure.restrict_apply hv.measurableSet,
      inter_eq_left.mpr hVC]
    exact hvol
  exact hpos.trans_le (measure_mono inter_subset_right)

theorem neumannValues_unit_nonempty (c : ℝ) (s : Configuration (n+2)) :
    (neumannValues 0 1 c s).Nonempty :=
  ⟨_,trial,trial_smooth,trial_compact,trial_antisym s,trial_mass_pos,rfl⟩

end MaYang.CanonicalBoxTrial
