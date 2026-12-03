import MaYang.SpinAlgebra

/-! Finite weight decomposition on the original spin labels. -/
open scoped BigOperators
namespace MaYang.SpinWeights
open PhysicalSpin SpinAlgebra
variable {N : ℕ} {H : Type*} [AddCommGroup H] [Module ℝ H]

def downCount (σ : Configuration N) : ℕ :=
  (Finset.univ.filter fun i => σ i = false).card

theorem weight_eq_count (σ : Configuration N) :
    weight σ = (N:ℝ)/2 - downCount σ := by
  unfold weight downCount
  have h (i : Fin N) : (if σ i then (1/2:ℝ) else -(1/2:ℝ)) =
      1/2-(if σ i = false then 1 else 0) := by cases hi : σ i <;> norm_num [hi]
  simp_rw [h,Finset.sum_sub_distrib]
  simp [Finset.sum_boole,nsmul_eq_mul,div_eq_mul_inv]

noncomputable def project (m : ℝ) (u : Configuration N → H) : Configuration N → H :=
  fun σ => if weight σ = m then u σ else 0

theorem project_weight (m : ℝ) (u : Configuration N → H) :
    spinZ (project m u) = m • project m u := by
  funext σ
  by_cases h : weight σ = m <;> simp [project,spinZ,h]

theorem project_Z (m : ℝ) (u : Configuration N → H) :
    project m (spinZ u) = spinZ (project m u) := by
  funext σ
  by_cases h : weight σ = m <;> simp [project,spinZ,h]

omit [Module ℝ H] in
theorem project_add (m : ℝ) (u v : Configuration N → H) :
    project m (u+v) = project m u + project m v := by
  funext σ
  by_cases h : weight σ = m <;> simp [project,h]

theorem project_smul (m a : ℝ) (u : Configuration N → H) :
    project m (a • u) = a • project m u := by
  funext σ
  by_cases h : weight σ = m <;> simp [project,h]

omit [Module ℝ H] in
theorem project_raise (m : ℝ) (u : Configuration N → H) :
    project (m+1) (spinRaise u) = spinRaise (project m u) := by
  funext σ
  by_cases h : weight σ = m+1
  · rw [project,if_pos h]
    simp only [spinRaise]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : σ i
    · simp [hi]
    · have ht : weight (flip i σ) = m := by linarith only [weight_flip_up i σ hi,h]
      have he : Function.update σ i false = flip i σ := by simp [SpinAlgebra.flip,hi]
      simp [hi,project,he,ht]
  · rw [project,if_neg h]
    simp only [spinRaise]
    symm
    apply Finset.sum_eq_zero
    intro i _
    cases hi : σ i
    · simp [hi]
    · have ht : weight (flip i σ) ≠ m := fun he => h (by linarith only [weight_flip_up i σ hi,he])
      have he : Function.update σ i false = flip i σ := by simp [SpinAlgebra.flip,hi]
      simp [hi,project,he,ht]

omit [Module ℝ H] in
theorem project_lower (m : ℝ) (u : Configuration N → H) :
    project (m-1) (spinLower u) = spinLower (project m u) := by
  funext σ
  by_cases h : weight σ = m-1
  · rw [project,if_pos h]
    simp only [spinLower]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : σ i
    · have ht : weight (flip i σ) = m := by linarith only [weight_flip_down i σ hi,h]
      have he : Function.update σ i true = flip i σ := by simp [SpinAlgebra.flip,hi]
      simp [hi,project,he,ht]
    · simp [hi]
  · rw [project,if_neg h]
    simp only [spinLower]
    symm
    apply Finset.sum_eq_zero
    intro i _
    cases hi : σ i
    · have ht : weight (flip i σ) ≠ m := fun he => h (by linarith only [weight_flip_down i σ hi,he])
      have he : Function.update σ i true = flip i σ := by simp [SpinAlgebra.flip,hi]
      simp [hi,project,he,ht]
    · simp [hi]

theorem project_casimir (m : ℝ) (u : Configuration N → H) :
    project m (spinCasimir u) = spinCasimir (project m u) := by
  simp only [spinCasimir,project_add,project_Z]
  have h := project_lower (m+1) (spinRaise u)
  rw [add_sub_cancel_right,project_raise] at h
  rw [h]

theorem project_casimir_eigen (J m : ℝ) (u : Configuration N → H)
    (hc : spinCasimir u = (J*(J+1)) • u) :
    spinCasimir (project m u) = (J*(J+1)) • project m u := by
  rw [← project_casimir,hc,project_smul]

noncomputable def allWeights (N : ℕ) : Finset ℝ :=
  Finset.univ.image (weight (N := N))

theorem weight_mem (σ : Configuration N) : weight σ ∈ allWeights N :=
  Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩

omit [Module ℝ H] in
theorem project_sum (u : Configuration N → H) :
    (∑ m ∈ allWeights N, project m u) = u := by
  funext σ
  rw [Finset.sum_apply,Finset.sum_eq_single (weight σ)]
  · simp [project]
  · intro m _ hm
    simp [project,hm.symm]
  · intro hn
    exact (hn (weight_mem σ)).elim

omit [Module ℝ H] in
theorem score_sum_weights (F : H → ℝ) (hF : F 0 = 0) (u : Configuration N → H) :
    (∑ m ∈ allWeights N, ∑ σ, F (project m u σ)) = ∑ σ, F (u σ) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_eq_single (weight σ)]
  · simp [project]
  · intro m _ hm
    simp [project,hm.symm,hF]
  · intro hn
    exact (hn (weight_mem σ)).elim

end MaYang.SpinWeights
