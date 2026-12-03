import MaYang.CanonicalBulkJoint

/-! The genuine zero- and one-particle cases of the finite-box bulk lower
bound. No inequality for another boundary condition is asserted here. -/
open Set Filter Function
open scoped ContDiff Topology
namespace MaYang.CanonicalBulkSmallCounts
open ManyBodyCoordinates PhysicalSpin SpinWeights TrappedGraphLinear SmoothTrappedTrial
  CanonicalHomogeneousDirichlet CanonicalHomogeneousGraph CanonicalBoxScaling
  CanonicalBoxAffine CanonicalDirichletPush CanonicalDirichletWhole CanonicalIntervalMeasures
  CanonicalBulkPadding CanonicalPolarizedBulk CanonicalClosedQuadrantBulk
  CanonicalAttractiveBulkRay CanonicalRepulsiveBulkRay CanonicalBulkUniform
  CanonicalVacuumBulk CanonicalBulkFiniteLower CanonicalBulkRationalRay CanonicalBulkConvexity
variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem energy_one_le_translate (x y L c c' : ℝ) (hL : 0 < L)
    (σ τ : Configuration 1) : energy y L c' τ ≤ energy x L c σ := by
  apply le_csInf (values_nonempty x L c hL σ)
  rintro _ ⟨u,hd,hc,hi,_,hm,rfl⟩
  let v := u ∘ affBox x L hL 1
  have hv : ContDiff ℝ 1 v := by
    dsimp only [v]
    rw [pull_eq_push x L hL]
    exact smooth_push _ _ hd
  have hcv : HasCompactSupport v := by
    dsimp only [v]
    rw [pull_eq_push x L hL]
    exact compact_push _ _ (inv_pos.mpr hL) hc
  have hi' : tsupport u ⊆ intervalBox (fun _ : Fin 1 => Icc x (x+L)) :=
    fun _ hz i hi0 => Ioo_subset_Icc_self (hi hz i hi0)
  have hMP : boxMass 0 1 v = L⁻¹ * ‖stateLinear 1 (fromSmooth hd hc)‖^2 := by
    dsimp only [v]
    rw [mass_pull x L hL,boxMass_eq_graph hd hc x L hi',pow_one]
  have hKP : boxKinetic 0 1 v = (L⁻¹*L^2) * kinetic (fromSmooth hd hc) := by
    dsimp only [v]
    rw [kinetic_pull x L hL (hd.differentiable le_rfl),boxKinetic_eq_graph hd hc x L hi',pow_one,kinetic]
  have h := energy_one_le_scaled hv hcv (interior_pull x L hL hi)
    (hMP.symm ▸ mul_pos (inv_pos.mpr hL) hm) y L c' hL τ
  rw [hMP,hKP] at h
  rw [homogeneous_small c (by decide : 1 ≤ 1)]
  refine h.trans_eq ?_
  field_simp [hL.ne',hm.ne']
  ring

theorem energy_one_translate (x y L c c' : ℝ) (hL : 0 < L)
    (σ τ : Configuration 1) : energy y L c' τ = energy x L c σ :=
  le_antisymm (energy_one_le_translate x y L c c' hL σ τ)
    (energy_one_le_translate y x L c' c hL τ σ)

theorem energy_translation_all (x y L c : ℝ) (hL : 0 < L)
    (σ : Configuration d) : energy x L c σ = energy y L c σ := by
  rcases d with _ | _ | n
  · rw [energy_zero_particles x L c hL σ, energy_zero_particles y L c hL σ]
  · exact energy_one_translate y x L c c hL σ σ
  · exact energy_translation x y L c hL (by omega) σ

theorem polarized_repeat_one (x L c : ℝ) (hL : 0 < L) (m : ℕ) (hm : 0 < m) :
    energy x ((m:ℝ)*L) c (pol m) ≤ (m:ℝ)*energy x L c (pol 1) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      simp
    have hm2 : 2 ≤ n+1 := by omega
    have H := energy_adjacent_append (pol n) (pol 1) hm2 x ((n:ℝ)*L) L c
      (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hL) hL
    rw [append_pol,energy_one_translate x (x+(n:ℝ)*L) L c c hL (pol 1) (pol 1)] at H
    have h := H.trans (add_le_add_right (ih (Nat.pos_of_ne_zero hn)) _)
    push_cast
    rw [add_mul,one_mul,add_mul,one_mul]
    exact h

theorem polarized_one_bulk_lower (x L c : ℝ) (hL : 0 < L) :
    L*((L⁻¹)^3*polarizedConstant) ≤ energy x L c (pol 1) := by
  let V (j : ℕ) := ((j:ℝ)+1)*L
  have hV (j : ℕ) : 0 < V j := mul_pos (by positivity) hL
  have hN : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j 1) tendsto_id
  have hρ : Tendsto (fun j : ℕ => ((j+1:ℕ):ℝ)/V j) atTop (𝓝 L⁻¹) := by
    apply tendsto_const_nhds.congr
    intro j
    dsimp only [V]
    rw [Nat.cast_add,Nat.cast_one]
    have h : (j:ℝ)+1 ≠ 0 := by positivity
    field_simp [hL.ne',h]
  have h := polarized_arbitrary_tendsto c (fun _ => x) V (fun j => j+1) hV hN hρ
  have hh : (L⁻¹)^3*polarizedConstant ≤ energy x L c (pol 1)/L := by
    apply le_of_tendsto h
    refine Eventually.of_forall fun j => ?_
    apply (div_le_iff₀ (hV j)).2
    have hf := polarized_repeat_one x L c hL (j+1) (Nat.succ_pos j)
    have he : (energy x L c (pol 1)/L) * V j = ((j+1:ℕ):ℝ)*energy x L c (pol 1) := by
      dsimp only [V]
      rw [Nat.cast_add,Nat.cast_one]
      field_simp [hL.ne']; ring
    rw [he]
    simpa only [V,Nat.cast_add,Nat.cast_one] using hf
  rw [mul_comm L]
  exact (le_div_iff₀ hL).mp hh

theorem finite_dirichlet_lower_all (σ : Configuration d) (x L c : ℝ) (hL : 0 < L) :
    L*quadrantBulk c (boxDensities L σ).1 (boxDensities L σ).2 ≤ energy x L c σ := by
  rcases d with _ | _ | n
  · rw [energy_zero_particles x L c hL σ]
    have h : downCount σ = 0 := Nat.eq_zero_of_le_zero (downCount_le σ)
    simp [boxDensities,upCount,h,quadrantBulk]
  · have hσ : σ = pol 1 ∨ σ = flip (pol 1) := by
      cases h : σ 0
      · right
        funext i
        change σ i = false
        exact (congrArg σ (Fin.ext (by have hi := i.isLt; omega) : i = 0)).trans h
      · left
        funext i
        change σ i = true
        exact (congrArg σ (Fin.ext (by have hi := i.isLt; omega) : i = 0)).trans h
    rcases hσ with rfl | rfl
    · simpa [boxDensities,pol_down,upCount,quadrantBulk,one_div] using polarized_one_bulk_lower x L c hL
    · rw [energy_flip]
      have h : downCount (flip (pol 1)) = 1 := by rw [flip_downCount,pol_down,Nat.sub_zero]
      simpa [boxDensities,h,upCount,quadrantBulk,one_div,hL.ne'] using polarized_one_bulk_lower x L c hL
  · exact finite_dirichlet_lower (by omega) σ x L c hL

end MaYang.CanonicalBulkSmallCounts
