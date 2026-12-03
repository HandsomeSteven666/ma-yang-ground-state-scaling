import MaYang.CoordinateOccupation
import MaYang.FermionicSector

/-! The two-coordinate orbital coefficient vanishes under odd exchange. -/
open MeasureTheory Filter
open scoped InnerProductSpace
namespace MaYang.DoubleOccupation
open SpectatorProjection

section Product
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]

noncomputable def pairKernel (η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := η p.1 * η p.2

noncomputable def pairCoefficient (η : ℝ → ℝ) (u : S × (ℝ × ℝ) → ℂ) (w : S) : ℂ :=
  ∫ p : ℝ × ℝ, pairKernel η p • u (w,p) ∂((volume : Measure ℝ).prod volume)

omit [SFinite ν] in
theorem pairCoefficient_zero_of_odd {η : ℝ → ℝ} {u : S × (ℝ × ℝ) → ℂ}
    (hodd : (fun t => u (t.1,t.2.swap)) =ᵐ[ν.prod ((volume : Measure ℝ).prod volume)]
      (fun t => -u t)) :
    ∀ᵐ w ∂ν, pairCoefficient η u w = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hodd] with w hw
  let F (p : ℝ × ℝ) := pairKernel η p • u (w,p)
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) :=
    ⟨MeasurableEquiv.prodComm.measurable,Measure.prod_swap⟩
  have hf : (fun p : ℝ × ℝ => F p.swap) =ᵐ[(volume : Measure ℝ).prod volume] fun p => -F p := by
    filter_upwards [hw] with p hp
    change u (w,p.swap) = -u (w,p) at hp
    simp only [F,pairKernel,Prod.fst_swap,Prod.snd_swap,hp,smul_neg]
    rw [mul_comm]
  have he : (∫ p : ℝ × ℝ, F p.swap ∂((volume : Measure ℝ).prod volume)) = ∫ p, F p := by
    exact hs.integral_comp MeasurableEquiv.prodComm.measurableEmbedding F
  change (∫ p, F p) = 0
  rw [integral_congr_ae hf,integral_neg] at he
  have hz : (2:ℂ)*(∫ p, F p) = 0 := by linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem pairCoefficient_iterated {η : ℝ → ℝ} (hη : MemLp η 2 volume)
    {u : S × (ℝ × ℝ) → ℂ} (hu : MemLp u 2 (ν.prod ((volume : Measure ℝ).prod volume))) :
    pairCoefficient η u =ᵐ[ν] fun w => ∫ r, η r • (∫ s, η s • u (w,(r,s))) := by
  have h₁ := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  filter_upwards [h₁.prod_right_ae,hu.aestronglyMeasurable.prodMk_left] with w hw hw'
  have hU : MemLp (fun p : ℝ × ℝ => u (w,p)) 2 ((volume : Measure ℝ).prod volume) :=
    (memLp_two_iff_integrable_sq_norm hw').2 hw
  have hK : MemLp (pairKernel η) 2 ((volume : Measure ℝ).prod volume) :=
    tensor_memLp hη hη
  have HI := WeakContact.kernel_pairing_integrable hK hU
  unfold pairCoefficient
  rw [integral_prod _ HI]
  apply integral_congr_ae
  filter_upwards with r
  rw [← integral_smul]
  simp_rw [pairKernel,← mul_smul]

end Product
section Cartesian
open ManyBodyCoordinates CoordinateOccupation CartesianWeakGraph FermionicSector
variable {m : ℕ}

noncomputable def joinTwo (i : Fin (m+2)) (j : Fin (m+1)) :
    (Cartesian m × (ℝ × ℝ)) ≃ᵐ Cartesian (m+2) :=
  (((MeasurableEquiv.refl (Cartesian m)).prodCongr MeasurableEquiv.prodComm).trans
    MeasurableEquiv.prodAssoc.symm).trans
    (((joinCoordinate j).prodCongr (MeasurableEquiv.refl ℝ)).trans (joinCoordinate i))

theorem joinTwo_apply (i : Fin (m+2)) (j : Fin (m+1)) (w : Cartesian m) (r s : ℝ) :
    joinTwo i j (w,(r,s)) = i.insertNth r (j.insertNth s w) := rfl

theorem joinTwo_volume (i : Fin (m+2)) (j : Fin (m+1)) :
    MeasurePreserving (joinTwo i j) := by
  have hSwap : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) :=
    ⟨MeasurableEquiv.prodComm.measurable,Measure.prod_swap⟩
  have hA : MeasurePreserving (MeasurableEquiv.prodAssoc : (Cartesian m × ℝ) × ℝ ≃ᵐ _) :=
    volume_preserving_prodAssoc
  have hJ : MeasurePreserving (((joinCoordinate j).prodCongr (MeasurableEquiv.refl ℝ))) := by
    refine ⟨((joinCoordinate j).prodCongr (MeasurableEquiv.refl ℝ)).measurable,?_⟩
    change Measure.map (Prod.map (joinCoordinate j) id)
      ((volume : Measure (Cartesian m × ℝ)).prod (volume : Measure ℝ)) =
      ((volume : Measure (Cartesian (m+1))).prod (volume : Measure ℝ))
    rw [← Measure.map_prod_map _ _ (joinCoordinate j).measurable measurable_id,
      (joinCoordinate_volume j).map_eq,Measure.map_id]
  have hS : MeasurePreserving (((MeasurableEquiv.refl (Cartesian m)).prodCongr
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ))) := by
    refine ⟨((MeasurableEquiv.refl (Cartesian m)).prodCongr
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)).measurable,?_⟩
    change Measure.map (Prod.map id (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ))
      ((volume : Measure (Cartesian m)).prod (volume : Measure (ℝ × ℝ))) =
      ((volume : Measure (Cartesian m)).prod (volume : Measure (ℝ × ℝ)))
    rw [← Measure.map_prod_map _ _ measurable_id MeasurableEquiv.prodComm.measurable,
      Measure.map_id,hSwap.map_eq]
  exact ((joinCoordinate_volume i).comp hJ).comp ((hA.symm _).comp hS)

theorem joinTwo_swap (i : Fin (m+2)) (j : Fin (m+1)) (w : Cartesian m) (r s : ℝ) :
    permCoordinates (Equiv.swap i (i.succAbove j)) (joinTwo i j (w,(r,s))) =
      joinTwo i j (w,(s,r)) := by
  funext l
  rw [permCoordinates_apply,Equiv.symm_swap,joinTwo_apply,joinTwo_apply]
  by_cases h₁ : l=i
  · subst l
    simp [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  by_cases h₂ : l=i.succAbove j
  · subst l
    simp [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h₁
  have hk : k≠j := fun h => h₂ (congrArg i.succAbove h)
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hk
  simp only [Fin.insertNth_apply_succAbove]

theorem joinTwo_update (i : Fin (m+2)) (j : Fin (m+1)) (w : Cartesian m)
    (r₀ s₀ r s : ℝ) :
    Function.update (Function.update (joinTwo i j (w,(r₀,s₀))) i r) (i.succAbove j) s =
      joinTwo i j (w,(r,s)) := by
  funext l
  by_cases h₁ : l=i
  · subst l
    simp [joinTwo_apply,Function.update_of_ne (Fin.succAbove_ne i j).symm]
  by_cases h₂ : l=i.succAbove j
  · subst l
    simp [joinTwo_apply,Fin.insertNth_apply_succAbove]
  rw [Function.update_of_ne h₂,Function.update_of_ne h₁]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h₁
  have hk : k≠j := fun h => h₂ (congrArg i.succAbove h)
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hk
  simp only [joinTwo_apply,Fin.insertNth_apply_succAbove]

theorem coordinate_double_zero_of_odd (i : Fin (m+2)) (j : Fin (m+1))
    {η : ℝ → ℝ} (hη : MemLp η 2 volume) (h1 : (∫ r, η r^2)=1)
    (u : Ltwo (m+2))
    (hodd : (fun x => u (permCoordinates (Equiv.swap i (i.succAbove j)) x)) =ᵐ[volume]
      (fun x => -u x)) :
    coordinateProj i hη h1 (coordinateProj (i.succAbove j) hη h1 u) = 0 := by
  classical
  let a := i.succAbove j
  let J := joinTwo i j
  let U (p : Cartesian m × (ℝ × ℝ)) := u (J p)
  have hU : MemLp U 2 volume := (Lp.memLp u).comp_measurePreserving (joinTwo_volume i j)
  have hOj : (fun t : Cartesian m × (ℝ × ℝ) => U (t.1,t.2.swap)) =ᵐ[volume]
      (fun t => -U t) := by
    filter_upwards [(joinTwo_volume i j).quasiMeasurePreserving.ae_eq_comp hodd] with p hp
    rcases p with ⟨w,r,s⟩
    change u (permCoordinates (Equiv.swap i a) (J (w,(r,s)))) = -u (J (w,(r,s))) at hp
    rw [joinTwo_swap i j w r s] at hp
    exact hp
  have hW : ∀ᵐ w : Cartesian m ∂volume, (∫ r, η r • (∫ s, η s • U (w,(r,s)))) = 0 := by
    filter_upwards [pairCoefficient_zero_of_odd (η:=η) hOj,
      pairCoefficient_iterated hη hU] with w h₀ h₁
    exact h₁.symm.trans h₀
  have hF := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (ℝ×ℝ)))).ae hW
  have hO := ((joinTwo_volume i j).symm J).quasiMeasurePreserving.ae hF
  have hP := ae_coordinate_update i (coordinateProj_direct_ae a hη h1 u)
  apply Lp.ext
  filter_upwards [coordinateProj_direct_ae i hη h1 (coordinateProj a hη h1 u), hP, hO,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Cartesian (m+2)))] with x hx hPJ hOx hzero
  let p := J.symm x
  have hp : J (p.1,(p.2.1,p.2.2)) = x := J.apply_symm_apply x
  have hup (r s : ℝ) : Function.update (Function.update x i r) a s = J (p.1,(r,s)) := by
    rw [← hp]
    exact joinTwo_update i j p.1 p.2.1 p.2.2 r s
  rw [hzero,hx]
  change η (x i) • (∫ r, η r • coordinateProj a hη h1 u (Function.update x i r)) = 0
  have hInt :
      (∫ r, η r • coordinateProj a hη h1 u (Function.update x i r)) =
        η (x a) • (∫ r, η r • (∫ s, η s • U (p.1,(r,s)))) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [hPJ] with r hr
    change coordinateProj a hη h1 u (Function.update x i r) =
      η (Function.update x i r a) • ∫ s, η s • u (Function.update (Function.update x i r) a s) at hr
    rw [hr,Function.update_of_ne (Fin.succAbove_ne i j)]
    simp only [hup,U]
    rw [smul_comm]
  rw [hInt]
  change (∫ r, η r • (∫ s, η s • U (p.1,(r,s)))) = 0 at hOx
  rw [hOx,smul_zero,smul_zero]

/-- At most one particle can occupy the same normalized real orbital
in an exchange-odd coordinate set. The projections are not axiomatized. -/
theorem coordinate_occupation_le (S : Finset (Fin (m+2))) {η : ℝ → ℝ}
    (hη : MemLp η 2 volume) (h1 : (∫ r, η r^2)=1) (u : Ltwo (m+2))
    (hodd : ∀ i ∈ S, ∀ j ∈ S, i≠j →
      (fun x => u (permCoordinates (Equiv.swap i j) x)) =ᵐ[volume] (fun x => -u x)) :
    (∑ i ∈ S, ‖coordinateProj i hη h1 u‖^2) ≤ ‖u‖^2 := by
  apply PauliOccupation.complex_components_le S u (fun i => coordinateProj i hη h1 u)
  · intro i hi j hj hij
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    rw [coordinateProj_selfAdjoint,
      coordinate_double_zero_of_odd i a hη h1 u (hodd i hi _ hj hij),inner_zero_right]
  · intro i _
    have h := coordinateProj_selfAdjoint i hη h1 (coordinateProj i hη h1 u) u
    rw [coordinateProj_idempotent,inner_self_eq_norm_sq_to_K] at h
    exact h.trans (Complex.ofReal_pow _ _).symm

end Cartesian
end MaYang.DoubleOccupation
