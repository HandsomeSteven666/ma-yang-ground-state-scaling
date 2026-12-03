import MaYang.CanonicalHomogeneousDirichlet

/-! Relabeling all spin sites leaves the genuine homogeneous box infimum
invariant, so the choice of repeated spin ordering does not matter. -/
open Set Function
open scoped ContDiff
namespace MaYang.CanonicalBulkSpinRelabel
open PhysicalSpin ManyBodyCoordinates SmoothTrappedTrial TrappedGraphLinear
  CanonicalHomogeneousDirichlet CanonicalHomogeneousGraph CanonicalHomogeneousOrbit
  CanonicalOrbitTrial CanonicalSupportOrthogonal CanonicalIntervalMeasures CanonicalBoxLowerLift
  GraphPermutation FermionicSector
variable {d n : ℕ}

theorem permTrial_antisym (π : Equiv.Perm (Fin d)) (σ : Configuration d)
    {u : Cartesian d → ℂ} (h : blockAntisym σ u) :
    blockAntisym (σ ∘ π) (permTrial π u) := by
  intro i j hij hspin x
  have he : π * Equiv.swap i j = Equiv.swap (π i) (π j) * π := by
    have hconj : π * Equiv.swap i j * π⁻¹ = Equiv.swap (π i) (π j) :=
      Equiv.symm_trans_swap_trans i j π
    rw [← hconj,mul_assoc (π * Equiv.swap i j),inv_mul_cancel,mul_one]
  unfold permTrial
  rw [permCoordinates_mul,he,← permCoordinates_mul,
    h (π i) (π j) (fun hh => hij (π.injective hh)) hspin,smul_neg]

theorem homogeneous_signedAct (π : Equiv.Perm (Fin (n+2))) (c : ℝ)
    (v : trappedSubmodule (n+2)) :
    homogeneous c (signedAct π v) = homogeneous c v := by
  simp only [homogeneous_eq_shifted,WallPermutation.shifted_signedAct,signedAct_mass,trap_signedAct]

theorem values_perm_subset (a L c : ℝ) (π : Equiv.Perm (Fin (n+2)))
    (σ : Configuration (n+2)) : values a L c σ ⊆ values a L c (σ ∘ π) := by
  rintro _ ⟨u,hd,hc,hs,ha,hm,rfl⟩
  have hs' : tsupport (permTrial π u) ⊆ intervalBox (fun _ => Ioo a (a+L)) :=
    (tsupport_smul_subset_right (fun _ => exchangeSign π) (u ∘ permCoordinates π)).trans
      (support_perm_box (κ := Unit) (a := fun _ => ()) (I := fun _ => Ioo a (a+L)) hs π)
  refine ⟨permTrial π u,diff_permTrial π hd,compact_permTrial π hc,hs',
    permTrial_antisym π σ ha,?_,?_⟩
  · rw [graph_permTrial π hd hc,signedAct_mass]
    exact hm
  · rw [graph_permTrial,signedAct_mass,homogeneous_signedAct]

theorem values_perm (a L c : ℝ) (π : Equiv.Perm (Fin (n+2)))
    (σ : Configuration (n+2)) : values a L c (σ ∘ π) = values a L c σ := by
  apply Subset.antisymm _ (values_perm_subset a L c π σ)
  have h : (σ ∘ π) ∘ π.symm = σ := by funext i; simp
  simpa only [h] using values_perm_subset a L c π.symm (σ ∘ π)

theorem energy_of_same_weight (a L c : ℝ) (hN : 2 ≤ d)
    (σ ρ : Configuration d) (h : weight σ = weight ρ) :
    energy a L c σ = energy a L c ρ := by
  rcases d with _ | _ | n
  · omega
  · omega
  obtain ⟨π,hπ⟩ := SlaterPointSeed.exists_perm_of_weight_eq σ ρ h
  rw [← hπ,energy,energy,values_perm]

end MaYang.CanonicalBulkSpinRelabel
