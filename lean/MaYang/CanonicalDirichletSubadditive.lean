import MaYang.CanonicalHomogeneousDirichlet

/-! Genuine homogeneous Dirichlet subadditivity. The tensor is projected
into the physical same-spin alternating class before taking the infimum. -/
open Set Function
open scoped ContDiff
namespace MaYang.CanonicalDirichletSubadditive
open ManyBodyCoordinates PhysicalSpin TrappedGraphLinear SmoothTrappedTrial
  CanonicalIntervalMeasures CanonicalBoxLowerLift CanonicalHomogeneousDirichlet
  CanonicalHomogeneousGraph CanonicalHomogeneousOrbit CanonicalTensorTrial
  CanonicalTensorSpin CanonicalTensorUpper CanonicalOrbitTrial
variable {m k n : ℕ}

set_option maxHeartbeats 1600000 in
theorem values_add_mem (e : Fin m ⊕ Fin k ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    (σ : Configuration (n+2)) (a L b R A D c : ℝ)
    (hI : Ioo a (a+L) ⊆ Ioo A (A+D)) (hJ : Ioo b (b+R) ⊆ Ioo A (A+D))
    (hIJ : Disjoint (Ioo a (a+L)) (Ioo b (b+R))) {E F : ℝ}
    (hE : E ∈ values a L c (fun i => σ (e (.inl i))))
    (hF : F ∈ values b R c (fun i => σ (e (.inr i)))) :
    E+F ∈ values A D c σ := by
  obtain ⟨u,hu,hcu,hsu,ha,hm,rfl⟩ := hE
  obtain ⟨v,hv,hcv,hsv,hb,hk,rfl⟩ := hF
  let t := tensor e u v
  let hd := tensor_diff e hu hv
  let hc := tensor_compact e hcu hcv
  let w := orbitTrial σ t
  let hw := diff_orbitTrial σ hd
  let hcw := compact_orbitTrial σ hc
  have hs := tensor_support_blockOf e hsu hsv
  have hswap := tensor_internal_swap e σ ha hb
  have hp := pairwise_blockInterval hIJ
  have ht : tsupport t ⊆ intervalBox (fun _ => Ioo A (A+D)) := by
    intro x hx i hi
    have hh := hs hx i hi
    cases h : blockOf e i
    · exact hI (by simpa only [Function.comp_apply,h,blockInterval,Bool.false_eq_true,if_false] using hh)
    · exact hJ (by simpa only [Function.comp_apply,h,blockInterval,if_true] using hh)
  have ho := graph_orbitTrial σ hd hc
  have hmass : ‖stateLinear (n+2) (fromSmooth hw hcw)‖^2 =
      orbitFactor σ (blockOf e) * ‖stateLinear (n+2) (fromSmooth hd hc)‖^2 := by
    rw [ho]
    exact (orbit_mass_energy σ (blockOf e) hd hc hs hp hswap c).1
  have hpos : 0 < ‖stateLinear (n+2) (fromSmooth hw hcw)‖^2 := by
    rw [hmass,tensor_graph_mass e hu hv hcu hcv]
    exact mul_pos (orbitFactor_pos σ _) (mul_pos hm hk)
  refine ⟨w,hw,hcw,orbitTrial_support σ ht,orbitTrial_antisym σ hd hc,hpos,?_⟩
  rw [hmass,ho,orbit_homogeneous σ (blockOf e) hd hc hs hp hswap c,
    mul_div_mul_left _ _ (orbitFactor_pos σ (blockOf e)).ne',
    tensor_homogeneous_quotient e el er hu hv hcu hcv hsu hsv hIJ c hm hk]

theorem energy_subadditive (e : Fin m ⊕ Fin k ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    (σ : Configuration (n+2)) (a L b R A D c : ℝ)
    (hL : 0 < L) (hR : 0 < R) (hD : 0 < D)
    (hI : Ioo a (a+L) ⊆ Ioo A (A+D)) (hJ : Ioo b (b+R) ⊆ Ioo A (A+D))
    (hIJ : Disjoint (Ioo a (a+L)) (Ioo b (b+R))) :
    energy A D c σ ≤ energy a L c (fun i => σ (e (.inl i))) +
      energy b R c (fun i => σ (e (.inr i))) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : 0 < ε/2 := by linarith
  obtain ⟨E,hE,hEl⟩ := exists_lt_of_csInf_lt (values_nonempty a L c hL _)
    (lt_add_of_pos_right _ he)
  obtain ⟨F,hF,hFl⟩ := exists_lt_of_csInf_lt (values_nonempty b R c hR _)
    (lt_add_of_pos_right _ he)
  have hb := csInf_le (values_bddBelow A D c hD σ)
    (values_add_mem e el er σ a L b R A D c hI hJ hIJ hE hF)
  change energy A D c σ ≤ E + F at hb
  change E < energy a L c (fun i => σ (e (.inl i))) + ε/2 at hEl
  change F < energy b R c (fun i => σ (e (.inr i))) + ε/2 at hFl
  linarith only [hEl,hFl,hb]

theorem energy_adjacent (e : Fin m ⊕ Fin k ≃ Fin (n+2))
    (el : StrictMono fun i => e (.inl i)) (er : StrictMono fun i => e (.inr i))
    (σ : Configuration (n+2)) (a L R c : ℝ) (hL : 0 < L) (hR : 0 < R) :
    energy a (L+R) c σ ≤ energy a L c (fun i => σ (e (.inl i))) +
      energy (a+L) R c (fun i => σ (e (.inr i))) := by
  apply energy_subadditive e el er σ a L (a+L) R a (L+R) c hL hR (add_pos hL hR)
  · intro x hx
    exact ⟨hx.1,by linarith [hx.2]⟩
  · intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · exact Set.disjoint_left.mpr fun _ hx hy => (lt_irrefl _) (hx.2.trans hy.1)

end MaYang.CanonicalDirichletSubadditive
