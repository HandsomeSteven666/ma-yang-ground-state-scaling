import MaYang.CanonicalBulkClosedConvex

/-! Finite Dirichlet boxes with at least two particles lie above the
thermodynamic energy at their own density, at the same signed coupling. -/
open Set Filter
open scoped Topology
namespace MaYang.CanonicalBulkFiniteLower
open PhysicalSpin SpinWeights CanonicalHomogeneousDirichlet CanonicalBulkInterior
  CanonicalRepulsiveBulkRay CanonicalAttractiveBulkRay CanonicalBulkRationalRay
  CanonicalBulkConvexity CanonicalClosedQuadrantBulk CanonicalBulkUniform
variable {d : ℕ}

theorem repeatSpin_upCount (hd : 0 < d) (σ : Configuration d) (m : ℕ) :
    upCount (repeatSpin hd σ m) = m * upCount σ := by
  simp only [upCount,repeatSpin_downCount,Nat.mul_sub_left_distrib]

theorem ray_equals_quadrantBulk (hd : 2 ≤ d) (σ : Configuration d)
    (L c : ℝ) (hL : 0 < L) :
    (rayEnergy_subadditive hd σ L c hL).lim / L =
      quadrantBulk c (boxDensities L σ).1 (boxDensities L σ).2 := by
  let V (j : ℕ) := L*((j:ℝ)+1)
  have hv (j : ℕ) : 0 < V j := mul_pos hL (by positivity)
  have hd0 : 0 < d := by omega
  have hEqD (j : ℕ) : (downCount (repeatSpin hd0 σ (j+1)):ℝ)/V j = (boxDensities L σ).1 := by
    simp only [V,boxDensities,repeatSpin_downCount,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have h : (j:ℝ)+1 ≠ 0 := by positivity
    field_simp [hL.ne',h]; ring
  have hEqU (j : ℕ) : (upCount (repeatSpin hd0 σ (j+1)):ℝ)/V j = (boxDensities L σ).2 := by
    simp only [V,boxDensities,repeatSpin_upCount,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have h : (j:ℝ)+1 ≠ 0 := by positivity
    field_simp [hL.ne',h]; ring
  let P : DensityPath (boxDensities L σ).1 (boxDensities L σ).2 :=
    ⟨V,hv,volume_atTop_linear L hL,fun j => (j+1)*d,fun j => repeatSpin hd0 σ (j+1),
      tendsto_const_nhds.congr (fun j => (hEqD j).symm),
      tendsto_const_nhds.congr (fun j => (hEqU j).symm)⟩
  have hr := (rayEnergy_perLength_tendsto_all hd σ L c hL).comp
    (tendsto_atTop_mono (fun j : ℕ => Nat.le_add_right j 1) tendsto_id)
  have hP := tendsto_quadrantBulk (boxDensities_mem hL σ).1 (boxDensities_mem hL σ).2 P c
  apply tendsto_nhds_unique _ hP
  refine hr.congr fun j => ?_
  simp only [Function.comp_apply,rayEnergy,Nat.add_one_ne_zero,if_false,
    DensityPath.normalized,P,V,Nat.cast_add,Nat.cast_one,mul_comm L]

theorem finite_dirichlet_lower (hd : 2 ≤ d) (σ : Configuration d)
    (x L c : ℝ) (hL : 0 < L) :
    L * quadrantBulk c (boxDensities L σ).1 (boxDensities L σ).2 ≤ energy x L c σ := by
  rw [← ray_equals_quadrantBulk hd σ L c hL]
  have hmul : L * ((rayEnergy_subadditive hd σ L c hL).lim / L) =
      (rayEnergy_subadditive hd σ L c hL).lim := by field_simp [hL.ne']
  rw [hmul]
  rw [ray_limit_infimum hd σ L c hL]
  let hd0 : 0 < d := by omega
  let f := fun m : ℕ => rayEnergy hd0 σ L c m/(m:ℝ)
  have hbb : BddBelow (f '' Ici 1) :=
    (rayEnergy_normalized_bddBelow_all hd σ L c hL).mono (image_subset_range _ _)
  have hmem : f 1 ∈ f '' Ici 1 := ⟨1,by simp,rfl⟩
  refine (csInf_le hbb hmem).trans ?_
  have hrep (i : Fin (1*d)) :
      repeatSpin hd0 σ 1 i = σ (finCongr (one_mul d) i) := by
    unfold repeatSpin
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (by simpa using i.isLt))
  have eq (N : ℕ) (h : N=d) :
      energy 0 L c (fun i : Fin N => σ (finCongr h i)) = energy 0 L c σ := by
    subst N
    rfl
  have H := eq (1*d) (one_mul d)
  dsimp only [f]
  rw [rayEnergy,if_neg one_ne_zero,Nat.cast_one,show (1:ℝ)*L = L from one_mul L,div_one,
    show repeatSpin hd0 σ 1 = _ from funext hrep,H,
    energy_translation 0 x L c hL hd]

end MaYang.CanonicalBulkFiniteLower
