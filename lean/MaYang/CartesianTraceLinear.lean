import MaYang.TrappedGraphLinear

/-! The actual scale-one Cartesian contact trace is a real linear map
on the original trapped graph. -/

open MeasureTheory Filter
namespace MaYang.CartesianTraceLinear
open ManyBodyCoordinates SpectatorProjection WeakContact
open CartesianWeakGraph TrappedGraphLinear CartesianContactSum

section SectionLinear
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
local notation "μ" => ν.prod (volume : Measure ℝ)

private theorem ae_section_memLp (u : Lp ℂ 2 μ) :
    ∀ᵐ w ∂ν, MemLp (fun r => u (w,r)) 2 volume := by
  have hu := Lp.memLp u
  have h := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  filter_upwards [h.prod_right_ae,hu.aestronglyMeasurable.prodMk_left] with w hw hm
  exact (memLp_two_iff_integrable_sq_norm hm).2 hw

private noncomputable def sectionLp {k : ℝ → ℝ} (hk : MemLp k 2 volume)
    (u : Lp ℂ 2 μ) : Lp ℂ 2 ν :=
  (sectionPairing_memLp hk (Lp.memLp u)).toLp (sectionPairing k (⇑u))

private theorem sectionLp_ae {k : ℝ → ℝ} (hk : MemLp k 2 volume) (u : Lp ℂ 2 μ) :
    (⇑(sectionLp hk u) : S → ℂ) =ᵐ[ν] sectionPairing k (⇑u) :=
  MemLp.coeFn_toLp _

noncomputable def sectionLinear {k : ℝ → ℝ} (hk : MemLp k 2 volume) :
    Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 ν where
  toFun := sectionLp hk
  map_add' u v := by
    apply Lp.ext
    have hx := Measure.ae_ae_of_ae_prod (Lp.coeFn_add u v)
    filter_upwards [sectionLp_ae hk (u+v),sectionLp_ae hk u,sectionLp_ae hk v,
      Lp.coeFn_add (sectionLp hk u) (sectionLp hk v),hx,
      ae_section_memLp u,ae_section_memLp v] with w hUV hU hV hsum hw hmu hmv
    change (sectionLp hk (u+v)) w = (sectionLp hk u + sectionLp hk v) w
    rw [hUV,hsum]
    simp only [Pi.add_apply,hU,hV]
    unfold sectionPairing
    rw [← integral_add (kernel_pairing_integrable hk hmu) (kernel_pairing_integrable hk hmv)]
    apply integral_congr_ae
    filter_upwards [hw] with r hr
    change k r • (u+v) (w,r) = k r • u (w,r) + k r • v (w,r)
    rw [← smul_add]
    exact congrArg (k r • ·) hr
  map_smul' c u := by
    apply Lp.ext
    have hx := Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)
    filter_upwards [sectionLp_ae hk (c • u),sectionLp_ae hk u,
      Lp.coeFn_smul c (sectionLp hk u),hx] with w hCU hU hs hw
    change (sectionLp hk (c • u)) w = (c • sectionLp hk u) w
    rw [hCU,hs]
    simp only [Pi.smul_apply,hU]
    unfold sectionPairing
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [hw] with r hr
    change k r • (c • u) (w,r) = c • (k r • u (w,r))
    have he : (c • u) (w,r) = c • u (w,r) := hr
    rw [he]
    exact smul_comm (k r) c (u (w,r))

theorem sectionLinear_ae {k : ℝ → ℝ} (hk : MemLp k 2 volume) (u : Lp ℂ 2 μ) :
    (⇑(sectionLinear hk u) : S → ℂ) =ᵐ[ν] sectionPairing k (⇑u) :=
  sectionLp_ae hk u

end SectionLinear

variable {n : ℕ}

private noncomputable def relativePull (i : Fin (n+2)) (j : Fin (n+1)) :
    Ltwo (n+2) →ₗ[ℝ] Lp ℂ 2 ((volume : Measure (Cartesian n × ℝ)).prod (volume : Measure ℝ)) :=
  Lp.compMeasurePreservingₗ ℝ (toRelative i j).symm (fromRelative_volume i j)

private noncomputable def relativeD (p : Pair n) :
    trappedSubmodule (n+2) →ₗ[ℝ] Ltwo (n+2) :=
  (1/2 : ℝ) • (derivativeLinear p.1 - derivativeLinear p.2)

noncomputable def traceLinear (p : Pair n) :
    trappedSubmodule (n+2) →ₗ[ℝ] Lp ℂ 2 (volume : Measure (Cartesian n × ℝ)) :=
  let P := relativePull p.1 (secondIndex p)
  (1/2 : ℝ) • ((sectionLinear (even_memLp zero_lt_one)).comp (P.comp (stateLinear (n+2))) -
    (sectionLinear (odd_memLp zero_lt_one)).comp (P.comp (relativeD p)))

private theorem relativePull_ae (i : Fin (n+2)) (j : Fin (n+1)) (u : Ltwo (n+2)) :
    (⇑(relativePull i j u) : ((Cartesian n × ℝ) × ℝ) → ℂ) =ᵐ[(volume : Measure (Cartesian n × ℝ)).prod (volume : Measure ℝ)]
      (⇑u) ∘ (toRelative i j).symm :=
  Lp.coeFn_compMeasurePreserving u (fromRelative_volume i j)

private theorem relativeD_ae (p : Pair n) (u : trappedSubmodule (n+2)) :
    (⇑(relativeD p u) : State n) =ᵐ[volume]
      fun x => (1/2 : ℝ) • (u.val.2.1 p.1 x - u.val.2.1 p.2 x) := by
  have hS := Lp.coeFn_smul (1/2 : ℝ) (u.val.2.1 p.1 - u.val.2.1 p.2)
  have hD := Lp.coeFn_sub (u.val.2.1 p.1) (u.val.2.1 p.2)
  filter_upwards [hS,hD] with x hs hd
  change ((1/2 : ℝ) • (u.val.2.1 p.1 - u.val.2.1 p.2)) x =
    (1/2 : ℝ) • (u.val.2.1 p.1 x - u.val.2.1 p.2 x)
  rw [hs,Pi.smul_apply,hd,Pi.sub_apply]

theorem traceLinear_eq_cartesian_ae (p : Pair n) (u : trappedSubmodule (n+2)) :
    (⇑(traceLinear p u) : Cartesian n × ℝ → ℂ) =ᵐ[volume]
      cartesianTrace p.1 (secondIndex p) u.val.1
        (fun x => (1/2 : ℝ) • (u.val.2.1 p.1 x - u.val.2.1 p.2 x)) := by
  let i := p.1
  let j := secondIndex p
  let P := relativePull i j
  let U := P u.val.1
  let G := P (relativeD p u)
  let V := sectionLinear (even_memLp zero_lt_one) U
  let W := sectionLinear (odd_memLp zero_lt_one) G
  have hU := Measure.ae_ae_of_ae_prod (relativePull_ae i j u.val.1)
  have hG := Measure.ae_ae_of_ae_prod ((relativePull_ae i j (relativeD p u)).trans
    ((fromRelative_volume i j).quasiMeasurePreserving.ae_eq_comp (relativeD_ae p u)))
  change (⇑((1/2 : ℝ) • (V-W)) : Cartesian n × ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (V-W),Lp.coeFn_sub V W,
     sectionLinear_ae (even_memLp zero_lt_one) U,sectionLinear_ae (odd_memLp zero_lt_one) G,hU,hG]
    with w hs hd hv hw hUs hGs
  rw [hs,Pi.smul_apply,hd,Pi.sub_apply]
  change (1/2 : ℝ) • (V w - W w) = _
  rw [hv,hw]
  unfold cartesianTrace fiberTrace
  have ht := traceAtScale_congr_ae (H := ℂ) 1 hUs hGs
  rw [← ht,traceAtScale,one_smul]
  rfl

theorem traceLinear_norm_sq (p : Pair n) (u : trappedSubmodule (n+2)) :
    ‖traceLinear p u‖^2 =
      pairContact u.val.1 (fun k => ⇑(u.val.2.1 k)) p := by
  let v := traceLinear p u
  change ‖v‖^2 = _
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ v,L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  refine (traceLinear_eq_cartesian_ae p u).mono (fun w hw => ?_)
  change _ = ‖cartesianTrace p.1 (secondIndex p) u.val.1
    (fun x => (1/2 : ℝ) • (u.val.2.1 p.1 x - u.val.2.1 p.2 x)) w‖^2
  simp [v, hw, inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]

end MaYang.CartesianTraceLinear
