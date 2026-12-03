import MaYang.AttractiveMajority
import MaYang.MinoritySlices

/-! The conditional cross-spin contact is the original Cartesian
trace, not a wall with a new normalization. -/
open MeasureTheory Filter Set
open scoped BigOperators
namespace MaYang.CrossWallSplit
open ManyBodyCoordinates MinoritySlices CartesianContactSum RankShiftWallSum
open CoordinateOccupation AttractiveMajority AttractiveSite

variable {m k n : ℕ}

def liftLabel (i : Fin (m+2)) : Fin (m+1) ⊕ Fin k → Fin (m+2) ⊕ Fin k :=
  Sum.map i.succAbove id

private theorem liftLabel_ne (i : Fin (m+2)) (l : Fin (m+1) ⊕ Fin k) :
    liftLabel i l ≠ Sum.inl i := by
  cases l <;> simp [liftLabel,Fin.succAbove_ne]

noncomputable def dropLabelFun (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2)) (i : Fin (m+2))
    (l : Fin (m+1) ⊕ Fin k) : Fin (n+1) :=
  secondIndex (e (.inl i), e (liftLabel i l))

theorem dropLabelFun_spec (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2)) (i : Fin (m+2))
    (l : Fin (m+1) ⊕ Fin k) :
    (e (.inl i)).succAbove (dropLabelFun e i l) = e (liftLabel i l) :=
  secondIndex_spec_of_ne (fun h => liftLabel_ne i l (e.injective h))

noncomputable def dropLabel (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2)) (i : Fin (m+2)) :
    Fin (m+1) ⊕ Fin k ≃ Fin (n+1) :=
  Equiv.ofBijective (dropLabelFun e i) (by
    constructor
    · intro a b h
      have he := congrArg (e (.inl i)).succAbove h
      rw [dropLabelFun_spec,dropLabelFun_spec] at he
      have hh := e.injective he
      cases a <;> cases b <;> simp only [liftLabel,Sum.map_inl,Sum.map_inr,id_eq,Sum.inl.injEq,
        Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at hh
      · exact congrArg Sum.inl (Fin.succAbove_right_injective hh)
      · exact congrArg Sum.inr hh
    · intro j
      obtain ⟨a,ha⟩ := e.surjective ((e (.inl i)).succAbove j)
      cases a with
      | inl l =>
        have hl : l≠i := by
          intro h
          subst l
          exact (Fin.succAbove_ne (e (.inl i)) j) ha.symm
        obtain ⟨q,rfl⟩ := Fin.exists_succAbove_eq hl
        refine ⟨.inl q,Fin.succAbove_right_injective (p:=e (.inl i)) ?_⟩
        rw [dropLabelFun_spec]
        exact ha
      | inr l =>
        refine ⟨.inr l,Fin.succAbove_right_injective (p:=e (.inl i)) ?_⟩
        rw [dropLabelFun_spec]
        exact ha)

theorem dropLabel_spec (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2)) (i : Fin (m+2))
    (l : Fin (m+1) ⊕ Fin k) :
    (e (.inl i)).succAbove (dropLabel e i l) = e (liftLabel i l) :=
  dropLabelFun_spec e i l

theorem join_insert (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2)) (i : Fin (m+2))
    (w : Cartesian (m+1)) (y : Cartesian k) (r : ℝ) :
    join e (i.insertNth r w,y) = (e (.inl i)).insertNth r (join (dropLabel e i) (w,y)) := by
  funext s
  refine (e (.inl i)).succAboveCases ?_ (fun j => ?_) s
  · simp [Fin.insertNth_apply_same]
  · obtain ⟨l,rfl⟩ := (dropLabel e i).surjective j
    rw [Fin.insertNth_apply_succAbove,dropLabel_spec,join_apply]
    cases l with
    | inl a => simp [liftLabel,Fin.insertNth_apply_succAbove]
    | inr a => simp [liftLabel]

theorem join_cross_coordinate (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2)) (i : Fin (m+2))
    (j : Fin k) (w : Cartesian (m+1)) (y : Cartesian k) :
    join (dropLabel e i) (w,y) (secondIndex (e (.inl i), e (.inr j))) = y j := by
  change join (dropLabel e i) (w,y) (dropLabel e i (.inr j)) = y j
  rw [join_right]

/-- The conditional majority trace at one fixed minority coordinate
integrates with the same center Lebesgue measure as the original trace. -/
theorem cross_wall_eq (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2))
    (i : Fin (m+2)) (j : Fin k) {u : Cartesian (n+2) → ℂ}
    (hu : Continuous u) (hc : HasCompactSupport u) :
    (∫ y : Cartesian k, siteD (slice e u y) i (y j)) =
      orientedEval (fun x => ‖u x‖^2) (e (.inl i), e (.inr j)) := by
  let a := e (.inl i)
  let l := secondIndex (a,e (.inr j))
  let F := fun Z : Cartesian (n+1) => ‖u (a.insertNth (Z l) Z)‖^2
  let J := joinMeas (dropLabel e i)
  have hF : Integrable F := RankShiftSmoothIntegrable.integrable_wall_eval hu hc a l
  have hJ := join_volume (dropLabel e i)
  have hprod := (hJ.integrable_comp_emb J.measurableEmbedding).2 hF
  have he (w : Cartesian (m+1)) (y : Cartesian k) :
      ‖slice e u y (i.insertNth (y j) w)‖^2 = (F ∘ J) (w,y) := by
    change ‖u (join e (i.insertNth (y j) w,y))‖^2 = _
    rw [join_insert]
    simp only [F,J,Function.comp_apply,joinMeas_eq]
    rw [join_cross_coordinate e i j w y]
  simp_rw [siteD,he]
  rw [← integral_prod_symm _ hprod]
  have hJint : (∫ p, (F ∘ J) p ∂(volume.prod volume)) = ∫ Z, F Z :=
    hJ.integral_comp J.measurableEmbedding F
  rw [hJint]
  unfold orientedEval
  rw [if_neg (fun h => Sum.inr_ne_inl (e.injective h))]
  exact RankShiftDrift.wall_eval_integral a l (fun x => ‖u x‖^2)

theorem cross_wall_integrable (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2))
    (i : Fin (m+2)) (j : Fin k) {u : Cartesian (n+2) → ℂ}
    (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun y : Cartesian k => siteD (slice e u y) i (y j)) := by
  let a := e (.inl i)
  let l := secondIndex (a,e (.inr j))
  let F := fun Z : Cartesian (n+1) => ‖u (a.insertNth (Z l) Z)‖^2
  let J := joinMeas (dropLabel e i)
  have hF : Integrable F := RankShiftSmoothIntegrable.integrable_wall_eval hu hc a l
  have hprod := ((join_volume (dropLabel e i)).integrable_comp_emb J.measurableEmbedding).2 hF
  refine hprod.integral_prod_right.congr ?_
  filter_upwards with y
  unfold siteD
  apply integral_congr_ae
  filter_upwards with w
  change _ = ‖u (join e (i.insertNth (y j) w,y))‖^2
  rw [join_insert]
  simp only [F,J,Function.comp_apply,joinMeas_eq]
  rw [join_cross_coordinate e i j w y]

open PhysicalSpin SpinSmoothDensity SmoothTrappedTrial CartesianTraceLinear in
theorem smooth_like_oriented_zero {f : Configuration (n+2) → Cartesian (n+2) → ℂ}
    (hf : pointAntisym f) (σ : Configuration (n+2)) (p : Pair n)
    (h : σ p.1=σ p.2) :
    orientedEval (fun x => ‖f σ x‖^2) p = 0 := by
  classical
  by_cases hp : p.2=p.1
  · simp [orientedEval,hp]
  · unfold orientedEval
    rw [if_neg hp]
    have he (w : Cartesian n × ℝ) : f σ ((toRelative p.1 (secondIndex p)).symm (w,0))=0 := by
      apply point_same_spin_wall_zero hf σ _ _ (Ne.symm hp) h
      have hh := secondIndex_spec_of_ne hp
      rw [← hh,fromRelative_first,fromRelative_second]
      simp
    simp [he]

open SmoothTrappedTrial CartesianTraceLinear in
theorem smooth_oriented_eq_trace {u : Cartesian (n+2) → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (p : Pair n) (hp : p ∈ PairAccounting.pairIndices (Fin (n+2))) :
    orientedEval (fun x => ‖u x‖^2) p = ‖traceLinear p (fromSmooth hu hc)‖^2 := by
  unfold orientedEval
  rw [if_neg (ne_of_gt (Finset.mem_filter.mp hp).2),traceLinear_norm_sq]
  apply integral_congr_ae
  let U := fromSmooth hu hc
  filter_upwards [fromSmooth_trace_eval_ae hu hc p hp,traceLinear_eq_cartesian_ae p U] with w ha hb
  rw [← ha,hb]

open PhysicalSpin SpinSmoothDensity SmoothTrappedTrial CartesianTraceLinear in
theorem cross_contact_sum_eq (e : Fin (m+2) ⊕ Fin k ≃ Fin (n+2))
    {f : Configuration (n+2) → Cartesian (n+2) → ℂ}
    (ha : pointAntisym f) (σ : Configuration (n+2))
    (hL : ∀ i, σ (e (.inl i)) = true) (hR : ∀ j, σ (e (.inr j)) = false)
    (hu : ContDiff ℝ 1 (f σ)) (hc : HasCompactSupport (f σ)) :
    (∑ j : Fin k, ∑ i : Fin (m+2), ∫ y : Cartesian k, siteD (slice e (f σ) y) i (y j)) =
      ∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), ‖traceLinear p (fromSmooth hu hc)‖^2 := by
  classical
  let F := orientedEval (fun x => ‖f σ x‖^2)
  have hsum := PairAccounting.sum_pair_twice F (orientedEval_flip _) (fun i => by simp [F,orientedEval])
  have hre := Fintype.sum_equiv (Equiv.prodCongr e e)
    (fun p : (Fin (m+2) ⊕ Fin k) × (Fin (m+2) ⊕ Fin k) => F (e p.1,e p.2)) F (fun _ => rfl)
  have hLL (i j : Fin (m+2)) : F (e (.inl i),e (.inl j)) = 0 :=
    smooth_like_oriented_zero ha σ _ ((hL i).trans (hL j).symm)
  have hRR (i j : Fin k) : F (e (.inr i),e (.inr j)) = 0 :=
    smooth_like_oriented_zero ha σ _ ((hR i).trans (hR j).symm)
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type] at hre
  simp_rw [Fintype.sum_sum_type] at hre
  simp only [hLL,hRR,Finset.sum_const_zero,zero_add,add_zero] at hre
  have hcross : (∑ i : Fin (m+2), ∑ j : Fin k,F (e (.inl i),e (.inr j))) =
      ∑ j : Fin k, ∑ i : Fin (m+2),F (e (.inr j),e (.inl i)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl (fun i _ => (orientedEval_flip _ (e (.inl i),e (.inr j))).symm)
  rw [← hcross,← two_mul] at hre
  rw [← hre] at hsum
  have hEq : (∑ i : Fin (m+2), ∑ j : Fin k,F (e (.inl i),e (.inr j))) =
      ∑ p ∈ PairAccounting.pairIndices (Fin (n+2)), F p := by linarith only [hsum]
  simp_rw [cross_wall_eq e _ _ hu.continuous hc]
  change (∑ j : Fin k, ∑ i : Fin (m+2), F (e (.inl i),e (.inr j))) = _
  rw [Finset.sum_comm,hEq]
  exact Finset.sum_congr rfl (fun p hp => smooth_oriented_eq_trace hu hc p hp)

end MaYang.CrossWallSplit
