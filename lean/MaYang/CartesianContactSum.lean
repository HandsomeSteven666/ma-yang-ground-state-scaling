import MaYang.SpectatorProjection
import MaYang.PairAccounting

/-! The original finite contact sum on the Cartesian scalar weak domain. -/

open MeasureTheory
open scoped BigOperators

namespace MaYang.CartesianContactSum

open ManyBodyCoordinates CartesianWeak SpectatorProjection
open PairAccounting (pairIndices)

variable {n : ℕ}

abbrev Pair (n : ℕ) := Fin (n+2) × Fin (n+2)

noncomputable def secondIndex (p : Pair n) : Fin (n+1) :=
  if h : p.2 ≠ p.1 then Classical.choose (Fin.exists_succAbove_eq h) else 0

theorem secondIndex_spec_of_ne {p : Pair n} (hp : p.2 ≠ p.1) :
    p.1.succAbove (secondIndex p) = p.2 := by
  unfold secondIndex
  rw [dif_pos hp]
  exact Classical.choose_spec (Fin.exists_succAbove_eq hp)

theorem secondIndex_spec {p : Pair n} (hp : p ∈ pairIndices (Fin (n+2))) :
    p.1.succAbove (secondIndex p) = p.2 :=
  secondIndex_spec_of_ne (ne_of_gt (Finset.mem_filter.mp hp).2)

abbrev State (n : ℕ) := Cartesian (n+2) → ℂ
abbrev Partials (n : ℕ) := Fin (n+2) → State n

noncomputable def mass (u : State n) : ℝ := ∫ x, ‖u x‖^2

noncomputable def kinetic (g : Partials n) : ℝ :=
  (1/2 : ℝ) * ∑ i, mass (g i)

noncomputable def pairContact (u : State n) (g : Partials n) (p : Pair n) : ℝ :=
  ∫ w, ‖cartesianTrace p.1 (secondIndex p) u
    (fun x => (1/2 : ℝ) • (g p.1 x - g p.2 x)) w‖^2

noncomputable def contacts (u : State n) (g : Partials n) : ℝ :=
  ∑ p ∈ pairIndices (Fin (n+2)), pairContact u g p

theorem contacts_nonneg (u : State n) (g : Partials n) : 0 ≤ contacts u g :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem norm_lp_sq {f : State n} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = mass f := by
  let v := hf.toLp f
  change ‖v‖^2 = _
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx => ?_)
  simp [v, hx, inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.normSq_apply]

private noncomputable def partialLp {g : Partials n}
    (hg : ∀ i, MemLp (g i) 2 volume) := fun i => (hg i).toLp (g i)

noncomputable local instance : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure (Cartesian (n+2)))) :=
  InnerProductSpace.rclikeToReal ℂ _

private theorem kinetic_lp {g : Partials n} (hg : ∀ i, MemLp (g i) 2 volume) :
    PairAccounting.kinetic (partialLp hg) = kinetic g := by
  unfold PairAccounting.kinetic kinetic
  congr 1
  exact Finset.sum_congr rfl (fun i _ => norm_lp_sq (hg i))

private theorem relative_lp {g : Partials n} (hg : ∀ i, MemLp (g i) 2 volume) (p : Pair n) :
    ‖PairAccounting.relativeVelocity (partialLp hg) p‖^2 =
      mass (fun x => (1/2 : ℝ) • (g p.1 x - g p.2 x)) := by
  let d := fun x => (1/2 : ℝ) • (g p.1 x - g p.2 x)
  have hd : MemLp d 2 volume := ((hg p.1).sub (hg p.2)).const_smul _
  have he : PairAccounting.relativeVelocity (partialLp hg) p = hd.toLp d := by
    apply Lp.ext
    have h1 := (hg p.1).coeFn_toLp
    have h2 := (hg p.2).coeFn_toLp
    have h3 := Lp.coeFn_sub ((hg p.1).toLp (g p.1)) ((hg p.2).toLp (g p.2))
    have h4 := Lp.coeFn_smul (1/2 : ℝ) (((hg p.1).toLp (g p.1)) - ((hg p.2).toLp (g p.2)))
    filter_upwards [h1,h2,h3,h4,hd.coeFn_toLp] with x hx1 hx2 hx3 hx4 hxd
    unfold partialLp PairAccounting.relativeVelocity
    rw [hx4,hxd]
    simp only [Pi.smul_apply]
    rw [hx3]
    simp only [Pi.sub_apply, hx1, hx2]
    rfl
  rw [he,norm_lp_sq hd]

theorem pairContact_bound {u : State n} {g : Partials n}
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ k, IsDirectionalWeak (Pi.single k 1) u (g k))
    {l : ℝ} (hl : 0 < l) {p : Pair n} (hp : p ∈ pairIndices (Fin (n+2))) :
    pairContact u g p ≤
      (1/(2*l)) * mass (fun x => (1/2 : ℝ) • (g p.1 x - g p.2 x)) + (l/2)*mass u := by
  simpa only [pairContact, mass, secondIndex_spec hp] using
    cartesianTrace_from_partials_bound p.1 (secondIndex p) hl hu hg hw

theorem contacts_bound {u : State n} {g : Partials n}
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ k, IsDirectionalWeak (Pi.single k 1) u (g k)) {l : ℝ} (hl : 0 < l) :
    contacts u g ≤ (n+2 : ℝ)/(4*l) * kinetic g +
      ((pairIndices (Fin (n+2))).card : ℝ)*(l/2)*mass u := by
  have h := PairAccounting.sum_contact_bound (partialLp hg) (pairContact u g) (mass u) l hl
    (fun p hp => by rw [relative_lp hg p]; exact pairContact_bound hu hg hw hl hp)
  simpa [contacts,kinetic_lp hg] using h

theorem contacts_infinitesimal {u : State n} {g : Partials n}
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ k, IsDirectionalWeak (Pi.single k 1) u (g k)) {ε : ℝ} (he : 0 < ε) :
    contacts u g ≤ ε * kinetic g +
      ((pairIndices (Fin (n+2))).card : ℝ)*((n+3 : ℝ)/(8*ε))*mass u := by
  have h := PairAccounting.contacts_infinitesimal (partialLp hg) (pairContact u g) (mass u) ε he
    (fun l hl p hp => by rw [relative_lp hg p]; exact pairContact_bound hu hg hw hl hp)
  simpa [contacts,kinetic_lp hg, show (3 : ℝ) = 2+1 by norm_num, add_assoc] using h

/-- Original quadratic oscillator contribution, without any weak-domain
membership claim for an arbitrary representative. -/
noncomputable def trap (u : State n) : ℝ :=
  (1/2 : ℝ) * ∑ k : Fin (n+2), mass (fun x => x k • u x)

noncomputable def form (c : ℝ) (u : State n) (g : Partials n) : ℝ :=
  kinetic g + trap u + c * contacts u g

noncomputable def shift (n : ℕ) (c : ℝ) : ℝ :=
  |c| * ((pairIndices (Fin (n+2))).card : ℝ) * ((n+3 : ℝ)/4) * (|c|+1)

theorem kinetic_nonneg (g : Partials n) : 0 ≤ kinetic g :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

theorem trap_nonneg (u : State n) : 0 ≤ trap u :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

theorem perturb_bound {u : State n} {g : Partials n}
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ k, IsDirectionalWeak (Pi.single k 1) u (g k)) (c : ℝ) :
    |c * contacts u g| ≤ (1/2 : ℝ) * kinetic g + shift n c * mass u := by
  let ε : ℝ := 1 / (2*(|c|+1))
  have he : 0 < ε := by dsimp [ε]; positivity
  have h := mul_le_mul_of_nonneg_left (contacts_infinitesimal hu hg hw he) (abs_nonneg c)
  rw [abs_mul, abs_of_nonneg (contacts_nonneg u g)]
  refine h.trans ?_
  rw [mul_add]
  have hcoef : |c| * ε ≤ 1/2 := by
    dsimp [ε]
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 2*(|c|+1))]
    ring_nf
    linarith
  have hshift : |c| * (((pairIndices (Fin (n+2))).card : ℝ)*((n+3 : ℝ)/(8*ε))) =
      shift n c := by
    have hn : 0 < |c|+1 := by positivity
    dsimp [ε, shift]
    field_simp; ring
  rw [← mul_assoc, ← mul_assoc, hshift]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hcoef (kinetic_nonneg g)) _

/-- Explicit two-sided quadratic estimates on the original trap plus
contact expression. Closure of the underlying trapped graph is a
separate analytic step. -/
theorem shifted_form_bounds {u : State n} {g : Partials n}
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ k, IsDirectionalWeak (Pi.single k 1) u (g k)) (c : ℝ) :
    (1/2 : ℝ) * kinetic g + trap u + mass u ≤
      form c u g + (shift n c + 1) * mass u ∧
    form c u g + (shift n c + 1) * mass u ≤
      (3/2 : ℝ) * kinetic g + trap u + (2 * shift n c + 1) * mass u := by
  have h := abs_le.mp (perturb_bound hu hg hw c)
  constructor <;> unfold form <;> nlinarith only [h.1,h.2]

theorem contacts_congr_state_ae {u u' : State n} {g g' : Partials n}
    (hu : u =ᵐ[volume] u')
    (hg : ∀ i, MemLp (g i) 2 volume) (hg' : ∀ i, MemLp (g' i) 2 volume)
    (hw : ∀ i, IsDirectionalWeak (Pi.single i 1) u (g i))
    (hw' : ∀ i, IsDirectionalWeak (Pi.single i 1) u' (g' i)) :
    contacts u g = contacts u' g' := by
  unfold contacts
  apply Finset.sum_congr rfl
  intro p _
  have hd (i : Fin (n+2)) : g i =ᵐ[volume] g' i :=
    cartesianDirectional_unique hu (hg i) (hg' i) (hw i) (hw' i)
  have hj : (fun x => (1/2 : ℝ) • (g p.1 x - g p.2 x)) =ᵐ[volume]
      (fun x => (1/2 : ℝ) • (g' p.1 x - g' p.2 x)) := by
    filter_upwards [hd p.1,hd p.2] with x h1 h2
    rw [h1,h2]
  unfold pairContact
  exact integral_congr_ae ((cartesianTrace_congr_ae p.1 (secondIndex p) hu hj).mono
    (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))

end MaYang.CartesianContactSum
