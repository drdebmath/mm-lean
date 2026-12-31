module

public import MobilityMatters.Survey.Separation.Async.ThreeEarly
public import MobilityMatters.Survey.Separation.Shared.PosOfCompletes

@[expose] public section

/-!
# Third revision for `separation/async`: teams of one colour

Hub task 6967.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own third revision**
(`Async/RevisedThree.lean`, task 6925), never the printed one, and the statements are ours about it.  No survey
row is booked.

## Status

| source | Lean | status |
|---|---|---|
| P2-d (ours; p. 187), robots of one colour never meet | `p2_oneColour : P2_oneColour` | PROVED, no hypothesis |
| P7-a (ours; Theorem 2, p. 189, for one colour), at least five robots of one colour are separated in `C` times `epochs` epochs | `p7_oneColour : P7_oneColour` | PROVED, no hypothesis, with `C = 2` |
| the same for any number of robots of one colour (ours) | `oneColour_time` | PROVED, for a world of one colour and `0 < δ` |
| the rules that a team of one colour can use (ours) | `oneColour_rule` | PROVED, for a robot that sees a team of one colour |
| distinct abscissae after `n` epochs, one colour (ours) | `oneColour_distinct` | PROVED, for an admitted run of one colour with nobody on a common line meanwhile |

## The argument

A team of one colour uses three rules only: it stays if all robots are on one horizontal or one vertical line;
otherwise rule A (`Spread`) while two robots share an abscissa; otherwise rule B (`Rise`).  The rules for four
robots, for a row and for a frame need two colours, so the leaders play no part here.

1. The invariant `Two.Pre` of rules A and B holds for ever (`oneColour_pre`).  Heights only grow, and a robot that
   left its starting column does not come back (`Grows`).
2. As long as the robots are on no common line, every epoch frees one more robot of every starting column, so
   the abscissae are distinct after `n` epochs, and they stay distinct.
3. From then on every epoch lifts every robot by `δ`, or to the greatest height of the start, which never
   changes.  So after `⌈h/δ⌉` further epochs the robots are on one row.
4. On that row no target is pending (`Two.Pre.row_idle`), so nobody moves again.

In sum `n + ⌈h/δ⌉` epochs, at most twice `epochs`.

## Test before the proof: evidence only

Random schedules in exact rational arithmetic, `n = 5, …, 8`, one to `n` starting columns, outdated *Looks*, both
rights, moves stopped also at the coordinates of other robots: no meeting, a common line after `n + ⌈h/δ⌉` epochs
and no move afterwards, in 45144 runs.  The walks are random, not exhaustive.  The search does find failures of
two altered rules (rule A with three quarters of the way; rule B that sometimes goes down).
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## P2-d: no collision -/

/-- **P2-d**: robots of one colour never meet. -/
theorem p2_oneColour : P2_oneColour :=
  fun _ _ w _ hr hc t => (loose_all hr (.inr hc) t).injective w.2.2.1

/-! ## The rules for one colour -/

/-- All robots are on one horizontal or on one vertical line. -/
def OnLine {n : ℕ} (p : Fin n → P) : Prop := (∀ a b, p a 1 = p b 1) ∨ ∀ a b, p a 0 = p b 0

/-- **The rules of a team of one colour**: stay on a common line, rule A, rule B. -/
theorem oneColour_rule {n m : ℕ} {p : Fin n → P} {col : Fin n → Fin m} {i : Fin n} {O : Seen m}
    (hv : Two.ViewOf p col i O) (hc : ∀ a b, col a = col b) {σ : ℝ} {D : P} (h : Step σ (p i) O D) :
    (OnLine p ∧ D = p i) ∨ (¬ OnLine p ∧
      ((SharedIn p ∧ Spread σ (p i) O D) ∨ (¬ SharedIn p ∧ Rise (p i) O D))) := by
  have hK := hv.pal_iff.2 hc
  have hcol : AllCol (p i) O ↔ ∀ a b, p a 0 = p b 0 := by
    constructor
    · intro h
      have key : ∀ j, p j 0 = p i 0 := fun j => by
        by_cases hj : j = i
        · rw [hj]
        · exact h _ ((hv.mem _).2 ⟨j, hj, rfl⟩)
      exact fun a b => (key a).trans (key b).symm
    · intro h q hq
      obtain ⟨j, -, rfl⟩ := (hv.mem _).1 hq
      exact h j i
  have hl : AllRow (p i) O ∨ AllCol (p i) O ↔ OnLine p := or_congr hv.row hcol
  rcases h with ⟨⟨-, h⟩, e⟩ | ⟨h, ⟨hs, hD⟩ | ⟨hs, ⟨-, hD⟩ | ⟨hk, -⟩⟩⟩
  · exact .inl ⟨hl.1 h, e⟩
  · exact .inr ⟨fun h' => h ⟨hK, hl.2 h'⟩, .inl ⟨hv.shared.1 hs, hD⟩⟩
  · exact .inr ⟨fun h' => h ⟨hK, hl.2 h'⟩, .inr ⟨fun h' => hs (hv.shared.2 h'), hD⟩⟩
  · exact absurd hK hk

/-- The lowest robot of a shared column stands on its starting column. -/
theorem home_of_low {n : ℕ} {S p g : Fin n → P} (h : Two.Pre S p g) (hS : Function.Injective S)
    {i : Fin n} (hl : Columns.LowAt p i) : p i 0 = S i 0 := by
  obtain ⟨⟨a, ha, ha0⟩, -⟩ := hl
  have := (h.inv.home hS (Ne.symm ha) (by rw [Two.Pre.fl0, Two.Pre.fl0]; exact ha0.symm)).2
  rwa [Two.Pre.fl0] at this

section runs

variable {δ : ℝ} {w : SepWorld}

/-- From time `s` to time `t` heights of places and targets only grow, and no place and no target returns to its
starting column. -/
structure Grows (r : SepERun (axesAt δ) program w.1 w.junk) (s t : ℕ) : Prop where
  pos0 : ∀ i, r.posAt s i 0 ≠ w.1.start i 0 → r.posAt t i 0 ≠ w.1.start i 0
  aim0 : ∀ i, aimAt r s i 0 ≠ w.1.start i 0 → aimAt r t i 0 ≠ w.1.start i 0
  pos1 : ∀ i, r.posAt s i 1 ≤ r.posAt t i 1
  aim1 : ∀ i, aimAt r s i 1 ≤ aimAt r t i 1

variable {r : SepERun (axesAt δ) program w.1 w.junk}

/-- A completed cycle ends at the target. -/
theorem oneColour_completes {t : ℕ} {i : Fin w.1.n} (hi : r.Completes t i) :
    r.posAt (t + 1) i = aimAt r t i := by
  obtain ⟨y, hy, h⟩ := pos_of_completes_moving (r := r) hi
  have e : aimAt r t i = y := by
    show Two.aimBy program (r.state t) i = y
    unfold Two.aimBy; rw [hy]
  rw [e]; exact h

/-- **The target after a *Look*** at time `t`: a non-rigid move to the destination of the rules. -/
theorem oneColour_looks (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hp : Function.Injective (r.posAt t))
    {i : Fin w.1.n} (hi : r.Looks t i) :
    ∃ (σ : ℝ) (D : P) (O : Seen w.1.m), Two.ViewOf (r.posAt t) w.1.col i O ∧
      Step σ (r.posAt t i) O D ∧ NonRigidMove δ (r.posAt t i) D (aimAt r (t + 1) i) := by
  have e : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
    funext j
    exact Prod.ext rfl (coloured_at hr t j).1
  have ha : aimAt r (t + 1) i =
      Two.stopBy program δ (r.adv t) (fun j => (r.posAt t j, w.1.col j)) i := by
    rw [← e]
    show Two.aimBy program ((r.state t).run _ _ (r.adv t) (r.ev t)) i = _
    rw [hi.1]
    simp [EState.run, hi.2, Two.aimBy]
  have hF : FramesOk (framesValue (axesAt δ).frames) (r.adv t) := hr.2.2.left t
  have hσ : ((r.adv t).frames i).R 0 0 = 1 ∨ ((r.adv t).frames i).R 0 0 = -1 :=
    (AxisMap.ofFrame ((r.adv t).frames i) (hF i)).hε
  refine ⟨_, _, _, Two.viewOf hp w.2.2.2 i, worldDest_spec hσ (scene_of_world w.2 hp i), ?_⟩
  rw [ha]
  have h := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl (r.adv t)
    (fun j => (r.posAt t j, w.1.col j)) i (program.dest w.1.m (ColouredView.ofSnapshot
      ((colouredSystem (axesAt δ) w.1.n w.1.m).look (r.adv t) (fun j => (r.posAt t j, w.1.col j)) i)))
  exact (congrArg (fun D => NonRigidMove δ (r.posAt t i) D
    (Two.stopBy program δ (r.adv t) (fun j => (r.posAt t j, w.1.col j)) i))
    (program_look δ (r.adv t) (fun j => (r.posAt t j, w.1.col j)) i hF)).mp h

/-- **On a common line with no target pending nobody moves again**, for one colour. -/
theorem oneColour_stays (hr : EAdmitted (axesAt δ) w.1 r) (hc : ∀ a b, w.1.col a = w.1.col b) {s : ℕ}
    (hl : OnLine (r.posAt s)) (hg : aimAt r s = r.posAt s) :
    ∀ t ≥ s, r.posAt t = r.posAt s ∧ aimAt r t = r.posAt s := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨rfl, hg⟩
  | succ t _ ih =>
    obtain ⟨h1, h2⟩ := ih
    rcases run_event hr ((loose_all hr (.inr hc) t).injective w.2.2.1) with ⟨hp, hg⟩ |
      ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, -, -, -, -, hz, hD⟩
    · exact ⟨hp.trans h1, hg.trans h2⟩
    · refine ⟨?_, hg.trans h2⟩
      rw [h1, h2, segment_same] at hq
      rw [hp, h1, Set.mem_singleton_iff.1 hq, Function.update_eq_self]
    · refine ⟨hp.trans h1, ?_⟩
      have hzi : z = r.posAt t i := by
        rcases oneColour_rule hv hc hD with ⟨-, e⟩ | ⟨h, -⟩
        · exact Columns.plane_ext (by rw [hz 0, e]; ring) (by rw [hz 1, e]; ring)
        · rw [h1] at h; exact absurd hl h
      rw [hg, hzi, ← hi, Function.update_eq_self, h2]

/-- One event for one colour: the invariant of rules A and B is kept, and nothing goes back. -/
theorem oneColour_succ (hr : EAdmitted (axesAt δ) w.1 r) (hc : ∀ a b, w.1.col a = w.1.col b) {t : ℕ}
    (h : Two.Pre w.1.start (r.posAt t) (aimAt r t)) :
    Two.Pre w.1.start (r.posAt (t + 1)) (aimAt r (t + 1)) ∧ Grows r t (t + 1) := by
  rcases run_event hr (h.injective w.2.2.1) with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ |
    ⟨i, z, σ, D, β, O, hi, hp, hg, hv, -, -, h0, h1, hz, hD⟩
  · refine ⟨by rw [hp, hg]; exact h, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hp]; exact fun _ h => h
    · rw [hg]; exact fun _ h => h
    · rw [hp]; exact fun _ => le_rfl
    · rw [hg]; exact fun _ => le_rfl
  · refine ⟨by rw [hp, hg]; exact h.move w.2.2.1 hq, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro j hj
      rw [hp]
      refine Columns.update_ind (fun x : P => x 0 ≠ w.1.start j 0) (fun e => ?_) (fun _ => hj)
      subst e
      obtain ⟨b, b0, b1, hb⟩ := Two.Pre.seg hq
      obtain ⟨l, l0, l1, el⟩ := h.inv.btw j
      rw [Two.Pre.fl0, Two.Pre.fl0] at el
      have hne : l * (aimAt r t j 0 - w.1.start j 0) ≠ 0 := by rw [← el]; exact sub_ne_zero.2 hj
      have hl : 0 < l := lt_of_le_of_ne l0 (Ne.symm (left_ne_zero_of_mul hne))
      have e : q 0 - w.1.start j 0 = (l + b * (1 - l)) * (aimAt r t j 0 - w.1.start j 0) := by
        rw [hb 0]; linear_combination (1 - b) * el
      have hpos : 0 < l + b * (1 - l) := by nlinarith [mul_nonneg b0 (sub_nonneg.2 l1)]
      exact sub_ne_zero.1 (by rw [e]; exact mul_ne_zero hpos.ne' (right_ne_zero_of_mul hne))
    · rw [hg]; exact fun _ h => h
    · intro j
      rw [hp]
      refine Columns.update_ind (fun x : P => r.posAt t j 1 ≤ x 1) (fun e => ?_) (fun _ => le_rfl)
      subst e
      obtain ⟨b, b0, b1, hb⟩ := Two.Pre.seg hq
      rw [hb 1]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 (h.up j))]
    · rw [hg]; exact fun _ => le_rfl
  -- a *Look*: what is needed of the new target
  have fin : Two.Pre w.1.start (r.posAt t) (Function.update (aimAt r t) i z) →
      (r.posAt t i 0 ≠ w.1.start i 0 → z 0 ≠ w.1.start i 0) → r.posAt t i 1 ≤ z 1 →
      Two.Pre w.1.start (r.posAt (t + 1)) (aimAt r (t + 1)) ∧ Grows r t (t + 1) := by
    intro k1 k2 k3
    refine ⟨by rw [hp, hg]; exact k1, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hp]; exact fun _ h => h
    · intro j hj
      rw [hg]
      refine Columns.update_ind (fun x : P => x 0 ≠ w.1.start j 0) (fun e => ?_) (fun _ => hj)
      subst e
      rw [hi] at hj
      exact k2 hj
    · rw [hp]; exact fun _ => le_rfl
    · intro j
      rw [hg]
      refine Columns.update_ind (fun x : P => aimAt r t j 1 ≤ x 1) (fun e => ?_) (fun _ => le_rfl)
      subst e
      rw [hi]
      exact k3
  have stay : z = r.posAt t i → Two.Pre w.1.start (r.posAt (t + 1)) (aimAt r (t + 1)) ∧
      Grows r t (t + 1) := by
    intro e
    refine fin ?_ (fun h => by rwa [e]) (by rw [e])
    rw [e, ← hi, Function.update_eq_self]; exact h
  rcases oneColour_rule hv hc hD with ⟨-, e⟩ | ⟨-, ⟨hs, hA⟩ | ⟨hs, hB⟩⟩
  · exact stay (Columns.plane_ext (by rw [hz 0, e]; ring) (by rw [hz 1, e]; ring))
  · rcases Two.spread_far hv h0 h1 hA hz with e | ⟨a, b, c⟩
    · exact stay e
    · exact fin (h.look_spread w.2.2.1 hs a b c) (fun h' => absurd (home_of_low h w.2.2.1 a) h') b.ge
  · obtain ⟨d0, ⟨q, hq, d1⟩, hle⟩ := hB
    rw [hv.pos_eq] at hq hle
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have k := hle _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have z0 : z 0 = r.posAt t i 0 := by rw [hz 0, d0]; ring
    have z1 : r.posAt t i 1 ≤ z 1 := by
      rw [hz 1]; nlinarith [mul_nonneg h0 (sub_nonneg.2 k)]
    refine fin (h.look_rise hs hi z0 z1 ⟨j, ?_⟩) (fun h => by rwa [z0]) z1
    rw [← d1, hz 1]; nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 k)]

section one

variable (hr : EAdmitted (axesAt δ) w.1 r) (hc : ∀ a b, w.1.col a = w.1.col b)

include hr hc

/-- **The invariant of rules A and B holds for ever**, for one colour. -/
theorem oneColour_pre : ∀ t, Two.Pre w.1.start (r.posAt t) (aimAt r t)
  | 0 => by
    obtain ⟨h1, h2⟩ := run_start hr
    rw [h1, h2]; exact Two.Pre.start _
  | t + 1 => (oneColour_succ hr hc (oneColour_pre t)).1

theorem oneColour_grows {s t : ℕ} (hst : s ≤ t) : Grows r s t := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨fun _ h => h, fun _ h => h, fun _ => le_rfl, fun _ => le_rfl⟩
  | succ t _ ih =>
    have h := (oneColour_succ hr hc (oneColour_pre hr hc t)).2
    exact ⟨fun i hi => h.pos0 i (ih.pos0 i hi), fun i hi => h.aim0 i (ih.aim0 i hi),
      fun i => (ih.pos1 i).trans (h.pos1 i), fun i => (ih.aim1 i).trans (h.aim1 i)⟩

/-- Robots that share an abscissa shared it at every earlier time. -/
theorem oneColour_shared {s t : ℕ} (hst : s ≤ t) (h : SharedIn (r.posAt t)) : SharedIn (r.posAt s) := by
  obtain ⟨a, b, hab, e⟩ := h
  have hI := (oneColour_pre hr hc t).inv
  have h1 := hI.home w.2.2.1 hab (by rw [Two.Pre.fl0, Two.Pre.fl0]; exact e)
  have h2 := hI.home w.2.2.1 hab.symm (by rw [Two.Pre.fl0, Two.Pre.fl0]; exact e.symm)
  rw [Two.Pre.fl0] at h1 h2
  have hG := oneColour_grows hr hc hst
  have ha : r.posAt s a 0 = w.1.start a 0 := by
    by_contra h'; exact hG.pos0 a h' h1.2
  have hb : r.posAt s b 0 = w.1.start b 0 := by
    by_contra h'; exact hG.pos0 b h' h2.2
  exact ⟨a, b, hab, by rw [ha, hb, h1.1]⟩

/-- If the start is not one column, the places are never one column. -/
theorem oneColour_not_col (h0 : ¬ OnLine w.1.start) (t : ℕ) : ¬ ∀ a b, r.posAt t a 0 = r.posAt t b 0 := by
  intro h
  refine h0 (.inr fun a b => ?_)
  obtain ⟨k, -, hk, -⟩ := (oneColour_pre hr hc t).exists_top a
  obtain ⟨l, -, hl, -⟩ := (oneColour_pre hr hc t).exists_top b
  rw [← hk, ← hl]; exact h k l

/-- Before the robots are on one row they were on no common line. -/
theorem oneColour_no_line (h0 : ¬ OnLine w.1.start) {s t : ℕ} (hst : s ≤ t)
    (h : ¬ ∀ a b, r.posAt t a 1 = r.posAt t b 1) : ¬ OnLine (r.posAt s) := by
  rintro (hl | hl)
  · have hg : aimAt r s = r.posAt s := funext fun i => (oneColour_pre hr hc s).row_idle hl i
    have := (oneColour_stays hr hc (.inl hl) hg t hst).1
    rw [this] at h
    exact h hl
  · exact oneColour_not_col hr hc h0 s hl

variable (hδ : 0 < δ)

include hδ

/-- **One epoch frees one more robot of every starting column.** -/
theorem oneColour_free {k s u : ℕ} (hs : SharedIn (r.posAt u)) (hl : ∀ t ≤ u, ¬ OnLine (r.posAt t))
    (he : r.Epoch s u) (h : ∀ i, Columns.Below w.1.start i → Columns.rankOf w.1.start i < k →
      r.posAt s i 0 ≠ w.1.start i 0) :
    ∀ i, Columns.Below w.1.start i → Columns.rankOf w.1.start i < k + 1 →
      r.posAt u i 0 ≠ w.1.start i 0 := by
  intro i hi hrk hhome
  obtain ⟨a, b, hsa, hab, hbu, hla, hcb⟩ := he.2 i
  have hne : a ≠ b := by
    rintro rfl
    have := hla.1.symm.trans hcb.1
    cases this
  have hI := oneColour_pre hr hc a
  have hsh : SharedIn (r.posAt a) := oneColour_shared hr hc (by omega) hs
  have hy := hI.shared hsh
  have hpa : r.posAt a i 0 = w.1.start i 0 := by
    by_contra h'
    exact (oneColour_grows hr hc (by omega : a ≤ u)).pos0 i h' hhome
  -- `i` is the lowest robot of a shared column when it looks
  have hlow : Columns.LowAt (r.posAt a) i := by
    constructor
    · obtain ⟨k', -, hkp, hmax⟩ := hI.exists_top i
      obtain ⟨j, hj, hlt⟩ := hi
      refine ⟨k', fun e => ?_, hkp.trans hpa.symm⟩
      have := hmax j hj
      rw [e] at this
      exact absurd this hlt.not_ge
    · intro j hji hj
      have hS := (hI.inv.home w.2.2.1 hji (by rw [Two.Pre.fl0, Two.Pre.fl0]; exact hj)).1
      rw [(hy i).1, (hy j).1]
      rcases lt_trichotomy (w.1.start j 1) (w.1.start i 1) with hl' | hl' | hl'
      · have hj' := h j ⟨i, hS.symm, hl'⟩ (by have := Columns.rankOf_lt w.1.start hS hl'; omega)
        exact absurd (hj.trans (hpa.trans hS.symm)) ((oneColour_grows hr hc hsa).pos0 j hj')
      · exact absurd (w.2.2.1 (Columns.plane_ext hS hl')) hji
      · exact hl'
  -- so its target is off the column
  have haim : aimAt r (a + 1) i 0 ≠ w.1.start i 0 := by
    obtain ⟨σ, D, O, hv, hD, hmv, hstop⟩ := oneColour_looks hr (hI.injective w.2.2.1) hla
    obtain ⟨β, -, -, hz⟩ := Two.Pre.seg hmv
    rcases oneColour_rule hv hc hD with ⟨h', -⟩ | ⟨-, ⟨-, hA⟩ | ⟨h', -⟩⟩
    · exact absurd h' (hl a (by omega))
    swap
    · exact absurd hsh h'
    rcases hA with ⟨-, d1, hA⟩ | ⟨h', -⟩
    swap
    · refine absurd ⟨?_, fun q hq hq0 => ?_⟩ h'
      · obtain ⟨j, hj, hj0⟩ := hlow.1
        exact ⟨(r.posAt a j, w.1.col j), (hv.mem _).2 ⟨j, hj, rfl⟩, hj0⟩
      · obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq
        exact hlow.2 j hj hq0
    have d0 : D 0 ≠ r.posAt a i 0 := by
      rcases hA with ⟨h', -⟩ | ⟨-, q, -, hq0, -, e⟩
      · refine absurd (Or.inr fun c d => ?_) (hl a (by omega))
        have key : ∀ j, r.posAt a j 0 = r.posAt a i 0 := fun j => by
          by_cases hj : j = i
          · rw [hj]
          · exact h' (r.posAt a j, w.1.col j) ((hv.mem _).2 ⟨j, hj, rfl⟩)
        exact (key c).trans (key d).symm
      · intro e'
        rw [e', sub_self] at e
        exact hq0 (by linarith)
    intro e
    have hzp : aimAt r (a + 1) i = r.posAt a i :=
      Columns.plane_ext (e.trans hpa.symm) (by rw [hz 1, d1]; ring)
    rcases hstop with h' | h'
    · exact d0 (by rw [← h', hzp])
    · rw [hzp, dist_self] at h'; linarith
  have h3 := (oneColour_grows hr hc (by omega : a + 1 ≤ b)).aim0 i haim
  rw [← oneColour_completes hcb] at h3
  exact (oneColour_grows hr hc (by omega : b + 1 ≤ u)).pos0 i h3 hhome

/-- **Rule A in `n` epochs for one colour**: distinct abscissae, unless the robots get on a common line. -/
theorem oneColour_distinct {T : ℕ} (hE : r.EpochsBetween w.1.n 0 T)
    (hl : ∀ t ≤ T, ¬ OnLine (r.posAt t)) : ¬ SharedIn (r.posAt T) := by
  intro hs
  have key : ∀ l k s, r.EpochsBetween l s T → (∀ i, Columns.Below w.1.start i →
      Columns.rankOf w.1.start i < k → r.posAt s i 0 ≠ w.1.start i 0) →
      ∀ i, Columns.Below w.1.start i → Columns.rankOf w.1.start i < k + l →
        r.posAt T i 0 ≠ w.1.start i 0 := by
    intro l
    induction l with
    | zero => exact fun k s hE h i hi hk => (oneColour_grows hr hc hE).pos0 i (h i hi hk)
    | succ l ih =>
      rintro k s ⟨u, hu, hE⟩ h
      have huT := epochs_le hE
      have := ih (k + 1) u hE (oneColour_free hr hc hδ (oneColour_shared hr hc huT hs)
        (fun t ht => hl t (ht.trans huT)) hu h)
      rwa [Nat.add_right_comm] at this
  have hF := key w.1.n 0 0 hE fun i _ h => absurd h (Nat.not_lt_zero _)
  rw [Nat.zero_add] at hF
  obtain ⟨i, j, hij, e⟩ := hs
  obtain ⟨hS, hi⟩ := (oneColour_pre hr hc T).inv.home w.2.2.1 hij
    (by rw [Two.Pre.fl0, Two.Pre.fl0]; exact e)
  rw [Two.Pre.fl0] at hi
  rcases lt_trichotomy (w.1.start i 1) (w.1.start j 1) with hl | hl | hl
  · exact hF i ⟨j, hS.symm, hl⟩ (Columns.rankOf_lt_n _ _) hi
  · exact hij (w.2.2.1 (Columns.plane_ext hS hl))
  · exact hF j ⟨i, hS, hl⟩ (Columns.rankOf_lt_n _ _) (e.symm.trans (hi.trans hS))

omit hδ in
/-- **One epoch of rule B** lifts every robot by `δ` or to the height that the robot `top` has at the start. -/
theorem oneColour_lift (top : Fin w.1.n) {s u : ℕ}
    (hs : ¬ SharedIn (r.posAt s)) (hl : ∀ t ≤ u, ¬ OnLine (r.posAt t)) (he : r.Epoch s u)
    (i : Fin w.1.n) : min (r.posAt s i 1 + δ) (w.1.start top 1) ≤ r.posAt u i 1 := by
  obtain ⟨a, b, hsa, hab, hbu, hla, hcb⟩ := he.2 i
  have hne : a ≠ b := by
    rintro rfl
    have := hla.1.symm.trans hcb.1
    cases this
  have hI := oneColour_pre hr hc a
  have haim : min (r.posAt s i 1 + δ) (w.1.start top 1) ≤ aimAt r (a + 1) i 1 := by
    obtain ⟨σ, D, O, hv, hD, hmv, hstop⟩ := oneColour_looks hr (hI.injective w.2.2.1) hla
    obtain ⟨β, b0, -, hz⟩ := Two.Pre.seg hmv
    rcases oneColour_rule hv hc hD with ⟨h', -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, d0, -, hle⟩⟩
    · exact absurd h' (hl a (by omega))
    · exact absurd (oneColour_shared hr hc hsa h') hs
    rw [hv.pos_eq] at hle
    have k1 := hle _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have k2 := hle _ (Finset.mem_image_of_mem _ (Finset.mem_univ top))
    rcases hstop with h' | h'
    · rw [h']; exact (min_le_right _ _).trans ((hI.low top).trans k2)
    · refine (min_le_left _ _).trans ?_
      have z0 : aimAt r (a + 1) i 0 = r.posAt a i 0 := by rw [hz 0, d0]; ring
      have z1 : r.posAt a i 1 ≤ aimAt r (a + 1) i 1 := by
        rw [hz 1]; nlinarith [mul_nonneg b0 (sub_nonneg.2 k1)]
      have hd : dist (r.posAt a i) (aimAt r (a + 1) i) = aimAt r (a + 1) i 1 - r.posAt a i 1 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, z0, dist_self, Real.dist_eq, sq_abs]
        rw [show (0 : ℝ) ^ 2 + (r.posAt a i 1 - aimAt r (a + 1) i 1) ^ 2 =
          (aimAt r (a + 1) i 1 - r.posAt a i 1) ^ 2 by ring]
        exact Real.sqrt_sq (sub_nonneg.2 z1)
      rw [hd] at h'
      have := (oneColour_grows hr hc hsa).pos1 i
      linarith
  have h3 := (oneColour_grows hr hc (by omega : a + 1 ≤ b)).aim1 i
  rw [← oneColour_completes hcb] at h3
  exact haim.trans (h3.trans ((oneColour_grows hr hc (by omega : b + 1 ≤ u)).pos1 i))

/-- `k` epochs of rule B lift every robot by `k δ` or to that height. -/
theorem oneColour_lifts (top : Fin w.1.n) {T : ℕ}
    (hl : ∀ t ≤ T, ¬ OnLine (r.posAt t)) (i : Fin w.1.n) : ∀ k s, ¬ SharedIn (r.posAt s) →
      r.EpochsBetween k s T → min (r.posAt s i 1 + k * δ) (w.1.start top 1) ≤ r.posAt T i 1
  | 0, s, _, hE => by
    refine (min_le_left _ _).trans ?_
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact (oneColour_grows hr hc hE).pos1 i
  | k + 1, s, hs, ⟨u, hu, hE⟩ => by
    have huT := epochs_le hE
    have h1 := oneColour_lift hr hc top hs (fun t ht => hl t (ht.trans huT)) hu i
    have h2 := oneColour_lifts top hl i k u (fun h => hs (oneColour_shared hr hc hu.1 h)) hE
    refine le_trans (le_min ?_ (min_le_right _ _)) h2
    push_cast
    have hk : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    rcases le_total (r.posAt s i 1 + δ) (w.1.start top 1) with h | h
    · rw [min_eq_left h] at h1
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h] at h1
      exact (min_le_right _ _).trans (by linarith)

/-- **A common line after `n + ⌈h/δ⌉` epochs**, for one colour and a start that is on no common line. -/
theorem oneColour_row (h0 : ¬ OnLine w.1.start) {T : ℕ}
    (hE : r.EpochsBetween (w.1.n + ⌈height w.1 / δ⌉₊) 0 T) :
    ∀ a b, r.posAt T a 1 = r.posAt T b 1 := by
  by_contra hrow
  have hl : ∀ t ≤ T, ¬ OnLine (r.posAt t) := fun t ht => oneColour_no_line hr hc h0 ht hrow
  obtain ⟨u, h1, h2⟩ := epochs_add _ hE
  have hs := oneColour_distinct hr hc hδ h1 fun t ht => hl t (ht.trans (epochs_le h2))
  obtain ⟨top, -, htop⟩ := Finset.univ.exists_max_image (fun i => w.1.start i 1)
    ⟨(⟨0, w.2.1⟩ : Fin w.1.n), Finset.mem_univ _⟩
  have htop : ∀ i, w.1.start i 1 ≤ w.1.start top 1 := fun i => htop i (Finset.mem_univ _)
  have hI := oneColour_pre hr hc T
  have key : ∀ i, r.posAt T i 1 = w.1.start top 1 := by
    intro i
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := hI.cap i
      exact (hI.up i).trans (hk.trans (htop k))
    refine le_trans (le_min ?_ le_rfl) (oneColour_lifts hr hc hδ top hl i _ u hs h2)
    have a1 := (oneColour_pre hr hc u).low i
    have a2 : height w.1 ≤ ⌈height w.1 / δ⌉₊ * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
    have a3 : w.1.start top 1 ≤ ⨆ i, w.1.start i 1 :=
      le_ciSup (Set.finite_range fun i => w.1.start i 1).bddAbove top
    have a4 : (⨅ i, w.1.start i 1) ≤ w.1.start i 1 :=
      ciInf_le (Set.finite_range fun i => w.1.start i 1).bddBelow i
    unfold height at a2 ⊢
    linarith
  exact hrow fun a b => (key a).trans (key b).symm

end one

/-! ## P7-a: the time -/

/-- Robots of one colour on one line are separated by lines parallel to it. -/
theorem separated_of_line {n m : ℕ} {col : Fin n → Fin m} (hc : ∀ a b, col a = col b) {p : Config n}
    (a : Fin 2 → ℝ) (i0 : Fin n) (h : ∀ i, a 0 * p i 0 + a 1 * p i 1 = a 0 * p i0 0 + a 1 * p i0 1) :
    SeparatedAt col (ParallelLines a) p := by
  refine ⟨0, fun j => Survey.Separation.Line a (a 0 * p i0 0 + a 1 * p i0 1 + ((j.val : ℝ) - (col i0).val)),
    fun j => ⟨_, rfl⟩, fun j j' hne => ?_, fun i => ?_⟩
  · refine parallelLines_disjoint fun e => hne (Fin.ext ?_)
    have : (j.val : ℝ) = j'.val := by linarith
    exact_mod_cast this
  · show a 0 * p i 0 + a 1 * p i 1 = _
    rw [h i, hc i i0]; ring

/-- **Any number of robots of one colour**: after `2` times `epochs` epochs they are on one line and nobody moves
any more. -/
theorem oneColour_time (hδ : 0 < δ) (hc : ∀ a b, w.1.col a = w.1.col b) :
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (2 * epochs δ w.1) := by
  intro r hr T hE
  have goal : ∀ s ≤ T, OnLine (r.posAt s) → aimAt r s = r.posAt s →
      asyncGoal.holdsFrom w.1.col r.posAt T := by
    intro s hs hl hg
    have hst := oneColour_stays hr hc hl hg
    have hT : ∀ t ≥ T, r.posAt t = r.posAt T := fun t ht =>
      (hst t (le_trans hs ht)).1.trans (hst T hs).1.symm
    rw [← (hst T hs).1] at hl
    rcases hl with hl | hl
    · refine ⟨![0, 1], fun h => by simpa using congrFun h 1, hT,
        separated_of_line hc _ ⟨0, w.2.1⟩ fun i => ?_⟩
      simpa using hl i ⟨0, w.2.1⟩
    · refine ⟨![1, 0], fun h => by simpa using congrFun h 0, hT,
        separated_of_line hc _ ⟨0, w.2.1⟩ fun i => ?_⟩
      simpa using hl i ⟨0, w.2.1⟩
  obtain ⟨s1, s2⟩ := run_start hr
  by_cases h0 : OnLine w.1.start
  · exact goal 0 (Nat.zero_le _) (by rw [s1]; exact h0) (by rw [s1, s2])
  have hh : 1 ≤ ⌈height w.1 / δ⌉₊ := by
    refine Nat.one_le_iff_ne_zero.2 fun e => h0 (.inl ?_)
    have h1 : height w.1 ≤ 0 := by
      have := (div_le_iff₀ hδ).1 (Nat.ceil_eq_zero.1 e)
      rwa [zero_mul] at this
    unfold height at h1
    have b1 : ∀ i, w.1.start i 1 ≤ ⨆ i, w.1.start i 1 := fun i =>
      le_ciSup (Set.finite_range fun i => w.1.start i 1).bddAbove i
    have b2 : ∀ i, (⨅ i, w.1.start i 1) ≤ w.1.start i 1 := fun i =>
      ciInf_le (Set.finite_range fun i => w.1.start i 1).bddBelow i
    exact fun a b => le_antisymm (by linarith [b1 a, b2 b]) (by linarith [b1 b, b2 a])
  have hle : w.1.n + ⌈height w.1 / δ⌉₊ ≤ 2 * epochs δ w.1 := by
    have hn := w.2.1
    unfold epochs
    have c1 : w.1.n * 1 ≤ w.1.n * (⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊) :=
      Nat.mul_le_mul_left _ (by omega)
    have c2 : 1 * (⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊) ≤
        w.1.n * (⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊) := Nat.mul_le_mul_right _ hn
    omega
  have hrow := oneColour_row hr hc hδ h0 (epochs_fewer hE hle)
  exact goal T le_rfl (.inl hrow) (funext fun i => (oneColour_pre hr hc T).row_idle hrow i)

/-- **P7-a**: at least five robots of one colour are separated within `2` times `epochs` epochs. -/
theorem p7_oneColour : P7_oneColour :=
  ⟨2, fun _ hδ _ _ hc => oneColour_time hδ hc⟩

end runs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three
