module

public import MobilityMatters.Survey.Separation.Opaque.ThreeDistinct

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the third revision has no deadlock

Hub task #6996.  `RevisedThree.Waiting` for `RevisedThree.revStep3`, the step of the third revision of **the
revised program** (`Opaque/RevisedThree.lean`), is **true**: in every state that is not final some robot moves
whenever it is active, whichever robots are active with it and whatever the signs of the frames are.  Source of
the algorithm that was revised: [Pyati2026Separation], Theorem 1, p. 23 (arXiv version 2510.22434; the journal
version was not read).  `Waiting` is a statement of our own about one state.  It is no field of `StageProps3`, and
the assembly of Theorem 1 does not use it.
This is a result about our revised program, never about the algorithm as printed.  Theorem 1 is not proved here,
no stage lemma is, and no survey row is booked.

| source | Lean name | status |
|---|---|---|
| no deadlock, for the third revision | `waiting_revStep3` | PROVED, no hypothesis besides those inside `Waiting`: every colour is on two robots, distinct robots, the state is not `Done` |
| the same: if every robot stays for one sign of its own, the state is final | `still_done` | PROVED, hypotheses: the palette is not empty, distinct robots, every colour on two robots, at least two robots |
| the ends of a state in which nobody moves | `still_base` | PROVED, hypotheses: distinct robots, at least two, all stay |
| nobody is above the ends if nobody is loose | `still_above` | PROVED, hypotheses: distinct robots, all stay, `Base`, nobody is loose |
| a highest loose robot sees everybody | `still_sees_end`, `still_sees_all` | PROVED, hypotheses: distinct robots, all stay, `Base`; for `still_sees_all` the palette is not empty |
| the end phase, everybody in sight | `inside_done` | PROVED, hypotheses: the palette is not empty, distinct robots, every colour on two robots, `Diam`, all in sight, somebody inside, all stay |
| stages 3 to 5, pp. 10-15, everybody on the semicircle and two colours | `circle_moves` | PROVED, hypotheses: the palette is not empty, distinct robots, every colour on two robots, `Diam`, all on the semicircle, two colours; it refutes that all stay |
| stages 4 and 5 on the grid, without geometry | `Wd.not_idle` | PROVED, hypotheses: `Wd` (grid, places on the semicircle, two colours), each view is a `Fr` of one reference view |
| the final configuration, Definition 1, p. 4 | `semicircles` | PROVED, hypotheses: `Diam`, ends of one colour, every other robot on the semicircle of its colour |
| progress in a bounded number of epochs, Lemmas 1 to 6, pp. 16-22 | `Lemma1R` to `Lemma6R` | STATED ONLY, in `RevisedThree`; `Waiting` gives no bound and no progress |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

"All stay" is `Still`: each robot keeps its place for at least one sign of its own frame.  This is what the
negation of `Waiting` gives, and it is weaker than that nobody moves in one round.

**Dependence.** The file uses the reading lemmas of `Opaque/ThreeDistinct.lean` (#6995: `Reads`, `task2_spec`,
`free_spec`, `cp`, `go_spec`, the short moves), which were not declared a second time.

## The proof

Suppose that every robot stays for one sign of its own.

1. *Ends.*  The two extreme robots are alone in their columns, on one level, and nobody else is on it.
2. *Nobody loose, somebody above*: a lowest robot above the ends sees both ends, and lands or rises.
3. *Somebody loose.*  Let `u` be a highest loose robot.  A robot that hides an end from `u` is on the
   semicircle, sees both ends and `u`, and shifts (`Blocks`).  So `u` sees both ends, and its view is legal.
   If `u` does not see everybody, take a highest robot `c` next to `u` that hides another one.  It sees both
   ends: a robot `w` between `c` and an end is hidden from `u` by general position, and the robot that hides `w`
   is higher than `c`.  So `c` sees `u` and the robot behind itself on one line, and its view is not legal.
   Then `c` moves: it is loose, or at a rational place, by the view of `u`.
4. *Everybody in sight, somebody inside*: all views are legal; a highest robot of the semicircle that has to go
   inside dives, and if there is none, the state is final for all signs.
5. *Everybody on the semicircle*: an occupied heir place sends an end inside; off the grid some robot has a free
   way (`StageGrid.exists_free`); on the grid a command is obeyed, or its leader moves, or a lowest robot shows
   the mark that the leader waits for; without a leader a lowest robot that the others do not skip becomes one.

## Search before the proof (scratch program, 1500 bits; not exact, no proof)

4583 states on the semicircle with none, one or two leaders, and 14593 states of the end phase with robots hidden
behind others.  Each robot was tried with both signs.  No state without a move was found.  The start of the
deadlock of #6979 is `RevisedThree.dead_no_fixed`, proved there.
-/

namespace MobilityMatters.Survey.Separation.Opaque.ThreeWaiting

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl refl_refl eq_polar polar_sq side_pm ownSide_pm
  flip_fst flip_snd Diam unitOf)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_refl side_polar refl_polar')
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct

noncomputable section

/-! ## On the semicircle: what one robot reads -/

section Read

open Classical

variable {n m : ℕ} {E : View m} {v : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i j : Fin n}

/-- The index of a place depends on its height only. -/
theorem idx_snd {z z' : ℝ × ℝ} (h : z.2 = z'.2) : E.idx z = E.idx z' := by
  unfold View.idx; simp only [h]

/-- A heir place is no grid point. -/
theorem heir_idx (hm : 0 < m) {z : ℝ × ℝ} (h : z.2 = (heirPt E 1).2) : E.idx z = 0 := by
  by_contra h0
  obtain ⟨h1, h2⟩ := idx_spec (Nat.pos_of_ne_zero h0)
  rw [h, heir_snd, neg_inj] at h2
  have ha := alpha_pos (D := E) hm
  have hx : (1 : ℝ) ≤ E.idx z := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hg := grid_ang (D := E) hm h1.le
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := E.alpha / 2) (y := E.idx z * E.alpha)
    (by linarith [Real.pi_pos]) hg.2 (by nlinarith)
  linarith

/-- **On the grid nobody is on a heir place.** -/
theorem not_heirIn (hm : 0 < m) (h : E.GridOK) : ¬ HeirIn E := by
  rintro ⟨s, hs, h1⟩
  have ht := (target_heir (E := E) hm hs).onC
  have h2 : (heirPt E s).2 = (heirPt E 1).2 := by rw [heir_snd, heir_snd]
  have h3 := not_arc_heir hm h2
  have h4 := heir_idx hm h2
  rcases h1 with h1 | ⟨o, ho, h1⟩
  · have := h.2.2 (by rw [h1]; exact ht) (by rw [h1]; exact h3)
    rw [h1, h4] at this; exact lt_irrefl _ this
  · have := h.2.1 o (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ho, by rw [h1]; exact h3⟩, by rw [h1]; exact ht⟩)
    rw [h1, h4] at this; exact lt_irrefl _ this

/-- The stages 4 and 5, on the grid with two colours. -/
theorem act3_grid (hm : 0 < m) (hk : 1 < E.k) (h : E.GridOK) (g : Prop) : act3 E g =
    if E.Arc E.me then lead3 E else if E.arcs.Nonempty then follow3 E g else unled3 E g := by
  unfold act3
  rw [ite_eq_right (not_le.2 hk), ite_eq_right (not_heirIn hm h), ite_eq_right (not_not.2 h)]

theorem task2_same (hS : E.SameEnds) {s : ℝ} {k : ℕ} (h : 0 < task2 E s k) :
    ∃ c, E.colAt (E.grid s k) = some c ∧ task2 E s k = E.mv k (E.freeSlot s (E.rank c)) := by
  cases hc : E.colAt (E.grid s k) with
  | none => unfold task2 at h; rw [hc] at h; exact absurd h (lt_irrefl _)
  | some c =>
    refine ⟨c, rfl, ?_⟩
    have e : task2 E s k = if E.SameEnds ∧ ∀ o ∈ E.onW, E.Sorted o then
        if E.Plain k ∧ E.sect k = E.rank c then 0 else E.mv k (E.freeSlot s (E.rank c))
        else E.task s k := by unfold task2; rw [hc]
    have e' : E.task s k = if E.SameEnds then
        if E.Slot k ∧ E.sect k = E.rank c then 0 else E.mv k (E.freeSlot s (E.rank c))
        else if (endAt (-s), c) ∈ E.seen then E.mv k (E.I + 1)
        else if (endAt s, c) ∈ E.seen then E.mv k (E.I + 2) else 0 := by unfold View.task; rw [hc]
    rw [e] at h ⊢
    rw [e', ite_eq_left hS] at h ⊢
    split_ifs at h ⊢ <;> first | rfl | exact absurd h (lt_irrefl _)

theorem task2_diff (hS : ¬ E.SameEnds) {s : ℝ} {k : ℕ} (h : 0 < task2 E s k) :
    task2 E s k = E.mv k (E.I + 1) ∨ task2 E s k = E.mv k (E.I + 2) := by
  cases hc : E.colAt (E.grid s k) with
  | none => unfold task2 at h; rw [hc] at h; exact absurd h (lt_irrefl _)
  | some c =>
    have e : task2 E s k = if (endAt (-s), c) ∈ E.seen then E.mv k (E.I + 1)
        else if (endAt s, c) ∈ E.seen then E.mv k (E.I + 2) else 0 := by
      unfold task2; rw [hc]; simp only
      rw [ite_eq_right fun h => hS h.1]; unfold View.task; rw [hc]; simp only
      rw [ite_eq_right hS]
    rw [e] at h ⊢
    split_ifs at h ⊢
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h (lt_irrefl _)

variable (H : Reads E v col B a b i)
include H

theorem inner_empty : E.inner = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun o ho => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ho
  obtain ⟨j, hj, -, -, rfl⟩ := H.mem_rest.1 h1
  exact h2 (H.onC j hj)

/-- If all are in their sectors, a robot on a marked slot gets a command. -/
theorem task2_marked (hj : j ∈ B) (hji : j ≠ i) (hA : ¬ E.Arc (v j)) (hx : 0 < E.idx (v j))
    (hP : ¬ E.Plain (E.idx (v j))) (hS : E.SameEnds) (hs : ∀ o ∈ E.onW, E.Sorted o) :
    0 < task2 E (side (v j)) (E.idx (v j)) := by
  have hc : E.colAt (E.grid (side (v j)) (E.idx (v j))) = some (col j) := by
    rw [← (H.place hj hx).2]; exact H.colAt_eq hj hji hA
  unfold task2
  rw [hc]; simp only
  rw [ite_eq_left ⟨hS, hs⟩, ite_eq_right fun h => hP h.1]
  unfold View.mv; omega

/-- With ends of two colours, a robot with the colour of an end gets a command. -/
theorem task2_ends (hj : j ∈ B) (hji : j ≠ i) (hA : ¬ E.Arc (v j)) (hx : 0 < E.idx (v j))
    (hS : ¬ E.SameEnds) (hc' : col j = col a ∨ col j = col b) : 0 < task2 E (side (v j)) (E.idx (v j)) := by
  have hp := H.place hj hx
  have hc : E.colAt (E.grid (side (v j)) (E.idx (v j))) = some (col j) := by
    rw [← hp.2]; exact H.colAt_eq hj hji hA
  have hs' : -side (v j) = 1 ∨ -side (v j) = -1 := by rcases hp.1 with h | h <;> rw [h] <;> norm_num
  unfold task2
  rw [hc]; simp only
  rw [ite_eq_right fun h => hS h.1]
  unfold View.task
  rw [hc]; simp only
  rw [ite_eq_right hS]
  split_ifs with h1 h2
  · unfold View.mv; omega
  · unfold View.mv; omega
  · exfalso
    rw [H.endAt_seen hs'] at h1
    rw [H.endAt_seen hp.1] at h2
    rcases hp.1 with h | h <;> rw [h] at h1 h2 <;> unfold endI at h1 h2 <;> norm_num at h1 h2 <;> tauto

theorem can_cmd (hj : j ∈ B) (hx : 0 < E.idx (v j)) {two : Prop} (h2 : two → side (v j) = ownSide (v i))
    (h : 0 < task2 E (side (v j)) (E.idx (v j))) : ∃ k e, CanCmd2 E two e k :=
  ⟨E.idx (v j), side (v j), hx, (idx_spec hx).1, (H.place hj hx).1, fun h' => by rw [h2 h', H.me], h⟩

/-- **A leader that keeps its place although it has a command to give** shows a command that somebody can obey. -/
theorem cmd_shown (hm : 0 < m) {two : Prop} (h : cmd2 E two = v i) (hA : E.Arc (v i))
    (hc : ∃ k e, CanCmd2 E two e k) :
    ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (v j) ∧ side (v i) = side (v j) ∧ 0 < E.idx (v j) ∧
      ∃ t < E.M, E.code (v i) = E.mv (E.idx (v j)) t ∧
        ((E.SameEnds ∧ 1 ≤ t ∧ t < E.I ∧ ∀ x ∈ B, x ≠ i → E.grid (side (v j)) t ≠ v x) ∨
          (¬ E.SameEnds ∧ E.I < t)) := by
  have keep : ∀ e k, CanCmd2 E two e k → E.codePt e (task2 E e k) = v i → Keep2 E two := by
    intro e k hcan he
    obtain ⟨k1, k2, hs, h3, h4⟩ := hcan
    obtain ⟨j, -, -, -, -, ⟨t, t1, t2⟩, -⟩ := H.task2_spec hm h4
    have hg : task2 E e k < E.G := by rw [t2]; exact mv_lt k2 t1
    obtain ⟨-, -, c3, c4⟩ := Reads.codePt_spec (E := E) hm hs hg
    rw [he] at c3 c4
    refine ⟨by rw [H.me]; exact hA, k, t, t1, by rw [H.me, c4, t2], ?_, Or.inl ?_⟩
    · rw [H.me, c3]; exact ⟨k1, k2, hs, h3, h4⟩
    · rw [H.me, c3, c4]
  have hK : Keep2 E two := by
    unfold cmd2 at h
    by_cases h1 : Keep2 E two
    · exact h1
    rw [ite_eq_right h1, dite_eq_left hc] at h
    split_ifs at h with h3
    · exact keep _ _ h3 h
    · obtain ⟨s, hs⟩ := Nat.find_spec hc
      have e : s = -ownSide E.me := by
        have h5 : s ≠ ownSide E.me := fun h => h3 (h ▸ hs)
        rcases hs.2.2.1 with h | h <;> rcases ownSide_pm E.me with h' | h' <;>
          first | exact absurd (h.trans h'.symm) h5 | (rw [h, h']; norm_num) | rw [h, h']
      rw [e] at hs
      exact keep _ _ hs h
  obtain ⟨-, k, t, t1, hcode, ⟨k1, k2, hs, -, h4⟩, hor⟩ := hK
  rw [H.me] at hcode hs h4 hor
  obtain ⟨j, j1, j2, j3, j4, -⟩ := H.task2_spec hm h4
  have hx : E.idx (v j) = k := by rw [j4]; exact idx_grid _ k1 k2
  have hsd : side (v j) = side (v i) := by rw [j4]; exact side_grid hs k2
  refine ⟨j, j1, j2, j3, hsd.symm, by omega, t, t1, by rw [hx]; exact hcode, ?_⟩
  rw [hsd]
  by_cases hS : E.SameEnds
  · refine Or.inl ⟨hS, ?_⟩
    rcases hor with h5 | ⟨-, c, -, h6, -, h8⟩
    · obtain ⟨c, hc1, e⟩ := task2_same hS h4
      obtain ⟨x, x1, x2, x3, -, rfl⟩ := H.colAt_some hc1
      have hseen : (v x, col x) ∈ E.seen := rest_seen (H.mem_rest.2 ⟨x, x1, x2, x3, rfl⟩)
      have hr := rank_bounds hseen
      have e2 := (mv_inj t1 (Reads.slot_lt_M hm hseen _) (hcode.symm.trans (h5.trans e))).2
      obtain ⟨f1, f2, -, f4⟩ := H.free_target hm (side (v i)) hr.1 (hr.2.trans (k_le E))
      rw [e2]; exact ⟨f1, f2, f4⟩
    · obtain ⟨p1, p2, -⟩ := h6
      have p3 : t < E.I := by omega
      exact ⟨p1, p3, H.grid_free p1 p3 h8⟩
  · refine Or.inr ⟨hS, ?_⟩
    rcases hor with h5 | ⟨h5, -⟩
    · rcases task2_diff hS h4 with e | e
      · have := (mv_inj t1 (by unfold View.M; omega) (hcode.symm.trans (h5.trans e))).2; omega
      · have := (mv_inj t1 (by unfold View.M; omega) (hcode.symm.trans (h5.trans e))).2; omega
    · exact absurd h5 hS

omit H in
theorem grid_ne_arc (hA : E.Arc (v j)) {e : ℝ} {f : ℕ} (h1 : 1 ≤ f) (h2 : f < E.I) : E.grid e f ≠ v j := fun h =>
  not_arc_grid h1 h2 (by rw [grid_snd, grid_snd]) (h ▸ hA)

/-- **A robot with a command that it can obey** does not stay. -/
theorem told_moves (hm : 0 < m) (hG : GridB E v B) (hk : 1 < E.k) (hA : ¬ E.Arc (v i)) {l : Fin n} (hl : l ∈ B)
    (hlA : E.Arc (v l)) (hs : side (v l) = side (v i)) {t : ℕ} (ht : t < E.M)
    (hc : E.code (v l) = E.mv (E.idx (v i)) t)
    (h : (E.SameEnds ∧ 1 ≤ t ∧ t < E.I ∧ ∀ x ∈ B, E.grid (side (v i)) t ≠ v x) ∨
      (¬ E.SameEnds ∧ E.I < t ∧ ∀ x ∈ B, E.Arc (v x) → x = l)) {g : Prop}
    (hi : act3 E g = .stay ∨ act3 E g = .go (v i)) : False := by
  have hli : l ≠ i := fun e => hA (e ▸ hlA)
  have hla := H.mem_arcs.2 ⟨l, hl, hli, hlA, rfl⟩
  have hx := (hG.2 i H.own).resolve_left hA
  have hT : ∃ t, E.Told2 t := by
    refine ⟨t, inner_empty H, ht, ⟨_, hla, by rw [H.me]; exact hs, by rw [H.me]; exact hc⟩, ?_⟩
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨h1, h2, h3, fun o ho => ?_⟩
      obtain ⟨x, x1, -, rfl⟩ := (H.mem o).1 ho
      rw [H.me]; exact (h4 x x1).symm
    · refine Or.inr ⟨h1, h2, Finset.card_eq_one.2 ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨hla, fun o ho => ?_⟩⟩⟩
      obtain ⟨x, x1, -, x3, rfl⟩ := H.mem_arcs.1 ho
      rw [h3 x x1 x3]
  have ht0 : Nat.find hT = t := by
    obtain ⟨-, h1, ⟨o, ho, o1, o2⟩, -⟩ := Nat.find_spec hT
    obtain ⟨x, x1, -, x3, rfl⟩ := H.mem_arcs.1 ho
    rw [H.me] at o1 o2
    have e : x = l := Reads.arc_side hG x1 hl x3 hlA (o1.trans hs.symm)
    subst e
    exact (mv_inj h1 ht (o2.symm.trans hc)).2
  rw [act3_grid hm hk (H.gridOK.2 hG), ite_eq_right (by rw [H.me]; exact hA), ite_eq_left ⟨_, hla⟩] at hi
  unfold follow3 at hi
  rw [dite_eq_left hT, ht0, H.me] at hi
  have hh : ∀ e, heirPt E e ≠ v i := fun e h' => by
    rw [heir_idx hm (z := v i) (by rw [← h', heir_snd, heir_snd])] at hx; exact lt_irrefl _ hx
  split_ifs at hi with c1 c2
  · rcases hi with hi | hi
    · exact hi.elim
    · injection hi with hi; exact hh _ hi
  · rcases hi with hi | hi
    · exact hi.elim
    · injection hi with hi; exact hh _ hi
  · rcases hi with hi | hi
    · exact hi.elim
    · injection hi with hi
      rcases h with ⟨-, -, -, h4⟩ | ⟨-, h2, -⟩
      · exact h4 i H.own hi
      · exact c1 h2

/-- A new leader goes to the signalling arc. -/
theorem cmd2_arc (hm : 0 < m) (hA : ¬ E.Arc (v i)) (two : Prop) : cmd2 E two ≠ v i := by
  intro h
  have hK : ¬ Keep2 E two := fun hK => hA (H.me ▸ hK.1)
  have cmd : ∀ s : ℝ, ∀ k, CanCmd2 E two s k → E.Arc (E.codePt s (task2 E s k)) := by
    rintro s k ⟨h1, h2, hs, h3, h4⟩
    obtain ⟨j, -, -, -, -, ⟨t, t1, t2⟩, -⟩ := H.task2_spec hm h4
    exact arc_codePt hm hs (by rw [t2]; exact mv_lt h2 t1)
  refine hA (h ▸ ?_)
  unfold cmd2
  rw [ite_eq_right hK]
  split_ifs with h2 h3 h4
  · exact cmd _ _ h3
  · obtain ⟨s, hs⟩ := Nat.find_spec h2
    have e : s = -ownSide E.me := by
      have h5 : s ≠ ownSide E.me := fun h => h3 (h ▸ hs)
      rcases hs.2.2.1 with h | h <;> rcases ownSide_pm E.me with h' | h' <;>
        first | exact absurd (h.trans h'.symm) h5 | (rw [h, h']; norm_num) | rw [h, h']
    rw [e] at hs
    exact cmd _ _ hs
  · unfold View.nothing
    rw [ite_eq_right fun h => hA (H.me ▸ h.1)]
    split_ifs
    · exact (lowPt_spec (D := E) hm (ownSide_pm _) _).1
    · exact (lowPt_spec (D := E) hm (ownSide_pm _) _).1
  · exact arc_codePt hm (ownSide_pm _) (Reads.small_lt_G (by omega))

end Read

/-! ## On the semicircle: all robots, each in a frame of its own -/

section World

open Classical

variable {n m : ℕ} {R : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b : Fin n}

/-- **The view `E` of robot `i` in a frame of sign `s`**, compared with one view `R`: the places are those of `w` or
their mirror images, and the numbers are those of `R`. -/
structure Fr (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (a b : Fin n)
    (E : View m) (s : ℝ) (i : Fin n) : Prop where
  hs : s = 1 ∨ s = -1
  rd : ∃ a' b', ((s = 1 ∧ a' = a ∧ b' = b) ∨ (s = -1 ∧ a' = b ∧ b' = a)) ∧
    Reads E (fun j => refl s (w j)) col B a' b' i
  hn : E.n = R.n
  hk : E.k = R.k
  rk : col a = col b → ∀ c, E.rank c = R.rank c

/-- **All robots are on the grid or are leaders**, and two colours are present. -/
structure Wd (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (a b : Fin n) : Prop where
  hm : 0 < m
  onC : ∀ j ∈ B, OnC (w j)
  inj : ∀ j ∈ B, ∀ j' ∈ B, w j = w j' → j = j'
  grid : GridB R w B
  two : 1 < R.k
  diff : col a ≠ col b → ∀ l, ∃ j ∈ B, j ≠ l ∧ (col j = col a ∨ col j = col b)
  same : col a = col b → ∀ l, ∃ j ∈ B, j ≠ l
  low : col a = col b → ∃ j ∈ B, R.rank (col j) < R.k

/-- **Every robot between the ends keeps its place**, each in its own frame. -/
def Idle (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∀ i ∈ B, ∃ E s, ∃ g : Prop, Fr R w col B a b E s i ∧ g ∧ (act3 E g = .stay ∨ act3 E g = .go (refl s (w i)))

namespace Fr

variable {E : View m} {s : ℝ} {i j : Fin n} (F : Fr R w col B a b E s i)
include F

theorem arc : E.Arc (refl s (w j)) ↔ R.Arc (w j) := by rw [arc_refl F.hs, arc_num F.hn]
theorem idx : E.idx (refl s (w j)) = R.idx (w j) := by rw [idx_refl, idx_num F.hn]
theorem code : E.code (refl s (w j)) = R.code (w j) := by rw [code_refl F.hs, code_num F.hn]

theorem side_eq (i j : Fin n) : side (refl s (w i)) = side (refl s (w j)) ↔ side (w i) = side (w j) := by
  rw [side_refl F.hs, side_refl F.hs]
  rcases F.hs with rfl | rfl <;> constructor <;> intro h <;> linarith

theorem grid_eq (z : ℝ × ℝ) (t : ℕ) : E.grid (side (refl s (w j))) t = refl s z ↔ R.grid (side (w j)) t = z := by
  rw [grid_num F.hn, side_refl F.hs, ← refl_grid]
  exact ⟨fun h => InnerPoint.refl_inj F.hs h, fun h => by rw [h]⟩

theorem gridB : GridB E (fun j => refl s (w j)) B ↔ GridB R w B := by
  have hss : s * s = 1 := by rcases F.hs with rfl | rfl <;> norm_num
  have e : ∀ x y : ℝ, s * x * (s * y) = x * y := fun x y => by
    rw [show s * x * (s * y) = s * s * (x * y) by ring, hss, one_mul]
  unfold GridB
  simp only [F.arc, F.idx, side_refl F.hs, e]

theorem me : E.me = refl s (w i) := by obtain ⟨_, _, -, H⟩ := F.rd; exact H.me

theorem ends : E.SameEnds ↔ col a = col b := by
  obtain ⟨a', b', h, H⟩ := F.rd
  rw [H.sameEnds]
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rfl
  · exact eq_comm

theorem gridOK (W : Wd R w col B a b) : E.GridOK := by
  obtain ⟨a', b', -, H⟩ := F.rd; exact H.gridOK.2 (F.gridB.2 W.grid)

theorem onW {o : (ℝ × ℝ) × Fin m} : o ∈ E.onW ↔ ∃ j ∈ B, j ≠ i ∧ ¬ R.Arc (w j) ∧ o = (refl s (w j), col j) := by
  obtain ⟨a', b', -, H⟩ := F.rd; rw [H.mem_onW]; simp only [F.arc]

theorem arcs {o : (ℝ × ℝ) × Fin m} : o ∈ E.arcs ↔ ∃ j ∈ B, j ≠ i ∧ R.Arc (w j) ∧ o = (refl s (w j), col j) := by
  obtain ⟨a', b', -, H⟩ := F.rd; rw [H.mem_arcs]; simp only [F.arc]

theorem arcs_ne : E.arcs.Nonempty ↔ ∃ j ∈ B, j ≠ i ∧ R.Arc (w j) :=
  ⟨fun ⟨_, ho⟩ => by obtain ⟨j, h1, h2, h3, -⟩ := F.arcs.1 ho; exact ⟨j, h1, h2, h3⟩,
    fun ⟨j, h1, h2, h3⟩ => ⟨_, F.arcs.2 ⟨j, h1, h2, h3, rfl⟩⟩⟩

theorem mark (x : ℕ) : E.mark x = R.mark x := by
  unfold View.mark View.off; rw [I_num F.hn, F.hn, F.hk]

theorem slot (x : ℕ) : E.Slot x ↔ R.Slot x := by
  unfold View.Slot; rw [F.mark]; unfold View.Plain View.off; rw [I_num F.hn, F.hn]

theorem sect (x : ℕ) : E.sect x = R.sect x := by unfold View.sect; rw [F.hn]

theorem sorted (hab : col a = col b) (c : Fin m) : E.Sorted (refl s (w j), c) ↔ R.Sorted (w j, c) := by
  unfold View.Sorted; simp only [F.idx, F.slot, F.sect, F.rk hab]

theorem inner : E.inner = ∅ := by obtain ⟨_, _, -, H⟩ := F.rd; exact inner_empty H

theorem othersOK (W : Wd R w col B a b) (hab : col a = col b) :
    E.OthersOK ↔ ∀ j ∈ B, j ≠ i → ¬ R.Arc (w j) → R.Sorted (w j, col j) := by
  constructor
  · intro h j h1 h2 h3
    exact (F.sorted hab _).1 (h.2.2.1 _ (F.onW.2 ⟨j, h1, h2, h3, rfl⟩))
  · intro h
    refine ⟨F.gridOK W, F.ends.2 hab, fun o ho => ?_, fun o ho => ?_⟩
    · obtain ⟨j, h1, h2, h3, rfl⟩ := F.onW.1 ho
      exact (F.sorted hab _).2 (h j h1 h2 h3)
    · rw [F.inner] at ho; exact absurd ho (Finset.notMem_empty _)

theorem smaller (hj : side (w j) = 1 ∨ side (w j) = -1) :
    E.SmallerEnd (side (refl s (w j))) ↔ SmallS col a b (side (w j)) := by
  obtain ⟨a', b', h, H⟩ := F.rd
  have h1 : side (refl s (w j)) = 1 ∨ side (refl s (w j)) = -1 := by
    rw [side_refl F.hs]; rcases F.hs with rfl | rfl <;> rcases hj with h | h <;> rw [h] <;> norm_num
  rw [H.smaller h1, side_refl F.hs]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hj with h | h <;> rw [h] <;>
    simp [SmallS, endI] <;> norm_num

theorem rank_le (hj : j ∈ B) (hji : j ≠ i) : 1 ≤ E.rank (col j) ∧ E.rank (col j) ≤ E.k := by
  obtain ⟨a', b', -, H⟩ := F.rd
  exact rank_bounds (z := refl s (w j)) (Finset.mem_filter.1 ((H.mem _).2 ⟨j, hj, hji, rfl⟩)).1

theorem act_lead (W : Wd R w col B a b) (hA : R.Arc (w i)) (g : Prop) : act3 E g = lead3 E := by
  rw [act3_grid W.hm (F.hk ▸ W.two) (F.gridOK W), ite_eq_left (by rw [F.me]; exact F.arc.2 hA)]

end Fr

namespace Wd

variable (W : Wd R w col B a b) (A : Idle R w col B a b)
include W

theorem side_pm {j : Fin n} (hj : j ∈ B) (hA : ¬ R.Arc (w j)) : side (w j) = 1 ∨ side (w j) = -1 :=
  InnerPoint.side_pm (grid_off_axis (W.onC j hj) ((W.grid.2 j hj).resolve_left hA))

include A

/-- **No leader shows a command that is still useful.** -/
theorem no_cmd {l : Fin n} (hl : l ∈ B) (hlA : R.Arc (w l)) {E : View m} {s : ℝ} (F : Fr R w col B a b E s l)
    {two : Prop} (h : cmd2 E two = refl s (w l)) (hc : ∃ k e, CanCmd2 E two e k)
    (hone : col a ≠ col b → ∀ x ∈ B, R.Arc (w x) → x = l) : False := by
  obtain ⟨a', b', -, H⟩ := F.rd
  obtain ⟨j, j1, j2, j3, j4, j5, t, t1, t2, h3⟩ := cmd_shown H W.hm h (F.arc.2 hlA) hc
  simp only [ne_eq, F.arc, F.idx, F.code, F.side_eq, F.grid_eq, F.ends, I_num F.hn, M_num F.hn, mv_num F.hn] at *
  obtain ⟨E', s', g, F', hg, hi⟩ := A j j1
  obtain ⟨a'', b'', -, H'⟩ := F'.rd
  refine told_moves H' W.hm (F'.gridB.2 W.grid) (F'.hk ▸ W.two) ?_ hl ?_ ?_ (t := t) ?_ ?_ ?_ hi <;>
    simp only [ne_eq, F'.arc, F'.idx, F'.code, F'.side_eq, F'.grid_eq, F'.ends, I_num F'.hn, M_num F'.hn, mv_num F'.hn]
  · exact j3
  · exact hlA
  · exact j4
  · exact t1
  · exact t2
  · rcases h3 with ⟨h4, h5, h6, h7⟩ | ⟨h4, h5⟩
    · refine Or.inl ⟨h4, h5, h6, fun x hx => ?_⟩
      by_cases e : x = l
      · rw [e]; exact grid_ne_arc hlA h5 h6
      · exact h7 x hx e
    · exact Or.inr ⟨h4, h5, hone h4⟩

/-- What a leader that keeps its place does. -/
theorem lead_idle {l : Fin n} (hl : l ∈ B) (hlA : R.Arc (w l)) : ∃ E s, Fr R w col B a b E s l ∧
    (lead3 E = .stay ∨ lead3 E = .go (refl s (w l))) := by
  obtain ⟨E, s, g, F, -, hi⟩ := A l hl
  exact ⟨E, s, F, by rwa [F.act_lead W hlA] at hi⟩

/-- Ends of one colour: a leader that shows a command, and has one to give, is obeyed. -/
theorem same_cmd (hab : col a = col b) {l : Fin n} (hl : l ∈ B) (hlA : R.Arc (w l)) {E : View m} {s : ℝ}
    (F : Fr R w col B a b E s l) (h : cmd2 E E.arcs.Nonempty = refl s (w l)) {j : Fin n} (hj : j ∈ B)
    (hjA : ¬ R.Arc (w j)) (h2 : (∃ x ∈ B, x ≠ l ∧ R.Arc (w x)) → side (w j) = side (w l))
    (h3 : ¬ R.Sorted (w j, col j) ∨
      ((∀ x ∈ B, x ≠ l → ¬ R.Arc (w x) → R.Sorted (w x, col x)) ∧ ¬ R.Plain (R.idx (w j)))) : False := by
  have hjl : j ≠ l := fun e => hjA (e ▸ hlA)
  have hx := (W.grid.2 j hj).resolve_left hjA
  obtain ⟨a', b', -, H⟩ := F.rd
  refine W.no_cmd A hl hlA F h (can_cmd H hj (by rw [F.idx]; exact hx) (fun h' => ?_) ?_) fun h' => absurd hab h'
  · have e := (F.side_eq j l).2 (h2 (F.arcs_ne.1 h'))
    have hp : side (refl s (w j)) = 1 ∨ side (refl s (w j)) = -1 := by
      rw [side_refl F.hs]
      rcases F.hs with rfl | rfl <;> rcases W.side_pm hj hjA with h | h <;> rw [h] <;> norm_num
    rw [e] at hp
    rw [side_own hp]; exact e
  · rcases h3 with h3 | ⟨h3, h4⟩
    · exact H.task2_pos hj hjl (fun h => hjA (F.arc.1 h)) (by rw [F.idx]; exact hx) (F.ends.2 hab)
        fun h => h3 ((F.sorted hab _).1 h)
    · refine task2_marked H hj hjl (fun h => hjA (F.arc.1 h)) (by rw [F.idx]; exact hx) ?_ (F.ends.2 hab)
        ((F.othersOK W hab).2 h3).2.2.1
      rw [F.idx]; unfold View.Plain View.off; rw [I_num F.hn, F.hn]; exact h4

/-- Ends of one colour, all others sorted: a leader that has not said so says so, or clears the marked slots. -/
theorem same_quiet (hab : col a = col b) {l : Fin n} (hl : l ∈ B) (hlA : R.Arc (w l)) {E : View m} {s : ℝ}
    (F : Fr R w col B a b E s l) (h : cmd2 E E.arcs.Nonempty = refl s (w l))
    (h3 : ∀ x ∈ B, x ≠ l → ¬ R.Arc (w x) → R.Sorted (w x, col x)) (hq : ¬ E.Quiet (E.code E.me)) : False := by
  by_cases hc : ∃ k e, CanCmd2 E E.arcs.Nonempty e k
  · exact W.no_cmd A hl hlA F h hc fun h' => absurd hab h'
  have hS := (F.othersOK W hab).2 h3
  unfold cmd2 at h
  rw [ite_eq_right fun hK : Keep2 _ _ => ?_, dite_eq_right hc, ite_eq_right] at h
  · have h1 := code_codePt (D := E) W.hm (ownSide_pm E.me) (Reads.small_lt_G (g := 1) (by omega))
    rw [h, ← F.me] at h1
    exact hq ⟨h1.ge, by omega⟩
  · rintro (h | ⟨o, ho, h⟩)
    · exact h hS.2.1
    · exact h (hS.2.2.1 o ho)
  · obtain ⟨-, k, t, -, -, h1, -⟩ := hK; exact hc ⟨k, _, h1⟩

/-- **Two leaders, ends of two colours**: the one at the end of the greater colour leaves. -/
theorem two_diff (hab : col a ≠ col b) {l l' : Fin n} (hl : l ∈ B) (hlA : R.Arc (w l)) (hl' : l' ∈ B)
    (hne : l' ≠ l) (hlA' : R.Arc (w l')) (hs : side (w l) = 1 ∨ side (w l) = -1) :
    SmallS col a b (side (w l)) := by
  obtain ⟨E, s, F, hi⟩ := W.lead_idle A hl hlA
  have hne' : E.arcs.Nonempty := F.arcs_ne.2 ⟨l', hl', hne, hlA'⟩
  have hS : ¬ E.SameEnds := fun h => hab (F.ends.1 h)
  by_contra hsm
  unfold lead3 at hi
  rw [ite_eq_right fun h => hS h.1, ite_eq_left ⟨hne', hS⟩, F.me,
    ite_eq_right fun h => hsm ((F.smaller hs).1 h)] at hi
  rcases hi with hi | hi
  · exact absurd hi (by simp)
  · injection hi with hi
    obtain ⟨a', b', -, H⟩ := F.rd
    obtain ⟨f1, f2, -⟩ := H.free_target W.hm (side (refl s (w l))) le_rfl W.hm
    exact grid_ne_arc (v := fun j => refl s (w j)) (F.arc.2 hlA) f1 f2 hi

/-- **Two leaders, ends of one colour**: all others are sorted. -/
theorem two_unsorted (hab : col a = col b) {l : Fin n} (hl : l ∈ B) (hlA : R.Arc (w l)) {j : Fin n} (hj : j ∈ B)
    (hjA : ¬ R.Arc (w j)) (hs : (∃ x ∈ B, x ≠ l ∧ R.Arc (w x)) → side (w j) = side (w l)) :
    R.Sorted (w j, col j) := by
  by_contra h
  obtain ⟨E, s, F, hi⟩ := W.lead_idle A hl hlA
  have hO : ¬ E.OthersOK := fun h' => h ((F.othersOK W hab).1 h' j hj (fun e => hjA (e ▸ hlA)) hjA)
  unfold lead3 at hi
  rw [ite_eq_right fun h => hO h.2.2.1, ite_eq_right fun h => h.2 (F.ends.2 hab), ite_eq_right hO] at hi
  rcases hi with hi | hi
  · exact absurd hi (by simp)
  · injection hi with hi
    exact W.same_cmd A hab hl hlA F hi hj hjA hs (Or.inl h)

/-- **Two leaders, all others sorted**: each shows the number of the other, and does not leave. -/
theorem two_sorted (hab : col a = col b) {l l' : Fin n} (hl : l ∈ B) (hlA : R.Arc (w l)) (hl' : l' ∈ B)
    (hne : l' ≠ l) (hlA' : R.Arc (w l')) (hu : ∀ x ∈ B, x ≠ l → R.Arc (w x) → x = l')
    (hs : side (w l) = 1 ∨ side (w l) = -1) (h3 : ∀ x ∈ B, x ≠ l → ¬ R.Arc (w x) → R.Sorted (w x, col x)) :
    R.code (w l) = 1 + R.rank (col l') ∧ 1 ≤ R.rank (col l') ∧ R.rank (col l') ≤ R.k ∧
      ¬ (2 ≤ R.code (w l') ∧ R.code (w l') ≤ 1 + R.k) := by
  obtain ⟨E, s, F, hi⟩ := W.lead_idle A hl hlA
  have hO := (F.othersOK W hab).2 h3
  have hne' : E.arcs.Nonempty := F.arcs_ne.2 ⟨l', hl', hne, hlA'⟩
  have hr := F.rank_le hl' hne
  have hkm := k_le E
  unfold lead3 at hi
  split_ifs at hi with c1 c2 c3
  · rcases hi with hi | hi
    · exact hi.elim
    · injection hi with hi
      exact (W.same_quiet A hab hl hlA F hi h3 c1.2.1).elim
  · exact absurd (F.ends.2 hab) c2.2
  · exact absurd (F.ends.2 hab) c2.2
  · have hex : ∃ o, o ∈ E.arcs := hne'
    have he : hex.choose = (refl s (w l'), col l') := by
      obtain ⟨x, x1, x2, x3, e⟩ := F.arcs.1 hex.choose_spec
      rw [e, hu x x1 x2 x3]
    have hsd : side (refl s (w l)) = 1 ∨ side (refl s (w l)) = -1 := by
      rw [side_refl F.hs]; rcases F.hs with rfl | rfl <;> rcases hs with h | h <;> rw [h] <;> norm_num
    unfold leadTwo3 at hi
    rw [dite_eq_left hex, he, F.me] at hi
    simp only [F.code] at hi
    split_ifs at hi with d
    · exfalso
      rcases hi with hi | hi
      · exact absurd hi (by simp)
      injection hi with hi
      obtain ⟨a', b', -, H⟩ := F.rd
      have hkn := k_lt_n (E := E)
      unfold View.leaveTo at hi
      rw [F.me] at hi
      split_ifs at hi with d3
      · obtain ⟨f1, f2, -⟩ := H.free_target W.hm (side (refl s (w l))) (j := R.code (w l') - 1) (by omega) (by omega)
        exact grid_ne_arc (v := fun j => refl s (w j)) (F.arc.2 hlA) f1 f2 hi
      · obtain ⟨f1, f2, -⟩ := slot_facts (E := E) (j := R.code (w l') - 1) (t := E.n + E.rank (col l'))
          (by omega) (by omega) (by omega) (by omega)
        rw [← add_assoc] at f1 f2
        exact grid_ne_arc (v := fun j => refl s (w j)) (F.arc.2 hlA) f1 f2 hi
    · rcases hi with hi | hi
      · exact absurd hi (by simp)
      injection hi with hi
      have h1 := code_codePt (D := E) W.hm hsd (Reads.small_lt_G (g := 1 + E.rank (col l')) (by omega))
      rw [hi, F.code] at h1
      rw [← F.rk hab, ← F.hk]
      exact ⟨h1, hr.1, hr.2, fun h => d ⟨h.1, h.2, h1⟩⟩

/-- **There are not two leaders.** -/
theorem not_two {l l' : Fin n} (hl : l ∈ B) (hlA : R.Arc (w l)) (hl' : l' ∈ B) (hne : l' ≠ l)
    (hlA' : R.Arc (w l')) : False := by
  have h1 := W.grid.1 l hl l' hl' hne.symm hlA hlA'
  have sd : ∀ x y : ℝ × ℝ, side x * side y = -1 → side x = 1 ∨ side x = -1 := fun x y h =>
    InnerPoint.side_pm fun h0 => by
      have : side x = 0 := by unfold side; rw [h0]; simp
      rw [this, zero_mul] at h; norm_num at h
  have s1 := sd _ _ h1
  have s2 := sd _ _ (by rw [mul_comm]; exact h1)
  have hopp : side (w l') = -side (w l) := by
    rcases s1 with h | h <;> rw [h] at h1 ⊢ <;> linarith
  by_cases hab : col a = col b
  · have hu : ∀ x y, x ∈ B → y ∈ B → R.Arc (w x) → R.Arc (w y) → y ≠ x → ∀ z ∈ B, z ≠ x → R.Arc (w z) → z = y := by
      intro x y hx hy hxA hyA hxy z hz hzx hzA
      by_contra hzy
      exact no_three (W.grid.1 x hx y hy hxy.symm hxA hyA) (W.grid.1 x hx z hz (Ne.symm hzx) hxA hzA)
        (W.grid.1 y hy z hz (Ne.symm hzy) hyA hzA)
    have hso : ∀ x ∈ B, ¬ R.Arc (w x) → R.Sorted (w x, col x) := by
      intro x hx hxA
      by_cases e : side (w x) = side (w l)
      · exact W.two_unsorted A hab hl hlA hx hxA fun _ => e
      · refine W.two_unsorted A hab hl' hlA' hx hxA fun _ => ?_
        rw [hopp]
        rcases W.side_pm hx hxA with h | h <;> rcases s1 with h' | h' <;>
          first | exact absurd (h.trans h'.symm) e | (rw [h, h']; done) | (rw [h, h']; norm_num)
    obtain ⟨p1, p2, p3, p4⟩ := W.two_sorted A hab hl hlA hl' hne hlA' (hu l l' hl hl' hlA hlA' hne) s1
      fun x hx _ => hso x hx
    obtain ⟨q1, q2, q3, q4⟩ := W.two_sorted A hab hl' hlA' hl hne.symm hlA (hu l' l hl' hl hlA' hlA hne.symm) s2
      fun x hx _ => hso x hx
    exact p4 ⟨by omega, by omega⟩
  · have t1 := W.two_diff A hab hl hlA hl' hne hlA' s1
    have t2 := W.two_diff A hab hl' hlA' hl hne.symm hlA s2
    rw [hopp] at t2
    unfold SmallS at t1 t2
    rw [neg_neg] at t2
    exact lt_asymm t1 t2

/-- **There is not one leader.** -/
theorem not_one {l : Fin n} (hl : l ∈ B) (hlA : R.Arc (w l)) (hu : ∀ x ∈ B, R.Arc (w x) → x = l) : False := by
  have no2 : ¬ ∃ x ∈ B, x ≠ l ∧ R.Arc (w x) := fun ⟨x, h1, h2, h3⟩ => h2 (hu x h1 h3)
  by_cases hab : col a = col b
  swap
  · obtain ⟨E, s, F, hi⟩ := W.lead_idle A hl hlA
    have hS : ¬ E.SameEnds := fun h => hab (F.ends.1 h)
    have hne : ¬ E.arcs.Nonempty := fun h => no2 (F.arcs_ne.1 h)
    unfold lead3 at hi
    rw [ite_eq_right fun h => hS h.1, ite_eq_right fun h => hne h.1, ite_eq_right fun h : E.OthersOK => hS h.2.1] at hi
    rcases hi with hi | hi
    · exact absurd hi (by simp)
    injection hi with hi
    obtain ⟨j, j1, j2, j3⟩ := W.diff hab l
    have hjA : ¬ R.Arc (w j) := fun h => j2 (hu j j1 h)
    have hx := (W.grid.2 j j1).resolve_left hjA
    obtain ⟨a', b', hab', H⟩ := F.rd
    refine W.no_cmd A hl hlA F hi (can_cmd H j1 (by rw [F.idx]; exact hx) (fun h' => absurd h' hne) ?_) fun _ => hu
    refine task2_ends H j1 j2 (fun h => hjA (F.arc.1 h)) (by rw [F.idx]; exact hx) hS ?_
    rcases hab' with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact j3
    · exact j3.symm
  have hso : ∀ x ∈ B, x ≠ l → ¬ R.Arc (w x) → R.Sorted (w x, col x) := fun x hx _ hxA =>
    W.two_unsorted A hab hl hlA hx hxA fun h => absurd h no2
  obtain ⟨E, s, F, hi⟩ := W.lead_idle A hl hlA
  have hne : ¬ E.arcs.Nonempty := fun h => no2 (F.arcs_ne.1 h)
  have hO := (F.othersOK W hab).2 hso
  obtain ⟨j0, j1, j2⟩ := W.same hab l
  have hWne : E.onW.Nonempty := ⟨_, F.onW.2 ⟨j0, j1, j2, fun h => j2 (hu j0 j1 h), rfl⟩⟩
  -- the leader says that all are sorted, and sees no mark
  have key : R.Quiet (R.code (w l)) ∧ ¬ ∃ v, Mark3 E v := by
    unfold lead3 at hi
    split_ifs at hi with c1 c2 c3
    · rcases hi with hi | hi
      · exact hi.elim
      · injection hi with hi
        exact (W.same_quiet A hab hl hlA F hi hso c1.2.1).elim
    · exact absurd c2.1 hne
    · exact absurd c2.1 hne
    · unfold leadOne3 at hi
      by_cases hq : E.Quiet (E.code E.me)
      · refine ⟨by rw [F.me, F.code] at hq; exact hq, fun hv => ?_⟩
        rw [ite_eq_left ⟨hWne, hq⟩, dite_eq_left hv] at hi
        rcases hi with hi | hi
        · exact absurd hi (by simp)
        injection hi with hi
        obtain ⟨v0, o, ho, -, hv'⟩ := Nat.find_spec hv
        have hmk := mark_bounds (E := E) (x := E.idx o.1) (by rw [hv']; exact v0)
        have hk := k_le E
        obtain ⟨a', b', -, H⟩ := F.rd
        obtain ⟨f1, f2, -⟩ := H.free_target W.hm (side E.me) (j := Nat.find hv) v0 (by omega)
        exact grid_ne_arc (v := fun j => refl s (w j)) (F.arc.2 hlA) f1 f2 hi
      · rw [ite_eq_right fun h => hq h.2] at hi
        rcases hi with hi | hi
        · exact absurd hi (by simp)
        injection hi with hi
        have h1 := code_codePt (D := E) W.hm (ownSide_pm E.me) (Reads.small_lt_G (g := 1) (by omega))
        rw [hi, ← F.me] at h1
        exact absurd ⟨h1.ge, by omega⟩ hq
  obtain ⟨hq, hmark⟩ := key
  -- a lowest robot of the others
  obtain ⟨x, hx, hlow⟩ := Finset.exists_min_image (B.filter fun j => ¬ R.Arc (w j)) (fun j => (w j).2)
    ⟨j0, Finset.mem_filter.2 ⟨j1, fun h => j2 (hu j0 j1 h)⟩⟩
  obtain ⟨hx, hxA⟩ := Finset.mem_filter.1 hx
  have hxl : x ≠ l := fun e => hxA (e ▸ hlA)
  have hx0 := (W.grid.2 x hx).resolve_left hxA
  have hsx := hso x hx hxl hxA
  -- it is on a marked slot
  have hoff : R.n < R.off (R.idx (w x)) := by
    obtain ⟨E', s', g, F', hg, hi'⟩ := A x hx
    obtain ⟨a'', b'', -, H'⟩ := F'.rd
    have hxA' : ¬ E'.Arc E'.me := by rw [F'.me]; exact fun h => hxA (F'.arc.1 h)
    have hla : (refl s' (w l), col l) ∈ E'.arcs := F'.arcs.2 ⟨l, hl, hxl.symm, hlA, rfl⟩
    have harcs : ∀ o ∈ E'.arcs, o = (refl s' (w l), col l) := fun o ho => by
      obtain ⟨y, y1, -, y3, rfl⟩ := F'.arcs.1 ho; rw [hu y y1 y3]
    rw [act3_grid W.hm (F'.hk ▸ W.two) (F'.gridOK W), ite_eq_right hxA', ite_eq_left ⟨_, hla⟩] at hi'
    have hT : ¬ ∃ t, E'.Told2 t := by
      rintro ⟨t, -, -, ⟨o, ho, -, h2⟩, -⟩
      rw [harcs o ho, F'.code] at h2
      have h3 := mv_ge (E := E') (E'.idx E'.me) t
      have h4 := hq.2
      omega
    have hon : ∀ o ∈ E'.onW, E'.me.2 ≤ o.1.2 := fun o ho => by
      obtain ⟨y, y1, -, y3, rfl⟩ := F'.onW.1 ho
      rw [F'.me]; exact hlow y (Finset.mem_filter.2 ⟨y1, y3⟩)
    have hC : OnC E'.me := by rw [F'.me]; exact H'.onC x hx
    have hL : Legit3 E' g := by
      refine ⟨(F'.othersOK W hab).2 fun y y1 _ y3 => hso y y1 (fun e => y3 (e ▸ hlA)) y3, Or.inr (Or.inl ⟨hC, ?_⟩), hg, ?_⟩
      · rw [F'.me, F'.idx, F'.slot]; exact hsx.1
      · rw [ite_eq_left (Or.inr ⟨_, hla⟩)]
        refine ⟨F'.inner, hC, fun o ho => ?_, Or.inr (Or.inr (Or.inr ⟨hC, hxA'⟩))⟩
        rw [harcs o ho, F'.code]; exact hq
    have hv : ∃ v, ∃ o ∈ E'.arcs, E'.rank o.2 = v := ⟨_, _, hla, rfl⟩
    have hvv : Nat.find hv = E'.rank (col l) := by
      obtain ⟨o, ho, h⟩ := Nat.find_spec hv; rw [← h, harcs o ho]
    have hr := F'.rank_le hl hxl.symm
    unfold follow3 at hi'
    rw [dite_eq_right hT, ite_eq_left ⟨hL, Finset.card_eq_one.2 ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨hla, harcs⟩⟩,
      hon⟩, dite_eq_left hv, hvv] at hi'
    have hkn := k_lt_n (E := E')
    have hx1 : 0 < E'.idx E'.me := by rw [F'.me, F'.idx]; exact hx0
    obtain ⟨b1, b2⟩ := sect_bounds (idx_spec hx1).1
    obtain ⟨f1, f2, f3⟩ := slot_facts (E := E') (t := E'.n + E'.rank (col l)) b1 b2 (by omega) (by omega)
    rw [← add_assoc] at f1 f2 f3
    change 1 ≤ E'.markSlot (E'.sect (E'.idx E'.me)) (E'.rank (col l)) at f1
    change E'.markSlot (E'.sect (E'.idx E'.me)) (E'.rank (col l)) < _ at f2
    have hge : E'.markSlot (E'.sect (E'.idx E'.me)) (E'.rank (col l)) ≤ E'.idx E'.me := by
      by_contra hlt
      split_ifs at hi' with c
      · rcases c with c | ⟨o, ho, c⟩
        · exact hlt c.le
        · have h1 := hon o ho
          have h2 := grid_lt (D := E') W.hm (side E'.me) (side E'.me) (not_le.1 hlt) f2.le
          have h3 : E'.me = E'.grid (side E'.me) (E'.idx E'.me) := by
            have := (H'.place hx (by rw [F'.idx]; exact hx0)).2
            rw [← F'.me] at this; exact this
          rw [← h3, ← c] at h2
          linarith
      · rcases hi' with hi' | hi'
        · exact absurd hi' (by simp)
        injection hi' with hi'
        have h2 := idx_grid (D := E') (side E'.me) f1 f2
        rw [hi', ← F'.me] at h2
        omega
    have e1 : E'.idx E'.me = R.idx (w x) := by rw [F'.me, F'.idx]
    rw [e1] at hge hx1
    unfold View.markSlot at hge
    rw [F'.sect, F'.hn] at hge
    unfold View.sect at hge
    unfold View.off
    have h5 := Nat.div_add_mod (R.idx (w x) - 1) (2 * R.n)
    rw [Nat.add_sub_cancel, mul_comm] at hge
    omega
  have hmk : 0 < R.mark (R.idx (w x)) := by
    rcases hsx.1 with h | h
    · exact absurd h.2.2 (not_le.2 hoff)
    · exact h
  refine hmark ⟨_, by rw [F.idx, F.mark]; exact hmk, _, F.onW.2 ⟨x, hx, hxl, hxA, rfl⟩, fun o ho => ?_, rfl⟩
  obtain ⟨y, y1, -, y3, rfl⟩ := F.onW.1 ho
  exact hlow y (Finset.mem_filter.2 ⟨y1, y3⟩)

/-! ### No leader -/

omit W A in
theorem marked_iff {E : View m} {s : ℝ} {i : Fin n} (F : Fr R w col B a b E s i) (hi : i ∈ B) (hC : OnC (w i))
    (hn : ∀ x ∈ B, ¬ R.Arc (w x)) : Marked E ↔ ∃ j ∈ B, 0 < R.mark (R.idx (w j)) := by
  unfold Marked
  constructor
  · rintro (⟨o, ho, h⟩ | ⟨-, h⟩)
    · obtain ⟨j, j1, -, -, rfl⟩ := F.onW.1 ho
      rw [F.idx, F.mark] at h; exact ⟨j, j1, h⟩
    · rw [F.me, F.idx, F.mark] at h; exact ⟨i, hi, h⟩
  · rintro ⟨j, j1, h⟩
    by_cases e : j = i
    · subst e
      obtain ⟨a', b', -, H⟩ := F.rd
      refine Or.inr ⟨⟨by rw [F.me]; exact H.onC j hi, by rw [F.me]; exact fun h => hn j hi (F.arc.1 h)⟩, ?_⟩
      rw [F.me, F.idx, F.mark]; exact h
    · exact Or.inl ⟨_, F.onW.2 ⟨j, j1, e, hn j j1, rfl⟩, by rw [F.idx, F.mark]; exact h⟩

/-- **A robot that sees no leader and keeps its place**: its view is a legal one, or a robot that it does not skip is
lower, or it loses the tie. -/
theorem unled_idle (hn : ∀ x ∈ B, ¬ R.Arc (w x)) {i : Fin n} (hi : i ∈ B) :
    ∃ E s, ∃ g : Prop, Fr R w col B a b E s i ∧ g ∧
      ((Legit3 E g ∧ ¬ (E.MeU ∧ ∀ o ∈ E.U, o.1.2 ≤ E.me.2)) ∨
        (¬ Legit3 E g ∧ ((∃ o ∈ E.onW, ¬ Skip3 E o ∧ o.1.2 < E.me.2) ∨
          (Tie3 E ∧ ¬ E.SameEnds ∧ ¬ E.SmallerEnd (side E.me))))) := by
  obtain ⟨E, s, g, F, hg, h⟩ := A i hi
  refine ⟨E, s, g, F, hg, ?_⟩
  have hA : ¬ E.Arc (refl s (w i)) := fun h => hn i hi (F.arc.1 h)
  rw [act3_grid W.hm (F.hk ▸ W.two) (F.gridOK W), F.me, ite_eq_right hA,
    ite_eq_right fun h => by obtain ⟨j, j1, -, j3⟩ := F.arcs_ne.1 h; exact hn j j1 j3] at h
  unfold unled3 at h
  by_cases c1 : Legit3 E g
  · refine Or.inl ⟨c1, fun c => ?_⟩
    rw [ite_eq_left c1] at h
    unfold goIn3 at h
    rw [ite_eq_left c] at h
    rcases h with h | h <;> exact absurd h (by simp)
  refine Or.inr ⟨c1, ?_⟩
  rw [ite_eq_right c1] at h
  by_cases c2 : ∃ o ∈ E.onW, ¬ Skip3 E o ∧ o.1.2 < E.me.2
  · exact Or.inl c2
  rw [ite_eq_right c2] at h
  by_cases c3 : Tie3 E ∧ ¬ E.SameEnds ∧ ¬ E.SmallerEnd (side E.me)
  · exact Or.inr c3
  rw [ite_eq_right c3] at h
  exfalso
  rcases h with h | h
  · exact absurd h (by simp)
  injection h with h
  obtain ⟨a', b', -, H⟩ := F.rd
  exact cmd2_arc H W.hm hA _ h

/-- **There is a leader.** -/
theorem not_none (hn : ∀ x ∈ B, ¬ R.Arc (w x)) : False := by
  have hx0 : ∀ x ∈ B, 0 < R.idx (w x) := fun x hx => (W.grid.2 x hx).resolve_left (hn x hx)
  by_cases hab : col a = col b
  swap
  · -- ends of two colours: a lowest robot goes
    have key : ∀ i ∈ B, (∀ j ∈ B, (w i).2 ≤ (w j).2) → ¬ SmallS col a b (side (w i)) ∧
        ∃ j ∈ B, j ≠ i ∧ (w j).2 = (w i).2 := by
      intro i hi hlow
      obtain ⟨E, s, g, F, -, h⟩ := W.unled_idle A hn hi
      have hS : ¬ E.SameEnds := fun h => hab (F.ends.1 h)
      rcases h with ⟨h, -⟩ | ⟨-, ⟨o, ho, -, h⟩ | ⟨⟨o, ho, -, h⟩, -, h'⟩⟩
      · exact absurd h.1.2.1 hS
      · obtain ⟨j, j1, -, -, rfl⟩ := F.onW.1 ho
        rw [F.me] at h
        exact absurd (hlow j j1) (not_le.2 h)
      · obtain ⟨j, j1, j2, -, rfl⟩ := F.onW.1 ho
        rw [F.me] at h h'
        exact ⟨fun h1 => h' ((F.smaller (W.side_pm hi (hn i hi))).2 h1), j, j1, j2, h⟩
    obtain ⟨j0, j1, -⟩ := W.diff hab a
    obtain ⟨i, hi, hlow⟩ := Finset.exists_min_image B (fun j => (w j).2) ⟨j0, j1⟩
    obtain ⟨h1, j, hj, hji, hy⟩ := key i hi hlow
    obtain ⟨h2, -⟩ := key j hj fun x hx => hy.le.trans (hlow x hx)
    have hp : ∀ x ∈ B, w x = R.grid (side (w x)) (R.idx (w x)) := fun x hx => by
      obtain ⟨p1, p2⟩ := idx_spec (hx0 x hx)
      obtain ⟨s, hs, e⟩ := eq_polar (W.onC x hx) p2
      have h3 : side (w x) = s := by rw [e]; exact side_polar hs (grid_cos p1)
      rw [h3]; exact e
    have hopp : side (w j) ≠ side (w i) := fun h => hji (W.inj j hj i hi (by
      rw [hp j hj, hp i hi, h, idx_snd hy]))
    unfold SmallS at h1 h2
    rcases W.side_pm hi (hn i hi) with h | h <;> rcases W.side_pm hj (hn j hj) with h' | h' <;>
      first
        | exact hopp (h'.trans h.symm)
        | (rw [h] at h1; rw [h'] at h2; unfold endI at h1 h2; norm_num at h1 h2
           first | exact hab (le_antisymm h1 h2) | exact hab (le_antisymm h2 h1))
  -- ends of one colour
  have sk : ∀ {E : View m} {s : ℝ} {i j : Fin n}, Fr R w col B a b E s i → i ∈ B →
      (∃ x ∈ B, 0 < R.mark (R.idx (w x))) → ¬ R.Sorted (w j, col j) →
      (∀ x ∈ B, ¬ R.Sorted (w x, col x) → x = j) → Skip3 E (refl s (w j), col j) := by
    intro E s i j F hi hM h1 h2
    refine ⟨(marked_iff F hi (W.onC i hi) hn).2 hM, F.inner, F.ends.2 hab, fun h => h1 ((F.sorted hab _).1 h), ?_⟩
    intro o ho h
    obtain ⟨x, x1, -, -, rfl⟩ := F.onW.1 ho
    rw [h2 x x1 fun h' => h ((F.sorted hab _).2 h')]
  -- a lowest robot of `T` goes, if its view is not legal and it skips all others
  have go : ∀ T : Finset (Fin n), T ⊆ B → T.Nonempty →
      (∀ i ∈ T, ∃ x ∈ B, x ≠ i ∧ ¬ R.Sorted (w x, col x) ∨ ¬ ∃ x ∈ B, 0 < R.mark (R.idx (w x))) →
      (∀ j ∈ B, j ∉ T → (∃ x ∈ B, 0 < R.mark (R.idx (w x))) ∧ ¬ R.Sorted (w j, col j) ∧
        ∀ x ∈ B, ¬ R.Sorted (w x, col x) → x = j) → False := by
    intro T hT hTn h1 h2
    obtain ⟨i, hi, hlow⟩ := Finset.exists_min_image T (fun j => (w j).2) hTn
    obtain ⟨E, s, g, F, -, h⟩ := W.unled_idle A hn (hT hi)
    have hM := marked_iff F (hT hi) (W.onC i (hT hi)) hn
    rcases h with ⟨h, -⟩ | ⟨-, ⟨o, ho, h3, h⟩ | ⟨-, h, -⟩⟩
    · obtain ⟨x, x1, ⟨x2, x3⟩ | x3⟩ := h1 i hi
      · exact x3 ((F.othersOK W hab).1 h.1 x x1 x2 (hn x x1))
      · have h4 := h.2.2.2
        rw [ite_eq_right] at h4
        · rcases h4 with h4 | h4 | h4
          · rw [F.inner] at h4; exact Finset.not_nonempty_empty h4
          · refine h4 ?_
            obtain ⟨a', b', -, H⟩ := F.rd
            rw [F.me]; exact H.onC i (hT hi)
          · exact x3 (hM.1 h4)
        · rintro (h5 | h5)
          · rw [F.me] at h5; exact hn i (hT hi) (F.arc.1 h5)
          · obtain ⟨j, j1, -, j3⟩ := F.arcs_ne.1 h5; exact hn j j1 j3
    · obtain ⟨j, j1, -, -, rfl⟩ := F.onW.1 ho
      by_cases hj : j ∈ T
      · rw [F.me] at h; exact absurd (hlow j hj) (not_le.2 h)
      · obtain ⟨h4, h5, h6⟩ := h2 j j1 hj
        exact h3 (sk F (hT hi) h4 h5 h6)
    · exact h (F.ends.2 hab)
  obtain ⟨u, hu, hul⟩ := W.low hab
  by_cases hM : ∃ x ∈ B, 0 < R.mark (R.idx (w x))
  swap
  · exact go B subset_rfl ⟨u, hu⟩ (fun i _ => ⟨u, hu, Or.inr hM⟩) fun j hj h => absurd hj h
  by_cases hN : ∃ o ∈ B, ¬ R.Sorted (w o, col o)
  · obtain ⟨o, ho, hos⟩ := hN
    by_cases h1 : ∀ x ∈ B, ¬ R.Sorted (w x, col x) → x = o
    · obtain ⟨j, hj, hjo⟩ := W.same hab o
      refine go (B.erase o) (Finset.erase_subset _ _) ⟨j, Finset.mem_erase.2 ⟨hjo, hj⟩⟩
        (fun i hi => ⟨o, ho, Or.inl ⟨(Finset.ne_of_mem_erase hi).symm, hos⟩⟩) fun j hj h => ?_
      have : j = o := by by_contra h2; exact h (Finset.mem_erase.2 ⟨h2, hj⟩)
      subst this
      exact ⟨hM, hos, h1⟩
    · push Not at h1
      obtain ⟨x, hx, hxs, hxo⟩ := h1
      refine go B subset_rfl ⟨u, hu⟩ (fun i _ => ?_) fun j hj h => absurd hj h
      by_cases e : i = o
      · exact ⟨x, hx, Or.inl ⟨e ▸ hxo, hxs⟩⟩
      · exact ⟨o, ho, Or.inl ⟨Ne.symm e, hos⟩⟩
  · -- all are sorted: the highest one that has to dives
    push Not at hN
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (B.filter fun j => R.rank (col j) < R.k) (fun j => (w j).2)
      ⟨u, Finset.mem_filter.2 ⟨hu, hul⟩⟩
    obtain ⟨hi, hil⟩ := Finset.mem_filter.1 hi
    obtain ⟨E, s, g, F, hg, h⟩ := W.unled_idle A hn hi
    have hC : OnC E.me := by obtain ⟨a', b', -, H⟩ := F.rd; rw [F.me]; exact H.onC i hi
    have hA : ¬ E.Arc E.me := by rw [F.me]; exact fun h => hn i hi (F.arc.1 h)
    have hL : Legit3 E g := by
      refine ⟨(F.othersOK W hab).2 fun j hj _ _ => hN j hj, Or.inr (Or.inl ⟨hC, ?_⟩), hg, ?_⟩
      · rw [F.me, F.idx, F.slot]; exact (hN i hi).1
      · rw [ite_eq_right]
        · exact Or.inr (Or.inr ((marked_iff F hi (W.onC i hi) hn).2 hM))
        · rintro (h5 | h5)
          · exact hA h5
          · obtain ⟨j, j1, -, j3⟩ := F.arcs_ne.1 h5; exact hn j j1 j3
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · refine h ⟨⟨⟨hC, hA⟩, ?_⟩, fun o ho => ?_⟩
      · rw [F.me, F.idx, F.sect, F.hk]
        have := (hN i hi).2; simp only at this
        rw [this]; exact hil
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ho
        obtain ⟨j, j1, -, -, rfl⟩ := F.onW.1 h1
        rw [F.rk hab, F.hk] at h2
        rw [F.me]; exact hmax j (Finset.mem_filter.2 ⟨j1, h2⟩)
    · exact h hL

/-- **On the grid somebody moves**, whatever the frames are (stages 4 and 5, pp. 12-15, of the revised program). -/
theorem not_idle : False := by
  by_cases h : ∃ l ∈ B, R.Arc (w l)
  · obtain ⟨l, hl, hlA⟩ := h
    by_cases h2 : ∃ l' ∈ B, l' ≠ l ∧ R.Arc (w l')
    · obtain ⟨l', h1, h2, h3⟩ := h2
      exact W.not_two A hl hlA h1 h2 h3
    · exact W.not_one A hl hlA fun x hx hxA => by_contra fun e => h2 ⟨x, hx, e, hxA⟩
  · exact W.not_none A fun x hx hxA => h ⟨x, hx, hxA⟩

end Wd

end World

/-! ## From the plane to the views, with all robots in sight -/

section Frame

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b i : Fin n} {s : ℝ}

/-- **Robot `i` keeps its place** if its frame has the sign `s`. -/
def Rest (col : Fin n → Fin m) (p : Config n) (s : ℝ) (i : Fin n) : Prop :=
  rule3 (flip s (p i)) (globalView col (fun j => flip s (p j)) i) = flip s (p i)

theorem rest_iff (hs : s = 1 ∨ s = -1) : destOf revisedThree col s p i = p i ↔ Rest col p s i := by
  have e : destOf revisedThree col s p i =
      flip s (rule3 (flip s (p i)) (globalView col (fun j => flip s (p j)) i)) := by
    unfold destOf; rw [view_flip hs]; rfl
  rw [e]
  constructor
  · intro h; have := congrArg (flip s) h; rwa [flip_flip hs] at this
  · intro h; unfold Rest at h; rw [h, flip_flip hs]

/-- The places in the chart that all robots share if everybody sees everybody. -/
def pl (m : ℕ) (p : Config n) (a b j : Fin n) : ℝ × ℝ := cp (numV n m) (p a) (p b) (p j)

theorem bend_neg (hm : 0 < m) {D : View m} {z : ℝ × ℝ} (h : z.2 < 0) : (bend (unwarp D) z).2 < 0 := by
  by_cases hC : OnC z
  · exact (bend_low hm hC h).2
  · unfold bend; rw [ite_eq_right fun h => hC h.1]; exact h

theorem bend_onC (hm : 0 < m) {D : View m} {z : ℝ × ℝ} (h : z.2 < 0) : OnC (bend (unwarp D) z) ↔ OnC z := by
  by_cases hC : OnC z
  · exact iff_of_true (bend_low hm hC h).1 hC
  · unfold bend; rw [ite_eq_right fun h => hC h.1]

theorem pl_world (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p) (htw : Twice col) :
    InnerPoint.UnitWorld (pl m p a b) col a b where
  left := (cp_ends H.level H.left).1
  right := (cp_ends H.level H.left).2
  below i ha hb := bend_neg hm ((unit_neg H.left).2 (H.below i ha hb).1)
  inj _ _ h := hp (cp_inj hm H.left h)
  twice := htw

theorem vin_n (H : Diam p a b) (hp : Function.Injective p) (i : Fin n) : (Revised.viewIn p a b col i).n = n := by
  have hi : 0 < n := i.pos
  unfold View.n Revised.viewIn
  simp only
  rw [Finset.card_image_of_injective _ (fun j j' h => hp (InnerPoint.unit_inj H (congrArg Prod.fst h))),
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- The ends of the diameter in the frame of sign `s`. -/
def InFr (s : ℝ) (a b a' b' : Fin n) : Prop := (s = 1 ∧ a' = a ∧ b' = b) ∨ (s = -1 ∧ a' = b ∧ b' = a)

/-- **Every frame shows the same places**, up to the mirror image. -/
theorem frame (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p) (hs : s = 1 ∨ s = -1) :
    ∃ a' b', InFr s a b a' b' ∧ Diam (fun j => flip s (p j)) a' b' ∧
      (∀ j, unitOf (fun j => flip s (p j)) a' b' j = refl s (unitOf p a b j)) ∧
      ∀ i, chart (Revised.viewIn (fun j => flip s (p j)) a' b' col i) = rv (pl m p a b) col s i := by
  have key : ∀ (q : Config n) (a' b' : Fin n), Diam q a' b' → Function.Injective q →
      (∀ j, cp (numV n m) (q a') (q b') (q j) = refl s (pl m p a b j)) →
      ∀ i, chart (Revised.viewIn q a' b' col i) = rv (pl m p a b) col s i := by
    intro q a' b' H' hq h i
    have hn : (Revised.viewIn q a' b' col i).n = (numV n m).n := by rw [vin_n H' hq i, numV_n i.pos hm]
    have h2 : ∀ j, bend (unwarp (Revised.viewIn q a' b' col i)) (unitOf q a' b' j) = refl s (pl m p a b j) :=
      fun j => (cp_num hn _ _ _).trans (h j)
    unfold chart rv
    rw [Revised.View.mk.injEq]
    refine ⟨h2 i, ?_⟩
    ext o
    simp only [Revised.viewIn, InnerPoint.viewIn, InnerPoint.discOf, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, by rw [← h2 j]; rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨_, ⟨j, hj, rfl⟩, by rw [← h2 j]; rfl⟩
  rcases hs with rfl | rfl
  · simp only [Distinct.flip_id]
    refine ⟨a, b, Or.inl ⟨rfl, rfl, rfl⟩, H, fun j => ?_, key p a b H hp fun j => ?_⟩
    · exact Prod.ext (one_mul _).symm rfl
    · exact Prod.ext (one_mul _).symm rfl
  · refine ⟨b, a, Or.inr ⟨rfl, rfl, rfl⟩, InnerPoint.diam_mirror H, InnerPoint.unitOf_mirror H,
      key _ b a (InnerPoint.diam_mirror H) ((Distinct.flip_injective neg_pm).comp hp) fun j => ?_⟩
    exact cp_flip _ H.level.symm _

theorem view_all (hsee : ∀ i j, i ≠ j → SeesOpaque p i j) (hs : s = 1 ∨ s = -1) (i : Fin n) :
    globalView col (fun j => flip s (p j)) i = InnerPoint.allOthers (fun j => flip s (p j)) col i := by
  rw [← view_flip hs]; exact InnerPoint.globalView_all hsee i s

/-- The robots of the semicircle read the protocol. -/
theorem rv_reads {w : Fin n → ℝ × ℝ} (H : SemiWorld w col a b) {a' b' : Fin n} (hf : InFr s a b a' b')
    (hi : i ∈ body a b) : Reads (rv w col s i) (fun j => refl s (w j)) col (body a b) a' b' i := by
  have hs : s = 1 ∨ s = -1 := by rcases hf with h | h; exacts [Or.inl h.1, Or.inr h.1]
  obtain ⟨ia, ib⟩ := mem_body.1 hi
  have eL : endAt (-1) = endL := by unfold endAt; rw [ite_eq_right (by norm_num)]
  have eR : endAt 1 = endR := by unfold endAt; rw [ite_eq_left (by norm_num)]
  have h1 := fun c => Codes.mem_end H.toUnitWorld hs (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) ia ib c
  have h2 := fun c => Codes.mem_end H.toUnitWorld hs (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ia ib c
  rw [eL] at h1; rw [eR] at h2
  refine ⟨rfl, hi, fun o => ?_, fun c => (h1 c).trans ?_, fun c => (h2 c).trans ?_, fun j _ => onC_refl H hs j,
    fun j _ j' _ h => H.inj (InnerPoint.refl_inj hs h)⟩
  · rw [rv_others H hs]
    constructor
    · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, mem_body.2 ⟨h2, h3⟩, h1, h4⟩
    · rintro ⟨j, h2, h1, h4⟩; exact ⟨j, h1, (mem_body.1 h2).1, (mem_body.1 h2).2, h4⟩
  · rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  · rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num

/-- The number of present colours. -/
theorem world_k {w : Fin n → ℝ × ℝ} (H : InnerPoint.UnitWorld w col a b) (s : ℝ) (i : Fin n) :
    (rv w col s i).k = (Finset.univ.image col).card := InnerPoint.viewIn_k H s i

theorem two_card (h2 : TwoColours col) : 1 < (Finset.univ.image col).card := by
  obtain ⟨x, y, h⟩ := h2
  exact Finset.one_lt_card.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x), _,
    Finset.mem_image_of_mem _ (Finset.mem_univ y), h⟩

theorem number_top (r : Fin n) : Codes.number col (col r) (col r) = (Finset.univ.image col).card := by
  unfold Codes.number; rw [ite_eq_left rfl]

theorem number_low {r j : Fin n} (h : col j ≠ col r) :
    Codes.number col (col r) (col j) < (Finset.univ.image col).card := by
  refine lt_of_le_of_ne (Codes.number_le (col r) j).2 fun e => h ?_
  exact Codes.number_inj r j r (e.trans (number_top r).symm)

/-- Another robot between the ends, if they have one colour and there are two. -/
theorem other_mid (htw : Twice col) (h2 : TwoColours col) (hab : col a = col b) (l : Fin n) :
    ∃ j ∈ body a b, j ≠ l ∧ col j ≠ col a := by
  obtain ⟨x, hx⟩ : ∃ x, col x ≠ col a := by
    by_contra h; push Not at h
    obtain ⟨x, y, h'⟩ := h2; exact h' ((h x).trans (h y).symm)
  obtain ⟨y, hy, hyx⟩ := htw x
  have hm : ∀ z, col z ≠ col a → z ∈ body a b := fun z hz =>
    mem_body.2 ⟨fun e => hz (by rw [e]), fun e => hz (by rw [e]; exact hab.symm)⟩
  by_cases e : x = l
  · exact ⟨y, hm y (hyx ▸ hx), fun e' => hy (e'.trans e.symm), hyx ▸ hx⟩
  · exact ⟨x, hm x hx, e, hx⟩

theorem other_diff (htw : Twice col) (hab : col a ≠ col b) (l : Fin n) :
    ∃ j ∈ body a b, j ≠ l ∧ (col j = col a ∨ col j = col b) := by
  obtain ⟨x, hx, hxa⟩ := htw a
  obtain ⟨y, hy, hyb⟩ := htw b
  have hxB : x ∈ body a b := mem_body.2 ⟨hx, fun e => hab (by rw [← hxa, e])⟩
  have hyB : y ∈ body a b := mem_body.2 ⟨fun e => hab (by rw [← hyb, e]), hy⟩
  by_cases e : x = l
  · exact ⟨y, hyB, fun e' => hab (by rw [← hxa, ← hyb, e, e']), Or.inr hyb⟩
  · exact ⟨x, hxB, e, Or.inl hxa⟩

variable (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p) (htw : Twice col)
include hm H hp

/-- **A robot of the semicircle that keeps its place**, everybody being on the semicircle: its action is to stay,
or to go to its own place. -/
theorem circ_idle (W : SemiWorld (pl m p a b) col a b) (hC : ∀ i, OnC (unitOf p a b i))
    (hsee : ∀ i j, i ≠ j → SeesOpaque p i j) (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b) (h : Rest col p s i) :
    ∃ g : Prop, g ∧ (act3 (rv (pl m p a b) col s i) g = .stay ∨
      act3 (rv (pl m p a b) col s i) g = .go (refl s (pl m p a b i))) := by
  obtain ⟨ia, ib⟩ := mem_body.1 hi
  obtain ⟨a', b', hf, H', hu, hch⟩ := frame (col := col) hm H hp hs
  have ia' : i ≠ a' := by rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> assumption
  have ib' : i ≠ b' := by rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> assumption
  have hq : Function.Injective fun j => flip s (p j) := (Distinct.flip_injective hs).comp hp
  have hC' : ∀ j, OnC (unitOf (fun j => flip s (p j)) a' b' j) := fun j => by
    rw [hu j]; have := hC j; unfold OnC InnerPoint.refl at *; rcases hs with rfl | rfl <;> simpa using this
  unfold Rest at h
  rw [view_all hsee hs] at h
  have h' := (rule3_circle (col := col) H' hC' ia' ib').symm.trans h
  rw [hch i] at h'
  set q : Config n := fun j => flip s (p j) with hqd
  have hz : q i ∉ (InnerPoint.allOthers q col i).image Prod.fst := fun h => by
    obtain ⟨j, h1, h2⟩ := InnerPoint.mem_pos.1 h; exact h1 (hq h2)
  have hA := (InnerPoint.mem_pos (q := q) (col := col) (i := i)).2 ⟨a', ia'.symm, rfl⟩
  have hB := (InnerPoint.mem_pos (q := q) (col := col) (i := i)).2 ⟨b', ib'.symm, rfl⟩
  have hO := RevisedTwo.onCirc_of_onC H' (hC' i)
  have hlt := (H'.below i ia' ib').1
  refine ⟨Apart3 (Revised.viewIn q a' b' col i), ?_, ?_⟩
  · intro z hz hz'
    exfalso
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hz' (hC' i)
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ho
      exact hz' (hC' j)
  · cases hact : act3 (rv (pl m p a b) col s i) (Apart3 (Revised.viewIn q a' b' col i)) with
    | stay => exact Or.inl rfl
    | project =>
      exfalso
      rw [hact] at h'
      have h1 := (slide_up H'.left hA hB hz hO hlt).1
      have h2 := congrArg (fun x : P => x 1) h'
      exact absurd h2 h1.ne'
    | jump r =>
      exfalso
      rw [hact] at h'
      exact (dive_column hm H'.left hA hB hO hlt r).1 (congrArg (fun x : P => x 0) h')
    | go u =>
      right
      have hR := rv_reads (s := s) W hf hi
      have hBc : (body a b).card < (rv (pl m p a b) col s i).I := by
        have h1 := (body a b).card_le_univ
        rw [Fintype.card_fin] at h1
        have h2 := rv_n W hs i
        have h3 : 0 < n := i.pos
        unfold View.I; rw [h2]
        nlinarith
      rcases hR.act_prot hm (fun j hj => W.below j (mem_body.1 hj).1 (mem_body.1 hj).2) hBc hact with e | ⟨hT, -⟩
      · rw [e]
      · rw [hact] at h'
        have h1 := (go_spec (D := Revised.viewIn q a' b' col i) (z := q i) hm
          ((InnerPoint.allOthers q col i).image Prod.fst) H'.left hT).2.2.2
        have h2 : cp (Revised.viewIn q a' b' col i) (q a') (q b') (q i) = u := by
          rw [← h1]; exact congrArg _ h'.symm
        have h3 := congrArg View.me (hch i)
        have h4 : cp (Revised.viewIn q a' b' col i) (q a') (q b') (q i) = refl s (pl m p a b i) := h3
        rw [← h2, h4]

include htw

omit htw in
/-- **An end with its heir place occupied** goes inside. -/
theorem heir_leaves (hC : ∀ i, OnC (unitOf p a b i)) (h2 : TwoColours col)
    (hsee : ∀ i j, i ≠ j → SeesOpaque p i j) (W : SemiWorld (pl m p a b) col a b)
    (A : ∀ i, ∃ s, (s = 1 ∨ s = -1) ∧ Rest col p s i) {j : Fin n} (hj : j ∈ body a b) {e : ℝ} (he : e = 1 ∨ e = -1)
    (h : pl m p a b j = heirPt (numV n m) e) : False := by
  obtain ⟨s, hs, hr⟩ := A (endI a b e)
  obtain ⟨ja, jb⟩ := mem_body.1 hj
  obtain ⟨a', b', hf, H', hu, hch⟩ := frame (col := col) hm H hp hs
  have hse : s * e = 1 ∨ s * e = -1 := Codes.sign_mul hs he
  have hC' : ∀ j, OnC (unitOf (fun j => flip s (p j)) a' b' j) := fun j => by
    rw [hu j]; have := hC j; unfold OnC InnerPoint.refl at *; rcases hs with rfl | rfl <;> simpa using this
  unfold Rest at hr
  rw [view_all hsee hs] at hr
  set c := endI a b e with hc
  have hce : (s * e = 1 ∧ c = b') ∨ (s * e = -1 ∧ c = a') := by
    rw [hc]; unfold endI
    rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases he with rfl | rfl <;> norm_num
  have hjc : j ≠ c := by rw [hc]; unfold endI; split_ifs <;> assumption
  have hn : (rv (pl m p a b) col s c).n = (numV n m).n := by rw [rv_n W hs, numV_n c.pos hm]
  have hL : Leaves3 (flip s (p a')) (flip s (p b')) (flip s (p c)) (InnerPoint.allOthers (fun j => flip s (p j)) col c)
      ((InnerPoint.allOthers (fun j => flip s (p j)) col c).image Prod.fst) (s * e) := by
    have hv := viewAt_all (col := col) (fun j => flip s (p j)) a' b' c
    refine ⟨H'.level, fun x hx h3 h4 => ?_, ?_, ?_⟩
    · obtain ⟨l, -, rfl⟩ := InnerPoint.mem_pos.1 hx
      exact ⟨(H'.below l (fun e => h3 (by rw [e])) fun e => h4 (by rw [e])).1, RevisedTwo.onCirc_of_onC H' (hC' l)⟩
    · have h5 := chart_k (Revised.viewIn (fun j => flip s (p j)) a' b' col c)
      rw [hch c, world_k W.toUnitWorld] at h5
      rw [hv, ← h5]; exact two_card h2
    · rw [hv, hch c]
      refine ⟨_, (rv_others W hs).2 ⟨j, hjc, ja, jb, rfl⟩, ?_⟩
      show refl s (pl m p a b j) = _
      rw [h]; unfold heirPt; rw [refl_polar', alpha_num hn]
  have hgo : ∀ S : Finset P, perform3 (viewAt (flip s (p a')) (flip s (p b')) (flip s (p c))
      (InnerPoint.allOthers (fun j => flip s (p j)) col c)) (flip s (p a')) (flip s (p b')) (flip s (p c)) S
      (.go ((chart (viewAt (flip s (p a')) (flip s (p b')) (flip s (p c))
        (InnerPoint.allOthers (fun j => flip s (p j)) col c))).grid (s * e) (freeIdx (chart (viewAt (flip s (p a'))
          (flip s (p b')) (flip s (p c)) (InnerPoint.allOthers (fun j => flip s (p j)) col c))) (s * e)))) ≠
      flip s (p c) := fun S h' => by
    obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart (viewAt (flip s (p a')) (flip s (p b')) (flip s (p c))
      (InnerPoint.allOthers (fun j => flip s (p j)) col c))) hm (s * e)
    have h1 := (go_spec (D := viewAt (flip s (p a')) (flip s (p b')) (flip s (p c))
      (InnerPoint.allOthers (fun j => flip s (p j)) col c)) (z := flip s (p c)) hm S H'.left
      (target_grid hm hse f1 f2.le)).2.1
    rw [h'] at h1
    rcases hce with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] at h1
    · exact absurd H'.level h1.ne'
    · exact lt_irrefl _ h1
  have hlev := H'.level
  rcases hce with ⟨he', hcb⟩ | ⟨he', hca⟩
  · rw [he'] at hL hgo
    rw [hcb] at hr hL hgo
    have hlt : ∀ l, l ≠ b' → flip s (p l) 0 < flip s (p b') 0 := fun l hl => StageInside.lt_right H' hl
    have hA := (InnerPoint.mem_pos (q := fun j => flip s (p j)) (col := col) (i := b')).2 ⟨a', H'.ne, rfl⟩
    have hR : RightTerm (flip s (p b')) ((InnerPoint.allOthers (fun j => flip s (p j)) col b').image Prod.fst) := by
      intro x hx; obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx; exact Or.inl (hlt l hl)
    have hLt : ¬ LeftTerm (flip s (p b')) ((InnerPoint.allOthers (fun j => flip s (p j)) col b').image Prod.fst) :=
      fun h => by
        have h1 := H'.left
        rcases h _ hA with h | h
        · exact lt_asymm h h1
        · exact h1.ne h.1
    have hE : leftEnd ((InnerPoint.allOthers (fun j => flip s (p j)) col b').image Prod.fst) = flip s (p a') := by
      refine InnerPoint.leftEnd_eq hA fun x hx hne => ?_
      obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx
      exact StageInside.left_lt H' fun e => hne (by rw [e])
    rw [rule3_hold (Or.inr hR) ⟨fun x hx => ?_, _, hA, hlev⟩, ite_eq_right hLt, hE] at hr
    · unfold endDest3 at hr; rw [ite_eq_left hL] at hr; exact hgo _ hr
    · obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx; exact (hlt l hl).ne
  · rw [he'] at hL hgo
    rw [hca] at hr hL hgo
    have hlt : ∀ l, l ≠ a' → flip s (p a') 0 < flip s (p l) 0 := fun l hl => StageInside.left_lt H' hl
    have hB := (InnerPoint.mem_pos (q := fun j => flip s (p j)) (col := col) (i := a')).2 ⟨b', H'.ne.symm, rfl⟩
    have hLt : LeftTerm (flip s (p a')) ((InnerPoint.allOthers (fun j => flip s (p j)) col a').image Prod.fst) := by
      intro x hx; obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx; exact Or.inl (hlt l hl)
    have hE : rightEnd ((InnerPoint.allOthers (fun j => flip s (p j)) col a').image Prod.fst) = flip s (p b') := by
      refine InnerPoint.rightEnd_eq hB fun x hx hne => ?_
      obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx
      exact StageInside.lt_right H' fun e => hne (by rw [e])
    rw [rule3_hold (Or.inl hLt) ⟨fun x hx => ?_, _, hB, hlev.symm⟩, ite_eq_left hLt, hE] at hr
    · unfold endDest3 at hr; rw [ite_eq_left hL] at hr; exact hgo _ hr
    · obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx; exact (hlt l hl).ne'

/-- **With two colours and all robots on the semicircle, somebody moves** (stages 3 to 5). -/
theorem circle_moves (hC : ∀ i, OnC (unitOf p a b i)) (h2 : TwoColours col)
    (A : ∀ i, ∃ s, (s = 1 ∨ s = -1) ∧ Rest col p s i) : False := by
  have hsee : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j hij => Circle.sees ⟨a, b, H, hC⟩ hp hij
  have U := pl_world hm H hp htw
  have W : SemiWorld (pl m p a b) col a b := ⟨U, fun i => by
    by_cases ha : i = a
    · rw [ha, U.left]; norm_num [OnC, endL]
    by_cases hb : i = b
    · rw [hb, U.right]; norm_num [OnC, endR]
    exact (bend_onC hm ((unit_neg H.left).2 (H.below i ha hb).1)).2 (hC i)⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ body a b := by
    by_cases hab : col a = col b
    · obtain ⟨j, h, -⟩ := other_mid htw h2 hab a; exact ⟨j, h⟩
    · obtain ⟨j, h, -⟩ := other_diff htw hab a; exact ⟨j, h⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = rv (pl m p a b) col 1 i0 := ⟨_, rfl⟩
  have hRn : R.n = n := by rw [hRd]; exact rv_n W (Or.inl rfl) i0
  have hRk : R.k = (Finset.univ.image col).card := by rw [hRd]; exact world_k U _ _
  have hk := two_card h2
  have hRr : col a = col b → ∀ c, R.rank c = Codes.number col (col a) c := fun hab c => by
    rw [hRd]; exact Codes.rank_eq U hab (Or.inl rfl) (mem_body.1 hi0).1 (mem_body.1 hi0).2 c
  have hI : ∀ i ∈ body a b, ∃ s, (s = 1 ∨ s = -1) ∧ ∃ g : Prop, Fr R (pl m p a b) col (body a b) a b
      (rv (pl m p a b) col s i) s i ∧ g ∧ (act3 (rv (pl m p a b) col s i) g = .stay ∨
        act3 (rv (pl m p a b) col s i) g = .go (refl s (pl m p a b i))) := by
    intro i hi
    obtain ⟨s, hs, hr⟩ := A i
    obtain ⟨g, hg, h⟩ := circ_idle hm H hp W hC hsee hs hi hr
    refine ⟨s, hs, g, ⟨hs, ?_, ?_, ?_, fun hab c => ?_⟩, hg, h⟩
    · rcases hs with rfl | rfl
      · exact ⟨a, b, Or.inl ⟨rfl, rfl, rfl⟩, rv_reads W (Or.inl ⟨rfl, rfl, rfl⟩) hi⟩
      · exact ⟨b, a, Or.inr ⟨rfl, rfl, rfl⟩, rv_reads W (Or.inr ⟨rfl, rfl, rfl⟩) hi⟩
    · rw [rv_n W hs, hRn]
    · rw [hRk]; exact world_k U _ _
    · rw [hRr hab]; exact Codes.rank_eq U hab hs (mem_body.1 hi).1 (mem_body.1 hi).2 c
  have hnv : (numV n m).n = R.n := by rw [hRn, numV_n a.pos hm]
  by_cases hh : HeirB R (pl m p a b) (body a b)
  · obtain ⟨j, hj, h⟩ := hh
    rw [heir_snd] at h
    obtain ⟨e, he, h⟩ := eq_polar (W.onC j) h
    exact heir_leaves hm H hp hC h2 hsee W A hj he (by rw [h]; unfold heirPt; rw [alpha_num hnv])
  by_cases hG : GridB R (pl m p a b) (body a b)
  · refine Wd.not_idle (R := R) (w := pl m p a b) (col := col) (B := body a b) (a := a) (b := b)
      ⟨hm, fun j _ => W.onC j, fun j _ j' _ h => U.inj h, hG, hRk ▸ hk, fun hab => other_diff htw hab,
        fun hab l => ?_, fun hab => ?_⟩ fun i hi => ?_
    · obtain ⟨j, h1, h2, -⟩ := other_mid htw h2 hab l; exact ⟨j, h1, h2⟩
    · obtain ⟨j, h1, -, h3⟩ := other_mid htw h2 hab a
      exact ⟨j, h1, by rw [hRr hab, hRk]; exact number_low h3⟩
    · obtain ⟨s, -, g, F, hg, h⟩ := hI i hi
      exact ⟨_, s, g, F, hg, h⟩
  · -- stage 3
    have hnI : n < R.I := by
      have h3 : 0 < n := a.pos
      unfold View.I; rw [hRn]; nlinarith
    have hg : ∀ r r', r < r' → r' ≤ n → (R.grid 1 r').2 < (R.grid 1 r).2 := fun r r' h h' =>
      grid_lt hm 1 1 h (h'.trans hnI.le)
    have hg1 : ∀ r ≤ n, -1 < (R.grid 1 r).2 := fun r h => by
      have h3 := grid_lt (D := R) hm 1 1 (h.trans_lt hnI) le_rfl
      rw [grid_snd, I_alpha hm, Real.sin_pi_div_two] at h3; exact h3
    by_cases hT : ∃ i ∈ body a b, ¬ AtT (body a b) (fun j => side (pl m p a b j)) (fun j => (pl m p a b j).2)
        (fun r => (R.grid 1 r).2) i
    · obtain ⟨i, hi, hiT, hfree⟩ := exists_free hg hg1 (semi_of W) hT
      obtain ⟨s, hs, g, F, -, h⟩ := hI i hi
      have hnG : ¬ (rv (pl m p a b) col s i).GridOK := fun h => hG (F.gridB.1 (by
        obtain ⟨a', b', -, H⟩ := F.rd; exact H.gridOK.1 h))
      have hnH : ¬ HeirIn (rv (pl m p a b) col s i) := by
        have e : ∀ e : ℝ, (heirPt (rv (pl m p a b) col s i) e).2 = (heirPt R 1).2 := fun e => by
          rw [heir_snd, heir_snd, alpha_num F.hn]
        rintro ⟨e', -, h | ⟨o, ho, h⟩⟩
        · exact hh ⟨i, hi, (congrArg Prod.snd h).trans (e _)⟩
        · obtain ⟨j, -, j2, j3, rfl⟩ := (rv_others W hs).1 ho
          exact hh ⟨j, mem_body.2 ⟨j2, j3⟩, (congrArg Prod.snd h).trans (e _)⟩
      obtain ⟨e, he, h3, ⟨h4, -⟩ | ⟨-, h4⟩⟩ := pack_rv W hs hRn (mem_body.1 hi).1 (mem_body.1 hi).2
      · exact hfree e he h3 h4
      · unfold act3 at h
        rw [ite_eq_right (not_le.2 (by rw [world_k U]; exact hk)), ite_eq_right hnH, ite_eq_left hnG, h4,
          ite_eq_right fun h => absurd h.1 (by simp)] at h
        rcases h with h | h
        · exact absurd h (by simp)
        injection h with h
        have h := InnerPoint.refl_inj hs h
        have hr := (rk_le (S := fun j => side (pl m p a b j)) (y := fun j => (pl m p a b j).2) hi e).trans_lt hnI
        have h5 : side (pl m p a b i) = e := by rw [← h]; exact side_grid he hr
        refine hiT ⟨by simp only [h5]; exact pm_ne he, ?_⟩
        simp only [h5]
        rw [← congrArg Prod.snd h, grid_snd, grid_snd]
    · push Not at hT
      have key : ∀ j ∈ body a b, 0 < R.idx (pl m p a b j) := fun j hj => by
        have h4 := (rk_le (S := fun j => side (pl m p a b j)) (y := fun j => (pl m p a b j).2) hj
          (side (pl m p a b j))).trans_lt hnI
        have h5 := (hT j hj).2
        simp only at h5
        rw [idx_eq (D := R) (Nat.succ_pos _) h4 (by rw [h5, grid_snd]; rfl)]
        exact Nat.succ_pos _
      exact hG ⟨fun j hj _ _ _ hA => absurd (idx_of_arc hA) (key j hj).ne', fun j hj => Or.inr (key j hj)⟩

end Frame

/-! ## Somebody inside, and everybody in sight -/

section Inside

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b i : Fin n} {s : ℝ}

section Num

variable {D D' : View m} (hn : D.n = D'.n) (hk : D.k = D'.k)
include hn

theorem sect_num (x : ℕ) : D.sect x = D'.sect x := by unfold View.sect; rw [hn]

include hk

theorem slot_num (x : ℕ) : D.Slot x ↔ D'.Slot x := by
  unfold View.Slot View.mark View.Plain View.off; rw [I_num hn, hn, hk]

end Num

/-- **Robot `j` is on a final place** of the end phase: on a slot of its sector, or on its own semicircle. -/
def Good (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a j : Fin n) : Prop :=
  (OnC (w j) ∧ ¬ R.Arc (w j) ∧ 0 < R.idx (w j) ∧ R.Slot (R.idx (w j)) ∧
      R.sect (R.idx (w j)) = Codes.number col (col a) (col j)) ∨
    (¬ OnC (w j) ∧ Codes.number col (col a) (col j) < R.k ∧
      (w j).1 ^ 2 + (w j).2 ^ 2 = ((Codes.number col (col a) (col j) : ℝ) / R.k) ^ 2)

/-- General position of all robots, in the plane. -/
def Ap (p : Config n) (a b : Fin n) : Prop :=
  ∀ x y, ¬ OnC (unitOf p a b x) → y ≠ x → (unitOf p a b y).1 ≠ (unitOf p a b x).1 ∧
    ∀ y', y' ≠ x → y ≠ y' → ¬ Coll (unitOf p a b x) (unitOf p a b y) (unitOf p a b y')

theorem onC_frame (hs : s = 1 ∨ s = -1) (z : ℝ × ℝ) : OnC (refl s z) ↔ OnC z := by
  unfold OnC InnerPoint.refl; rcases hs with rfl | rfl <;> simp

theorem coll_frame (hs : s = 1 ∨ s = -1) (x y z : ℝ × ℝ) : Coll (refl s x) (refl s y) (refl s z) ↔ Coll x y z := by
  unfold Coll InnerPoint.refl
  rcases hs with rfl | rfl
  · simp
  · simp only; constructor <;> intro h <;> linarith

theorem apart_iff (hs : s = 1 ∨ s = -1) {a' b' : Fin n} (H : Diam p a b) (hp : Function.Injective p)
    (hu : ∀ j, unitOf (fun j => flip s (p j)) a' b' j = refl s (unitOf p a b j)) (i : Fin n) :
    Apart3 (Revised.viewIn (fun j => flip s (p j)) a' b' col i) ↔ Ap p a b := by
  have hmem : ∀ z, z ∈ insert (Revised.viewIn (fun j => flip s (p j)) a' b' col i).me
      ((Revised.viewIn (fun j => flip s (p j)) a' b' col i).seen.image Prod.fst) ↔
      ∃ x, z = refl s (unitOf p a b x) := by
    intro z
    simp only [Revised.viewIn, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hu]
    constructor
    · rintro (h | ⟨_, ⟨j, -, rfl⟩, rfl⟩)
      · exact ⟨i, h⟩
      · exact ⟨j, rfl⟩
    · rintro ⟨x, rfl⟩
      by_cases e : x = i
      · exact Or.inl (by rw [e])
      · exact Or.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩
  have hinj : ∀ x y, refl s (unitOf p a b x) = refl s (unitOf p a b y) → x = y := fun x y h =>
    hp (InnerPoint.unit_inj H (InnerPoint.refl_inj hs h))
  have hs0 : s ≠ 0 := pm_ne hs
  constructor
  · intro h x y hx hyx
    obtain ⟨h1, h2⟩ := h _ ((hmem _).2 ⟨x, rfl⟩) (fun h => hx ((onC_frame hs _).1 h)) _ ((hmem _).2 ⟨y, rfl⟩)
      fun e => hyx (hinj _ _ e)
    refine ⟨fun e => h1 (by simp only [InnerPoint.refl, e]), fun y' h3 h4 h5 => ?_⟩
    exact h2 _ ((hmem _).2 ⟨y', rfl⟩) (fun e => h3 (hinj _ _ e)) (fun e => h4 (hinj _ _ e)) ((coll_frame hs _ _ _).2 h5)
  · intro h z hz hzC y hy hyz
    obtain ⟨x, rfl⟩ := (hmem _).1 hz
    obtain ⟨y, rfl⟩ := (hmem _).1 hy
    obtain ⟨h1, h2⟩ := h x y (fun h => hzC ((onC_frame hs _).2 h)) fun e => hyz (by rw [e])
    refine ⟨fun e => h1 (mul_left_cancel₀ hs0 e), fun y' hy' h3 h4 h5 => ?_⟩
    obtain ⟨y', rfl⟩ := (hmem _).1 hy'
    exact h2 y' (fun e => h3 (by rw [e])) (fun e => h4 (by rw [e])) ((coll_frame hs _ _ _).1 h5)

/-- **A legal view puts a robot of the semicircle at a rational multiple of `π`.** -/
theorem legit_rat (hm : 0 < m) {D : View m} {g : Prop} (h : Legit3 (chart D) g) (hme : ¬ OnC D.me) (hme2 : D.me.2 < 0)
    {z : ℝ × ℝ} {c : Fin m} (hz : (z, c) ∈ D.seen) (hC : OnC z) (h2 : z.2 < 0) :
    ∃ q : ℚ, z.2 = -Real.sin (q * Real.pi) := by
  have hme' : ¬ OnC (chart D).me := fun h => hme ((bend_onC hm hme2).1 h)
  have hna : ¬ ((chart D).Arc (chart D).me ∨ (chart D).arcs.Nonempty) := fun h' => by
    have := h.2.2.2; rw [ite_eq_left h'] at this; exact hme' this.2.1
  have hs : (bend (unwarp D) z, c) ∈ (chart D).seen := Finset.mem_image.2 ⟨_, hz, rfl⟩
  have hl := bend_low (D := D) hm hC h2
  have ho : (bend (unwarp D) z, c) ∈ (chart D).others := by
    refine Finset.mem_filter.2 ⟨hs, fun e => ?_, fun e => ?_⟩ <;>
      (have := hl.2; simp only at e; rw [e] at this; exact lt_irrefl _ this)
  have hA : ¬ (chart D).Arc (bend (unwarp D) z) := fun hA => hna (Or.inr ⟨_, Finset.mem_filter.2 ⟨ho, hA⟩⟩)
  have hx := h.1.1.2.1 _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ho, hA⟩, hl.1⟩)
  obtain ⟨i1, i2⟩ := idx_spec hx
  obtain ⟨e, he, h3⟩ := eq_polar hl.1 i2
  have hT : Target ((chart D).grid e ((chart D).idx (bend (unwarp D) z))) := target_grid hm he hx i1.le
  obtain ⟨⟨e', -, q, -, -, h4⟩, -⟩ := target_bend (D := D) hm hT
  have h5 : (chart D).grid e ((chart D).idx (bend (unwarp D) z)) = bend (unwarp D) z := h3.symm
  rw [h5, bend_back hm] at h4
  exact ⟨q, by rw [h4]; simp [polar]⟩

/-! ### Legal views and final places -/

section Legal

variable {w : Fin n → ℝ × ℝ} (U : InnerPoint.UnitWorld w col a b) {R : View m} (hRn : R.n = n)
  (hRk : R.k = (Finset.univ.image col).card) (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b)
include U hRn hRk hs hi

omit hRn hRk hi in
theorem w_others {o : (ℝ × ℝ) × Fin m} : o ∈ (rv w col s i).others ↔
    ∃ j ∈ body a b, j ≠ i ∧ o = (refl s (w j), col j) := by
  refine (InnerPoint.mem_others U hs).trans ⟨?_, ?_⟩
  · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, mem_body.2 ⟨h2, h3⟩, h1, h4⟩
  · rintro ⟨j, h2, h1, h4⟩; exact ⟨j, h1, (mem_body.1 h2).1, (mem_body.1 h2).2, h4⟩

theorem legit_good (hin : ∃ u ∈ body a b, ¬ OnC (w u)) {g : Prop} (h : Legit3 (rv w col s i) g) :
    col a = col b ∧ ∀ j ∈ body a b, j ≠ i → Good R w col a j := by
  have hn : (rv w col s i).n = R.n := (show (rv w col s i).n = n from InnerPoint.viewIn_n U hs i).trans hRn.symm
  have hk : (rv w col s i).k = R.k := (world_k U s i).trans hRk.symm
  have hab : col a = col b := (Codes.sameEnds_iff U hs (mem_body.1 hi).1 (mem_body.1 hi).2).1 h.1.2.1
  have hr : ∀ c, (rv w col s i).rank c = Codes.number col (col a) c :=
    Codes.rank_eq U hab hs (mem_body.1 hi).1 (mem_body.1 hi).2
  have hna : ¬ ((rv w col s i).Arc (rv w col s i).me ∨ (rv w col s i).arcs.Nonempty) := fun h' => by
    have h3 := h.2.2.2
    rw [ite_eq_left h'] at h3
    obtain ⟨u, hu, huC⟩ := hin
    by_cases e : u = i
    · subst e; exact huC ((onC_frame hs _).1 h3.2.1)
    · have hC : ¬ OnC (refl s (w u)) := fun h => huC ((onC_frame hs _).1 h)
      have : (refl s (w u), col u) ∈ (rv w col s i).inner := Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨(w_others U hs).2 ⟨u, hu, e, rfl⟩, fun h => hC h.1⟩, hC⟩
      rw [h3.1] at this; exact Finset.notMem_empty _ this
  refine ⟨hab, fun j hj hji => ?_⟩
  have ho := (w_others U hs).2 ⟨j, hj, hji, rfl⟩
  have hA : ¬ (rv w col s i).Arc (refl s (w j)) := fun h => hna (Or.inr ⟨_, Finset.mem_filter.2 ⟨ho, h⟩⟩)
  have hrest : (refl s (w j), col j) ∈ (rv w col s i).rest := Finset.mem_filter.2 ⟨ho, hA⟩
  by_cases hC : OnC (w j)
  · have hW : (refl s (w j), col j) ∈ (rv w col s i).onW := Finset.mem_filter.2 ⟨hrest, (onC_frame hs _).2 hC⟩
    have h1 := h.1.1.2.1 _ hW
    have h2 := h.1.2.2.1 _ hW
    unfold View.Sorted at h2
    simp only [idx_refl, hr] at h1 h2
    rw [arc_refl hs, arc_num hn] at hA
    rw [idx_num hn] at h1 h2
    rw [slot_num hn hk, sect_num hn] at h2
    exact Or.inl ⟨hC, hA, h1, h2.1, h2.2⟩
  · have h2 := h.1.2.2.2 _ (Finset.mem_filter.2 ⟨hrest, fun h => hC ((onC_frame hs _).1 h)⟩)
    unfold View.Settled at h2
    simp only [hr, hk] at h2
    refine Or.inr ⟨hC, h2.1, ?_⟩
    rw [← h2.2]; unfold InnerPoint.refl
    rcases hs with rfl | rfl <;> simp

theorem good_legit (hin : ∃ u ∈ body a b, ¬ OnC (w u)) (hab : col a = col b)
    (hG : ∀ j ∈ body a b, Good R w col a j) {g : Prop} (hg : g) : Legit3 (rv w col s i) g := by
  have hn : (rv w col s i).n = R.n := (show (rv w col s i).n = n from InnerPoint.viewIn_n U hs i).trans hRn.symm
  have hk : (rv w col s i).k = R.k := (world_k U s i).trans hRk.symm
  have hr : ∀ c, (rv w col s i).rank c = Codes.number col (col a) c :=
    Codes.rank_eq U hab hs (mem_body.1 hi).1 (mem_body.1 hi).2
  have hA : ∀ j ∈ body a b, ¬ (rv w col s i).Arc (refl s (w j)) := fun j hj h => by
    rw [arc_refl hs, arc_num hn] at h
    rcases hG j hj with h1 | h1
    · exact h1.2.1 h
    · exact h1.1 h.1
  have hme : (rv w col s i).me = refl s (w i) := rfl
  have harcs : (rv w col s i).arcs = ∅ := Finset.eq_empty_of_forall_notMem fun o ho => by
    obtain ⟨ho, h⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, -, rfl⟩ := (w_others U hs).1 ho
    exact hA j hj h
  have hW : ∀ o ∈ (rv w col s i).onW, 0 < (rv w col s i).idx o.1 ∧ (rv w col s i).Sorted o := fun o ho => by
    obtain ⟨ho, hC⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, -, rfl⟩ := (w_others U hs).1 (Finset.mem_filter.1 ho).1
    unfold View.Sorted
    simp only [idx_refl, hr]
    rw [idx_num hn, slot_num hn hk, sect_num hn]
    rcases hG j hj with h1 | h1
    · exact ⟨h1.2.2.1, h1.2.2.2⟩
    · exact absurd ((onC_frame hs _).1 hC) h1.1
  have hOO : (rv w col s i).OthersOK := by
    refine ⟨⟨Or.inr ⟨hA i hi, Or.inl (by rw [harcs]; simp)⟩, fun o ho => (hW o ho).1, fun h _ => ?_⟩,
      (Codes.sameEnds_iff U hs (mem_body.1 hi).1 (mem_body.1 hi).2).2 hab, fun o ho => (hW o ho).2, fun o ho => ?_⟩
    · rw [hme, idx_refl, idx_num hn]
      rcases hG i hi with h1 | h1
      · exact h1.2.2.1
      · exact absurd ((onC_frame hs _).1 h) h1.1
    · obtain ⟨ho, hC⟩ := Finset.mem_filter.1 ho
      obtain ⟨j, hj, -, rfl⟩ := (w_others U hs).1 (Finset.mem_filter.1 ho).1
      unfold View.Settled
      simp only [hr, hk]
      rcases hG j hj with h1 | h1
      · exact absurd ((onC_frame hs _).2 h1.1) hC
      · refine ⟨h1.2.1, ?_⟩
        rw [← h1.2.2]; unfold InnerPoint.refl
        rcases hs with rfl | rfl <;> simp
  refine ⟨hOO, ?_, hg, ?_⟩
  · rcases hG i hi with h1 | h1
    · refine Or.inr (Or.inl ⟨(onC_frame hs _).2 h1.1, ?_⟩)
      rw [hme, idx_refl, idx_num hn, slot_num hn hk]; exact h1.2.2.2.1
    · refine Or.inr (Or.inr ⟨fun h => h1.1 ((onC_frame hs _).1 h), _, (Codes.number_le (col a) i).1, hk ▸ h1.2.1, ?_⟩)
      rw [hk, ← h1.2.2, hme]; unfold InnerPoint.refl
      rcases hs with rfl | rfl <;> simp
  · rw [ite_eq_right]
    · obtain ⟨u, hu, huC⟩ := hin
      have hC : ¬ OnC (refl s (w u)) := fun h => huC ((onC_frame hs _).1 h)
      by_cases e : u = i
      · subst e; exact Or.inr (Or.inl hC)
      · exact Or.inl ⟨_, Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨(w_others U hs).2 ⟨u, hu, e, rfl⟩, hA u hu⟩, hC⟩⟩
    · rintro (h | h)
      · exact hA i hi h
      · rw [harcs] at h; exact Finset.not_nonempty_empty h

omit hRn hRk hi in
/-- In a legal view of the end phase a robot of the semicircle dives or stays. -/
theorem act_inside (h2 : TwoColours col) (hin : ∃ u ∈ body a b, ¬ OnC (w u)) (hC : OnC (w i)) {g : Prop}
    (h : Legit3 (rv w col s i) g) : act3 (rv w col s i) g = goIn3 (rv w col s i) := by
  have hna : ¬ ((rv w col s i).Arc (rv w col s i).me ∨ (rv w col s i).arcs.Nonempty) := fun h' => by
    have h3 := h.2.2.2
    rw [ite_eq_left h'] at h3
    obtain ⟨u, hu, huC⟩ := hin
    have hC' : ¬ OnC (refl s (w u)) := fun h => huC ((onC_frame hs _).1 h)
    have e : u ≠ i := fun e => huC (e ▸ hC)
    have : (refl s (w u), col u) ∈ (rv w col s i).inner := Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(w_others U hs).2 ⟨u, hu, e, rfl⟩, fun h => hC' h.1⟩, hC'⟩
    rw [h3.1] at this; exact Finset.notMem_empty _ this
  have hm : 0 < m := Fin.pos (col i)
  rw [act3_grid hm (by rw [world_k U]; exact two_card h2) h.1.1, ite_eq_right fun h => hna (Or.inl h),
    ite_eq_right fun h => hna (Or.inr h)]
  unfold unled3; rw [ite_eq_left h]

end Legal

/-! ### The rule with everybody in sight -/

section Rule

variable (H : Diam p a b) (hp : Function.Injective p)
include H

theorem mid_all (ha : i ≠ a) (hb : i ≠ b) : rule3 (p i) (InnerPoint.allOthers p col i) =
    midRule3 (p a) (p b) (p i) (InnerPoint.allOthers p col i) ((InnerPoint.allOthers p col i).image Prod.fst) := by
  have hbt := H.between ha hb
  have hA := (InnerPoint.mem_pos (q := p) (col := col) (i := i)).2 ⟨a, ha.symm, rfl⟩
  have hB := (InnerPoint.mem_pos (q := p) (col := col) (i := i)).2 ⟨b, hb.symm, rfl⟩
  have h1 : ¬ (LeftTerm (p i) ((InnerPoint.allOthers p col i).image Prod.fst) ∨
      RightTerm (p i) ((InnerPoint.allOthers p col i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h _ hA with h | h
      · exact lt_asymm hbt.1 h
      · exact hbt.1.ne h.1
    · rcases h _ hB with h | h
      · exact lt_asymm hbt.2 h
      · exact hbt.2.ne' h.1
  unfold rule3
  simp only
  rw [ite_eq_right h1, (InnerPoint.ends H ha hb).1, (InnerPoint.ends H ha hb).2]

theorem clean_all (i : Fin n) : Clean (p a) (p b) ((InnerPoint.allOthers p col i).image Prod.fst) := by
  constructor
  · rintro x ⟨hx, h3, h4, h5⟩
    obtain ⟨j, -, rfl⟩ := InnerPoint.mem_pos.1 hx
    exact not_lt.2 h5 (H.below j (fun e => h3 (by rw [e])) fun e => h4 (by rw [e])).1
  · rintro x ⟨hx, h3, h4, -⟩
    obtain ⟨j, -, rfl⟩ := InnerPoint.mem_pos.1 hx
    exact (H.below j (fun e => h3 (by rw [e])) fun e => h4 (by rw [e])).2

theorem circle_all (ha : i ≠ a) (hb : i ≠ b) (hC : OnCirc (p a) (p b) (p i)) :
    rule3 (p i) (InnerPoint.allOthers p col i) = circleRule3 (p a) (p b) (p i) (InnerPoint.allOthers p col i)
      ((InnerPoint.allOthers p col i).image Prod.fst) := by
  have hbl := (H.below i ha hb).1
  rw [mid_all H ha hb]
  unfold midRule3
  rw [ite_eq_right (not_not.2 ⟨H.level, H.left⟩), ite_eq_right hbl.ne, ite_eq_right (not_lt.2 hbl.le), ite_eq_left hC]

include hp

omit H in
theorem own_all (i : Fin n) : p i ∉ (InnerPoint.allOthers p col i).image Prod.fst := fun h => by
  obtain ⟨j, h1, h2⟩ := InnerPoint.mem_pos.1 h; exact h1 (hp h2)

theorem loose_all (ha : i ≠ a) (hb : i ≠ b) (hC : ¬ OnCirc (p a) (p b) (p i))
    (h : rule3 (p i) (InnerPoint.allOthers p col i) = p i) :
    1 < (Revised.viewIn p a b col i).k ∧ LegalAt (p a) (p b) (p i) (InnerPoint.allOthers p col i) := by
  by_contra hN
  have h1 := loose_moves (InnerPoint.allOthers p col i) ⟨_, (InnerPoint.mem_pos (col := col)).2 ⟨a, ha.symm, rfl⟩⟩
    (own_all (col := col) hp i) H.level H.left (H.below i ha hb).1 hC fun h => hN (by rw [viewAt_all] at h; exact h.2.2)
  rw [← mid_all H ha hb, h] at h1
  exact lt_irrefl _ h1

theorem circ_all (ha : i ≠ a) (hb : i ≠ b) (hC : OnCirc (p a) (p b) (p i)) {u : Fin n} (hua : u ≠ a) (hub : u ≠ b)
    (hu : ¬ OnCirc (p a) (p b) (p u)) (hr : RatAngle (Revised.viewIn p a b col i))
    (h : rule3 (p i) (InnerPoint.allOthers p col i) = p i) :
    LegalAt (p a) (p b) (p i) (InnerPoint.allOthers p col i) ∧
      perform3 (Revised.viewIn p a b col i) (p a) (p b) (p i) ((InnerPoint.allOthers p col i).image Prod.fst)
        (act3 (chart (Revised.viewIn p a b col i)) (Apart3 (Revised.viewIn p a b col i))) = p i := by
  have hui : u ≠ i := fun e => hu (e ▸ hC)
  have hcl := clean_all (col := col) H i
  have hL : ∃ q, Loose (p a) (p b) ((InnerPoint.allOthers p col i).image Prod.fst) q :=
    ⟨p u, InnerPoint.mem_pos.2 ⟨u, hui, rfl⟩, hp.ne hua, hp.ne hub, (H.below u hua hub).1, hu⟩
  rw [circle_all H ha hb hC] at h
  unfold circleRule3 at h
  rw [viewAt_all] at h
  by_cases hl : LegalAt (p a) (p b) (p i) (InnerPoint.allOthers p col i)
  · rw [ite_eq_left ⟨hcl.1, Or.inr ⟨hcl, hl⟩⟩] at h
    exact ⟨hl, h⟩
  · exfalso
    rw [ite_eq_right (by rintro ⟨-, h | h⟩; exacts [hL.elim h, hl h.2]), ite_eq_left (Or.inr hr)] at h
    have h1 := (slide_up H.left (InnerPoint.mem_pos.2 ⟨a, ha.symm, rfl⟩) (InnerPoint.mem_pos.2 ⟨b, hb.symm, rfl⟩)
      (own_all (col := col) hp i) hC (H.below i ha hb).1).1
    exact absurd (congrArg (fun x : P => x 1) h) h1.ne'

end Rule

/-- The final configuration of Definition 1 (p. 4). -/
theorem semicircles (H : Diam p a b) (hab : col a = col b)
    (h : ∀ j ∈ body a b, (OnC (unitOf p a b j) ∧ col j = col a) ∨ (unitOf p a b j).1 ^ 2 + (unitOf p a b j).2 ^ 2 =
      ((Codes.number col (col a) (col j) : ℝ) / (Finset.univ.image col).card) ^ 2) : SemicirclesAt col p := by
  have hR := H.radius_pos
  have hK : 0 < (Finset.univ.image col).card :=
    (Codes.number_le (col := col) (col a) a).1.trans (Codes.number_le (col := col) (col a) a).2
  have hK' : (0 : ℝ) < (Finset.univ.image col).card := by exact_mod_cast hK
  refine ⟨!₂[midX (p a) (p b), p a 1], radius (p a) (p b) / (Finset.univ.image col).card, false,
    Codes.number col (col a), by positivity, ?_, fun i => ?_⟩
  · have hinj : Set.InjOn (Codes.number col (col a)) (PresentColours col : Set (Fin m)) := by
      intro c hc c' hc' h
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc')
      exact Codes.number_inj a x y h
    refine ⟨hinj, Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_Icc.2 (Codes.number_le (col a) y)
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  · have key : ∀ r : ℝ, 0 ≤ r → (p i 0 - midX (p a) (p b)) ^ 2 + (p i 1 - p a 1) ^ 2 = r ^ 2 →
        dist (p i) !₂[midX (p a) (p b), p a 1] = r := fun r hr h => by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      show √((p i 0 - midX (p a) (p b)) ^ 2 + (p i 1 - p a 1) ^ 2) = r
      rw [h, Real.sqrt_sq hr]
    have he : (Codes.number col (col a) (col a) : ℝ) * (radius (p a) (p b) / (Finset.univ.image col).card) =
        radius (p a) (p b) := by
      rw [number_top]; field_simp
    obtain ⟨ca, cb⟩ := circ_ends (q := p) H.level
    by_cases ha : i = a
    · subst ha
      exact ⟨by rw [he]; exact key _ hR.le ca, le_refl (p i 1)⟩
    by_cases hb : i = b
    · subst hb
      exact ⟨by rw [← hab, he]; exact key _ hR.le cb, show p i 1 ≤ p a 1 from H.level.ge⟩
    refine ⟨?_, show p i 1 ≤ p a 1 from (H.below i ha hb).1.le⟩
    rcases h i (mem_body.2 ⟨ha, hb⟩) with ⟨h1, h2⟩ | h1
    · rw [h2, he]; exact key _ hR.le ((unit_onC H.left).1 h1)
    · refine key _ (by positivity) ?_
      have e : (p i 0 - midX (p a) (p b)) ^ 2 + (p i 1 - p a 1) ^ 2 =
          radius (p a) (p b) ^ 2 * ((unitOf p a b i).1 ^ 2 + (unitOf p a b i).2 ^ 2) := by
        unfold unitOf Program.unit; simp only; field_simp
      rw [e, h1]; ring

/-- **Somebody inside, everybody in sight**: if every robot keeps its place in some frame, the state is final. -/
theorem inside_done (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p) (htw : Twice col)
    (hsee : ∀ i j, i ≠ j → SeesOpaque p i j) (hin : ∃ u ∈ body a b, ¬ OnC (unitOf p a b u))
    (A : ∀ i, ∃ s, (s = 1 ∨ s = -1) ∧ Rest col p s i) : Done revStep3 n m col p := by
  have U := pl_world hm H hp htw
  have hneg : ∀ j ∈ body a b, (unitOf p a b j).2 < 0 := fun j hj =>
    (unit_neg H.left).2 (H.below j (mem_body.1 hj).1 (mem_body.1 hj).2).1
  have hpC : ∀ j ∈ body a b, (OnC (pl m p a b j) ↔ OnC (unitOf p a b j)) := fun j hj => bend_onC hm (hneg j hj)
  have hin' : ∃ u ∈ body a b, ¬ OnC (pl m p a b u) := by
    obtain ⟨u, hu, h⟩ := hin; exact ⟨u, hu, fun h' => h ((hpC u hu).1 h')⟩
  -- the ends in a frame are the ends
  have fr : ∀ {s : ℝ} {a' b' : Fin n}, InFr s a b a' b' → ∀ j ∈ body a b, j ≠ a' ∧ j ≠ b' := by
    rintro s a' b' (⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩) j hj
    · exact mem_body.1 hj
    · exact (mem_body.1 hj).symm
  -- a robot inside has a legal view
  have hLoose : ∀ i ∈ body a b, ¬ OnC (unitOf p a b i) → TwoColours col ∧ ∃ s, (s = 1 ∨ s = -1) ∧
      Legit3 (rv (pl m p a b) col s i) (Ap p a b) := by
    intro i hi hC
    obtain ⟨s, hs, h⟩ := A i
    obtain ⟨a', b', hf, H', hu, hch⟩ := frame (col := col) hm H hp hs
    have hq : Function.Injective fun j => flip s (p j) := (Distinct.flip_injective hs).comp hp
    unfold Rest at h
    rw [view_all hsee hs] at h
    have hC' : ¬ OnCirc (flip s (p a')) (flip s (p b')) (flip s (p i)) := fun h => hC (by
      have := (unit_onC H'.left).2 h
      exact (onC_frame hs _).1 ((hu i) ▸ this))
    obtain ⟨h1, h2⟩ := loose_all H' hq (fr hf i hi).1 (fr hf i hi).2 hC' h
    constructor
    · have h5 := chart_k (Revised.viewIn (fun j => flip s (p j)) a' b' col i)
      rw [hch i, world_k U] at h5
      rw [← h5] at h1
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h1
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨x, y, hxy⟩
    · refine ⟨s, hs, ?_⟩
      unfold LegalAt at h2
      rw [viewAt_all (fun j => flip s (p j)) a' b' i, hch i, propext (apart_iff hs H hp hu i)] at h2
      exact h2
  obtain ⟨u, hu, huC⟩ := hin
  obtain ⟨h2, su, hsu, hLu⟩ := hLoose u hu huC
  obtain ⟨R, hRd⟩ : ∃ R, R = rv (pl m p a b) col 1 u := ⟨_, rfl⟩
  have hRn : R.n = n := by rw [hRd]; exact InnerPoint.viewIn_n U (Or.inl rfl) u
  have hRk : R.k = (Finset.univ.image col).card := by rw [hRd]; exact world_k U _ _
  have hAp : Ap p a b := hLu.2.2.1
  have hab := (legit_good U hRn hRk hsu hu hin' hLu).1
  -- a robot of the semicircle is at a rational multiple of `π`
  have hrat : ∀ i ∈ body a b, OnC (unitOf p a b i) → ∃ q : ℚ, (unitOf p a b i).2 = -Real.sin (q * Real.pi) := by
    intro i hi hC
    obtain ⟨a', b', hf, H', hun, hch⟩ := frame (col := col) hm H hp hsu
    rw [← hch u] at hLu
    have hmem : (refl su (unitOf p a b i), col i) ∈ (Revised.viewIn (fun j => flip su (p j)) a' b' col u).seen :=
      Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => huC (e ▸ hC)⟩, by rw [hun i]⟩
    have hme : (Revised.viewIn (fun j => flip su (p j)) a' b' col u).me = refl su (unitOf p a b u) := hun u
    have h := legit_rat hm hLu (by rw [hme]; exact fun h => huC ((onC_frame hsu _).1 h))
      (by rw [hme]; exact hneg u hu) hmem ((onC_frame hsu _).2 hC) (hneg i hi)
    exact h
  -- a robot of the semicircle has a legal view, and does not dive
  have hCirc : ∀ i ∈ body a b, OnC (unitOf p a b i) → ∃ s, (s = 1 ∨ s = -1) ∧
      Legit3 (rv (pl m p a b) col s i) (Ap p a b) ∧ ∀ r, goIn3 (rv (pl m p a b) col s i) ≠ .jump r := by
    intro i hi hC
    obtain ⟨s, hs, h⟩ := A i
    obtain ⟨a', b', hf, H', hun, hch⟩ := frame (col := col) hm H hp hs
    have hq : Function.Injective fun j => flip s (p j) := (Distinct.flip_injective hs).comp hp
    unfold Rest at h
    rw [view_all hsee hs] at h
    have hC' : OnCirc (flip s (p a')) (flip s (p b')) (flip s (p i)) := (unit_onC H'.left).1 (by
      have := (onC_frame hs _).2 hC; rw [← hun i] at this; exact this)
    have huC' : ¬ OnCirc (flip s (p a')) (flip s (p b')) (flip s (p u)) := fun h => huC (by
      have := (unit_onC H'.left).2 h
      exact (onC_frame hs _).1 ((hun u) ▸ this))
    have hr : RatAngle (Revised.viewIn (fun j => flip s (p j)) a' b' col i) := by
      obtain ⟨q, hq⟩ := hrat i hi hC
      refine ⟨q, ?_⟩
      show (unitOf (fun j => flip s (p j)) a' b' i).2 = _
      rw [hun i]; exact hq
    obtain ⟨h3, h4⟩ := circ_all H' hq (fr hf i hi).1 (fr hf i hi).2 hC' (fr hf u hu).1 (fr hf u hu).2 huC' hr h
    unfold LegalAt at h3
    rw [viewAt_all (fun j => flip s (p j)) a' b' i, hch i, propext (apart_iff hs H hp hun i)] at h3
    rw [hch i, propext (apart_iff hs H hp hun i),
      act_inside U hs h2 hin' ((hpC i hi).2 hC) h3] at h4
    refine ⟨s, hs, h3, fun r hr => ?_⟩
    rw [hr] at h4
    exact (dive_column hm H'.left (InnerPoint.mem_pos.2 ⟨a', (fr hf i hi).1.symm, rfl⟩)
      (InnerPoint.mem_pos.2 ⟨b', (fr hf i hi).2.symm, rfl⟩) hC' (H'.below i (fr hf i hi).1 (fr hf i hi).2).1 r).1
        (congrArg (fun x : P => x 0) h4)
  -- everybody is on a final place
  have hG : ∀ j ∈ body a b, Good R (pl m p a b) col a j := by
    intro j hj
    obtain ⟨i, hi, hij, -⟩ := other_mid htw h2 hab j
    obtain ⟨s, hs, h⟩ : ∃ s, (s = 1 ∨ s = -1) ∧ Legit3 (rv (pl m p a b) col s i) (Ap p a b) := by
      by_cases hC : OnC (unitOf p a b i)
      · obtain ⟨s, hs, h, -⟩ := hCirc i hi hC; exact ⟨s, hs, h⟩
      · exact (hLoose i hi hC).2
    exact (legit_good U hRn hRk hs hi hin' h).2 j hj hij.symm
  -- nobody on the semicircle has to go inside
  have htop : ∀ j ∈ body a b, OnC (unitOf p a b j) → col j = col a := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hxC, hxc⟩ := hcon
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
      ((body a b).filter fun j => OnC (unitOf p a b j) ∧ col j ≠ col a) (fun j => (pl m p a b j).2)
      ⟨x, Finset.mem_filter.2 ⟨hx, hxC, hxc⟩⟩
    obtain ⟨hi, hiC, hic⟩ := Finset.mem_filter.1 hi
    obtain ⟨s, hs, h, hj⟩ := hCirc i hi hiC
    have hn : (rv (pl m p a b) col s i).n = R.n :=
      (show (rv (pl m p a b) col s i).n = n from InnerPoint.viewIn_n U hs i).trans hRn.symm
    have hk : (rv (pl m p a b) col s i).k = R.k := (world_k U s i).trans hRk.symm
    have hg := (hG i hi).resolve_right fun h => h.1 ((hpC i hi).2 hiC)
    refine hj (((rv (pl m p a b) col s i).sect ((rv (pl m p a b) col s i).idx (rv (pl m p a b) col s i).me) : ℝ) /
      (rv (pl m p a b) col s i).k) ?_
    unfold goIn3
    rw [ite_eq_left]
    refine ⟨⟨⟨(onC_frame hs _).2 hg.1, fun h => hg.2.1 ?_⟩, ?_⟩, fun o ho => ?_⟩
    · rw [← arc_num hn, ← arc_refl hs]; exact h
    · show (rv (pl m p a b) col s i).sect ((rv (pl m p a b) col s i).idx (refl s (pl m p a b i))) < _
      rw [idx_refl, idx_num hn, sect_num hn, hg.2.2.2.2, hk, hRk]; exact number_low hic
    · obtain ⟨ho, hlt⟩ := Finset.mem_filter.1 ho
      obtain ⟨ho, hoC⟩ := Finset.mem_filter.1 ho
      obtain ⟨j, hj, -, rfl⟩ := (w_others U hs).1 (Finset.mem_filter.1 ho).1
      refine hmax j (Finset.mem_filter.2 ⟨hj, (hpC j hj).1 ((onC_frame hs _).1 hoC), fun e => ?_⟩)
      rw [show (rv (pl m p a b) col s i).rank (col j) = _ from
        Codes.rank_eq U hab hs (mem_body.1 hi).1 (mem_body.1 hi).2 (col j), e, number_top, world_k U] at hlt
      exact lt_irrefl _ hlt
  -- the state is final
  refine ⟨semicircles H hab fun j hj => ?_, fun σ s hs => ?_⟩
  · by_cases hC : OnC (unitOf p a b j)
    · exact Or.inl ⟨hC, htop j hj hC⟩
    · right
      have h := ((hG j hj).resolve_left fun h => hC ((hpC j hj).1 h.1)).2.2
      rw [hRk] at h
      have e : pl m p a b j = unitOf p a b j := by
        show bend _ (unitOf p a b j) = _
        unfold bend; rw [ite_eq_right fun h => hC h.1]
      rwa [e] at h
  · funext i
    by_cases hi : i ∈ σ
    swap
    · show stepOf revisedThree col σ s p i = p i
      unfold stepOf; rw [ite_eq_right hi]
    have hr : Rest col p (s i) i := by
      have hs := hs i
      generalize s i = s at hs
      obtain ⟨a', b', hf, H', hun, hch⟩ := frame (col := col) hm H hp hs
      have hq : Function.Injective fun j => flip s (p j) := (Distinct.flip_injective hs).comp hp
      have huC' : ¬ OnCirc (flip s (p a')) (flip s (p b')) (flip s (p u)) := fun h => huC (by
        have := (unit_onC H'.left).2 h
        exact (onC_frame hs _).1 ((hun u) ▸ this))
      obtain ⟨ua, ub⟩ := fr hf u hu
      unfold Rest
      rw [view_all hsee hs]
      by_cases hia : i = a'
      · rw [hia]
        exact rule3_left H' fun h => huC' (h.2.1 _ (InnerPoint.mem_pos.2 ⟨u, ua, rfl⟩) (hq.ne ua) (hq.ne ub)).2
      by_cases hib : i = b'
      · rw [hib]
        exact rule3_right H' fun h => huC' (h.2.1 _ (InnerPoint.mem_pos.2 ⟨u, ub, rfl⟩) (hq.ne ua) (hq.ne ub)).2
      have hiB : i ∈ body a b := by
        rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · exact mem_body.2 ⟨hia, hib⟩
        · exact mem_body.2 ⟨hib, hia⟩
      have hL := good_legit U hRn hRk hs hiB hin' hab hG hAp
      have hL' : LegalAt (flip s (p a')) (flip s (p b')) (flip s (p i))
          (InnerPoint.allOthers (fun j => flip s (p j)) col i) := by
        unfold LegalAt
        rw [viewAt_all (fun j => flip s (p j)) a' b' i, hch i, propext (apart_iff hs H hp hun i)]; exact hL
      have hcl := clean_all (col := col) H' i
      have hbl := H'.below i hia hib
      by_cases hC : OnC (unitOf p a b i)
      · have hC' : OnCirc (flip s (p a')) (flip s (p b')) (flip s (p i)) := (unit_onC H'.left).1 (by
          have := (onC_frame hs _).2 hC; rw [← hun i] at this; exact this)
        refine (circle_all H' hia hib hC').trans ?_
        unfold circleRule3
        rw [ite_eq_left ⟨hcl.1, Or.inr ⟨hcl, hL'⟩⟩, viewAt_all (fun j => flip s (p j)) a' b' i, hch i,
          propext (apart_iff hs H hp hun i), act_inside U hs h2 hin' ((hpC i hiB).2 hC) hL]
        have hg := (hG i hiB).resolve_right fun h => h.1 ((hpC i hiB).2 hC)
        have hn : (rv (pl m p a b) col s i).n = R.n :=
          (show (rv (pl m p a b) col s i).n = n from InnerPoint.viewIn_n U hs i).trans hRn.symm
        unfold goIn3
        refine (congrArg _ (ite_eq_right ?_)).trans rfl
        · rintro ⟨⟨-, h⟩, -⟩
          have h : (rv (pl m p a b) col s i).sect ((rv (pl m p a b) col s i).idx (refl s (pl m p a b i))) < _ := h
          rw [idx_refl, idx_num hn, sect_num hn, hg.2.2.2.2, htop i hiB hC, number_top, world_k U] at h
          exact lt_irrefl _ h
      · have hC' : ¬ OnCirc (flip s (p a')) (flip s (p b')) (flip s (p i)) := fun h => hC (by
          have := (unit_onC H'.left).2 h
          exact (onC_frame hs _).1 ((hun i) ▸ this))
        refine (mid_all H' hia hib).trans ?_
        unfold midRule3
        rw [ite_eq_right (not_not.2 ⟨H'.level, H'.left⟩), ite_eq_right hbl.1.ne, ite_eq_right (not_lt.2 hbl.1.le),
          ite_eq_right hC']
        unfold looseRule3
        have hk : 1 < (viewAt (flip s (p a')) (flip s (p b')) (flip s (p i))
            (InnerPoint.allOthers (fun j => flip s (p j)) col i)).k := by
          rw [viewAt_all (fun j => flip s (p j)) a' b' i, ← chart_k, hch i, world_k U]
          exact two_card h2
        exact ite_eq_left ⟨hcl, hbl.2, hk, hL'⟩
    show stepOf revisedThree col σ s p i = p i
    unfold stepOf; rw [ite_eq_left hi]; exact (rest_iff (hs i)).2 hr

end Inside

/-! ## The whole configuration: the ends, and robots that hide one another -/

section Plane

open Classical

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b i : Fin n}

/-- A terminal robot moves, unless it is alone in its column and on the level of a robot in sight, or a lowest one. -/
theorem end_moves {S : Finset P} {z : P} (V : Finset (P × Fin m)) (hz : z ∉ S)
    (h : ¬ ((∀ y ∈ S, y 0 ≠ z 0) ∧ ((∃ y ∈ S, y 1 = z 1) ∨ ∀ y ∈ S, z 1 ≤ y 1))) : endRule3 z V S ≠ z := by
  have hzi := Finset.mem_insert_self z S
  have hB : ∀ y ∈ insert z S, bottom (insert z S) ≤ y 1 := fun y hy => Distinct.lowOf_le hy _
  have key : bottom (insert z S) < z 1 ∨ ∃ y ∈ S, y 0 = z 0 ∧ z 1 < y 1 := by
    rcases (hB _ hzi).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · right
      have h2 : ∀ y ∈ S, z 1 ≤ y 1 := fun y hy => h1 ▸ hB y (Finset.mem_insert_of_mem hy)
      by_contra h3
      exact h ⟨fun y hy h0 => h3 ⟨y, hy, h0, lt_of_le_of_ne (h2 y hy) fun e => hz (P_ext h0 e.symm ▸ hy)⟩, Or.inr h2⟩
  unfold endRule3
  rw [ite_eq_right fun h' => h ⟨h'.1, Or.inl h'.2⟩, ite_eq_right fun h' => h ⟨h'.1, Or.inr h'.2⟩]
  split_ifs with c
  · intro h'
    have h0 : highOf (insert z S) (fun y => y 1 + y 0) - bottom (insert z S) = z 0 := congrArg (fun x : P => x 0) h'
    have h1 := Distinct.le_highOf hzi fun y : P => y 1 + y 0
    simp only at h1
    rcases key with h | ⟨y, hy, h2, h3⟩
    · linarith
    · have h4 := Distinct.le_highOf (S := insert z S) (Finset.mem_insert_of_mem hy) fun y : P => y 1 + y 0
      simp only at h4
      linarith [hB _ hzi]
  · intro h'
    have h0 : bottom (insert z S) - highOf (insert z S) (fun y => y 1 - y 0) = z 0 := congrArg (fun x : P => x 0) h'
    have h1 := Distinct.le_highOf hzi fun y : P => y 1 - y 0
    simp only at h1
    rcases key with h | ⟨y, hy, h2, h3⟩
    · linarith
    · have h4 := Distinct.le_highOf (S := insert z S) (Finset.mem_insert_of_mem hy) fun y : P => y 1 - y 0
      simp only at h4
      linarith [hB _ hzi]

theorem end_rest (hq : Function.Injective q) (h : rule3 (q i) (globalView col q i) = q i)
    (hT : (∀ r, r ≠ i → q i 0 < q r 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) ∨
      ∀ r, r ≠ i → q r 0 < q i 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) :
    (∀ r, r ≠ i → q r 0 ≠ q i 0) ∧ ((∃ r, r ≠ i ∧ SeesOpaque q i r ∧ q r 1 = q i 1) ∨ ∀ r, r ≠ i → q i 1 ≤ q r 1) := by
  have hT' : LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨
      RightTerm (q i) ((globalView col q i).image Prod.fst) := by
    rcases hT with hT | hT
    · left; intro y hy; obtain ⟨j, h1, -, rfl⟩ := mem_vis.1 hy; exact hT j h1
    · right; intro y hy; obtain ⟨j, h1, -, rfl⟩ := mem_vis.1 hy; exact hT j h1
  unfold rule3 at h
  simp only at h
  rw [ite_eq_left hT'] at h
  have h1 := not_not.1 (mt (end_moves (globalView col q i) (own_not (col := col) (i := i) hq)) (not_not.2 h))
  refine ⟨fun r hr h0 => ?_, ?_⟩
  · obtain ⟨y, hy, t, -, -, h2, -⟩ := ray_vis (col := col) hq hr
    exact h1.1 y hy (by rw [h0, sub_self, mul_zero] at h2; linarith)
  · rcases h1.2 with ⟨y, hy, h2⟩ | h2
    · obtain ⟨j, h3, h4, rfl⟩ := mem_vis.1 hy; exact Or.inl ⟨j, h3, h4, h2⟩
    · right; intro r hr
      obtain ⟨y, hy, t, t0, -, -, h3⟩ := ray_vis (col := col) hq hr
      have h4 := h2 y hy
      by_contra h5
      nlinarith [mul_pos t0 (sub_pos.2 (not_le.1 h5))]

theorem mid_rule (hq : Function.Injective q) (hl : ∃ l, q l 0 < q i 0) (hr : ∃ r, q i 0 < q r 0) :
    rule3 (q i) (globalView col q i) = midRule3 (leftEnd ((globalView col q i).image Prod.fst))
      (rightEnd ((globalView col q i).image Prod.fst)) (q i) (globalView col q i)
        ((globalView col q i).image Prod.fst) ∧ ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  obtain ⟨y, hy, t, t0, -, h1, -⟩ := ray_vis (col := col) hq (show l ≠ i from fun e => by rw [e] at hl; exact lt_irrefl _ hl)
  obtain ⟨x, hx, u, u0, -, h2, -⟩ := ray_vis (col := col) hq (show r ≠ i from fun e => by rw [e] at hr; exact lt_irrefl _ hr)
  have h3 : y 0 < q i 0 := by nlinarith [mul_pos t0 (sub_pos.2 hl)]
  have h4 : q i 0 < x 0 := by nlinarith [mul_pos u0 (sub_pos.2 hr)]
  refine ⟨?_, y, hy, h3.ne⟩
  unfold rule3
  simp only
  rw [ite_eq_right]
  rintro (h | h)
  · rcases h y hy with h | h
    · exact lt_asymm h h3
    · exact h3.ne h.1
  · rcases h x hx with h | h
    · exact lt_asymm h h4
    · exact h4.ne' h.1

/-- **A robot on the level of an end in sight** leaves this level. -/
theorem level_mate (hq : Function.Injective q) (hl : ∃ l, q l 0 < q i 0) (hr : ∃ r, q i 0 < q r 0) {e : Fin n}
    (hei : e ≠ i) (he : SeesOpaque q i e) (h1 : q i 1 = q e 1)
    (hext : (∀ r, r ≠ e → q e 0 < q r 0) ∨ ∀ r, r ≠ e → q r 0 < q e 0) :
    rule3 (q i) (globalView col q i) ≠ q i := by
  obtain ⟨h2, y, hy, hy0⟩ := mid_rule (col := col) hq hl hr
  have hz := own_not (col := col) (i := i) hq
  have heS : q e ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨e, hei, he, rfl⟩
  have hrise := (rise_short ⟨y, hy, hy0⟩ hz).2.1
  have hE : leftEnd ((globalView col q i).image Prod.fst) = q e ∨ rightEnd ((globalView col q i).image Prod.fst) = q e := by
    rcases hext with h | h
    · left
      refine InnerPoint.leftEnd_eq heS fun x hx hne => ?_
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
      exact h j fun e => hne (by rw [e])
    · right
      refine InnerPoint.rightEnd_eq heS fun x hx hne => ?_
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
      exact h j fun e => hne (by rw [e])
  rw [h2]
  unfold midRule3
  intro h
  have hr : RevisedTwo.rise (q i) ((globalView col q i).image Prod.fst) ≠ q i := fun h => hrise (by rw [h])
  by_cases c1 : leftEnd ((globalView col q i).image Prod.fst) 1 = rightEnd ((globalView col q i).image Prod.fst) 1 ∧
      leftEnd ((globalView col q i).image Prod.fst) 0 < rightEnd ((globalView col q i).image Prod.fst) 0
  · rw [ite_eq_right (not_not.2 c1), ite_eq_left] at h
    · exact hr h
    · rcases hE with hE | hE
      · rw [hE]; exact h1
      · rw [c1.1, hE]; exact h1
  · rw [ite_eq_left c1, ite_eq_left] at h
    · exact hr h
    · rcases hE with hE | hE
      · exact Or.inl (by rw [hE]; exact h1)
      · exact Or.inr (by rw [hE]; exact h1)

/-- **The two ends of the configuration**: alone in their columns, on one level, and nobody else is on it. -/
structure Base (q : Config n) (a b : Fin n) : Prop where
  level : q a 1 = q b 1
  left : ∀ r, r ≠ a → q a 0 < q r 0
  right : ∀ r, r ≠ b → q r 0 < q b 0
  lev : ∀ r, r ≠ a → r ≠ b → q r 1 ≠ q a 1
  ne : a ≠ b

theorem Base.lt (B : Base q a b) : q a 0 < q b 0 := B.left b B.ne.symm

/-- A robot of the open lower half plane that is not on the semicircle. -/
def Loo (q : Config n) (a b u : Fin n) : Prop :=
  u ≠ a ∧ u ≠ b ∧ q u 1 < q a 1 ∧ ¬ OnCirc (q a) (q b) (q u)

/-- **The open segment between two places of the disc is inside.** -/
theorem seg_in {a b x y z : P} (hx : InDisc a b x) (hy : InDisc a b y) (hxy : x ≠ y) {t : ℝ} (t0 : 0 < t)
    (t1 : t < 1) (h0 : z 0 = x 0 + t * (y 0 - x 0)) (h1 : z 1 = x 1 + t * (y 1 - x 1)) :
    InDisc a b z ∧ ¬ OnCirc a b z := by
  have hd : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    by_contra h
    have q0 := sq_nonneg (y 0 - x 0)
    have q1 := sq_nonneg (y 1 - x 1)
    have z0 := pow_eq_zero_iff two_ne_zero |>.1 (show (y 0 - x 0) ^ 2 = 0 by linarith)
    have z1 := pow_eq_zero_iff two_ne_zero |>.1 (show (y 1 - x 1) ^ 2 = 0 by linarith)
    exact hxy (P_ext (by linarith) (by linarith))
  unfold InDisc at hx hy
  have e : (z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2 = (1 - t) * ((x 0 - midX a b) ^ 2 + (x 1 - a 1) ^ 2) +
      t * ((y 0 - midX a b) ^ 2 + (y 1 - a 1) ^ 2) - t * (1 - t) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := by
    rw [h0, h1]; ring
  have h2 : 0 < t * (1 - t) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := mul_pos (mul_pos t0 (by linarith)) hd
  have h3 : (z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2 < radius a b ^ 2 := by
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 1 - t), mul_le_mul_of_nonneg_left hy t0.le]
  exact ⟨h3.le, h3.ne⟩

section WithBase

variable (B : Base q a b) (hq : Function.Injective q)
include B

theorem on_ends : OnCirc (q a) (q b) (q a) ∧ OnCirc (q a) (q b) (q b) := circ_ends B.level

theorem between_mid {c d e : Fin n} (hc : c ≠ d) (he : e ≠ d) (h : StageInside.Between q c d e) : d ≠ a ∧ d ≠ b := by
  obtain ⟨t, t0, t1, e0, -⟩ := h
  constructor <;> rintro rfl
  · have h1 := B.left c hc
    have h2 := B.left e he
    nlinarith [mul_pos t0 (sub_pos.2 h2), mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]
  · have h1 := B.right c hc
    have h2 := B.right e he
    nlinarith [mul_pos t0 (sub_pos.2 h2), mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]

include hq

theorem mid_sees (ha : i ≠ a) (hb : i ≠ b) (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) :
    rule3 (q i) (globalView col q i) = midRule3 (q a) (q b) (q i) (globalView col q i)
      ((globalView col q i).image Prod.fst) := by
  rw [(mid_rule (col := col) hq ⟨a, B.left i ha⟩ ⟨b, B.right i hb⟩).1,
    InnerPoint.leftEnd_eq (mem_vis.2 ⟨a, ha.symm, sa, rfl⟩) fun x hx hne => ?_,
    InnerPoint.rightEnd_eq (mem_vis.2 ⟨b, hb.symm, sb, rfl⟩) fun x hx hne => ?_]
  · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx; exact B.right j fun e => hne (by rw [e])
  · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx; exact B.left j fun e => hne (by rw [e])

/-- **A lowest robot above the ends**, with nobody loose, lands or rises. -/
theorem above_moves (ha : i ≠ a) (hb : i ≠ b) (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (h1 : q a 1 < q i 1)
    (hno : ∀ u, ¬ Loo q a b u) (hlow : ∀ j, j ≠ a → j ≠ b → q a 1 < q j 1 → q i 1 ≤ q j 1) :
    rule3 (q i) (globalView col q i) ≠ q i := by
  have hz := own_not (col := col) (i := i) hq
  have hA : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ha.symm, sa, rfl⟩
  have hB : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, hb.symm, sb, rfl⟩
  rw [mid_sees B hq ha hb sa sb]
  unfold midRule3 aboveRule
  rw [ite_eq_right (not_not.2 ⟨B.level, B.lt⟩), ite_eq_right h1.ne', ite_eq_left h1, ite_eq_right]
  · intro h
    split_ifs at h with c
    · exact (rise_short ⟨_, hA, (B.left i ha).ne⟩ hz).2.1 (by rw [h])
    · obtain ⟨c1, c2⟩ := not_or.1 c
      exact (land_short hA hB hz (B.left i ha) (B.right i hb) h1 c1 c2).2.1 (by rw [h])
  · rintro (⟨x, hx, h2, h3, h4, h5⟩ | ⟨x, ⟨hx, h2, h3, h4⟩, h5⟩)
    · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
      exact hno j ⟨fun e => h2 (by rw [e]), fun e => h3 (by rw [e]), h4, h5⟩
    · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
      have ja : j ≠ a := fun e => h2 (by rw [e])
      have jb : j ≠ b := fun e => h3 (by rw [e])
      exact not_le.2 h5 (hlow j ja jb (lt_of_le_of_ne h4 (B.lev j ja jb).symm))

/-- **The robot that hides an outside robot from an end** shifts along the semicircle. -/
theorem hider_moves {c u e : Fin n} (ca : c ≠ a) (cb : c ≠ b) (sa : SeesOpaque q c a) (sb : SeesOpaque q c b)
    (su : SeesOpaque q c u) (hC : OnCirc (q a) (q b) (q c)) (hu : Loo q a b u)
    (hmax : ∀ v, Loo q a b v → q v 1 ≤ q u 1) (he : e = a ∨ e = b) (hbt : StageInside.Between q u c e) :
    rule3 (q c) (globalView col q c) ≠ q c := by
  have hz := own_not (col := col) (i := c) hq
  have hA : q a ∈ (globalView col q c).image Prod.fst := mem_vis.2 ⟨a, ca.symm, sa, rfl⟩
  have hB : q b ∈ (globalView col q c).image Prod.fst := mem_vis.2 ⟨b, cb.symm, sb, rfl⟩
  have huc : u ≠ c := fun e => hu.2.2.2 (e ▸ hC)
  have he1 : q e 1 = q a 1 := by rcases he with rfl | rfl; exacts [rfl, B.level.symm]
  have heC : OnCirc (q a) (q b) (q e) := by rcases he with rfl | rfl; exacts [(on_ends B).1, (on_ends B).2]
  have hue : u ≠ e := by rcases he with rfl | rfl; exacts [hu.1, hu.2.1]
  obtain ⟨t, t0, t1, e0, e1⟩ := hbt
  have hu1 := hu.2.2.1
  rw [he1] at e1
  have h1 : q u 1 < q c 1 := by nlinarith [mul_pos t0 (sub_pos.2 hu1)]
  have h2 : q c 1 < q a 1 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 hu1)]
  have hnD : ¬ InDisc (q a) (q b) (q u) := fun h =>
    (seg_in h (le_of_eq heC) (hq.ne hue) t0 t1 e0 (by rw [he1]; exact e1)).2 hC
  have hL : Loose (q a) (q b) ((globalView col q c).image Prod.fst) (q u) :=
    ⟨mem_vis.2 ⟨u, huc, su, rfl⟩, hq.ne hu.1, hq.ne hu.2.1, hu1, hu.2.2.2⟩
  rw [mid_sees B hq ca cb sa sb]
  unfold midRule3 circleRule3
  rw [ite_eq_right (not_not.2 ⟨B.level, B.lt⟩), ite_eq_right h2.ne, ite_eq_right (not_lt.2 h2.le), ite_eq_left hC,
    ite_eq_right, ite_eq_left]
  · intro h
    exact absurd (congrArg (fun x : P => x 1) h) (slide_up B.lt hA hB hz hC h2).1.ne'
  · refine Or.inl ⟨q u, hL, hnD, ?_, h1, q e, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨hx, h3, h4, h5, h6⟩
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
      exact hmax j ⟨fun e => h3 (by rw [e]), fun e => h4 (by rw [e]), h5, h6⟩
    · rcases he with rfl | rfl <;> simp
    · unfold turn; rw [he1, e0, e1]; ring
    · rcases le_total (q e 0) (q u 0) with h | h
      · rw [min_eq_left h]; nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 h)]
      · rw [min_eq_right h]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h)]
    · rcases le_total (q e 0) (q u 0) with h | h
      · rw [max_eq_right h]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h)]
      · rw [max_eq_left h]; nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 h)]
  · rintro ⟨-, h | h⟩
    · exact h _ hL
    · exact hnD (h.1.2 _ hL)

/-- What a legal view says about the robots in sight: general position. -/
theorem legal_apart (h : LegalAt (q a) (q b) (q i) (globalView col q i)) {x y y' : Fin n}
    (hx : x = i ∨ SeesOpaque q i x) (hy : y = i ∨ SeesOpaque q i y) (hy' : y' = i ∨ SeesOpaque q i y')
    (hC : ¬ OnCirc (q a) (q b) (q x)) (h1 : y ≠ x) (h2 : y' ≠ x) (h3 : y ≠ y') : turn (q x) (q y) (q y') ≠ 0 := by
  have hR := (radius_pos' B.lt).ne'
  have hmem : ∀ z, (z = i ∨ SeesOpaque q i z) → Program.unit (q a) (q b) (q z) ∈
      insert (viewAt (q a) (q b) (q i) (globalView col q i)).me
        ((viewAt (q a) (q b) (q i) (globalView col q i)).seen.image Prod.fst) := by
    intro z hz
    by_cases e : z = i
    · rw [e]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(_, col z), Finset.mem_image.2 ⟨(q z, col z), ?_, rfl⟩, rfl⟩)
      exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, e, hz.resolve_left e⟩, rfl⟩
  have hne : ∀ {z z'}, z ≠ z' → Program.unit (q a) (q b) (q z) ≠ Program.unit (q a) (q b) (q z') := fun h h' =>
    h (hq (ThreeDistinct.unit_inj B.lt h'))
  intro ht
  refine (h.2.2.1 _ (hmem x hx) (fun h => hC ((unit_onC B.lt).1 h)) _ (hmem y hy) (hne h1)).2 _ (hmem y' hy') (hne h2)
    (hne h3) ?_
  unfold turn at ht
  unfold Coll Program.unit
  simp only
  field_simp
  linarith

/-- **A loose robot that sees both ends and keeps its place** has a legal view, a clean one, and is in the disc. -/
theorem loose_view (hu : Loo q a b i) (sa : SeesOpaque q i a) (sb : SeesOpaque q i b)
    (h : rule3 (q i) (globalView col q i) = q i) :
    Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧ InDisc (q a) (q b) (q i) ∧
      LegalAt (q a) (q b) (q i) (globalView col q i) := by
  by_contra hN
  have h1 := loose_moves (globalView col q i) ⟨_, mem_vis.2 ⟨a, hu.1.symm, sa, rfl⟩⟩
    (own_not (col := col) (i := i) hq) B.level B.lt hu.2.2.1 hu.2.2.2 fun h => hN ⟨h.1, h.2.1, h.2.2.2⟩
  rw [← mid_sees B hq hu.1 hu.2.1 sa sb, h] at h1
  exact lt_irrefl _ h1

/-- **A robot of the semicircle at a rational place that sees a loose one** and keeps its place has a legal view. -/
theorem circ_view {u : Fin n} (ha : i ≠ a) (hb : i ≠ b) (hC : OnCirc (q a) (q b) (q i)) (hlt : q i 1 < q a 1)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hu : Loo q a b u) (su : SeesOpaque q i u)
    (hr : ∃ r : ℚ, (Program.unit (q a) (q b) (q i)).2 = -Real.sin (r * Real.pi))
    (h : rule3 (q i) (globalView col q i) = q i) : LegalAt (q a) (q b) (q i) (globalView col q i) := by
  by_contra hN
  have hui : u ≠ i := fun e => hu.2.2.2 (e ▸ hC)
  rw [mid_sees B hq ha hb sa sb] at h
  unfold midRule3 circleRule3 at h
  rw [ite_eq_right (not_not.2 ⟨B.level, B.lt⟩), ite_eq_right hlt.ne, ite_eq_right (not_lt.2 hlt.le), ite_eq_left hC,
    ite_eq_right, ite_eq_left (show Blocks (q a) (q b) (q i) ((globalView col q i).image Prod.fst) ∨
      RatAngle (viewAt (q a) (q b) (q i) (globalView col q i)) from Or.inr hr)] at h
  · exact absurd (congrArg (fun x : P => x 1) h) (slide_up B.lt (mem_vis.2 ⟨a, ha.symm, sa, rfl⟩)
      (mem_vis.2 ⟨b, hb.symm, sb, rfl⟩) (own_not (col := col) (i := i) hq) hC hlt).1.ne'
  · rintro ⟨-, h | h⟩
    · exact h (q u) ⟨mem_vis.2 ⟨u, hui, su, rfl⟩, hq.ne hu.1, hq.ne hu.2.1, hu.2.2.1, hu.2.2.2⟩
    · exact hN h.2

end WithBase

/-! ### The facts do not depend on the frame -/

theorem base_mirror (B : Base q a b) : Base (fun j => flip (-1) (q j)) b a where
  level := by simp only [flip_snd]; exact B.level.symm
  left r hr := by simp only [flip_fst]; linarith [B.right r hr]
  right r hr := by simp only [flip_fst]; linarith [B.left r hr]
  lev r hb ha := by simp only [flip_snd]; rw [← B.level]; exact B.lev r ha hb
  ne := B.ne.symm

theorem disc_flip {a b y : P} (hl : a 1 = b 1) : InDisc (flip (-1) b) (flip (-1) a) (flip (-1) y) ↔ InDisc a b y := by
  have e : |(-1) * a 0 - (-1) * b 0| = |b 0 - a 0| := by congr 1; ring
  unfold InDisc midX radius
  rw [flip_fst, flip_fst, flip_fst, flip_snd, flip_snd, e, ← hl]
  constructor <;> intro h <;> nlinarith

theorem turn_flip (x y z : P) : turn (flip (-1) x) (flip (-1) y) (flip (-1) z) = -turn x y z := by
  unfold turn; simp only [flip_fst, flip_snd]; ring

theorem between_flip {c d e : Fin n} (h : StageInside.Between q c d e) :
    StageInside.Between (fun j => flip (-1) (q j)) c d e := by
  obtain ⟨t, t0, t1, e0, e1⟩ := h
  exact ⟨t, t0, t1, by simp only [flip_fst]; rw [e0]; ring, by simp only [flip_snd]; exact e1⟩

theorem loo_mirror (B : Base q a b) (u : Fin n) : Loo (fun j => flip (-1) (q j)) b a u ↔ Loo q a b u := by
  unfold Loo
  simp only [circ_flip B.level.symm, flip_snd, B.level]
  tauto

theorem unit_mirror (B : Base q a b) (x : P) :
    (Program.unit (flip (-1) (q b)) (flip (-1) (q a)) (flip (-1) x)).2 = (Program.unit (q a) (q b) x).2 := by
  have e : |(-1) * q a 0 - (-1) * q b 0| = |q b 0 - q a 0| := by congr 1; ring
  unfold Program.unit radius
  simp only [flip_fst, flip_snd, e, B.level]

end Plane

section Final

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b i : Fin n}

/-- **Every robot keeps its place in some frame of its own.** -/
def Still (col : Fin n → Fin m) (p : Config n) : Prop := ∀ i, ∃ s, (s = 1 ∨ s = -1) ∧ Rest col p s i

/-- General position of the robots that robot `i` sees. -/
def ApV (q : Config n) (a b i : Fin n) : Prop := ∀ x y y', (x = i ∨ SeesOpaque q i x) → (y = i ∨ SeesOpaque q i y) →
  (y' = i ∨ SeesOpaque q i y') → ¬ OnCirc (q a) (q b) (q x) → y ≠ x → y' ≠ x → y ≠ y' → turn (q x) (q y) (q y') ≠ 0

/-- What a loose robot with a legal view knows. -/
def Facts (q : Config n) (a b i : Fin n) : Prop :=
  (∀ j, j ≠ i → SeesOpaque q i j → j ≠ a → j ≠ b → q j 1 < q a 1 ∧ InDisc (q a) (q b) (q j)) ∧
    InDisc (q a) (q b) (q i) ∧ ApV q a b i ∧
      ∀ j, j ≠ i → SeesOpaque q i j → j ≠ a → j ≠ b → OnCirc (q a) (q b) (q j) →
        ∃ r : ℚ, (Program.unit (q a) (q b) (q j)).2 = -Real.sin (r * Real.pi)

theorem loose_facts (hm : 0 < m) {q : Config n} (B : Base q a b) (hq : Function.Injective q) (hu : Loo q a b i)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (h : rule3 (q i) (globalView col q i) = q i) : Facts q a b i := by
  obtain ⟨hcl, hd, hl⟩ := loose_view B hq hu sa sb h
  have h1 : ∀ j, j ≠ i → SeesOpaque q i j → j ≠ a → j ≠ b → q j 1 < q a 1 ∧ InDisc (q a) (q b) (q j) := by
    intro j j1 j2 ja jb
    have hj : q j ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨j, j1, j2, rfl⟩
    have h2 : q j 1 < q a 1 := not_le.1 fun h => hcl.1 _ ⟨hj, hq.ne ja, hq.ne jb, h⟩
    refine ⟨h2, ?_⟩
    by_cases hC : OnCirc (q a) (q b) (q j)
    · exact le_of_eq hC
    · exact hcl.2 _ ⟨hj, hq.ne ja, hq.ne jb, h2, hC⟩
  refine ⟨h1, hd, fun x y y' hx hy hy' hC => legal_apart B hq hl hx hy hy' hC, fun j j1 j2 ja jb hC => ?_⟩
  exact legit_rat hm hl (fun h => hu.2.2.2 ((unit_onC B.lt).1 h)) ((unit_neg B.lt).2 hu.2.2.1)
    (z := Program.unit (q a) (q b) (q j)) (c := col j)
    (Finset.mem_image.2 ⟨(q j, col j), Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, j1, j2⟩, rfl⟩, rfl⟩)
    ((unit_onC B.lt).2 hC) ((unit_neg B.lt).2 (h1 j j1 j2 ja jb).1)

theorem apV_mirror (B : Base p a b) (h : ApV (fun j => flip (-1) (p j)) b a i) : ApV p a b i := by
  intro x y y' hx hy hy' hC h1 h2 h3 ht
  have := h x y y'
  simp only [sees_flip neg_pm, circ_flip B.level.symm, turn_flip] at this
  exact this hx hy hy' hC h1 h2 h3 (by rw [ht, neg_zero])

/-- **A highest loose robot sees both ends**, given a hider fact for the robots of the semicircle. -/
theorem sees_end_of_hider (hp : Function.Injective p) (B : Base p a b)
    (hider : ∀ (c u e : Fin n), c ≠ a → c ≠ b → SeesOpaque p c a → SeesOpaque p c b →
      SeesOpaque p c u → OnCirc (p a) (p b) (p c) → Loo p a b u →
        (∀ v, Loo p a b v → p v 1 ≤ p u 1) → (e = a ∨ e = b) →
          StageInside.Between p u c e → False)
    {u e : Fin n} (hu : Loo p a b u) (hmax : ∀ v, Loo p a b v → p v 1 ≤ p u 1)
    (he : e = a ∨ e = b) : SeesOpaque p u e := by
  by_contra h
  obtain ⟨c, c1, c2, c3, c4⟩ := StageInside.nearest hp h
  obtain ⟨ca, cb⟩ := between_mid B c1.symm c2.symm c3
  have lev : ∀ e, (e = a ∨ e = b) → p e 1 = p a 1 ∧ OnCirc (p a) (p b) (p e) := by
    rintro e (rfl | rfl)
    · exact ⟨rfl, (on_ends B).1⟩
    · exact ⟨B.level.symm, (on_ends B).2⟩
  have hu1 := hu.2.2.1
  have hgt : p u 1 < p c 1 ∧ p c 1 < p a 1 := by
    obtain ⟨t, t0, t1, -, e1⟩ := c3
    rw [(lev e he).1] at e1
    exact ⟨by nlinarith [mul_pos t0 (sub_pos.2 hu1)], by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 hu1)]⟩
  have hC : OnCirc (p a) (p b) (p c) := by
    by_contra hC; exact not_le.2 hgt.1 (hmax c ⟨ca, cb, hgt.2, hC⟩)
  have see : ∀ e, (e = a ∨ e = b) → SeesOpaque p c e := fun e he => by
    by_contra h
    obtain ⟨l, l1, l2, l3, -⟩ := StageInside.nearest hp h
    obtain ⟨la, lb⟩ := between_mid B l1.symm l2.symm l3
    obtain ⟨t, t0, t1, e0, e1⟩ := l3
    have hce : c ≠ e := by rcases he with rfl | rfl <;> assumption
    have h5 := (seg_in (le_of_eq hC) (le_of_eq (lev e he).2) (hp.ne hce) t0 t1 e0 e1).2
    rw [(lev e he).1] at e1
    exact not_le.2 (hgt.1.trans (by nlinarith [mul_pos t0 (sub_pos.2 hgt.2)] : p c 1 < p l 1))
      (hmax l ⟨la, lb, by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 hgt.2)], h5⟩)
  exact hider c u e ca cb (see a (Or.inl rfl)) (see b (Or.inr rfl)) (StageInside.sees_symm c4) hC hu hmax he c3

section Still

variable (hp : Function.Injective p) (A : Still col p)
include hp A

theorem still_end (hT : (∀ r, r ≠ i → p i 0 < p r 0 ∨ (p r 0 = p i 0 ∧ p i 1 ≤ p r 1)) ∨
      ∀ r, r ≠ i → p r 0 < p i 0 ∨ (p r 0 = p i 0 ∧ p i 1 ≤ p r 1)) :
    (∀ r, r ≠ i → p r 0 ≠ p i 0) ∧ ((∃ r, r ≠ i ∧ SeesOpaque p i r ∧ p r 1 = p i 1) ∨ ∀ r, r ≠ i → p i 1 ≤ p r 1) := by
  obtain ⟨s, rfl | rfl, h⟩ := A i <;> unfold Rest at h
  · simp only [Distinct.flip_id] at h; exact end_rest hp h hT
  · have := end_rest (q := fun j => flip (-1) (p j)) ((Distinct.flip_injective neg_pm).comp hp) h (by
      simp only [flip_fst, flip_snd]
      rcases hT with hT | hT
      · right; intro r hr
        rcases hT r hr with h | ⟨h, h'⟩
        · left; linarith
        · right; exact ⟨by rw [h], h'⟩
      · left; intro r hr
        rcases hT r hr with h | ⟨h, h'⟩
        · left; linarith
        · right; exact ⟨by rw [h], h'⟩)
    simp only [flip_fst, flip_snd, sees_flip neg_pm] at this
    exact ⟨fun r hr e => this.1 r hr (by rw [e]), this.2⟩

theorem still_mate (hl : ∃ l, p l 0 < p i 0) (hr : ∃ r, p i 0 < p r 0) {e : Fin n} (hei : e ≠ i)
    (he : SeesOpaque p i e) (h1 : p i 1 = p e 1)
    (hext : (∀ r, r ≠ e → p e 0 < p r 0) ∨ ∀ r, r ≠ e → p r 0 < p e 0) : False := by
  obtain ⟨s, rfl | rfl, h⟩ := A i <;> unfold Rest at h
  · simp only [Distinct.flip_id] at h; exact level_mate hp hl hr hei he h1 hext h
  · refine level_mate (q := fun j => flip (-1) (p j)) ((Distinct.flip_injective neg_pm).comp hp) ?_ ?_ hei
      ((sees_flip neg_pm p i e).2 he) (by simp only [flip_snd]; exact h1) ?_ h
    · obtain ⟨r, hr⟩ := hr; exact ⟨r, by simp only [flip_fst]; linarith⟩
    · obtain ⟨r, hr⟩ := hl; exact ⟨r, by simp only [flip_fst]; linarith⟩
    · simp only [flip_fst]
      rcases hext with h | h
      · right; intro r hr; linarith [h r hr]
      · left; intro r hr; linarith [h r hr]

/-- **The ends**: the two extreme robots are alone in their columns and on one level, and nobody else is on it. -/
theorem still_base (h2 : ∃ i j : Fin n, i ≠ j) : ∃ a b, Base p a b := by
  obtain ⟨x, y, hxy⟩ := h2
  have ext : ∀ f : Fin n → ℝ, ∃ a, ∀ r, f a < f r ∨ (f r = f a ∧ p a 1 ≤ p r 1) := fun f => by
    obtain ⟨u, -, hu⟩ := Finset.exists_min_image Finset.univ f ⟨x, Finset.mem_univ _⟩
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun r => f r = f u) (fun r => p r 1)
      ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have ha := (Finset.mem_filter.1 ha).2
    refine ⟨a, fun r => ?_⟩
    rcases (hu r (Finset.mem_univ _)).lt_or_eq with h | h
    · left; rw [ha]; exact h
    · right; exact ⟨by rw [ha]; exact h.symm, hmin r (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩)⟩
  obtain ⟨a, ha⟩ := ext fun r => p r 0
  obtain ⟨b, hb⟩ := ext fun r => -p r 0
  obtain ⟨a1, a2⟩ := still_end hp A (i := a) (Or.inl fun r _ => ha r)
  obtain ⟨b1, b2⟩ := still_end hp A (i := b) (Or.inr fun r _ => by
    rcases hb r with h | ⟨h, h'⟩
    · left; linarith
    · right; exact ⟨by linarith, h'⟩)
  have hl : ∀ r, r ≠ a → p a 0 < p r 0 := fun r hr => (ha r).resolve_right fun h => a1 r hr h.1
  have hr : ∀ r, r ≠ b → p r 0 < p b 0 := fun r hr => by
    rcases hb r with h | h
    · linarith
    · exact absurd (by linarith [h.1]) (b1 r hr)
  have hne : a ≠ b := by
    rintro rfl
    obtain ⟨r, hra⟩ : ∃ r, r ≠ a := by
      by_cases e : x = a
      · exact ⟨y, fun e' => hxy (e.trans e'.symm)⟩
      · exact ⟨x, e⟩
    exact lt_asymm (hl r hra) (hr r hra)
  -- nobody else is on the level of an end
  have mate : ∀ e, ((∀ r, r ≠ e → p e 0 < p r 0) ∨ ∀ r, r ≠ e → p r 0 < p e 0) → ∀ c, c ≠ a → c ≠ b → c ≠ e →
      p c 1 ≠ p e 1 := by
    intro e hext c ca cb ce h1
    by_cases hs : SeesOpaque p e c
    · exact still_mate hp A ⟨a, hl c ca⟩ ⟨b, hr c cb⟩ ce.symm (StageInside.sees_symm hs) h1 hext
    · obtain ⟨l, l1, l2, ⟨t, t0, t1, e0, e1⟩, l4⟩ := StageInside.nearest hp hs
      have hle : p l 1 = p e 1 := by rw [e1, h1]; ring
      have key : ∀ e, ((∀ r, r ≠ e → p e 0 < p r 0) ∨ ∀ r, r ≠ e → p r 0 < p e 0) → p l 0 = p e 0 + t * (p c 0 - p e 0) →
          (∃ x, p x 0 < p l 0) ∧ ∃ x, p l 0 < p x 0 := by
        intro e hext e0
        have hce : p c 0 ≠ p e 0 := fun h => by
          rw [h, sub_self, mul_zero, add_zero] at e0
          by_cases h' : l = e
          · exact l2 (hp (P_ext (by rw [e0, h]) (by rw [hle, h1])))
          · rcases hext with h2 | h2
            · exact (h2 l h').ne e0.symm
            · exact (h2 l h').ne e0
        rcases lt_or_gt_of_ne hce with h | h
        · exact ⟨⟨c, by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h)]⟩, e, by nlinarith [mul_pos t0 (sub_pos.2 h)]⟩
        · exact ⟨⟨e, by nlinarith [mul_pos t0 (sub_pos.2 h)]⟩, c, by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h)]⟩
      obtain ⟨k1, k2⟩ := key e hext e0
      exact still_mate hp A k1 k2 l1.symm (StageInside.sees_symm l4) hle hext
  have hlev : p a 1 = p b 1 := by
    rcases a2 with ⟨r, h1, -, h2⟩ | h1
    · by_cases e : r = b
      · rw [← h2, e]
      · exact absurd h2 (mate a (Or.inl hl) r h1 e h1)
    rcases b2 with ⟨r, h3, -, h4⟩ | h3
    · by_cases e : r = a
      · rw [← h4, e]
      · exact absurd h4 (mate b (Or.inr hr) r e h3 h3)
    exact le_antisymm (h1 b hne.symm) (h3 a hne)
  exact ⟨a, b, hlev, hl, hr, fun r h1 h2 => mate a (Or.inl hl) r h1 h2 h1, hne⟩

variable (B : Base p a b)
include B

/-- **Nobody is above the ends, unless somebody is loose.** -/
theorem still_above (hno : ∀ u, ¬ Loo p a b u) (ha : i ≠ a) (hb : i ≠ b) : p i 1 < p a 1 := by
  by_contra hcon
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => j ≠ a ∧ j ≠ b ∧ p a 1 < p j 1)
    (fun j => p j 1) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hb, lt_of_le_of_ne (not_lt.1 hcon) (B.lev i ha hb).symm⟩⟩
  obtain ⟨-, ca, cb, h1⟩ := Finset.mem_filter.1 hc
  have hlow : ∀ j, j ≠ a → j ≠ b → p a 1 < p j 1 → p c 1 ≤ p j 1 := fun j ja jb h =>
    hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, ja, jb, h⟩)
  have see : ∀ e, p e 1 = p a 1 → e ≠ c → SeesOpaque p c e := fun e he hec => by
    by_contra h
    obtain ⟨l, l1, l2, l3, -⟩ := StageInside.nearest hp h
    obtain ⟨la, lb⟩ := between_mid B l1.symm l2.symm l3
    obtain ⟨t, t0, t1, -, e1⟩ := l3
    rw [he] at e1
    have h3 : p a 1 < p l 1 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]
    have h4 : p l 1 < p c 1 := by nlinarith [mul_pos t0 (sub_pos.2 h1)]
    exact not_le.2 h4 (hlow l la lb h3)
  have sa := see a rfl ca.symm
  have sb := see b B.level.symm cb.symm
  obtain ⟨s, rfl | rfl, h⟩ := A c <;> unfold Rest at h
  · simp only [Distinct.flip_id] at h; exact above_moves B hp ca cb sa sb h1 hno hlow h
  · refine above_moves (base_mirror B) ((Distinct.flip_injective neg_pm).comp hp) cb ca ((sees_flip neg_pm p c b).2 sb)
      ((sees_flip neg_pm p c a).2 sa) ?_ (fun u hu => hno u ((loo_mirror B u).1 hu)) ?_ h <;>
      simp only [flip_snd, ← B.level]
    · exact h1
    · exact fun j jb ja => hlow j ja jb

theorem still_hider {c u e : Fin n} (ca : c ≠ a) (cb : c ≠ b) (sa : SeesOpaque p c a) (sb : SeesOpaque p c b)
    (su : SeesOpaque p c u) (hC : OnCirc (p a) (p b) (p c)) (hu : Loo p a b u)
    (hmax : ∀ v, Loo p a b v → p v 1 ≤ p u 1) (he : e = a ∨ e = b) (hbt : StageInside.Between p u c e) : False := by
  obtain ⟨s, rfl | rfl, h⟩ := A c <;> unfold Rest at h
  · simp only [Distinct.flip_id] at h; exact hider_moves B hp ca cb sa sb su hC hu hmax he hbt h
  · refine hider_moves (base_mirror B) ((Distinct.flip_injective neg_pm).comp hp) cb ca ((sees_flip neg_pm p c b).2 sb)
      ((sees_flip neg_pm p c a).2 sa) ((sees_flip neg_pm p c u).2 su) ((circ_flip B.level.symm).2 hC)
      ((loo_mirror B u).2 hu) (fun v hv => ?_) he.symm (between_flip hbt) h
    simp only [flip_snd]; exact hmax v ((loo_mirror B v).1 hv)

theorem still_facts (hm : 0 < m) {u : Fin n} (hu : Loo p a b u) (sa : SeesOpaque p u a) (sb : SeesOpaque p u b) :
    Facts p a b u := by
  obtain ⟨s, rfl | rfl, h⟩ := A u <;> unfold Rest at h
  · simp only [Distinct.flip_id] at h; exact loose_facts hm B hp hu sa sb h
  · obtain ⟨h1, h2, h3, h4⟩ := loose_facts hm (base_mirror B) ((Distinct.flip_injective neg_pm).comp hp)
      ((loo_mirror B u).2 hu) ((sees_flip neg_pm p u b).2 sb) ((sees_flip neg_pm p u a).2 sa) h
    simp only [sees_flip neg_pm, disc_flip B.level, circ_flip B.level.symm, flip_snd, ← B.level, unit_mirror B] at h1 h2 h4
    exact ⟨fun j j1 j2 ja jb => h1 j j1 j2 jb ja, h2, apV_mirror B h3, fun j j1 j2 ja jb => h4 j j1 j2 jb ja⟩

theorem still_circ {c u : Fin n} (ca : c ≠ a) (cb : c ≠ b) (hC : OnCirc (p a) (p b) (p c))
    (hlt : p c 1 < p a 1) (sa : SeesOpaque p c a) (sb : SeesOpaque p c b) (hu : Loo p a b u) (su : SeesOpaque p c u)
    (hr : ∃ r : ℚ, (Program.unit (p a) (p b) (p c)).2 = -Real.sin (r * Real.pi)) : ApV p a b c := by
  obtain ⟨s, rfl | rfl, h⟩ := A c <;> unfold Rest at h
  · simp only [Distinct.flip_id] at h
    exact fun x y y' hx hy hy' h1 => legal_apart B hp (circ_view B hp ca cb hC hlt sa sb hu su hr h) hx hy hy' h1
  · have hq := (Distinct.flip_injective neg_pm).comp hp
    have hl := circ_view (base_mirror B) hq cb ca ((circ_flip B.level.symm).2 hC)
      (by simp only [flip_snd, ← B.level]; exact hlt) ((sees_flip neg_pm p c b).2 sb)
      ((sees_flip neg_pm p c a).2 sa) ((loo_mirror B u).2 hu) ((sees_flip neg_pm p c u).2 su)
      (by simp only [unit_mirror B]; exact hr) h
    exact apV_mirror B fun x y y' hx hy hy' h1 => legal_apart (base_mirror B) hq hl hx hy hy' h1

/-- **A highest loose robot sees both ends.** -/
theorem still_sees_end {u e : Fin n} (hu : Loo p a b u) (hmax : ∀ v, Loo p a b v → p v 1 ≤ p u 1)
    (he : e = a ∨ e = b) : SeesOpaque p u e :=
  sees_end_of_hider hp B (fun _ _ _ ca cb sa sb su hC hu hmax he hbt =>
    still_hider hp A B ca cb sa sb su hC hu hmax he hbt) hu hmax he

omit A B in
/-- A robot that hides `j` from `u` hides a robot next to it. -/
theorem next_behind {u l j : Fin n} (hlu : l ≠ u) (hlj : l ≠ j) (h : StageInside.Between p u l j) :
    ∃ d, d ≠ u ∧ d ≠ l ∧ SeesOpaque p l d ∧ StageInside.Between p u l d := by
  have nu : ∀ d, StageInside.Between p u l d → d ≠ u := by
    rintro d ⟨t, -, -, e0, e1⟩ rfl
    exact hlu (hp (P_ext (by rw [e0]; ring) (by rw [e1]; ring)))
  by_cases hs : SeesOpaque p l j
  · exact ⟨j, nu j h, hlj.symm, hs, h⟩
  obtain ⟨d, d1, -, ⟨r, r0, r1, f0, f1⟩, d4⟩ := StageInside.nearest hp hs
  obtain ⟨t, t0, t1, e0, e1⟩ := h
  have hk : 0 < t + r * (1 - t) := by nlinarith [mul_pos r0 (sub_pos.2 t1)]
  have hb : StageInside.Between p u l d := by
    refine ⟨t / (t + r * (1 - t)), by positivity, ?_, ?_, ?_⟩
    · rw [div_lt_one hk]; nlinarith [mul_pos r0 (sub_pos.2 t1)]
    · have : p d 0 - p u 0 = (t + r * (1 - t)) * (p j 0 - p u 0) := by rw [f0, e0]; ring
      rw [this, e0]; field_simp
    · have : p d 1 - p u 1 = (t + r * (1 - t)) * (p j 1 - p u 1) := by rw [f1, e1]; ring
      rw [this, e1]; field_simp
  exact ⟨d, nu d hb, d1, d4, hb⟩

omit hp A B in
theorem turn_between {x y z : Fin n} (h : StageInside.Between p x y z) :
    turn (p x) (p y) (p z) = 0 ∧ turn (p y) (p x) (p z) = 0 ∧ turn (p z) (p x) (p y) = 0 := by
  obtain ⟨t, -, -, e0, e1⟩ := h
  unfold turn; rw [e0, e1]
  exact ⟨by ring, by ring, by ring⟩

/-- **A highest loose robot sees everybody.** -/
theorem still_sees_all (hm : 0 < m) {u : Fin n} (hu : Loo p a b u) (hmax : ∀ v, Loo p a b v → p v 1 ≤ p u 1)
    (j : Fin n) : SeesOpaque p u j := by
  have sa := still_sees_end hp A B hu hmax (Or.inl rfl)
  have sb := still_sees_end hp A B hu hmax (Or.inr rfl)
  obtain ⟨F1, F2, F3, F4⟩ := still_facts hp A B hm hu sa sb
  by_contra hcon
  -- among the robots next to `u` that hide somebody take a highest one
  obtain ⟨l, l1, l2, l3, l4⟩ := StageInside.nearest hp hcon
  obtain ⟨c, hc, htop⟩ := Finset.exists_max_image
    (Finset.univ.filter fun c => c ≠ u ∧ SeesOpaque p u c ∧ ∃ d, d ≠ u ∧ d ≠ c ∧ SeesOpaque p c d ∧ StageInside.Between p u c d)
    (fun c => p c 1) ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l1, l4, next_behind hp l1 l2 l3⟩⟩
  obtain ⟨-, cu, sc, d, du, dc, sd, hd⟩ := Finset.mem_filter.1 hc
  obtain ⟨ca, cb⟩ := between_mid B cu.symm dc hd
  obtain ⟨hc1, hcD⟩ := F1 c cu sc ca cb
  have lev : ∀ e, (e = a ∨ e = b) → p e 1 = p a 1 ∧ OnCirc (p a) (p b) (p e) := by
    rintro e (rfl | rfl)
    · exact ⟨rfl, (on_ends B).1⟩
    · exact ⟨B.level.symm, (on_ends B).2⟩
  have see : ∀ e, (e = a ∨ e = b) → SeesOpaque p c e := fun e he => by
    by_contra h
    have hce : c ≠ e := by rcases he with rfl | rfl <;> assumption
    have hue : e ≠ u := by rcases he with rfl | rfl; exacts [hu.1.symm, hu.2.1.symm]
    have se : SeesOpaque p u e := by rcases he with rfl | rfl <;> assumption
    obtain ⟨w, w1, w2, w3, -⟩ := StageInside.nearest hp h
    obtain ⟨wa, wb⟩ := between_mid B w1.symm w2.symm w3
    have hT := (turn_between w3).2.1
    obtain ⟨t, t0, t1, e0, e1⟩ := w3
    have hwC := (seg_in hcD (le_of_eq (lev e he).2) (hp.ne hce) t0 t1 e0 e1).2
    rw [(lev e he).1] at e1
    have h1 : p c 1 < p w 1 := by nlinarith [mul_pos t0 (sub_pos.2 hc1)]
    have h2 : p w 1 < p a 1 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 hc1)]
    by_cases hs : w = u ∨ SeesOpaque p u w
    · exact F3 w c e hs (Or.inr sc) (Or.inr se) hwC w1.symm w2.symm hce hT
    · obtain ⟨hwu, hs⟩ := not_or.1 hs
      obtain ⟨x, x1, x2, x3, x4⟩ := StageInside.nearest hp hs
      have h3 := htop x (Finset.mem_filter.2 ⟨Finset.mem_univ _, x1, x4, next_behind hp x1 x2 x3⟩)
      have h4 := hmax w ⟨wa, wb, h2, hwC⟩
      obtain ⟨r, r0, r1, -, f1⟩ := x3
      have h5 : p w 1 ≤ p x 1 := by rw [f1]; nlinarith [mul_nonneg (sub_nonneg.2 r1.le) (sub_nonneg.2 h4)]
      linarith
  have hsa := see a (Or.inl rfl)
  have hsb := see b (Or.inr rfl)
  have hAp : ApV p a b c := by
    by_cases hC : OnCirc (p a) (p b) (p c)
    · exact still_circ hp A B ca cb hC hc1 hsa hsb hu (StageInside.sees_symm sc) (F4 c cu sc ca cb hC)
    · exact (still_facts hp A B hm ⟨ca, cb, hc1, hC⟩ hsa hsb).2.2.1
  exact hAp u c d (Or.inr (StageInside.sees_symm sc)) (Or.inl rfl) (Or.inr sd) hu.2.2.2 cu du dc.symm (turn_between hd).1

end Still

/-- **If every robot keeps its place in some frame, the state is final.** -/
theorem still_done (hm : 0 < m) (hp : Function.Injective p) (htw : Twice col) (h2 : ∃ i j : Fin n, i ≠ j)
    (A : Still col p) : Done revStep3 n m col p := by
  obtain ⟨a, b, B⟩ := still_base hp A h2
  by_cases hL : ∃ u, Loo p a b u
  · -- somebody is loose
    obtain ⟨x, hx⟩ := hL
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun u => Loo p a b u) (fun u => p u 1)
      ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
    have hu := (Finset.mem_filter.1 hu).2
    have hmax : ∀ v, Loo p a b v → p v 1 ≤ p u 1 := fun v hv =>
      hmax v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    have hs : ∀ j, j ≠ u → SeesOpaque p u j := fun j hj => still_sees_all hp A B hm hu hmax j
    obtain ⟨F1, F2, F3, -⟩ := still_facts hp A B hm hu (hs a hu.1.symm) (hs b hu.2.1.symm)
    have hv : ∀ j, j = u ∨ SeesOpaque p u j := fun j => or_iff_not_imp_left.2 (hs j)
    have H : Diam p a b := ⟨B.level, B.lt, fun j ja jb => by
      by_cases e : j = u
      · rw [e]; exact ⟨hu.2.2.1, F2⟩
      · exact F1 j e (hs j e) ja jb⟩
    have hsee : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j hij => by
      by_contra h
      obtain ⟨l, l1, l2, l3, -⟩ := StageInside.nearest hp h
      obtain ⟨t1, t2, t3⟩ := turn_between l3
      by_cases ci : OnCirc (p a) (p b) (p i)
      swap
      · exact F3 i l j (hv _) (hv _) (hv _) ci l1 hij.symm l2 t1
      by_cases cj : OnCirc (p a) (p b) (p j)
      swap
      · exact F3 j i l (hv _) (hv _) (hv _) cj hij l2 l1.symm t3
      by_cases cl : OnCirc (p a) (p b) (p l)
      swap
      · exact F3 l i j (hv _) (hv _) (hv _) cl l1.symm l2.symm hij t2
      obtain ⟨t, t0, t1, e0, e1⟩ := l3
      exact (seg_in (le_of_eq ci) (le_of_eq cj) (hp.ne hij) t0 t1 e0 e1).2 cl
    exact inside_done hm H hp htw hsee ⟨u, mem_body.2 ⟨hu.1, hu.2.1⟩, fun h => hu.2.2.2 ((unit_onC H.left).1 h)⟩ A
  · -- everybody is on the semicircle
    have hno : ∀ u, ¬ Loo p a b u := fun u hu => hL ⟨u, hu⟩
    have hbl : ∀ j, j ≠ a → j ≠ b → p j 1 < p a 1 ∧ OnCirc (p a) (p b) (p j) := fun j ja jb => by
      have h := still_above hp A B hno ja jb
      exact ⟨h, by_contra fun hC => hno j ⟨ja, jb, h, hC⟩⟩
    have H : Diam p a b := ⟨B.level, B.lt, fun j ja jb => ⟨(hbl j ja jb).1, le_of_eq (hbl j ja jb).2⟩⟩
    have hC : ∀ j, OnC (unitOf p a b j) := fun j => (unit_onC H.left).2 (by
      by_cases ja : j = a
      · rw [ja]; exact (on_ends B).1
      by_cases jb : j = b
      · rw [jb]; exact (on_ends B).2
      exact (hbl j ja jb).2)
    by_cases hc : TwoColours col
    · exact (circle_moves hm H hp htw hC hc A).elim
    · exact oneColour_revStep3 n m col p htw hc hp ⟨a, b, H, hC⟩

/-- **The third revision never waits for ever**: `Waiting revStep3`, as named in `RevisedThree`. In every state that is
not final some robot moves whenever it is active, whatever the frames are. -/
theorem waiting_revStep3 : Waiting revStep3 := by
  intro n m col p htw hp hnd
  by_contra hcon
  push Not at hcon
  refine hnd ?_
  have A : Still col p := fun i => by
    obtain ⟨σ, s, hs, hi, h⟩ := hcon i
    refine ⟨s i, hs i, (rest_iff (hs i)).1 ?_⟩
    have h : stepOf revisedThree col σ s p i = p i := h
    unfold stepOf at h
    rwa [ite_eq_left hi] at h
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i⟩ := hn
    obtain ⟨j, hj, -⟩ := htw i
    exact still_done (Fin.pos (col i)) hp htw ⟨j, i, hj⟩ A
  · have he : ∀ i : Fin n, False := fun i => hn ⟨i⟩
    have hP : PresentColours col = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
      obtain ⟨i, -, -⟩ := Finset.mem_image.1 hc; exact he i
    refine ⟨⟨0, 1, false, fun _ => 0, one_pos, ?_, fun i => (he i).elim⟩, fun σ s _ => funext fun i => (he i).elim⟩
    unfold IsColourIndex
    rw [hP]; simp

end Final

end

end MobilityMatters.Survey.Separation.Opaque.ThreeWaiting
