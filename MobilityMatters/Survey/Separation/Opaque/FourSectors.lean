module

public import MobilityMatters.Survey.Separation.Opaque.FourRise
public import MobilityMatters.Survey.Separation.Opaque.FourStates

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fourth revision: a wrong dive uses up a mark

Hub task #7038, on **our** revised program (fourth revision, `Opaque/RevisedFour.lean`, #7012), never the algorithm as
printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434; the journal version was not read).  The task is
to prove or refute `∃ c, Lemma5R revStep4 c`, the third form of Lemma 5, p. 21.  **It is neither proved nor refuted here.**
By the ruling of the coordinator (24 Dec 2026, notes of #7038) a fifth revision will replace the fourth one, so no long
proof is given.  Proved are the two facts on wrong dives that `RevisedFour` has only by hand, one of them corrected, and a
way to cut `Lemma5R` into three statements.  What names no rule is in `Opaque/FourStates.lean`; the table covers both files.  A **wrong dive** is a dive of a robot `r` to a semicircle that is not that
of its colour.

| source | Lean name | status |
|---|---|---|
| Lemma 5, p. 21, third form | `RevisedThree.Lemma5R` for `revStep4` | OPEN: neither proved nor refuted |
| when the protocol dives | `jump_legit` | PROVED for `act3`, hypotheses: grid state of the view, two colours in sight, the palette is not empty |
| on the grid only one robot can dive wrongly; it is not lower than any other, and its sector is smaller than the number of its colour | `dive_wrong` | PROVED for `act3`, hypotheses: `Wd` (all on the semicircle, on the grid), ends of one colour, every colour that has to go inside is on two robots between the ends |
| "new marks come only from a quiet leader" (`RevisedFour`, by hand) | `new_mark` | PROVED IN A CORRECTED FORM for `act3`: or from a command that names this slot; hypotheses: all on the semicircle, grid state, two colours in sight |
| the state after a wrong dive | `After`, `IsMarked`, `marks` | DEFINED |
| a wrong dive leads to such a state | `after_dive` | PROVED as geometry, hypotheses: all on the semicircle, all others sorted, only `r` moves, its place is as a dive guarantees it (`ThreeInside.Landed`), on a wrong semicircle |
| such states exist, with a marked robot | `after_stale` | PROVED, no hypothesis: the first round of #7000 |
| in such a state everybody sees everybody | `After.sees` | PROVED, hypothesis: `After` |
| the ends and `r` stay; unmarked robots stay (R21) if somebody is marked; an active marked robot moves, to no grid point; no mark is new | `After.round`, `After.other`, `After.holds` | PROVED for `stepBy χ` and every `Chooser χ`, hypotheses: `Fix`, `After`, signs `1` or `-1` |
| the number of marks drops | `After.marks_round` | PROVED for every choice, the same hypotheses; strictly if somebody is marked and anybody moves |
| "a wrong dive ends by the move of a marked robot, and that mark is gone" (`RevisedFour`, by hand) | `wrong_dive_ends`, `wrong_dive_ends_revStep4` | PROVED for every choice, and for `revStep4`, hypotheses: a run, `Fix`, `After`, somebody is marked, one epoch |
| three statements | `LedEnds`, `StaleEnds`, `UnledDrops` | STATED ONLY, for any step rule; tested for `rule4` |
| all wrong dives together are linear | `unled_ends` | PROVED (CONDITIONAL: `UnledDrops St c`) |
| `Lemma5R` from the three | `lemma5R_of_stages`, `exists_lemma5R_revStep4_of` | PROVED (the implication only), for any step rule |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

No survey row is booked.  `Fix` says: ends of one colour, two colours, every colour on two robots, and the numbers of the
grid.  `RevisedFour` is accepted and is not edited, so its docstring still has the two sentences marked "by hand".

## Why all wrong dives should be linear (BY HAND, NOT PROVED, except where a name is given)

1. Let `r` dive wrongly from a grid state.  By `dive_wrong` all others are sorted, `r` is not lower than any of them, and the
   number of its colour is at least 2.
2. Within one epoch a marked robot leaves its slot (`wrong_dive_ends`); if only `r` was marked, no mark is left.  Then `r` sees a
   robot off the grid, goes up, and lands near its old column, so again on top of its half.
3. Whoever moves now packs to the grid point of its rank, which is a plain slot of sector 1.  So `r` is still not sorted, and
   if a robot of another colour than number 1 has moved, two robots are not sorted, and nobody can dive.  So before a
   leader comes, all wrong dives are made by one robot `r`, and each uses up a mark.
4. The order of the heights in each half is kept.  So a robot that has once come to the grid point of its rank comes back to it
   in one epoch.  Hence the packing of all stretches together is linear, too: this is the potential `Psi5`.
5. A new leader shows a quiet code only if all others are sorted and it has no mark to clear (R7).  Then the next mark is right.

**The correction in `new_mark`**: a leader of the *start* may show a command that names a marked slot, and the robot obeys.
The commands that the program gives name plain slots.  So this can happen once for each leader of the start.

## Tests (scratch programs, `ownscratch/lane1/t7038`; no proof, not exact arithmetic)

The rules in Python with 1500 bits; two places count as one if they agree to 250 digits.  The key by which states are merged is
not proved to lose nothing.  All numbers of epochs are lower bounds for the worst case.
* **Whole merged graph of each start** (`exact5.py` of #7012: all sets of active robots, both signs, three draws per free
  choice), starts with several outdated marks and up to two leaders with outdated or wrong codes:

  | robots | starts | most epochs | most wrong dives |
  |---|---|---|---|
  | 6 | 1726 | 17 | 3 |
  | 7 | 790 | 19 | 4 |
  | 8 | 136 | 14 (not computed for 11 starts) | 4 |

  No livelock.  **Control**: the same search for `rule3`, six robots, finds 13 of 127 starts unbounded.
* **Directed adversary** for the structure above (`dir8.py`: `r` on top, as many marked robots of colour number 1 as
  possible, one of them let go per wrong dive): 6, 8, 10, 12, 14 robots, 7392 runs, at most 13, 16, 20, 24, 32 epochs and 5 wrong
  dives; the goal was always reached.
* **The three statements** (`stages8.py`): 27527 adversarial runs of `rule4` from grid starts, 5 to 10 robots.  From every state
  `Led5` the goal came within 1.71 epochs per robot, without a dive and without leaving the grid.  From every other state with a
  leader one of the three goals of `StaleEnds` came within 10 epochs.  After each of the 922 returns to a state without a leader
  `Psi5` was smaller.  `UnledDrops` held with 2 epochs per unit.  A first version of this script read the places in wrong units; its
  numbers are not used.

## For the fifth revision

`Opaque/FourStates.lean` names no rule on top of `act3`, nor does `after_dive`.  The section on `After` is about
`rule4By χ` for every choice with the two known properties; it uses the rule on the semicircle, at the ends, and for a
robot inside with a legal view, not the rises above the ends.  Open are the three statements; the hard one is `UnledDrops`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FourSectors

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl Diam unitOf mem_pos allOthers eq_polar)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Fr Wd pl pl_world frame apart_iff bend_onC view_all world_k
  onC_frame w_others Ap act3_grid two_card sect_num slot_num turn_between seg_in)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (Fix Landed ap_iff disc_all base_diam pl_onC pl_inside)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser chooser_chooseTwo slideBy endDestBy endRuleBy
  circleRuleBy looseRuleBy midRuleBy rule4By stepBy stepBy_chooseTwo)
open MobilityMatters.Survey.Separation.Opaque.FourRise (short_round)
open MobilityMatters.Survey.Separation.Opaque.FourStates

noncomputable section

/-! ## After a wrong dive -/

section After

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b r i j : Fin n} {s : ℝ} {R : View m} {χ : Choice}

/-- **After a wrong dive of robot `r`**: distinct robots in general position; `r` is on an inner semicircle, not that of its
colour; every other robot between the ends is on the outer one, on a slot of its sector.  `R` only carries the numbers of
the grid.  Nothing is said about marks. -/
structure After (R : View m) (col : Fin n → Fin m) (a b : Fin n) (p : Config n) (r : Fin n) : Prop where
  diam : Diam p a b
  inj : Function.Injective p
  apart : Ap p a b
  mem : r ∈ body a b
  inside : ¬ OnC (pl m p a b r)
  wrong : ¬ (Codes.number col (col a) (col r) < R.k ∧
    (pl m p a b r).1 ^ 2 + (pl m p a b r).2 ^ 2 = ((Codes.number col (col a) (col r) : ℝ) / R.k) ^ 2)
  ring : ∃ j : ℕ, 1 ≤ j ∧ j < R.k ∧ (pl m p a b r).1 ^ 2 + (pl m p a b r).2 ^ 2 = ((j : ℝ) / R.k) ^ 2
  good : ∀ j ∈ body a b, j ≠ r → OnC (pl m p a b j) ∧ ¬ R.Arc (pl m p a b j) ∧ 0 < R.idx (pl m p a b j) ∧
    R.Slot (R.idx (pl m p a b j)) ∧ R.sect (R.idx (pl m p a b j)) = Codes.number col (col a) (col j)

/-- The robot is on a marked slot of the outer semicircle. -/
def IsMarked (R : View m) (a b : Fin n) (p : Config n) (j : Fin n) : Prop :=
  j ∈ body a b ∧ OnC (pl m p a b j) ∧ 0 < R.mark (R.idx (pl m p a b j))

/-- The number of marked robots. -/
def marks (R : View m) (a b : Fin n) (p : Config n) : ℕ := (Finset.univ.filter fun j => IsMarked R a b p j).card

/-- A robot between the ends is not terminal. -/
theorem not_term (H : Diam p a b) (ha : i ≠ a) (hb : i ≠ b) : ¬ (LeftTerm (p i) ((allOthers p col i).image Prod.fst) ∨
    RightTerm (p i) ((allOthers p col i).image Prod.fst)) := by
  obtain ⟨h1, h2⟩ := H.between ha hb
  rintro (h | h)
  · rcases h _ (mem_pos.2 ⟨a, ha.symm, rfl⟩) with h | h
    · exact lt_asymm h h1
    · exact h1.ne h.1
  · rcases h _ (mem_pos.2 ⟨b, hb.symm, rfl⟩) with h | h
    · exact lt_asymm h h2
    · exact h2.ne' h.1

namespace After

variable (F : Fix R col a b) (I : After R col a b p r)
include I

theorem ne_ends : r ≠ a ∧ r ≠ b := mem_body.1 I.mem

theorem off : ¬ OnCirc (p a) (p b) (p r) := fun h =>
  I.inside ((pl_onC (Fin.pos (col a)) I.diam I.mem).2 ((unit_onC I.diam.left).2 h))

/-- **Everybody sees everybody** (as `ThreeInside.Phase.sees`). -/
theorem sees : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j hij => by
  by_contra h
  obtain ⟨l, l1, l2, l3, -⟩ := StageInside.nearest I.inj h
  obtain ⟨-, t2, -⟩ := turn_between l3
  obtain ⟨t, t0, t1, e0, e1⟩ := l3
  exact (((ap_iff I.diam).1 I.apart l i
    (seg_in (disc_all I.diam i) (disc_all I.diam j) (I.inj.ne hij) t0 t1 e0 e1).2 l1.symm).2 j l2.symm hij) t2

include F

/-- **What a robot between the ends reads**, in a frame of either sign. -/
theorem view (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b) :
    (rv (pl m p a b) col s i).n = R.n ∧ (rv (pl m p a b) col s i).k = R.k ∧ (rv (pl m p a b) col s i).SameEnds ∧
    (∀ c, (rv (pl m p a b) col s i).rank c = Codes.number col (col a) c) ∧ (rv (pl m p a b) col s i).arcs = ∅ ∧
    ¬ (rv (pl m p a b) col s i).Arc (rv (pl m p a b) col s i).me ∧
    (∀ o, o ∈ (rv (pl m p a b) col s i).onW ↔ ∃ j ∈ body a b, j ≠ i ∧ j ≠ r ∧ o = (refl s (pl m p a b j), col j)) ∧
    (∀ o, o ∈ (rv (pl m p a b) col s i).inner ↔ r ≠ i ∧ o = (refl s (pl m p a b r), col r)) := by
  have U := pl_world F.hm I.diam I.inj F.twice
  obtain ⟨ia, ib⟩ := mem_body.1 hi
  have hn : (rv (pl m p a b) col s i).n = R.n :=
    (show (rv (pl m p a b) col s i).n = n from InnerPoint.viewIn_n U hs i).trans F.n_eq.symm
  have hk : (rv (pl m p a b) col s i).k = R.k := (world_k U s i).trans F.k_eq.symm
  have arc : ∀ j ∈ body a b, ¬ (rv (pl m p a b) col s i).Arc (refl s (pl m p a b j)) := fun j hj h => by
    rw [arc_refl hs, arc_num hn] at h
    by_cases e : j = r
    · rw [e] at h; exact I.inside h.1
    · exact (I.good j hj e).2.1 h
  have hot := fun o => w_others (o := o) (i := i) U hs
  have hrest : ∀ o, o ∈ (rv (pl m p a b) col s i).rest ↔ ∃ j ∈ body a b, j ≠ i ∧ o = (refl s (pl m p a b j), col j) :=
    fun o => by
      refine ⟨fun ho => (hot o).1 (Finset.mem_filter.1 ho).1, fun ho => Finset.mem_filter.2 ⟨(hot o).2 ho, ?_⟩⟩
      obtain ⟨j, hj, -, rfl⟩ := ho; exact arc j hj
  refine ⟨hn, hk, (Codes.sameEnds_iff U hs ia ib).2 F.ends, Codes.rank_eq U F.ends hs ia ib,
    Finset.eq_empty_of_forall_notMem fun o ho => ?_, arc i hi, fun o => ⟨fun ho => ?_, ?_⟩, fun o => ⟨fun ho => ?_, ?_⟩⟩
  · obtain ⟨ho, h⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, -, rfl⟩ := (hot o).1 ho
    exact arc j hj h
  · obtain ⟨ho, hC⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, ji, rfl⟩ := (hrest o).1 ho
    exact ⟨j, hj, ji, fun e => I.inside ((onC_frame hs _).1 (e ▸ hC)), rfl⟩
  · rintro ⟨j, hj, ji, jr, rfl⟩
    exact Finset.mem_filter.2 ⟨(hrest _).2 ⟨j, hj, ji, rfl⟩, (onC_frame hs _).2 (I.good j hj jr).1⟩
  · obtain ⟨ho, hC⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, ji, rfl⟩ := (hrest o).1 ho
    by_cases e : j = r
    · subst e; exact ⟨ji, rfl⟩
    · exact absurd ((onC_frame hs _).2 (I.good j hj e).1) hC
  · rintro ⟨hri, rfl⟩
    exact Finset.mem_filter.2 ⟨(hrest _).2 ⟨r, I.mem, hri, rfl⟩, fun h => I.inside ((onC_frame hs _).1 h)⟩

/-- All robots that `i` sees on the semicircle are sorted. -/
theorem sorted (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b) : (rv (pl m p a b) col s i).GridOK ∧
    ∀ o ∈ (rv (pl m p a b) col s i).onW, (rv (pl m p a b) col s i).Sorted o := by
  obtain ⟨hn, hk, -, hr, hA, hme, hW, -⟩ := I.view F hs hi
  refine ⟨⟨Or.inr ⟨hme, Or.inl (by rw [hA]; simp)⟩, fun o ho => ?_, fun hC _ => ?_⟩, fun o ho => ?_⟩
  · obtain ⟨j, hj, -, jr, rfl⟩ := (hW o).1 ho
    rw [idx_refl, idx_num hn]; exact (I.good j hj jr).2.2.1
  · have e : i ≠ r := fun e => I.inside ((onC_frame hs _).1 (e ▸ hC))
    show 0 < (rv (pl m p a b) col s i).idx (refl s (pl m p a b i))
    rw [idx_refl, idx_num hn]; exact (I.good i hi e).2.2.1
  · obtain ⟨j, hj, -, jr, rfl⟩ := (hW o).1 ho
    unfold View.Sorted
    simp only [idx_refl, hr]
    rw [idx_num hn, slot_num hn hk, sect_num hn]
    exact (I.good j hj jr).2.2.2

/-- The robot at the wrong place inside takes its own place to be right: its view is legal. -/
theorem legit_self (hs : s = 1 ∨ s = -1) : Legit3 (rv (pl m p a b) col s r) (Ap p a b) := by
  obtain ⟨hn, hk, hse, hr, hA, hme, hW, hI⟩ := I.view F hs I.mem
  obtain ⟨hG, hS⟩ := I.sorted F hs I.mem
  have hC : ¬ OnC (rv (pl m p a b) col s r).me := fun h => I.inside ((onC_frame hs _).1 h)
  refine ⟨⟨hG, hse, hS, fun o ho => absurd rfl ((hI o).1 ho).1⟩, Or.inr (Or.inr ⟨hC, ?_⟩), I.apart, ?_⟩
  · obtain ⟨j, j1, j2, j3⟩ := I.ring
    refine ⟨j, j1, hk ▸ j2, ?_⟩
    rw [hk, ← j3]
    show (s * (pl m p a b r).1) ^ 2 + (pl m p a b r).2 ^ 2 = _
    rcases hs with rfl | rfl <;> ring
  · rw [ite_eq_right (by rw [hA]; rintro (h | h); exacts [hme h, Finset.not_nonempty_empty h])]
    exact Or.inr (Or.inl hC)

/-- Nobody else has a legal view: everybody sees `r` at its wrong place. -/
theorem not_legit (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b) (hir : i ≠ r) (g : Prop) :
    ¬ Legit3 (rv (pl m p a b) col s i) g := fun h => by
  obtain ⟨-, hk, -, hr, -, -, -, hI⟩ := I.view F hs hi
  have h1 := h.1.2.2.2 _ ((hI _).2 ⟨hir.symm, rfl⟩)
  unfold View.Settled at h1
  simp only [hr, hk] at h1
  refine I.wrong ⟨h1.1, ?_⟩
  rw [← h1.2]
  show _ = (s * (pl m p a b r).1) ^ 2 + (pl m p a b r).2 ^ 2
  rcases hs with rfl | rfl <;> ring

omit F in
/-- The configuration in a frame of sign `s`, with all that is needed of it. -/
theorem frame_of (hm : 0 < m) (hs : s = 1 ∨ s = -1) : ∃ a' b', (∀ j, j ∈ body a b ↔ j ≠ a' ∧ j ≠ b') ∧
    Diam (fun j => Program.flip s (p j)) a' b' ∧ (Program.flip s (p a) 1 = Program.flip s (p a') 1) ∧
    (∀ x : P, OnCirc (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s x) ↔ OnCirc (p a) (p b) x) ∧
    (∀ x : P, (Program.unit (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s x)).2 =
      (Program.unit (p a) (p b) x).2) ∧
    ∀ i, chart (Revised.viewIn (fun j => Program.flip s (p j)) a' b' col i) = rv (pl m p a b) col s i ∧
      Apart3 (Revised.viewIn (fun j => Program.flip s (p j)) a' b' col i) = Ap p a b := by
  obtain ⟨a', b', hf, H', hun, hch⟩ := frame (col := col) hm I.diam I.inj hs
  refine ⟨a', b', fun j => ?_, H', ?_, fun x => ?_, fun x => ?_, fun i =>
    ⟨hch i, propext (apart_iff hs I.diam I.inj hun i)⟩⟩
  · rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact mem_body
    · exact mem_body.trans and_comm
  · rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rfl
    · simp [Program.flip, I.diam.level]
  · rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Distinct.flip_id]
    · unfold OnCirc
      rw [ThreeInside.midX_flip, ThreeInside.radius_flip]
      simp only [Program.flip, Matrix.cons_val_zero, Matrix.cons_val_one, I.diam.level]
      constructor <;> intro h <;> linarith
  · rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Distinct.flip_id]
    · unfold Program.unit
      simp only
      rw [ThreeInside.radius_flip]
      simp [Program.flip, I.diam.level]

end After

/-- What a rule does to robot `i`, if everybody sees everybody. -/
theorem dest_by (hsee : ∀ i j, i ≠ j → SeesOpaque p i j) (hs : s = 1 ∨ s = -1) (i : Fin n) :
    destOf (fun _ => rule4By χ) col s p i =
      Program.flip s (rule4By χ (Program.flip s (p i)) (allOthers (fun j => Program.flip s (p j)) col i)) := by
  have e : destOf (fun _ => rule4By χ) col s p i = Program.flip s (rule4By χ (Program.flip s (p i))
      (globalView col (fun j => Program.flip s (p j)) i)) := by unfold destOf; rw [view_flip hs]
  rw [e, view_all hsee hs]

namespace After

variable (F : Fix R col a b) (I : After R col a b p r)
include F I

/-- **The ends stay**: `r` is off their semicircle, so no end goes inside.  For every choice. -/
theorem ends_stay (hs : s = 1 ∨ s = -1) (hi : i ∉ body a b) : destOf (fun _ => rule4By χ) col s p i = p i := by
  obtain ⟨a', b', hb, H, -, hC, -, -⟩ := I.frame_of (col := col) F.hm hs
  have hr := (hb r).1 I.mem
  have hoff : ¬ OnCirc (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s (p r)) := fun h => I.off ((hC _).1 h)
  have hq : Function.Injective fun j => Program.flip s (p j) := (Distinct.flip_injective hs).comp I.inj
  rw [dest_by I.sees hs]
  generalize hqd : (fun j => Program.flip s (p j)) = q at *
  have qi : ∀ j, Program.flip s (p j) = q j := fun j => congrFun hqd j
  simp only [qi] at hoff ⊢
  have hii : i = a' ∨ i = b' := by
    by_contra h; push Not at h; exact hi ((hb i).2 h)
  have key : rule4By χ (q i) (allOthers q col i) = q i := by
    unfold rule4By
    rw [ite_eq_right (end_not_holds H hii)]
    rcases hii with rfl | rfl
    · have hB : q b' ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨b', H.ne.symm, rfl⟩
      have hL : LeftTerm (q i) ((allOthers q col i).image Prod.fst) := by
        intro x hx; obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
        by_cases e : l = b'
        · rw [e]; exact Or.inl H.left
        · exact Or.inl (H.between hl e).1
      have hE : rightEnd ((allOthers q col i).image Prod.fst) = q b' := by
        refine InnerPoint.rightEnd_eq hB fun x hx hne => ?_
        obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
        exact (H.between hl fun e => hne (by rw [e])).2
      have hstay : ∀ t, endDestBy χ (q i) (q b') (q i) (allOthers q col i) ((allOthers q col i).image Prod.fst) t = q i :=
        fun t => by
          unfold endDestBy
          rw [ite_eq_right fun h : Leaves3 _ _ _ _ _ _ => hoff
            (h.2.1 _ (mem_pos.2 ⟨r, hr.1, rfl⟩) (hq.ne hr.1) (hq.ne hr.2)).2]
      rw [ite_eq_left (Or.inl hL)]
      unfold endRuleBy
      rw [ite_eq_left, ite_eq_left hL, hE, hstay]
      refine ⟨fun x hx => ?_, _, hB, H.level.symm⟩
      rcases hL x hx with h | h
      · exact h.ne'
      · obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
        by_cases e : l = b'
        · rw [e]; exact H.left.ne'
        · exact (H.between hl e).1.ne'
    · have hA : q a' ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨a', H.ne, rfl⟩
      have hlt : ∀ l, l ≠ i → q l 0 < q i 0 := fun l hl => by
        by_cases e : l = a'
        · rw [e]; exact H.left
        · exact (H.between e hl).2
      have hT : RightTerm (q i) ((allOthers q col i).image Prod.fst) := by
        intro x hx; obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact Or.inl (hlt l hl)
      have hnL : ¬ LeftTerm (q i) ((allOthers q col i).image Prod.fst) := fun h => by
        rcases h _ hA with h | h
        · exact lt_asymm h H.left
        · exact H.left.ne h.1
      have hE : leftEnd ((allOthers q col i).image Prod.fst) = q a' := by
        refine InnerPoint.leftEnd_eq hA fun x hx hne => ?_
        obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
        exact (H.between (fun e => hne (by rw [e])) hl).1
      have hstay : ∀ t, endDestBy χ (q a') (q i) (q i) (allOthers q col i) ((allOthers q col i).image Prod.fst) t = q i :=
        fun t => by
          unfold endDestBy
          rw [ite_eq_right fun h : Leaves3 _ _ _ _ _ _ => hoff
            (h.2.1 _ (mem_pos.2 ⟨r, hr.2, rfl⟩) (hq.ne hr.1) (hq.ne hr.2)).2]
      rw [ite_eq_left (Or.inr hT)]
      unfold endRuleBy
      rw [ite_eq_left, ite_eq_right hnL, hE, hstay]
      refine ⟨fun x hx => ?_, _, hA, H.level⟩
      obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact (hlt l hl).ne
  rw [key, ← qi i, Program.flip_flip hs]

/-- **The robot at the wrong place stays**, as long as nobody else has moved.  For every choice. -/
theorem self_stays (hs : s = 1 ∨ s = -1) : destOf (fun _ => rule4By χ) col s p r = p r := by
  obtain ⟨a', b', hb, H, -, hC, -, hv⟩ := I.frame_of (col := col) F.hm hs
  obtain ⟨ra, rb⟩ := (hb r).1 I.mem
  have hoff : ¬ OnCirc (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s (p r)) := fun h => I.off ((hC _).1 h)
  have hL := I.legit_self F hs
  rw [dest_by I.sees hs]
  obtain ⟨v1, v2⟩ := hv r
  have hk := (I.view F hs I.mem).2.1
  generalize hqd : (fun j => Program.flip s (p j)) = q at *
  have qi : ∀ j, Program.flip s (p j) = q j := fun j => congrFun hqd j
  simp only [qi] at hoff ⊢
  have hbl := H.below r ra rb
  have key : rule4By χ (q r) (allOthers q col r) = q r := by
    unfold rule4By
    split_ifs with h1 h2
    · rfl
    · exact absurd h2 (not_term H ra rb)
    · rw [(InnerPoint.ends H ra rb).1, (InnerPoint.ends H ra rb).2]
      unfold midRuleBy
      rw [ite_eq_right (not_not.2 ⟨H.level, H.left⟩), ite_eq_right hbl.1.ne, ite_eq_right (not_lt.2 hbl.1.le),
        ite_eq_right hoff]
      unfold looseRuleBy
      refine ite_eq_left ⟨ThreeWaiting.clean_all H r, hbl.2, ?_, ?_⟩
      · rw [viewAt_all, ← chart_k, v1, hk, F.k_eq]; exact two_card F.two
      · unfold LegalAt; rw [viewAt_all, v1, v2]; exact hL
  rw [key, ← qi r, Program.flip_flip hs]

/-- **A robot on a plain slot holds** (R21), if somebody else on the semicircle is marked. -/
theorem holds (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b) (hir : i ≠ r) (h0 : R.mark (R.idx (pl m p a b i)) = 0)
    {x : Fin n} (hx : IsMarked R a b p x) :
    Holds (Program.flip s (p i)) (allOthers (fun j => Program.flip s (p j)) col i) := by
  obtain ⟨a', b', hb, H, -, hC, -, hv⟩ := I.frame_of (col := col) F.hm hs
  obtain ⟨ia, ib⟩ := (hb i).1 hi
  obtain ⟨hn, hk, hse, hr, hA, hme, hW, hI⟩ := I.view F hs hi
  obtain ⟨hG, hS⟩ := I.sorted F hs hi
  obtain ⟨g1, g2, g3, g4, g5⟩ := I.good i hi hir
  have hmk : ∀ y, (rv (pl m p a b) col s i).mark y = R.mark y := fun y => by
    unfold View.mark View.off; rw [I_num hn, hn, hk]
  have hxi : x ≠ i := fun e => by have := hx.2.2; rw [e, h0] at this; exact lt_irrefl _ this
  have hxr : x ≠ r := fun e => I.inside (e ▸ hx.2.1)
  have hon : OnCirc (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s (p i)) :=
    (hC _).2 ((unit_onC I.diam.left).1 ((pl_onC F.hm I.diam hi).1 g1))
  have hidx : (rv (pl m p a b) col s i).idx (rv (pl m p a b) col s i).me = R.idx (pl m p a b i) := by
    show (rv (pl m p a b) col s i).idx (refl s (pl m p a b i)) = _
    rw [idx_refl, idx_num hn]
  obtain ⟨v1, v2⟩ := hv i
  generalize hqd : (fun j => Program.flip s (p j)) = q at *
  have qi : ∀ j, Program.flip s (p j) = q j := fun j => congrFun hqd j
  simp only [qi] at hon ⊢
  refine ⟨not_term H ia ib, ?_⟩
  rw [(InnerPoint.ends H ia ib).1, (InnerPoint.ends H ia ib).2]
  refine ⟨⟨H.level, H.left⟩, (H.below i ia ib).1, hon, ?_, ?_⟩
  · rintro ⟨y, hy, hd, -⟩
    obtain ⟨j, -, rfl⟩ := mem_pos.1 hy.1
    exact hd (disc_all H j)
  rw [viewAt_all, v1, v2]
  have hplain : R.Plain (R.idx (pl m p a b i)) := g4.resolve_right (by rw [h0]; exact lt_irrefl _)
  refine ⟨by rw [hk, F.k_eq]; exact two_card F.two, I.apart, hG, hse, ⟨(onC_frame hs _).2 g1, hme⟩, ?_, hA, hS,
    ⟨_, (hW _).2 ⟨x, hx.1, hxi, hxr, rfl⟩, ?_⟩, (refl s (pl m p a b r), col r), ?_, ?_⟩
  · rw [hidx]; unfold View.Plain View.off at hplain ⊢; rw [I_num hn, hn]; exact hplain
  · rw [hmk, idx_refl, idx_num hn]; exact hx.2.2
  · exact Finset.eq_singleton_iff_unique_mem.2 ⟨(hI _).2 ⟨hir.symm, rfl⟩, fun o ho => ((hI o).1 ho).2⟩
  · intro h
    unfold View.Settled at h
    simp only [hr, hk] at h
    refine I.wrong ⟨h.1, ?_⟩
    rw [← h.2]
    show _ = (s * (pl m p a b r).1) ^ 2 + (pl m p a b r).2 ^ 2
    rcases hs with rfl | rfl <;> ring

/-- **What the others do**: for every choice, robot `i` stays, or it comes to a place of the semicircle that is no
rational multiple of `π`, so no grid point; if somebody is marked, only a marked robot can move; and a marked robot that is active does. -/
theorem other (hχ : Chooser χ) (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b) (hir : i ≠ r) :
    (destOf (fun _ => rule4By χ) col s p i = p i ∨
      (OnCirc (p a) (p b) (destOf (fun _ => rule4By χ) col s p i) ∧
        destOf (fun _ => rule4By χ) col s p i 1 < p a 1 ∧
        ¬ ∃ t : ℚ, (Program.unit (p a) (p b) (destOf (fun _ => rule4By χ) col s p i)).2 = -Real.sin (t * Real.pi))) ∧
    ((∃ x, IsMarked R a b p x) → ¬ IsMarked R a b p i → destOf (fun _ => rule4By χ) col s p i = p i) ∧
    (IsMarked R a b p i → destOf (fun _ => rule4By χ) col s p i ≠ p i) := by
  have hH := fun h0 x hx => I.holds F hs hi hir h0 (x := x) hx
  obtain ⟨a', b', hb, H, hlev, hC, hun, hv⟩ := I.frame_of (col := col) F.hm hs
  obtain ⟨ia, ib⟩ := (hb i).1 hi
  obtain ⟨ra, rb⟩ := (hb r).1 I.mem
  obtain ⟨g1, g2, g3, g4, g5⟩ := I.good i hi hir
  have hnL := I.not_legit F hs hi hir (Ap p a b)
  have hq : Function.Injective fun j => Program.flip s (p j) := (Distinct.flip_injective hs).comp I.inj
  have hon : OnCirc (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s (p i)) :=
    (hC _).2 ((unit_onC I.diam.left).1 ((pl_onC F.hm I.diam hi).1 g1))
  have hoff : ¬ OnCirc (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s (p r)) := fun h => I.off ((hC _).1 h)
  have hsq : ∀ i j, i ≠ j → SeesOpaque (fun j => Program.flip s (p j)) i j := fun i j hij =>
    (sees_flip hs p i j).2 (I.sees i j hij)
  obtain ⟨t, ht⟩ : ∃ t : ℚ, (Program.unit (p a) (p b) (p i)).2 = -Real.sin (t * Real.pi) :=
    rat_of_idx (D := numV n m) F.hm (by
      show 0 < (numV n m).idx (pl m p a b i)
      rw [idx_num ((numV_n i.pos F.hm).trans F.n_eq.symm)]; exact g3) g1
  obtain ⟨v1, v2⟩ := hv i
  have hu := hun (p i)
  have hgv : globalView col (fun j => Program.flip s (p j)) i = allOthers (fun j => Program.flip s (p j)) col i :=
    view_all I.sees hs i
  have hback : ∀ y : P, Program.flip s (Program.flip s y) = y := Program.flip_flip hs
  have e0 := dest_by (χ := χ) (col := col) I.sees hs i
  have hsr := short_round (col := col) (x := i) (h := r) hχ (base_diam H) hq ia ib hon (H.below i ia ib).1
    (hsq _ _ ia) (hsq _ _ ib) hir.symm ra rb (Or.inr ⟨(H.below r ra rb).2, hoff⟩)
  rw [hgv] at hsr
  have hnLA : ¬ LegalAt (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s (p i))
      (allOthers (fun j => Program.flip s (p j)) col i) := by
    unfold LegalAt; rw [viewAt_all (fun j => Program.flip s (p j)) a' b' i, v1, v2]; exact hnL
  have h1 : destOf (fun _ => rule4By χ) col s p i = p i ∨
      (OnCirc (p a) (p b) (destOf (fun _ => rule4By χ) col s p i) ∧
        destOf (fun _ => rule4By χ) col s p i 1 < p a 1 ∧
        ¬ ∃ t : ℚ, (Program.unit (p a) (p b) (destOf (fun _ => rule4By χ) col s p i)).2 = -Real.sin (t * Real.pi)) := by
    rw [e0]
    rcases hsr with h | ⟨h1, h2, h3⟩ | ⟨h, -⟩
    · left
      have h : rule4By χ (Program.flip s (p i)) (allOthers (fun j => Program.flip s (p j)) col i) = Program.flip s (p i) := h
      rw [h, hback]
    · right
      refine ⟨(hC _).1 (by rw [hback]; exact h1), ?_, ?_⟩
      · have h4 : (Program.flip s (p a')) 1 = p a 1 := hlev.symm
        rw [← h4]; exact h2
      · rw [← hun, hback]; exact h3
    · exact absurd h hnLA
  refine ⟨h1, fun ⟨x, hx⟩ h => ?_, fun h => ?_⟩
  · have h5 := hH (Nat.eq_zero_of_not_pos fun h' => h ⟨hi, g1, h'⟩) x hx
    rw [e0]; unfold rule4By; rw [ite_eq_left h5, hback]
  · -- a marked robot is on no plain slot, and does not hold; it is at a rational place
    intro h6
    have hnH : ¬ Holds (Program.flip s (p i)) (allOthers (fun j => Program.flip s (p j)) col i) := fun h7 => by
      obtain ⟨-, -, -, -, -, h8⟩ := h7
      rw [(InnerPoint.ends H ia ib).1, (InnerPoint.ends H ia ib).2, viewAt_all (fun j => Program.flip s (p j)) a' b' i, v1] at h8
      have h9 := h8.2.2.2.2.2.1.2.2
      have hn := (I.view F hs hi).1
      change (rv (pl m p a b) col s i).off ((rv (pl m p a b) col s i).idx (refl s (pl m p a b i))) ≤ _ at h9
      rw [idx_refl, idx_num hn] at h9
      have h10 := h.2.2
      unfold View.mark at h10
      split_ifs at h10 with h11
      · unfold View.off at h9 h11; rw [hn] at h9; omega
      · exact lt_irrefl _ h10
    have hz := ThreeDistinct.own_not (col := col) (i := i) hq
    rw [hgv] at hz
    have hA : Program.flip s (p a') ∈ (allOthers (fun j => Program.flip s (p j)) col i).image Prod.fst :=
      mem_pos.2 ⟨a', ia.symm, rfl⟩
    have hB : Program.flip s (p b') ∈ (allOthers (fun j => Program.flip s (p j)) col i).image Prod.fst :=
      mem_pos.2 ⟨b', ib.symm, rfl⟩
    have hbl := (H.below i ia ib).1
    have e1 : rule4By χ (Program.flip s (p i)) (allOthers (fun j => Program.flip s (p j)) col i) =
        slideBy χ (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s (p i))
          ((allOthers (fun j => Program.flip s (p j)) col i).image Prod.fst) := by
      unfold rule4By
      rw [ite_eq_right hnH, ite_eq_right (not_term H ia ib), (InnerPoint.ends H ia ib).1, (InnerPoint.ends H ia ib).2]
      unfold midRuleBy
      rw [ite_eq_right (not_not.2 ⟨H.level, H.left⟩), ite_eq_right hbl.ne, ite_eq_right (not_lt.2 hbl.le), ite_eq_left hon]
      unfold circleRuleBy
      rw [ite_eq_right, ite_eq_left]
      · right
        refine ⟨t, ?_⟩
        rw [viewAt_all (fun j => Program.flip s (p j)) a' b' i]
        exact hu.trans ht
      · rintro ⟨-, h7 | h7⟩
        · exact h7 _ ⟨mem_pos.2 ⟨r, hir.symm, rfl⟩, hq.ne ra, hq.ne rb, (H.below r ra rb).1, hoff⟩
        · exact hnLA h7.2
    have hgd := FourRise.slideBy_good hχ H.left hA hB hz hon hbl
    rw [← e1] at hgd
    refine FourRise.good_no_ratPt hA hB H.level H.left hgd ?_
    have e2 : rule4By χ (Program.flip s (p i)) (allOthers (fun j => Program.flip s (p j)) col i) = Program.flip s (p i) := by
      rw [e0] at h6; rw [← hback (rule4By χ _ _), h6]
    rw [e2]
    exact FourRise.ratPt_of H.left hon hbl (hu.trans ht)

end After

/-! ### One round -/

theorem step_by (σ : Set (Fin n)) (s : Fin n → ℝ) (i : Fin n) : stepBy χ n m col σ s p i =
    if i ∈ σ then destOf (fun _ => rule4By χ) col (s i) p i else p i := rfl

namespace After

variable (F : Fix R col a b) (I : After R col a b p r)
include F I

/-- **One round after a wrong dive**, for every choice of the free places and all signs: the ends and `r` keep their
places; no mark is new; an active marked robot leaves its slot; and as long as somebody is marked, only marked robots
move, and each that moves has lost its mark. -/
theorem round (hχ : Chooser χ) (σ : Set (Fin n)) {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∀ i, i ∉ body a b → stepBy χ n m col σ s p i = p i) ∧ stepBy χ n m col σ s p r = p r ∧
    (∀ j, IsMarked R a b (stepBy χ n m col σ s p) j → IsMarked R a b p j ∧ stepBy χ n m col σ s p j = p j) ∧
    (∀ j ∈ σ, IsMarked R a b p j → stepBy χ n m col σ s p j ≠ p j) ∧
    ((∃ x, IsMarked R a b p x) → ∀ j, stepBy χ n m col σ s p j ≠ p j → IsMarked R a b p j) := by
  have h1 : ∀ i, i ∉ body a b → stepBy χ n m col σ s p i = p i := fun i hi => by
    rw [step_by]; split_ifs
    · exact I.ends_stay F (hs i) hi
    · rfl
  have h2 : stepBy χ n m col σ s p r = p r := by
    rw [step_by]; split_ifs
    · exact I.self_stays F (hs r)
    · rfl
  have ea := h1 a fun h => (mem_body.1 h).1 rfl
  have eb := h1 b fun h => (mem_body.1 h).2 rfl
  have hpl : ∀ j, pl m (stepBy χ n m col σ s p) a b j = cp (numV n m) (p a) (p b) (stepBy χ n m col σ s p j) := fun j => by
    unfold pl; rw [ea, eb]
  have hni : ¬ IsMarked R a b p r := fun h => I.inside h.2.1
  refine ⟨h1, h2, fun j hj => ?_, fun j hjσ hj => ?_, fun hx j hj => ?_⟩
  · by_cases e : stepBy χ n m col σ s p j = p j
    · obtain ⟨k1, k2, k3⟩ := hj
      rw [hpl j, e] at k2 k3
      exact ⟨⟨k1, k2, k3⟩, e⟩
    · exfalso
      have hjr : j ≠ r := fun h => e (h ▸ h2)
      have hjσ : j ∈ σ := by by_contra h; exact e (by rw [step_by, ite_eq_right h])
      have e1 : stepBy χ n m col σ s p j = destOf (fun _ => rule4By χ) col (s j) p j := by rw [step_by, ite_eq_left hjσ]
      obtain ⟨k1, k2, k3⟩ := hj
      rw [hpl j] at k2 k3
      rw [e1] at e k2 k3
      have k4 := ((I.other F hχ (hs j) k1 hjr).1.resolve_left e).2.2
      refine k4 (rat_of_idx (D := numV n m) F.hm ?_ k2)
      rw [idx_num ((numV_n j.pos F.hm).trans F.n_eq.symm)]
      refine Nat.pos_of_ne_zero fun h => ?_
      rw [h] at k3; unfold View.mark at k3; norm_num at k3
  · rw [step_by, ite_eq_left hjσ]
    exact (I.other F hχ (hs j) hj.1 fun h => hni (h ▸ hj)).2.2 hj
  · by_contra hm
    have hjσ : j ∈ σ := by by_contra h; exact hj (by rw [step_by, ite_eq_right h])
    by_cases hb : j ∈ body a b
    · by_cases hjr : j = r
      · exact hj (hjr ▸ h2)
      · exact hj (by rw [step_by, ite_eq_left hjσ]; exact (I.other F hχ (hs j) hb hjr).2.1 hx hm)
    · exact hj (h1 j hb)

/-- **The number of marks never grows in such a round, and it drops if anybody moves while somebody is marked.** -/
theorem marks_round (hχ : Chooser χ) (σ : Set (Fin n)) {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    marks R a b (stepBy χ n m col σ s p) ≤ marks R a b p ∧
      ((∃ x, IsMarked R a b p x) → stepBy χ n m col σ s p ≠ p →
        marks R a b (stepBy χ n m col σ s p) < marks R a b p) := by
  obtain ⟨-, -, h3, -, h5⟩ := I.round F hχ σ hs
  have hsub : (Finset.univ.filter fun j => IsMarked R a b (stepBy χ n m col σ s p) j) ⊆
      Finset.univ.filter fun j => IsMarked R a b p j := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (h3 j (Finset.mem_filter.1 hj).2).1⟩
  refine ⟨Finset.card_le_card hsub, fun hx hne => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, stepBy χ n m col σ s p j ≠ p j := by
    by_contra h; push Not at h; exact hne (funext h)
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h5 hx j hj⟩, fun h => hj (h3 j (Finset.mem_filter.1 h).2).2⟩)

end After

/-- **A wrong dive uses up a mark within one epoch.**  In a run, for every choice of the free places: let robot `r` be at a
wrong place inside and somebody marked.  Then before the end of the epoch there is a first round in which anything
changes; in it `r` keeps its place, a marked robot leaves its slot, and the number of marks drops.  This is the sentence
that `Opaque/RevisedFour.lean` marks as "by hand, not proved". -/
theorem wrong_dive_ends (hχ : Chooser χ) (F : Fix R col a b) {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t u : ℕ}
    (hr : Run (stepBy χ) col σ c) (I : After R col a b (c t) r) (hx : ∃ x, IsMarked R a b (c t) x)
    (hu : RoundEpoch σ t u) : ∃ v, t ≤ v ∧ v < u ∧ (∀ w, t ≤ w → w ≤ v → c w = c t) ∧ c (v + 1) r = c t r ∧
      (∃ j, IsMarked R a b (c t) j ∧ c (v + 1) j ≠ c t j) ∧ marks R a b (c (v + 1)) < marks R a b (c t) := by
  obtain ⟨x, hx'⟩ := id hx
  obtain ⟨y, y1, y2, y3⟩ := hu.2 x
  have hex : ∃ v, t ≤ v ∧ v < u ∧ c (v + 1) ≠ c v := by
    by_contra h
    push Not at h
    have hall : ∀ d, t + d ≤ y → c (t + d) = c t := fun d => by
      induction d with
      | zero => intro _; rfl
      | succ d ih => intro hd; exact (h (t + d) (by omega) (by omega)).trans (ih (by omega))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le y1
    obtain ⟨s, hs, e⟩ := hr.step (t + d)
    have h1 := h (t + d) y1 y2
    rw [e, hall d le_rfl] at h1
    exact (I.round F hχ (σ (t + d)) hs).2.2.2.1 x y3 hx' (congrFun h1 x)
  obtain ⟨v1, v2, v3⟩ := Nat.find_spec hex
  have hmin : ∀ w, t ≤ w → w < Nat.find hex → c (w + 1) = c w := fun w h1 h2 => by
    by_contra h; exact Nat.find_min hex h2 ⟨h1, h2.trans v2, h⟩
  generalize Nat.find hex = v at *
  have hall : ∀ d, t + d ≤ v → c (t + d) = c t := fun d => by
    induction d with
    | zero => intro _; rfl
    | succ d ih => intro hd; exact (hmin (t + d) (by omega) (by omega)).trans (ih (by omega))
  have hcon : ∀ w, t ≤ w → w ≤ v → c w = c t := fun w h1 h2 => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1; exact hall d h2
  obtain ⟨s, hs, e⟩ := hr.step v
  rw [hcon v v1 le_rfl] at e v3
  obtain ⟨-, k2, -, -, k5⟩ := I.round F hχ (σ v) hs
  refine ⟨v, v1, v2, hcon, by rw [e]; exact k2, ?_, ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, c (v + 1) j ≠ c t j := by
      by_contra h; push Not at h; exact v3 (funext h)
    exact ⟨j, k5 hx j (by rw [← e]; exact hj), hj⟩
  · rw [e]; exact (I.marks_round F hχ (σ v) hs).2 hx (by rw [← e]; exact v3)

/-- The same for the fourth revision itself. -/
theorem wrong_dive_ends_revStep4 (F : Fix R col a b) {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t u : ℕ}
    (hr : Run revStep4 col σ c) (I : After R col a b (c t) r) (hx : ∃ x, IsMarked R a b (c t) x)
    (hu : RoundEpoch σ t u) : ∃ v, t ≤ v ∧ v < u ∧ (∀ w, t ≤ w → w ≤ v → c w = c t) ∧ c (v + 1) r = c t r ∧
      (∃ j, IsMarked R a b (c t) j ∧ c (v + 1) j ≠ c t j) ∧ marks R a b (c (v + 1)) < marks R a b (c t) :=
  wrong_dive_ends chooser_chooseTwo F (by rw [stepBy_chooseTwo]; exact hr) I hx hu

/-- **A wrong dive leads to such a state**: all robots on the semicircle, all others sorted, and only `r` moves, to a
place as `RevisedThree.dive` guarantees it (`ThreeInside.Landed`), on a semicircle that is not that of its colour. -/
theorem after_dive (H : Diam p a b) (hp : Function.Injective p) (hC : ∀ i, OnC (unitOf p a b i))
    (hr : r ∈ body a b) (hG : ∀ j ∈ body a b, j ≠ r → OnC (pl m p a b j) ∧ ¬ R.Arc (pl m p a b j) ∧
      0 < R.idx (pl m p a b j) ∧ R.Slot (R.idx (pl m p a b j)) ∧
        R.sect (R.idx (pl m p a b j)) = Codes.number col (col a) (col j))
    {q : Config n} (hq : ∀ i, i ≠ r → q i = p i) {x : ℕ} (x1 : 1 ≤ x) (x2 : x < R.k)
    (hx : x ≠ Codes.number col (col a) (col r))
    (hL : Landed (p a) (p b) (Finset.univ.image p) ((x : ℝ) / R.k) (q r)) : After R col a b q r := by
  obtain ⟨ra, rb⟩ := mem_body.1 hr
  have ea := hq a ra.symm
  have eb := hq b rb.symm
  have hR := H.radius_pos
  have hk : (0 : ℝ) < R.k := by exact_mod_cast (Nat.zero_lt_of_lt x2)
  have hx0 : (0 : ℝ) ≤ (x : ℝ) / R.k := by positivity
  have hx3 : (x : ℝ) / R.k < 1 := (div_lt_one hk).2 (by exact_mod_cast x2)
  have hmem : ∀ i, p i ∈ Finset.univ.image p := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have H' : Diam q a b := by
    refine ⟨by rw [ea, eb]; exact H.level, by rw [ea, eb]; exact H.left, fun i ia ib => ?_⟩
    rw [ea, eb]
    by_cases h : i = r
    · rw [h]
      refine ⟨hL.low, ?_⟩
      show _ ≤ _
      rw [hL.circ, mul_pow]
      have := pow_le_one₀ (n := 2) hx0 hx3.le
      nlinarith [sq_nonneg (radius (p a) (p b))]
    · rw [hq i h]; exact H.below i ia ib
  have hsq : (unitOf q a b r).1 ^ 2 + (unitOf q a b r).2 ^ 2 = ((x : ℝ) / R.k) ^ 2 := by
    unfold unitOf Program.unit
    simp only
    rw [ea, eb, div_pow, div_pow, ← add_div, hL.circ, mul_pow, mul_div_cancel_right₀ _ (pow_pos hR 2).ne']
  have hin : ¬ OnC (unitOf q a b r) := fun h => by
    unfold OnC at h
    rw [hsq] at h
    exact (pow_lt_one₀ hx0 hx3 two_ne_zero).ne h
  have hpr : pl m q a b r = unitOf q a b r := pl_inside hin
  have hpj : ∀ j, j ≠ r → pl m q a b j = pl m p a b j := fun j hj => by unfold pl; rw [ea, eb, hq j hj]
  refine ⟨H', fun i j hij => ?_, (ap_iff H').2 fun y z hy hzy => ?_, hr, by rw [hpr]; exact hin, ?_,
    ⟨x, x1, x2, by rw [hpr]; exact hsq⟩, fun j hj hjr => by rw [hpj j hjr]; exact hG j hj hjr⟩
  · by_cases h : i = r
    · by_cases h' : j = r
      · rw [h, h']
      · rw [h, hq j h'] at hij
        exact absurd (congrArg (fun v : P => v 0) hij.symm) (hL.column _ (hmem j))
    · by_cases h' : j = r
      · rw [h', hq i h] at hij
        exact absurd (congrArg (fun v : P => v 0) hij) (hL.column _ (hmem i))
      · rw [hq i h, hq j h'] at hij; exact hp hij
  · have hyr : y = r := by
      by_contra h
      rw [ea, eb, hq y h] at hy
      exact hy ((unit_onC H.left).1 (hC y))
    subst hyr
    rw [hq z hzy]
    refine ⟨hL.column _ (hmem z), fun z' h1 h2 h3 => hL.line _ (hmem z) _ (hmem z') (hp.ne h2) ?_⟩
    rw [hq z' h1] at h3
    rw [← h3]; unfold turn; ring
  · rintro ⟨-, h⟩
    rw [hpr, hsq] at h
    have h1 := (pow_left_inj₀ hx0 (by positivity) two_ne_zero).1 h
    rw [div_left_inj' hk.ne'] at h1
    exact hx (by exact_mod_cast h1)

end After

/-! ## The statements on `After` are not empty -/

section Example

open Classical
open MobilityMatters.Survey.Separation.Opaque.ThreeSectors
open MobilityMatters.Survey.Separation.Opaque.TwoLanding (L0 R0 l00 l01 r00 r01 mid_LR rad_LR onCirc_LR)

/-- **The first round of #7000 ends in such a state**, and one robot is marked: the six robots of `ThreeSectors.base 1`,
robot `2` after its dive. -/
theorem after_stale : ∃ u : P, Fix (Rb 1) lcol 0 1 ∧ After (Rb 1) lcol 0 1 (place u (gp (-1) 1)) 2 ∧
    ∃ x, IsMarked (Rb 1) 0 1 (place u (gp (-1) 1)) x := by
  have hf : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13 := Or.inl rfl
  have A := base_arcs hf
  have hR : (Rb 1).n = 6 := rv6_n A 2
  have hK : (Rb 1).k = 2 := rv6_k A 2
  have F : Fix (Rb 1) lcol 0 1 := ⟨by norm_num, lcol_twice, lcol_two, rfl, hR, by rw [hK]; exact lcol_card.symm⟩
  have ha : L0 ∈ (allOthers (base 1) lcol 2).image Prod.fst := mem_S (p := base 1) 0 (by decide)
  have hb : R0 ∈ (allOthers (base 1) lcol 2).image Prod.fst := mem_S (p := base 1) 1 (by decide)
  obtain ⟨c1, c2, -⟩ := gp_spec (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (f := 1) le_rfl (by norm_num)
  have hW : insert (gp 1 1) ((allOthers (base 1) lcol 2).image Prod.fst) = Finset.univ.image (base 1) := by
    ext y
    rw [Finset.mem_insert, mem_pos, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨j, -, h⟩)
      · exact ⟨2, Finset.mem_univ _, rfl⟩
      · exact ⟨j, Finset.mem_univ _, h⟩
    · rintro ⟨j, -, h⟩
      by_cases e : j = 2
      · exact Or.inl (by rw [← h, e]; rfl)
      · exact Or.inr ⟨j, e, h⟩
  have hL := ThreeInside.landed (m := 2) (r := 1 / 2) (by norm_num) ends_lt ha hb ((onCirc_LR _).2 c1) (by rw [l01]; exact c2)
    (by norm_num) (by norm_num) (by
      have h0 := gp_pos (f := 1) le_rfl (by norm_num)
      rw [mid_LR, rad_LR, sub_zero, abs_of_pos h0]
      have := gp_strip; norm_num; linarith)
  rw [hW] at hL
  have sorted : ∀ j ∈ body (0 : Fin 6) 1, j ≠ 2 → j = 3 ∨ j = 4 ∨ j = 5 := fun j hj h => (mem_b.1 hj).resolve_left h
  have hG : ∀ j ∈ body (0 : Fin 6) 1, j ≠ 2 → OnC (pl 2 (base 1) 0 1 j) ∧ ¬ (Rb 1).Arc (pl 2 (base 1) 0 1 j) ∧
      0 < (Rb 1).idx (pl 2 (base 1) 0 1 j) ∧ (Rb 1).Slot ((Rb 1).idx (pl 2 (base 1) 0 1 j)) ∧
        (Rb 1).sect ((Rb 1).idx (pl 2 (base 1) 0 1 j)) = Codes.number lcol (lcol 0) (lcol j) := fun j hj h => by
    have h1 := rb_sorted hf (sorted j hj h)
    refine ⟨A.semi.onC j, rb_arc hf hj, ?_, h1.1, ?_⟩
    · show 0 < (Rb 1).idx (wp (gp 1 1) (gp (-1) 1) j)
      rw [rb_idx hf hj]; exact (ix_range hf hj).2.1
    · exact h1.2.trans (rb_rank hf _)
  refine ⟨ThreeInside.diveTo 2 L0 R0 (gp 1 1) (Finset.univ.image (base 1)) (1 / 2), F, after_dive (p := base 1) A.diam A.inj A.onC (mem_b.2 (by decide)) hG
    (fun i hi => place_two (gp 1 1) _ (gp (-1) 1) hi) (x := 1) le_rfl (by rw [hK]; norm_num) ?_ ?_, 5, ?_⟩
  · have h5 : Codes.number lcol (lcol 0) (lcol 2) = 2 := (ThreeWaiting.number_top (col := lcol) 0).trans lcol_card
    omega
  · have e : ((1 : ℕ) : ℝ) / (Rb 1).k = 1 / 2 := by rw [hK]; norm_num
    rw [e]; exact hL
  · have h5 : (5 : Fin 6) ∈ body (0 : Fin 6) 1 := mem_b.2 (by decide)
    have e : ∀ u : P, pl 2 (place u (gp (-1) 1)) 0 1 5 = wp (gp 1 1) (gp (-1) 1) 5 := fun u => rfl
    refine ⟨h5, ?_, ?_⟩
    · rw [e]; exact A.semi.onC 5
    · rw [e, rb_idx hf h5]
      show 0 < (Rb 1).mark 8
      unfold View.mark View.off; rw [numI hR, hR, hK]; norm_num

end Example

/-! ## The assembly for the fourth revision -/

/-- The assembly for the fourth revision.  Its hypotheses are proved nowhere, so `Lemma5R revStep4 c` stays open. -/
theorem exists_lemma5R_revStep4_of (h : ∃ c₁ c₂ c₃, LedEnds revStep4 c₁ ∧ StaleEnds revStep4 c₂ ∧ UnledDrops revStep4 c₃) :
    ∃ c, Lemma5R revStep4 c := by
  obtain ⟨c₁, c₂, c₃, h1, h2, h3⟩ := h
  exact ⟨_, lemma5R_of_stages h1 h2 h3⟩

end

end MobilityMatters.Survey.Separation.Opaque.FourSectors
