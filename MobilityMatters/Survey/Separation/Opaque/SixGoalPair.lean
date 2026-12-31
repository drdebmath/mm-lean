module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalTwoTops

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots reach a `Pair` from every start

Hub task #7512 (continues #7501, `Opaque/SixGoalTwoTops.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; Lemma 2 / Lemma 3, pp. 18-19).
**Six robots form a `Pair` within 109 epochs from every start, for every `Chooser χ`** (`sixGoalPair_all`).  A `Pair` is: the two ends are on one level and all other robots are lower.
All three items of the task are proved without a further hypothesis on the start or on the run: level ends (`sixGoalPair_level`), not one column (`sixGoalPair_broad`), one column (`sixGoalPair_column`).
**`Goal3` for six robots, `FiveCircleFlagGoal χ 6 K`, stays OPEN for every `K`**: what happens after the first `Pair` is not treated here.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of the
side `o` (1 right, -1 left).  `Broad p`: the robots are not all in one column.  A departure (`FiveLosses.DepartsAt o`): the end of the side `o` goes inwards in this round.  A top robot is one on the highest level.
"Round" in the table is `SixGoalTwoTopsRound χ col τ s p q`: `Chooser χ`, one round of `step5` from `p` to `q`, both with distinct positions, `Broad p`, no `Pair` in `p`.  "No `Pair`" is assumed of the rounds of the
window only in lemmas that end in a contradiction or in a fact about these rounds; the main theorems do not have it.

| statement | Lean name | hypotheses | status |
|---|---|---|---|
| (1) from level ends a `Pair` within 108 epochs | `sixGoalPair_level` | `Chooser χ`, `n = 6` | PROVED |
| (2) from every start that is not one column a `Pair` within 108 epochs | `sixGoalPair_broad`, `sixGoalPair_window` | `Chooser χ`, `n = 6` | PROVED |
| (3) from every start a `Pair` within 109 epochs | `sixGoalPair_all` | `Chooser χ`, `n = 6` | PROVED |
| from one column not one column within one epoch | `sixGoalPair_column` | `Chooser χ`, `Run`, one epoch | PROVED, every `n` |
| the two ends never go inwards in the same round | `sixGoalPair_both` | Round | PROVED, every `n` |
| nobody comes above the highest level | `sixGoalPair_below` | Round | PROVED, every `n` |
| each end goes inwards within `4 n + 3` epochs | `sixGoalPair_departs` | `Chooser χ`, `Run`, `Broad`, no `Pair` in the window | PROVED, every `n` |
| its three parts: `n + 1`, `n` and `2 n + 2` epochs | `sixGoalPair_rise`, `sixGoalPair_empty`, `SixGoal.sixGoal_clear` | as before, no departure of this end | PROVED, every `n` |
| a side of at most two robots, once shut, has no departure and stays shut | `SixGoalPairShut.stays`, `SixGoalPairShut.next` | Round, `z` a top robot between the ends that rests, nobody comes to the side | PROVED, every `n` |
| at one top level one of the two ends goes inwards at most once | `sixGoalPair_once`, `sixGoalPair_same` | `Chooser χ`, `Run`, `Broad`, no `Pair`, `n ≤ 6` for the second | PROVED |
| after a round in which `e` goes inwards and the other top robot `z` sinks, on every side of at most two robots | `sixGoalPair_leave` | `n = 6`, `SixGoalTwoTopsLeave`, `SixGoalTurnsRound` (so `Chooser χ`, distinct positions, `Broad`, signs, not `Level`), no `Pair` in `q`, a departure in the round, `t = 1 ∨ t = -1`, `SixGoalFewRoundsTwo t q z` | PROVED |
| a drop of the top level in a round in which the end `e` goes inwards: one other top robot `z`, it sinks, and the state after the round holds for every side of `z` with at most two robots | `sixGoalPair_drop` | `n = 6`, `SixGoalTwoTopsRound` (so `Chooser χ`, distinct positions, `Broad`, signs, no `Pair` in `p`), no `Pair` in `q`, `o = 1 ∨ o = -1`, `Outer o p e`, `o * q e 0 < o * p e 0`, every robot below `p e 1` after the round | PROVED |
| the first drop of the top level after a departure leaves a side that stays shut | `sixGoalPair_first` | `n = 6`, `Chooser χ`, `Run`, `Broad (c d)`, `d ≤ k`, `SixGoalFewRoundsSame c M d k` (one top level `M`), no `Pair` in rounds `d` to `k + 1`, a departure in round `d`, every robot below `M` in round `k + 1` | PROVED |
| the top level drops in the window, if it is not the same top level in the whole window | `sixGoalPair_drops` | `Chooser χ`, `Run`, `Broad (c d)`, no `Pair` in rounds `d` to `T`, `M` is attained at `d` and every robot is at most `M` at `d`, `¬ SixGoalFewRoundsSame c M d T` | PROVED, every `n` |
| this state lasts, and its side has no departure | `SixGoalPairKeep.next`, `sixGoalPair_forever` | Round / `Run`, no `Pair`, `n = 6` | PROVED |
| `Goal3` for six robots | `FiveCircleFlag.FiveCircleFlagGoal χ 6 K` | | OPEN |

**The proof.**  Suppose there is no `Pair` for `4 * 27` epochs.  In every 27 epochs each end goes inwards (`sixGoalPair_departs`).  Take the first departure.  With one top level in the next two times 27 epochs each end
would go inwards twice, against `sixGoalPair_same`; so the top level drops.  Before the first drop an end `e` goes inwards and the only other top robot `z` sinks (`SixGoalTwoTops`; both ends at once is
excluded by `sixGoalPair_both`).  After it only ends are on top, or `z` is on top with a side of at most two lower robots.  From then on this side has no departure, against `sixGoalPair_departs`.
The step from "ends not level" to "no `Pair`" is the point: with level ends and a third robot on their level the lemmas of #7467-#7501 still hold where they are used here.  For this
`SixGoalTwoTops.lean` got a section `Free` (`SixGoalTwoTopsRound` and its lemmas), and `sixGoalTwoTops_noSink` and `SixGoalTwoTopsLeave.tops` ask for no `Pair` in place of ends that are not level.

**Where `FiveLevelStart.lean` uses `n = 5`** (the lead of the task; all its lemmas are typed for `Fin 5`).  In the proof: `_behind` (here `SixGoal.sixGoal_side`), `_fifth`, `One`, `Two` and their lemmas, `_unseen`, `_first`, `_overLeads`,
`_twoLeads`, `_after`, `_pair`.  Only in the type: `_go`, `_good`, `_step`, `_top`, `_stuck`, `_ways`, `_left`, `_right`, `_outer`, `_keep`, `_over`, `_hides`, `_sinks`, `_free`, `_ends`, `_high`, `_calm`, `_drop`.

**Search before the proof** (evidence, not a proof): about 241 000 random starts of six robots with level ends and one to four other robots on or above that level, and 115 000 runs continued after a departure, 1500-bit arithmetic, 5 CPU minutes:
every run had a `Pair` after at most 3 epochs and at most one departure.

**Not formalised.**  The constants 108 and 109 are not claimed to be best; the search suggests far smaller ones.  How many departures there are before the `Pair` is not bounded.  Seven or more robots: `sixGoalPair_same` and the
lemmas on the first drop use six.  What happens after the `Pair`, and so `Goal3`, Theorem 1 for six robots and every statement about the algorithm as printed.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalPair

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside (fiveInside_neg)
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveFar (FiveFarBrief fiveFarWidth)
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole (fiveFourWhole_cos fiveFourWhole_turn)
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoalFewRounds
open MobilityMatters.Survey.Separation.Opaque.SixGoalDrops
open MobilityMatters.Survey.Separation.Opaque.SixGoalSteep
open MobilityMatters.Survey.Separation.Opaque.SixGoalPassing
open MobilityMatters.Survey.Separation.Opaque.SixGoalTurns
open MobilityMatters.Survey.Separation.Opaque.SixGoalTops
open MobilityMatters.Survey.Separation.Opaque.SixGoalFour
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (aim5_eq slide5_short inward_step)
open MobilityMatters.Survey.Separation.Opaque.FiveUnled (lower_on)
open MobilityMatters.Survey.Separation.Opaque.SixGoalHidden
open MobilityMatters.Survey.Separation.Opaque.FiveHidden (fiveHidden_circleFrame)
open MobilityMatters.Survey.Separation.Opaque.SixGoalHiddenOut
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag (FiveCircleFlagLeads)

noncomputable section

open Classical
open MobilityMatters.Survey.Separation.Opaque.SixGoalTwoTops
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)

section Rounds

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a c e f h k l z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

/-- **No round brings a robot above the highest level**, as long as there is no `Pair` (`sixGoalFewRounds_below` asks for ends that are not level). -/
theorem sixGoalPair_below (V : SixGoalTwoTopsRound χ col τ s p q) (top : ∀ i, p i 1 ≤ p z 1) (j : Fin n) : q j 1 ≤ p z 1 := by
  have R := V.round
  have ends : ∀ o, o = 1 ∨ o = -1 → Outer o p j → q j 1 ≤ p z 1 := fun o ho he => by
    by_cases hσ : j ∈ τ
    swap
    · rw [R.idle j hσ]; exact top j
    by_cases hov : Over p j
    · obtain ⟨-, ⟨k, -, h1⟩, -⟩ := R.climb o j ho V.hb he hσ hov
      rw [h1]; exact top k
    · rcases R.top o j ho V.hb he hov with h | ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]; exact top j
      · rw [h]; exact top j
      · obtain ⟨c, h', G⟩ := V.go ho he h
        linarith [G.dep, G.xc, top j]
  by_cases h1 : Outer 1 p j
  · exact ends 1 (Or.inl rfl) h1
  by_cases h2 : Outer (-1) p j
  · exact ends (-1) (Or.inr rfl) h2
  have h := sixGoal_inner (τ := τ) (col := col) V.ch V.hp V.hb V.hs top h1 h2
  rw [← V.eq] at h
  rcases h with h | h
  · rw [h]; exact top j
  · exact h.le

/-- `sixGoal_inner` for such a round. -/
theorem sixGoalPair_inner (V : SixGoalTwoTopsRound χ col τ s p q) (top : ∀ i, p i 1 ≤ p z 1) (n1 : ¬ Outer 1 p l) (n2 : ¬ Outer (-1) p l) : q l = p l ∨ q l 1 < p z 1 := by
  have h := sixGoal_inner (τ := τ) (col := col) V.ch V.hp V.hb V.hs top n1 n2
  rwa [← V.eq] at h

/-- `sixGoal_side` for such a round. -/
theorem sixGoalPair_side (V : SixGoalTwoTopsRound χ col τ s p q) (top : ∀ i, p i 1 ≤ p z 1) (ho : o = 1 ∨ o = -1) (h : o * p z 0 < o * p l 0) : o * p z 0 < o * q l 0 := by
  rw [V.eq]; exact sixGoal_side V.ch V.hp V.hb V.hs top ho h

/-- An end on the top level that does not go inwards keeps its level and stays the end. -/
theorem sixGoalPair_keep (V : SixGoalTwoTopsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (top : ∀ i, p i 1 ≤ p e 1) (hd : ¬ FiveLosses.DepartsAt o p q) :
    Outer o q e ∧ q e 1 = p e 1 := by
  refine ⟨(sixGoal_outer V.round V.hb ho he hd).1, ?_⟩
  rcases V.round.top o e ho V.hb he (fun ⟨j, h⟩ => not_le.2 h (top j)) with h | ⟨-, h⟩ | ⟨h, -⟩
  · rw [h]
  · exact h
  · exact absurd ⟨e, he, h⟩ hd

/-- An end that goes inwards leaves the top level. -/
theorem sixGoalPair_falls (V : SixGoalTwoTopsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hlt : o * q e 0 < o * p e 0) : q e 1 < p e 1 ∧ ∀ i, p i 1 ≤ p e 1 := by
  obtain ⟨c, h, G⟩ := V.go ho he hlt
  exact ⟨by linarith [G.dep, G.xc], G.top⟩

/-- **Who is on the old top level after the round** rested between the ends, or is an end after it. -/
theorem sixGoalPair_who (V : SixGoalTwoTopsRound χ col τ s p q) (top : ∀ i, p i 1 ≤ p z 1) (hl : q l 1 = p z 1) :
    (¬ Outer 1 p l ∧ ¬ Outer (-1) p l ∧ q l = p l) ∨ ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ Outer o q l := by
  have ends : ∀ o : ℝ, o = 1 ∨ o = -1 → Outer o p l → Outer o q l := fun o ho he => by
    refine (sixGoal_outer V.round V.hb ho he fun ⟨e', he', hlt⟩ => ?_).1
    obtain rfl := outer_unique he' he
    linarith [(sixGoalPair_falls V ho he hlt).1, top e']
  by_cases h1 : Outer 1 p l
  · exact Or.inr ⟨1, Or.inl rfl, ends 1 (Or.inl rfl) h1⟩
  by_cases h2 : Outer (-1) p l
  · exact Or.inr ⟨-1, Or.inr rfl, ends (-1) (Or.inr rfl) h2⟩
  exact Or.inl ⟨h1, h2, (sixGoalPair_inner V top h1 h2).resolve_right (by rw [hl]; exact lt_irrefl _)⟩

/-- **A lower robot that is not in front of the partner `c` of an end `e` that goes inwards is hidden from `e` by a higher one**, which is strictly between the two and below the top level. -/
theorem sixGoalPair_ray (hp : Function.Injective p) (he : Outer o p e) (G : FiveGoalGo m o p e c h x) (lk : p k 1 < p e 1) (hk : o * p k 0 ≤ o * p c 0) :
    ∃ l, o * p c 0 < o * p l 0 ∧ p k 1 < p l 1 ∧ p l 1 < p e 1 := by
  have g : FiveGoalGeo (-o) p e c h := fiveGoal_geo (o := -o) (by rw [neg_neg]; exact G)
  have he' : Outer (- -o) p e := by rw [neg_neg]; exact he
  have ke : k ≠ e := fun h => by rw [h] at lk; exact lt_irrefl _ lk
  obtain ⟨l, t, -, -, -, t0, t1, -, e1, l1, -, l2⟩ := fiveGoal_ray hp he' g ke lk (fiveGoal_hidden g ke lk (by linarith))
  refine ⟨l, by linarith, ?_, l1⟩
  nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 lk)]

/-- **The two ends never go inwards in the same round**, for every number of robots, unless they are a `Pair`.  A lower robot in front of one partner would be hidden from the other end by a higher
one in front of the other partner, and so on without end. -/
theorem sixGoalPair_both (V : SixGoalTwoTopsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hf : Outer (-o) p f) (h1 : o * q e 0 < o * p e 0)
    (h2 : -o * q f 0 < -o * p f 0) : False := by
  obtain ⟨c, h, G⟩ := V.go ho he h1
  obtain ⟨c', h', G'⟩ := V.go (fiveInside_neg ho) hf h2
  have lf : p f 1 = p e 1 := le_antisymm (G.top f) (G'.top e)
  have sr : ∀ j, j ≠ e → o * p j 0 < o * p e 0 := fun j => fiveGoal_strict he G.top
  have sl : ∀ j, j ≠ f → -o * p j 0 < -o * p f 0 := fun j => fiveGoal_strict hf G'.top
  obtain ⟨j, je, jf, lj⟩ : ∃ j, j ≠ e ∧ j ≠ f ∧ p j 1 = p e 1 := by
    by_contra hno
    push Not at hno
    exact V.hN o e f ⟨ho, he, hf, outer_opp V.hb ho he hf, lf, fun j a b => lt_of_le_of_ne (G.top j) (hno j a b)⟩
  have cc : o * p c' 0 ≤ o * p c 0 := by
    by_contra hc
    by_cases ce : c' = e
    · have sc := G'.sc
      rw [ce] at sc
      exact fiveGoal_level_block ho (by linarith [sl j jf]) (sr j je) (lj.trans lf.symm) lf.symm sc
    · exact fiveGoal_level_block ho (not_le.1 hc) (sr c' ce) (G'.lc.trans (lf.trans G.lc.symm)) G.lc.symm (StageInside.sees_symm G.sc)
  have ch : o * p c 0 < o * p h 0 := by linarith [G.x1, G.x2, G.xc]
  have hl : p h 1 < p e 1 := lt_of_le_of_ne (G.top h) fun e' =>
    fiveGoal_level_block ho ch (sr h G.he) (e'.trans G.lc.symm) G.lc.symm (StageInside.sees_symm G.sc)
  obtain ⟨k, hk, hm⟩ := (Finset.univ.filter fun k => p k 1 < p e 1 ∧ (o * p k 0 < o * p c' 0 ∨ o * p c 0 < o * p k 0)).exists_max_image (fun k => p k 1)
    ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, Or.inr ch⟩⟩
  obtain ⟨-, lk, hk⟩ := Finset.mem_filter.1 hk
  rcases hk with hk | hk
  · obtain ⟨l, a1, a2, a3⟩ := sixGoalPair_ray V.hp he G lk (by linarith)
    exact not_le.2 a2 (hm l (Finset.mem_filter.2 ⟨Finset.mem_univ _, a3, Or.inr a1⟩))
  · obtain ⟨l, a1, a2, a3⟩ := sixGoalPair_ray V.hp hf G' (k := k) (by rw [lf]; exact lk) (by linarith)
    exact not_le.2 a2 (hm l (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← lf]; exact a3, Or.inl (by linarith)⟩))

/-- The two robots of `Ends` are the ends of the two sides. -/
theorem sixGoalPair_two {a b : Fin n} (E : Ends p a b) : Outer (-1) p a ∧ Outer 1 p b := by
  refine ⟨fun j hj => Or.inl ?_, fun j hj => Or.inl ?_⟩
  · by_cases h : j = b
    · rw [h]; linarith [E.1]
    · linarith [(E.2 j hj h).1]
  · by_cases h : j = a
    · rw [h]; linarith [E.1]
    · linarith [(E.2 j h hj).2]

/-- **Only ends on the top level and no `Pair`: the ends are not level**, so the lemmas about `SixGoalClear` before level ends apply. -/
theorem sixGoalPair_clear (hN : ∀ o e f, ¬ Pair o p e f) (ho : o = 1 ∨ o = -1) (H : SixGoalClear o p f) : ¬ Level p := fun ⟨a, b, E, lab⟩ => by
  obtain ⟨ea, eb⟩ := sixGoalPair_two E
  have low : ∀ j, j ≠ b → j ≠ a → p j 1 < p f 1 := fun j h1 h2 => H.low j (fun h => h1 (outer_unique h eb)) fun h => h2 (outer_unique h ea)
  have lb : p b 1 = p f 1 := by
    rcases ho with rfl | rfl
    · rw [outer_unique eb H.out]
    · rw [← lab, outer_unique ea H.out]
  exact hN 1 b a ⟨Or.inl rfl, eb, ea, by linarith [E.1], lab, fun j h1 h2 => by rw [lb]; exact low j h1 h2⟩

end Rounds

section Shut

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a c e f h k l z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **The side `o` of the top robot `z` is shut**: all robots further out than `z` are lower, or the end is on the level of `z` and all others there are lower and in the inner third. -/
def SixGoalPairShut (o : ℝ) (p : Config n) (z : Fin n) : Prop :=
  (∀ l, o * p z 0 < o * p l 0 → p l 1 < p z 1) ∨ ∃ e, Outer o p e ∧ o * p z 0 < o * p e 0 ∧ p e 1 = p z 1 ∧
    ∀ k, k ≠ e → o * p z 0 < o * p k 0 → p k 1 < p z 1 ∧ 3 * (o * p k 0 - o * p z 0) ≤ o * p e 0 - o * p z 0

/-- The end of a shut side does not go inwards. -/
theorem SixGoalPairShut.stays (S : SixGoalPairShut o p z) (V : SixGoalTwoTopsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p z 1) (nz : ¬ Outer o p z) :
    ¬ FiveLosses.DepartsAt o p q := fun ⟨e, he, hlt⟩ => by
  obtain ⟨le, -, xe, h, he', xh, -, wide⟩ := V.past ho top (fun h => nz (by rw [h]; exact he)) he hlt
  rcases S with S | ⟨e', h1, -, -, S⟩
  · exact absurd (S e xe) (by rw [le]; exact lt_irrefl _)
  · obtain rfl := outer_unique h1 he
    linarith [(S h he' xh).2]

/-- **A shut side of at most two robots stays shut** in a round in which `z` rests and nobody comes to this side. -/
theorem SixGoalPairShut.next (S : SixGoalPairShut o p z) (V : SixGoalTwoTopsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p z 1) (nz : ¬ Outer o p z)
    (nz' : ¬ Outer (-o) p z) (tw : SixGoalFewRoundsTwo o p z) (hz : q z = p z) (gain : ∀ l, o * p z 0 < o * q l 0 → o * p z 0 < o * p l 0) : SixGoalPairShut o q z := by
  have hd := S.stays V ho top nz
  unfold SixGoalPairShut
  rw [hz]
  by_cases hl : ∃ l, o * p z 0 < o * p l 0
  swap
  · exact Or.inl fun l h => absurd ⟨l, gain l h⟩ hl
  obtain ⟨l0, hl0⟩ := hl
  obtain ⟨e, he⟩ := exists_outer V.hp z ho
  obtain ⟨f, hf⟩ := exists_outer V.hp z (fiveInside_neg ho)
  have xe : o * p z 0 < o * p e 0 := hl0.trans_le (he.le l0)
  have fz : f ≠ z := fun h => nz' (by rw [← h]; exact hf)
  have xf : o * p f 0 ≤ o * p z 0 := by linarith [hf.le z]
  have mid : ∀ l, l ≠ e → o * p z 0 < o * p l 0 → ¬ Outer 1 p l ∧ ¬ Outer (-1) p l := fun l le xl => fiveGoal_mid ho he hf le fun h => by rw [h] at xl; linarith
  obtain ⟨he', xe'⟩ := sixGoal_outer V.round V.hb ho he hd
  rcases S with S | ⟨e', h1, -, le, S⟩
  · have low : ∀ l, l ≠ e → o * p z 0 < o * p l 0 → q l 1 < p z 1 := fun l h1 h2 => by
      rcases sixGoalPair_inner V top (mid l h1 h2).1 (mid l h1 h2).2 with h | h
      · rw [h]; exact S l h2
      · exact h
    by_cases up : q e 1 = p z 1
    · right
      have hσ : e ∈ τ := by
        by_contra h
        rw [V.round.idle e h] at up
        linarith [S e xe]
      have far := sixGoal_arrive (col := col) (τ := τ) (z := z) V.ch V.hp V.hb V.hs ho he hσ (S e xe) (fun k lk => not_lt.1 fun h => by linarith [S k h]) (by rw [← V.eq]; exact up)
      rw [← V.eq] at far
      refine ⟨e, he', by linarith, up, fun k ke xk => ⟨low k ke (gain k xk), ?_⟩⟩
      have := sixGoal_within V.round (mid k ke (gain k xk)).1 (mid k ke (gain k xk)).2 ho he
      linarith
    · left
      intro l xl
      by_cases h : l = e
      · rw [h]; exact lt_of_le_of_ne (sixGoalPair_below V top e) up
      · exact low l h (gain l xl)
  · obtain rfl := outer_unique h1 he
    right
    refine ⟨e', he', by linarith, by rw [(sixGoalPair_keep V ho he (by rw [le]; exact top) hd).2, le], fun k ke xk => ?_⟩
    have xk := gain k xk
    obtain ⟨lk, tk⟩ := S k ke xk
    have rest : q k = p k := by
      rw [V.eq]
      refine (sixGoal_nearest (col := col) (τ := τ) V.ch V.hp V.hb V.hs top (mid k ke xk).1 (mid k ke xk).2 ho fz xf xk lk fun i xi h => ?_).resolve_right ?_
      · rcases tw i k e' xi xk xe with h' | h' | h'
        · rw [h'] at h; exact lt_irrefl _ h
        · rw [h'] at h; linarith
        · exact ke h'
      · rintro ⟨-, a', b', -, bk, -, lb, hb'⟩
        have xb := hb' e' (by linarith)
        rcases tw b' k e' (xk.trans xb) xk xe with h' | h' | h'
        · exact bk h'
        · rw [h', le] at lb; linarith
        · exact ke h'
    rw [rest]
    exact ⟨lk, by linarith⟩

end Shut

section Wait

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o t : ℝ} {a c e f h k l z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **The top robot `z` waits with a shut side `o` of at most two robots**: `z` is alone in its column with robots on both sides, and no other robot between the ends is on its level. -/
structure SixGoalPairWait (o : ℝ) (p : Config n) (z : Fin n) : Prop where
  top : ∀ i, p i 1 ≤ p z 1
  right : ∃ e, o * p z 0 < o * p e 0
  left : ∃ f, o * p f 0 < o * p z 0
  col : ∀ l, l ≠ z → p l 0 ≠ p z 0
  low : ∀ l, l ≠ z → ¬ Outer 1 p l → ¬ Outer (-1) p l → p l 1 < p z 1
  few : SixGoalFewRoundsTwo o p z
  shut : SixGoalPairShut o p z

/-- The state after the first drop of the top level: the side `o` stays shut, or only ends are on the top level. -/
def SixGoalPairKeep (o : ℝ) (p : Config n) : Prop := (∃ z, SixGoalPairWait o p z) ∨ ∃ (t : ℝ) (f : Fin n), (t = 1 ∨ t = -1) ∧ SixGoalClear t p f

/-- **After a round in which `e` goes inwards and the other top robot `z` sinks**, on every side of at most two robots. -/
theorem sixGoalPair_leave (n6 : n = 6) (H : SixGoalTwoTopsLeave m o p q z e h f) (V : SixGoalTurnsRound χ col τ s p q) (hN' : ∀ o e f, ¬ Pair o q e f) (hd : FiveLosses.DepartsAt o p q)
    (ht : t = 1 ∨ t = -1) (tw : SixGoalFewRoundsTwo t q z) : SixGoalPairKeep t q := by
  obtain ⟨hc, xf, xe⟩ := H.free n6 V hd
  have ho := H.ho
  have sides : (∃ e, t * q z 0 < t * q e 0) ∧ ∃ f, t * q f 0 < t * q z 0 := by
    rcases ho with rfl | rfl <;> rcases ht with rfl | rfl
    · exact ⟨⟨e, xe⟩, f, xf⟩
    · exact ⟨⟨f, by linarith⟩, e, by linarith⟩
    · exact ⟨⟨f, by linarith⟩, e, by linarith⟩
    · exact ⟨⟨e, xe⟩, f, xf⟩
  rcases H.tops n6 V hN' hd with ⟨g, ⟨o', ho', hg⟩, lg⟩ | lone | ⟨g, ge, gz, gh, -, og, lg, low⟩
  · refine Or.inr ⟨o', g, ho', hg, fun i => ?_, fun i n1 n2 => lg i fun h => ?_⟩
    · by_cases h : i = g
      · rw [h]
      · exact (lg i h).le
    · rw [h] at n1 n2
      rcases ho' with rfl | rfl
      · exact n1 hg
      · exact n2 hg
  · refine Or.inl ⟨z, fun i => ?_, sides.1, sides.2, hc, fun l lz _ _ => lone l lz, tw, Or.inl fun l xl => lone l fun h => by rw [h] at xl; exact lt_irrefl _ xl⟩
    by_cases h : i = z
    · rw [h]
    · exact (lone i h).le
  · have xg : o * q z 0 < o * q g 0 := xe.trans_le (og.le e)
    have xh : o * q z 0 < o * q h 0 := H.rightStay V (by linarith [H.heir.1, H.wide])
    have tn : t = -o := by
      have : t ≠ o := fun h' => by
        rw [h'] at tw
        rcases tw e g h xe xg xh with h1 | h1 | h1
        · exact ge h1.symm
        · exact H.G.he h1.symm
        · exact gh h1
      rcases ho with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all
    refine Or.inl ⟨z, fun i => ?_, sides.1, sides.2, hc, fun l lz n1 n2 => low l lz fun h => ?_, tw, Or.inl fun l xl => low l (fun h => ?_) fun h => ?_⟩
    · by_cases h1 : i = z
      · rw [h1]
      by_cases h2 : i = g
      · rw [h2, lg]
      exact (low i h1 h2).le
    · rw [h] at n1 n2
      rcases ho with rfl | rfl
      · exact n1 og
      · exact n2 og
    · rw [h] at xl; exact lt_irrefl _ xl
    · rw [h, tn] at xl; linarith

/-- **A drop of the top level in a round in which the end `e` goes inwards**: there was one other top robot `z`, it sinks, and the state after the round holds for every side of `z` with at most two robots. -/
theorem sixGoalPair_drop (n6 : n = 6) (V : SixGoalTwoTopsRound χ col τ s p q) (hN' : ∀ o e f, ¬ Pair o q e f) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hlt : o * q e 0 < o * p e 0)
    (drop : ∀ l, q l 1 < p e 1) : ∃ z h f, SixGoalTwoTopsLeave m o p q z e h f ∧ SixGoalTurnsRound χ col τ s p q ∧ (∀ l, l ≠ z → l ≠ e → p l 1 < p z 1) ∧ p z 1 = p e 1 ∧
      ∀ t : ℝ, (t = 1 ∨ t = -1) → SixGoalFewRoundsTwo t q z → SixGoalPairKeep t q := by
  have hd : FiveLosses.DepartsAt o p q := ⟨e, he, hlt⟩
  have top := (sixGoalPair_falls V ho he hlt).2
  have hL : ¬ Level p := fun ⟨a, b, E, lab⟩ => by
    obtain ⟨ea, eb⟩ := sixGoalPair_two E
    obtain ⟨f, hf⟩ := exists_outer V.hp e (fiveInside_neg ho)
    have lf : p f 1 = p e 1 := by
      rcases ho with rfl | rfl
      · rw [outer_unique hf ea, outer_unique he eb, lab]
      · rw [neg_neg] at hf; rw [outer_unique hf eb, outer_unique he ea, lab]
    by_cases hd' : FiveLosses.DepartsAt (-o) p q
    · obtain ⟨f', hf', hlt'⟩ := hd'
      exact sixGoalPair_both V ho he hf' hlt hlt'
    · have := (sixGoalPair_keep V (fiveInside_neg ho) hf (by rw [lf]; exact top) hd').2
      linarith [drop f]
  have W := V.turns hL
  obtain ⟨z, ze, lz, two⟩ := sixGoalTwoTops_two n6 W ho he hd drop
  obtain ⟨h, f, -, -, hz | H⟩ := sixGoalTwoTops_leave W ho he hd ze lz two
  · have := drop z
    rw [hz, lz] at this; exact absurd this (lt_irrefl _)
  · exact ⟨z, h, f, H, W, two, lz, fun t ht tw => sixGoalPair_leave n6 H W hN' hd ht tw⟩

/-- The waiting robot is no end. -/
theorem SixGoalPairWait.mid (I : SixGoalPairWait o p z) : ¬ Outer o p z ∧ ¬ Outer (-o) p z := by
  obtain ⟨⟨e, he⟩, f, hf⟩ := I.right, I.left
  exact ⟨fun h => by linarith [h.le e], fun h => by linarith [h.le f]⟩

/-- No end of the sides `o` and `-o` is no end of the sides 1 and -1. -/
theorem sixGoalPair_ends (ho : o = 1 ∨ o = -1) (h1 : ¬ Outer o p z) (h2 : ¬ Outer (-o) p z) : ¬ Outer 1 p z ∧ ¬ Outer (-1) p z := by
  rcases ho with rfl | rfl
  · exact ⟨h1, h2⟩
  · rw [neg_neg] at h2; exact ⟨h2, h1⟩

/-- **The shut side has no departure, and the state goes on**, for six robots without a `Pair`. -/
theorem SixGoalPairWait.next (n6 : n = 6) (I : SixGoalPairWait o p z) (V : SixGoalTwoTopsRound χ col τ s p q) (hN' : ∀ o e f, ¬ Pair o q e f) (ho : o = 1 ∨ o = -1) :
    ¬ FiveLosses.DepartsAt o p q ∧ SixGoalPairKeep o q := by
  have hd := I.shut.stays V ho I.top I.mid.1
  refine ⟨hd, ?_⟩
  obtain ⟨n1, n2⟩ := sixGoalPair_ends ho I.mid.1 I.mid.2
  have ho' := fiveInside_neg ho
  have below := sixGoalPair_below V I.top
  -- who is on one side of `z` before the round is there after it, and conversely
  have back : ∀ l, o * p z 0 < o * q l 0 → l ≠ z → o * p z 0 < o * p l 0 := fun l h lz => by
    by_contra h'
    have h2 : o * p l 0 < o * p z 0 := lt_of_le_of_ne (not_lt.1 h') fun h => I.col l lz (sixGoalTwoTops_eq ho h)
    linarith [sixGoalPair_side V I.top ho' (l := l) (by linarith)]
  by_cases hz : q z = p z
  · left
    refine ⟨z, by rw [hz]; exact below, ?_, ?_, fun l lz => ?_, fun l lz m1 m2 => ?_, fun i j k xi xj xk => ?_, ?_⟩
    · obtain ⟨e, he⟩ := I.right
      exact ⟨e, by rw [hz]; exact sixGoalPair_side V I.top ho he⟩
    · obtain ⟨f, hf⟩ := I.left
      exact ⟨f, by rw [hz]; linarith [sixGoalPair_side V I.top ho' (l := f) (by linarith)]⟩
    · rw [hz]
      intro h
      rcases lt_or_gt_of_ne (sixGoalTwoTops_col ho (I.col l lz)) with h1 | h1
      · have := sixGoalPair_side V I.top ho' (l := l) (by linarith)
        rw [h] at this; exact lt_irrefl _ this
      · have := sixGoalPair_side V I.top ho h1
        rw [h] at this; exact lt_irrefl _ this
    · rw [hz]
      refine lt_of_le_of_ne (below l) fun h => ?_
      rcases sixGoalPair_who V I.top h with ⟨a1, a2, a3⟩ | ⟨t, rfl | rfl, a1⟩
      · have := I.low l lz a1 a2
        rw [← a3, h] at this; exact lt_irrefl _ this
      · exact m1 a1
      · exact m2 a1
    · rw [hz] at xi xj xk
      have nz : ∀ i, o * p z 0 < o * q i 0 → i ≠ z := fun i h h' => by rw [h', hz] at h; exact lt_irrefl _ h
      exact I.few i j k (back i xi (nz i xi)) (back j xj (nz j xj)) (back k xk (nz k xk))
    · exact I.shut.next V ho I.top I.mid.1 I.mid.2 I.few hz fun l h => back l h fun h' => by rw [h', hz] at h; exact lt_irrefl _ h
  -- `z` sinks, so an end is on its level
  have hσ : z ∈ τ := by by_contra h; exact hz (V.round.idle z h)
  obtain ⟨a, b, K, ⟨h1, -⟩ | ⟨hs, hab⟩⟩ := fiveGoal_high (fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ ho) I.top
  · rw [← V.eq] at h1; exact absurd h1 hz
  rw [← V.eq] at hs
  obtain ⟨w, wz, lw⟩ : ∃ w, w ≠ z ∧ p w 1 = p z 1 := by
    rcases hab with h | h
    · exact ⟨a, K.na, h.symm⟩
    · exact ⟨b, K.nb, h.symm⟩
  by_cases hM : ∃ l, q l 1 = p z 1
  · obtain ⟨l, hl⟩ := hM
    rcases sixGoalPair_who V I.top hl with ⟨a1, a2, a3⟩ | ⟨t, ht, a1⟩
    · exfalso
      by_cases lz : l = z
      · rw [lz] at hl; linarith [hs.1]
      · have := I.low l lz a1 a2
        rw [← a3, hl] at this; exact lt_irrefl _ this
    · refine Or.inr ⟨t, l, ht, a1, fun i => by rw [hl]; exact below i, fun i m1 m2 => ?_⟩
      rw [hl]
      refine lt_of_le_of_ne (below i) fun h => ?_
      rcases sixGoalPair_who V I.top h with ⟨a1, a2, a3⟩ | ⟨t, rfl | rfl, a1⟩
      · by_cases lz : i = z
        · rw [lz] at h; linarith [hs.1]
        · have := I.low i lz a1 a2
          rw [← a3, h] at this; exact lt_irrefl _ this
      · exact m1 a1
      · exact m2 a1
  have drop : ∀ l, q l 1 < p z 1 := fun l => lt_of_le_of_ne (below l) fun h => hM ⟨l, h⟩
  have wo : Outer (-o) p w := by
    by_contra h
    have h2 : Outer o p w := by
      by_contra h'
      obtain ⟨b1, b2⟩ := sixGoalPair_ends ho h' h
      exact absurd (I.low w wz b1 b2) (by rw [lw]; exact lt_irrefl _)
    have := (sixGoalPair_keep V ho h2 (by rw [lw]; exact I.top) hd).2
    linarith [drop w]
  have wd : FiveLosses.DepartsAt (-o) p q := by
    by_contra h
    have := (sixGoalPair_keep V ho' wo (by rw [lw]; exact I.top) h).2
    linarith [drop w]
  obtain ⟨w', hw', hlt⟩ := wd
  obtain rfl := outer_unique hw' wo
  obtain ⟨z', h, f, H, W, two, lz', key⟩ := sixGoalPair_drop n6 V hN' ho' wo hlt (by rw [lw]; exact drop)
  obtain rfl : z = z' := by
    by_contra hne
    have := two z hne wz.symm
    rw [lz', lw] at this; exact lt_irrefl _ this
  refine key o ho fun i j k xi xj xk => ?_
  have bk : ∀ i, o * q z 0 < o * q i 0 → o * p z 0 < o * p i 0 := fun i hi => by
    have iz : i ≠ z := fun h => by rw [h] at hi; exact lt_irrefl _ hi
    by_contra h'
    have h2 : o * p i 0 < o * p z 0 := lt_of_le_of_ne (not_lt.1 h') fun h => I.col i iz (sixGoalTwoTops_eq ho h)
    linarith [H.rightStay W (r := i) (by linarith)]
  exact I.few i j k (bk i xi) (bk j xj) (bk k xk)

/-- One round of the state after the first drop. -/
theorem SixGoalPairKeep.next (n6 : n = 6) (K : SixGoalPairKeep o p) (V : SixGoalTwoTopsRound χ col τ s p q) (hN' : ∀ o e f, ¬ Pair o q e f) (ho : o = 1 ∨ o = -1) :
    ¬ FiveLosses.DepartsAt o p q ∧ SixGoalPairKeep o q := by
  rcases K with ⟨z, I⟩ | ⟨t, f, ht, C⟩
  · exact I.next n6 V hN' ho
  · have hL := sixGoalPair_clear V.hN ht C
    refine ⟨fun ⟨e, he, hlt⟩ => sixGoal_noDeparture V.round V.hb hL C ⟨o, e, ho, he, hlt⟩, Or.inr ⟨t, f, ht, ?_⟩⟩
    rw [V.eq]; exact sixGoal_clearNext V.ch V.hp V.hb V.hs hL ht C

end Wait

section Runs

variable {n m N : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o M : ℝ} {e f h i j z : Fin n} {χ : Choice} {r T a b k d : ℕ}

/-- A resting robot that is no end of a side in round `T` was none in the rounds before. -/
theorem sixGoalPair_nonend (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (hz : ∀ k, r ≤ k → k ≤ T → c k z = c r z) (ho : o = 1 ∨ o = -1) (hn : ¬ Outer o (c T) z)
    (h1 : r ≤ k) (h2 : k ≤ T) : ¬ Outer o (c k) z := fun h => hn (by
  have key : ∀ j, k ≤ j → j ≤ T → Outer o (c j) z := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => h
    | succ j hj ih =>
      intro hT
      have he := ih (by omega)
      refine (sixGoal_outer (run_rounds hχ hr j) (run_broad hχ hr hb j (h1.trans hj)) ho he fun ⟨e, he', hlt⟩ => ?_).1
      obtain rfl := outer_unique he' he
      rw [hz (j + 1) (by omega) hT, hz j (by omega) (by omega)] at hlt; exact lt_irrefl _ hlt
  exact key T h2 le_rfl)

/-- **On a side of at most two robots at most one departure while the top robot `z` rests**, without a `Pair` (`sixGoalFewRounds_once` asks for ends that are not level):
after the first one the side is shut. -/
theorem sixGoalPair_once (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (hz : ∀ k, r ≤ k → k ≤ T → c k z = c r z)
    (top : ∀ k, r ≤ k → k ≤ T → ∀ i, c k i 1 ≤ c r z 1) (hN : ∀ k, r ≤ k → k ≤ T → ∀ o e f, ¬ Pair o (c k) e f) (ho : o = 1 ∨ o = -1) (n1 : ¬ Outer o (c T) z) (n2 : ¬ Outer (-o) (c T) z)
    (tw : SixGoalFewRoundsTwo o (c T) z) (ra : r ≤ a) (ab : a < b) (bT : b ≤ T) (da : FiveLosses.DepartsAt o (c a) (c (a + 1))) (db : FiveLosses.DepartsAt o (c b) (c (b + 1))) : False := by
  have hB := run_broad hχ hr hb
  have m1 := fun k (h1 : r ≤ k) (h2 : k ≤ T) => sixGoalPair_nonend hχ hr hb hz ho n1 h1 h2
  have m2 := fun k (h1 : r ≤ k) (h2 : k ≤ T) => sixGoalPair_nonend hχ hr hb hz (fiveInside_neg ho) n2 h1 h2
  have topk : ∀ k, r ≤ k → k ≤ T → ∀ i, c k i 1 ≤ c k z 1 := fun k h1 h2 i => by rw [hz k h1 h2]; exact top k h1 h2 i
  -- who is further out than `z` stays so
  have stay : ∀ i k k', r ≤ k → k ≤ k' → k' ≤ T → o * c k z 0 < o * c k i 0 → o * c k' z 0 < o * c k' i 0 := fun i k k' h1 h2 h3 h => by
    have := sixGoal_sides (z := z) (r := k) (r' := k') hχ hr (hB k h1) h2 (fun l a b => by rw [hz l (by omega) (by omega), hz k h1 (by omega)])
      (fun l a b i => by rw [hz k h1 (by omega)]; exact top l (by omega) (by omega) i) ho h
    rwa [hz k h1 (by omega), ← hz k' (by omega) h3] at this
  obtain ⟨e, he, hlt⟩ := da
  obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb ra (hN a ra (by omega))
  have ta := topk a ra (by omega)
  obtain ⟨le, fall, xe, h, he', xh, lh, -⟩ := V.past ho ta (fun h => m1 a ra (by omega) (by rw [h]; exact he)) he hlt
  have za : c (a + 1) z = c a z := by rw [hz (a + 1) (by omega) (by omega), hz a ra (by omega)]
  have only : ∀ k, a + 1 ≤ k → k ≤ T → ∀ l, o * c k z 0 < o * c k l 0 → l = e ∨ l = h := fun k h1 h2 l hl => by
    rcases tw l e h (stay l k T (by omega) h2 le_rfl hl) (stay e a T ra (by omega) le_rfl xe) (stay h a T ra (by omega) le_rfl xh) with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd h'.symm he'
  have key : ∀ k, a + 1 ≤ k → k ≤ b → SixGoalPairShut o (c k) z := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      refine fun _ => Or.inl fun l hl => ?_
      rcases only (a + 1) le_rfl (by omega) l hl with rfl | rfl
      · rw [za, ← le]; exact fall
      · rw [za]
        obtain ⟨f, hf⟩ := exists_outer V.hp z (fiveInside_neg ho)
        obtain ⟨a1, a2⟩ := fiveGoal_mid ho he hf he' fun h' => by rw [h'] at xh; linarith [hf.le z]
        rcases sixGoalPair_inner V ta a1 a2 with h' | h'
        · rw [h']; exact lh
        · exact h'
    | succ k hk ih =>
      intro hkb
      have rk : r ≤ k := by omega
      obtain ⟨s, W⟩ := sixGoalTwoTops_round hχ hr hb rk (hN k rk (by omega))
      have hz' : c (k + 1) z = c k z := by rw [hz (k + 1) (by omega) (by omega), hz k rk (by omega)]
      refine (ih (by omega)).next W ho (topk k rk (by omega)) (m1 k rk (by omega)) (m2 k rk (by omega)) (fun i j l xi xj xl => ?_) hz' fun l hl => ?_
      · exact tw i j l (stay i k T rk (by omega) le_rfl xi) (stay j k T rk (by omega) le_rfl xj) (stay l k T rk (by omega) le_rfl xl)
      · rw [← hz'] at hl
        rcases only (k + 1) (by omega) (by omega) l hl with rfl | rfl
        · exact stay _ a k ra (by omega) (by omega) xe
        · exact stay _ a k ra (by omega) (by omega) xh
  obtain ⟨s', W⟩ := sixGoalTwoTops_round hχ hr hb (by omega : r ≤ b) (hN b (by omega) bT)
  exact (key b ab le_rfl).stays W ho (topk b (by omega) bT) (m1 b (by omega) bT) db

/-- **While the top level is the same, one of the two ends goes inwards at most once**, for at most six robots without a `Pair` (`sixGoalFewRounds_same` asks for ends that are not level). -/
theorem sixGoalPair_same (hn : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (H : SixGoalFewRoundsSame c M r T)
    (hN : ∀ k, r ≤ k → k ≤ T → ∀ o e f, ¬ Pair o (c k) e f) {a a' b b' : ℕ} (a1 : r ≤ a) (a2 : a < a') (a3 : a' ≤ T) (b1 : r ≤ b) (b2 : b < b') (b3 : b' ≤ T)
    (da : FiveLosses.DepartsAt 1 (c a) (c (a + 1))) (da' : FiveLosses.DepartsAt 1 (c a') (c (a' + 1)))
    (db : FiveLosses.DepartsAt (-1) (c b) (c (b + 1))) (db' : FiveLosses.DepartsAt (-1) (c b') (c (b' + 1))) : False := by
  obtain ⟨R, ra, rb, rT, o, ho, e, he, hlt⟩ : ∃ R, a' ≤ R ∧ b' ≤ R ∧ R ≤ T ∧ ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ FiveLosses.DepartsAt o (c R) (c (R + 1)) := by
    rcases le_total a' b' with h | h
    · exact ⟨b', h, le_rfl, b3, -1, Or.inr rfl, db'⟩
    · exact ⟨a', le_rfl, h, a3, 1, Or.inl rfl, da'⟩
  have rR : r ≤ R := by omega
  obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb rR (hN R rR rT)
  obtain ⟨z, h, G⟩ := V.go ho he hlt
  have lz : c R z 1 = M := by
    obtain ⟨h1, i, h2⟩ := H R rR rT
    exact le_antisymm (h1 z) (by rw [← h2, G.lc]; exact G.top i)
  obtain ⟨f, hf⟩ := exists_outer V.hp z (fiveInside_neg ho)
  -- the partner `z` is not the other end: the two would be a `Pair`
  have zf : z ≠ f := fun h => by
    rw [← h] at hf
    refine V.hN o e z ⟨ho, he, hf, G.xc, G.lc, fun j je jz => lt_of_le_of_ne (G.top j) fun lj => ?_⟩
    exact fiveGoal_level_block ho (by linarith [fiveGoal_strict hf (by rw [G.lc]; exact G.top) jz]) (fiveGoal_strict he G.top je) (lj.trans G.lc.symm) G.lc.symm (StageInside.sees_symm G.sc)
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf G.ce zf
  have rest := sixGoalTwoTops_rests (T := R) hχ hr hb (fun k h1 h2 => H k h1 (h2.trans rT)) (fun k h1 h2 => hN k h1 (by omega)) lz n1 n2
  have rest' : ∀ k, r ≤ k → k ≤ R → c k z = c r z := fun k h1 h2 => by rw [rest k h1 h2, rest r le_rfl rR]
  have top : ∀ k, r ≤ k → k ≤ R → ∀ i, c k i 1 ≤ c r z 1 := fun k h1 h2 i => by rw [rest r le_rfl rR, lz]; exact (H k h1 (h2.trans rT)).1 i
  have hN' : ∀ k, r ≤ k → k ≤ R → ∀ o e f, ¬ Pair o (c k) e f := fun k h1 h2 => hN k h1 (h2.trans rT)
  rcases sixGoalFewRounds_small hn (c R) z with tw | tw
  · exact sixGoalPair_once hχ hr hb rest' top hN' (Or.inl rfl) n1 n2 tw a1 a2 ra da da'
  · exact sixGoalPair_once hχ hr hb rest' top hN' (Or.inr rfl) n2 (by rw [neg_neg]; exact n1) tw b1 b2 rb db db'

/-- An end that never goes inwards stays the end. -/
theorem sixGoalPair_fixed (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c a)) (ho : o = 1 ∨ o = -1) (hd : ∀ k, a ≤ k → k < b → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)))
    (he : Outer o (c a) e) : ∀ k, a ≤ k → k ≤ b → Outer o (c k) e := fun k hk => by
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => he
  | succ k hk ih => exact fun h => (sixGoal_outer (run_rounds hχ hr k) (run_broad hχ hr hb k hk) ho (ih (by omega)) (hd k hk h)).1

/-- **First part: the end reaches the highest level within `n + 1` epochs**, for every number of robots: every epoch in which it is lower brings a new robot into the front. -/
theorem sixGoalPair_rise (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c a)) (ho : o = 1 ∨ o = -1) (he : ∀ k, a ≤ k → k ≤ b → Outer o (c k) e)
    (hT : EpochsBetween σ (n + 1) a b) : ∃ k, a ≤ k ∧ k ≤ b ∧ ¬ Over (c k) e := by
  by_contra hno
  push Not at hno
  have hB := run_broad hχ hr hb
  obtain ⟨t, t0, tN, hE⟩ := epochs_of_between hT
  have mono : ∀ k k', a ≤ k → k ≤ k' → k' ≤ b → (front o (c k)).card ≤ (front o (c k')).card := fun k k' h1 h2 => by
    induction k', h2 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      exact fun h => (ih (by omega)).trans (Finset.card_le_card (FiveLosses.front_mono (run_rounds hχ hr j) (FiveLosses.run_sharp hχ hr j) (hB j (by omega)) ho (he j (by omega) (by omega))
        (hno j (by omega) (by omega))))
  have key : ∀ i, i ≤ n + 1 → i ≤ (front o (c (t i))).card := fun i => by
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro hi
      obtain ⟨⟨h1, h2⟩, -⟩ := hE i (by omega)
      obtain ⟨x, x1, x2, x3⟩ := h2 e
      have ai : a ≤ t i := by rw [← t0]; exact hE.mono (Nat.zero_le i) (by omega)
      have bi : t (i + 1) ≤ b := (hE.mono hi le_rfl).trans tN
      have x2 : x < t (i + 1) := x2
      have g1 := mono (t i) x ai x1 (by omega)
      have g2 := FiveLosses.front_grows (run_rounds hχ hr x) (FiveLosses.run_sharp hχ hr x) (hB x (by omega)) ho (he x (by omega) (by omega)) x3 (hno x (by omega) (by omega))
      have g3 := mono (x + 1) (t (i + 1)) (by omega) x2 bi
      have := ih (by omega)
      omega
  have h1 := key (n + 1) le_rfl
  have h2 := (front o (c (t (n + 1)))).card_le_univ
  rw [Fintype.card_fin] at h2
  omega

/-- **Second part: within `n` more epochs only ends are on the top level**, for every number of robots: in each epoch the top robot between the ends that is closest to the end sinks. -/
theorem sixGoalPair_empty (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c a)) (ho : o = 1 ∨ o = -1) (hN : ∀ k, a ≤ k → k < b → ∀ o e f, ¬ Pair o (c k) e f)
    (hd : ∀ k, a ≤ k → k < b → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1))) (he : Outer o (c a) e) (top : ∀ i, c a i 1 ≤ c a e 1) (hT : EpochsBetween σ n a b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ SixGoalClear o (c k) e := by
  have hB := run_broad hχ hr hb
  have hout := sixGoalPair_fixed hχ hr hb ho hd he
  obtain ⟨t, t0, tN, hE⟩ := epochs_of_between hT
  have lev : ∀ k, a ≤ k → k ≤ b → c k e 1 = c a e 1 ∧ ∀ i, c k i 1 ≤ c a e 1 := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, top⟩
    | succ k hk ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb hk (hN k hk (by omega))
      have h3 : ∀ i, c k i 1 ≤ c k e 1 := by rw [h1]; exact h2
      exact ⟨(sixGoalPair_keep V ho (hout k hk (by omega)) h3 (hd k hk (by omega))).2.trans h1, fun i => by rw [← h1]; exact sixGoalPair_below V h3 i⟩
  -- the top robots between the ends
  let S : ℕ → Finset (Fin n) := fun k => Finset.univ.filter fun i => c k i 1 = c a e 1 ∧ ¬ Outer 1 (c k) i ∧ ¬ Outer (-1) (c k) i
  have memS : ∀ k i, i ∈ S k ↔ c k i 1 = c a e 1 ∧ ¬ Outer 1 (c k) i ∧ ¬ Outer (-1) (c k) i := fun k i => by simp [S]
  have one : ∀ k, a ≤ k → k < b → ∀ i ∈ S (k + 1), i ∈ S k ∧ c (k + 1) i = c k i := fun k h1 h2 i hi => by
    obtain ⟨li, a1, a2⟩ := (memS _ _).1 hi
    obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb h1 (hN k h1 h2)
    obtain ⟨b1, b2, b3⟩ := V.back (fun j => by rw [li]; exact (lev k h1 h2.le).2 j) a1 a2
    exact ⟨(memS _ _).2 ⟨by rw [← b3, li], b1, b2⟩, b3⟩
  have anti : ∀ k k', a ≤ k → k ≤ k' → k' ≤ b → S k' ⊆ S k := fun k k' h1 h2 => by
    induction k', h2 using Nat.le_induction with
    | base => exact fun _ => Finset.Subset.refl _
    | succ j hj ih => exact fun h i hi => ih (by omega) (one j (by omega) (by omega) i hi).1
  by_contra hno
  push Not at hno
  have full : ∀ k, a ≤ k → k ≤ b → (S k).Nonempty := fun k h1 h2 => by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    refine hno k h1 h2 ⟨hout k h1 h2, fun i => by rw [(lev k h1 h2).1]; exact (lev k h1 h2).2 i, fun i a1 a2 => ?_⟩
    rw [(lev k h1 h2).1]
    refine lt_of_le_of_ne ((lev k h1 h2).2 i) fun h' => ?_
    have := (memS k i).2 ⟨h', a1, a2⟩
    rw [h] at this; exact absurd this (Finset.notMem_empty _)
  have drop : ∀ u v, a ≤ u → v ≤ b → RoundEpoch σ u v → (S v).card + 1 ≤ (S u).card := fun u v au vb hσ => by
    by_contra hlt
    have uv := hσ.1
    have eqS : ∀ k, u ≤ k → k ≤ v → S k = S u := fun k h1 h2 =>
      Finset.eq_of_subset_of_card_le (anti u k au h1 (by omega)) (by have := Finset.card_le_card (anti k v (by omega) h2 vb); omega)
    obtain ⟨z, hz, hm⟩ := (S u).exists_max_image (fun i => o * c u i 0) (full u au (by omega))
    have rest : ∀ k, u ≤ k → k ≤ v → ∀ i ∈ S u, c k i = c u i := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => exact fun _ _ _ => rfl
      | succ k hk ih => exact fun h i hi => ((one k (by omega) (by omega) i (by rw [eqS (k + 1) (by omega) h]; exact hi)).2).trans (ih (by omega) i hi)
    obtain ⟨x, x1, x2, x3⟩ := hσ.2 z
    have hzx : z ∈ S x := by rw [eqS x x1 x2.le]; exact hz
    obtain ⟨lz, a1, a2⟩ := (memS x z).1 hzx
    have ax : a ≤ x := by omega
    obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb ax (hN x ax (by omega))
    have hex := hout x ax (by omega)
    have sk := sixGoal_sink (col := col) (τ := σ x) (z := z) V.ch V.hp V.hb V.hs (fun i => by rw [lz]; exact (lev x ax (by omega)).2 i) a1 a2 x3 ho hex (by rw [lz, (lev x ax (by omega)).1])
      fun k ke lk => ?_
    · rw [← V.eq] at sk
      have h1 : z ∈ S (x + 1) := by rw [eqS (x + 1) (by omega) x2]; exact hz
      have := (one x ax (by omega) z h1).2
      have h2 := sk.1
      rw [this] at h2; exact lt_irrefl _ h2
    · by_cases hk : Outer (-o) (c x) k
      · linarith [hk.le z]
      · have hk' : ¬ Outer o (c x) k := fun h => ke (outer_unique h hex)
        obtain ⟨b1, b2⟩ := sixGoalPair_ends ho hk' hk
        have hS : k ∈ S u := by rw [← eqS x x1 x2.le]; exact (memS x k).2 ⟨by rw [lk, lz], b1, b2⟩
        rw [rest x x1 x2.le k hS, rest x x1 x2.le z hz]; exact hm k hS
  have ta : ∀ i, i ≤ n → a ≤ t i ∧ t i ≤ b := fun i hi => ⟨by rw [← t0]; exact hE.mono (Nat.zero_le i) hi, (hE.mono hi le_rfl).trans tN⟩
  have key : ∀ i, i ≤ n → (S (t i)).card + i ≤ n := fun i => by
    induction i with
    | zero => exact fun _ => by simpa using (S (t 0)).card_le_univ
    | succ i ih =>
      intro hi
      have h1 := drop (t i) (t (i + 1)) (ta i (by omega)).1 (ta (i + 1) hi).2 (hE i (by omega)).1
      have := ih (by omega)
      omega
  have h1 := key n le_rfl
  have h2 := (full (t n) (ta n le_rfl).1 (ta n le_rfl).2).card_pos
  omega

/-- **Without a `Pair` the end of each side goes inwards within `4 n + 3` epochs**, for every number of robots (`sixGoal_departs` asks for ends that are not level). -/
theorem sixGoalPair_departs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c a)) (ho : o = 1 ∨ o = -1) (hN : ∀ k, a ≤ k → k ≤ b → ∀ o e f, ¬ Pair o (c k) e f)
    (hT : EpochsBetween σ (4 * n + 3) a b) : ∃ k, a ≤ k ∧ k < b ∧ FiveLosses.DepartsAt o (c k) (c (k + 1)) := by
  by_contra hno
  push Not at hno
  have i0 : Fin n := hb.choose
  obtain ⟨e, he⟩ := exists_outer (hr.inj a) i0 ho
  have hB := run_broad hχ hr hb
  obtain ⟨u, hT1, hT2⟩ := epochsBetween_split (a := n + 1) (b := n + (2 * n + 2)) (by convert hT using 1; ring)
  have hout := sixGoalPair_fixed hχ hr hb ho hno he
  obtain ⟨k, k1, k2, hk⟩ := sixGoalPair_rise hχ hr hb ho (fun k h1 h2 => hout k h1 (h2.trans hT2.le)) hT1
  obtain ⟨v, hT3, hT4⟩ := epochsBetween_split (epochsBetween_start k2 hT2)
  obtain ⟨k', k1', k2', C⟩ := sixGoalPair_empty hχ hr (hB k k1) ho (fun j h1 h2 => hN j (by omega) (h2.le.trans hT4.le)) (fun j h1 h2 => hno j (by omega) (h2.trans_le hT4.le))
    (hout k k1 (k2.trans hT2.le)) (fun i => not_lt.1 fun h => hk ⟨i, h⟩) hT3
  obtain ⟨w, w1, w2, hL⟩ := sixGoal_clear hχ hr ho (hB k' (by omega)) C (epochsBetween_start k2' hT4)
  have key : ∀ j, k' ≤ j → j ≤ b → SixGoalClear o (c j) e := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => C
    | succ j hj ih =>
      intro h
      obtain ⟨s, hs, es⟩ := hr.step j
      have bj := hB j (by omega)
      rw [es]
      exact sixGoal_clearNext hχ (hr.inj j) bj hs (sixGoalPair_clear (hN j (by omega) (by omega)) ho (ih (by omega))) ho (ih (by omega))
  exact sixGoalPair_clear (hN w (by omega) w2) ho (key w w1 w2) hL

/-- **The state after the first drop lasts, and its side has no departure**, for six robots as long as there is no `Pair`. -/
theorem sixGoalPair_forever (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c a)) (ho : o = 1 ∨ o = -1) (hN : ∀ k, a ≤ k → k ≤ b → ∀ o e f, ¬ Pair o (c k) e f)
    (K : SixGoalPairKeep o (c a)) : ∀ k, a ≤ k → k < b → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)) := by
  have key : ∀ k, a ≤ k → k ≤ b → SixGoalPairKeep o (c k) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => K
    | succ k hk ih =>
      intro h
      obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb hk (hN k hk (by omega))
      exact ((ih (by omega)).next n6 V (hN (k + 1) (by omega) h) ho).2
  intro k h1 h2
  obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb h1 (hN k h1 h2.le)
  exact ((key k h1 h2.le).next n6 V (hN (k + 1) (by omega) h2) ho).1

/-- **The first drop of the top level after a departure** leaves a side that stays shut, for six robots without a `Pair`. -/
theorem sixGoalPair_first (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c d)) (dk : d ≤ k) (S : SixGoalFewRoundsSame c M d k)
    (hN : ∀ j, d ≤ j → j ≤ k + 1 → ∀ o e f, ¬ Pair o (c j) e f) (dep : Departure (c d) (c (d + 1))) (drop : ∀ l, c (k + 1) l 1 < M) : ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ SixGoalPairKeep o (c (k + 1)) := by
  obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb dk (hN k dk (by omega))
  obtain ⟨tk, z, lz⟩ := S k dk le_rfl
  have eq := V.eq
  rcases sixGoalFewRounds_drop (col := col) (τ := σ k) (z := z) V.ch V.hp V.hb V.hs (fun i => by rw [lz]; exact tk i) (fun i => by rw [← eq, lz]; exact drop i) with
    ⟨o, e, ho, he, le, hlt⟩ | ⟨low, i, j, ij, li, lj, -, -⟩
  · rw [← eq] at hlt
    obtain ⟨z', h, f, -, -, -, -, key⟩ := sixGoalPair_drop n6 V (hN (k + 1) (by omega) le_rfl) ho he hlt (by rw [le, lz]; exact drop)
    rcases sixGoalFewRounds_small n6.le (c (k + 1)) z' with tw | tw
    · exact ⟨1, Or.inl rfl, key 1 (Or.inl rfl) tw⟩
    · exact ⟨-1, Or.inr rfl, key (-1) (Or.inr rfl) tw⟩
  · exfalso
    rcases dk.eq_or_lt with rfl | dk
    · obtain ⟨o, e, ho, he, hlt⟩ := dep
      have := (sixGoalPair_falls V ho he hlt).2 z
      exact absurd (low o e ho he) (not_lt.2 this)
    · exact sixGoalTwoTops_noSink n6 hχ hr hb dk S (fun j h1 h2 => hN j h1 (by omega)) dep (fun o e ho he => by rw [← lz]; exact low o e ho he) ij (li.trans lz) (lj.trans lz) drop

/-- **The top level drops in the window** if it is not the same top level in the whole window (`¬ SixGoalFewRoundsSame c M d T`) and there is no `Pair`; every `n`. -/
theorem sixGoalPair_drops (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c d)) (hN : ∀ j, d ≤ j → j ≤ T → ∀ o e f, ¬ Pair o (c j) e f) (hM : ∃ i, c d i 1 = M) (tM : ∀ i, c d i 1 ≤ M)
    (hS : ¬ SixGoalFewRoundsSame c M d T) : ∃ k, d ≤ k ∧ k < T ∧ SixGoalFewRoundsSame c M d k ∧ ∀ l, c (k + 1) l 1 < M := by
  by_contra hno
  push Not at hno
  refine hS ?_
  have key : ∀ k, d ≤ k → k ≤ T → SixGoalFewRoundsSame c M d k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      intro _ j h1 h2
      obtain rfl : j = d := by omega
      exact ⟨tM, hM⟩
    | succ k hk ih =>
      intro h
      have ih := ih (by omega)
      obtain ⟨tk, z, lz⟩ := ih k hk le_rfl
      obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb hk (hN k hk (by omega))
      obtain ⟨l, hl⟩ := hno k hk h ih
      have below : ∀ i, c (k + 1) i 1 ≤ M := fun i => by rw [← lz]; exact sixGoalPair_below V (fun i => by rw [lz]; exact tk i) i
      intro j h1 h2
      rcases h2.eq_or_lt with rfl | h2
      · exact ⟨below, l, le_antisymm (below l) hl⟩
      · exact ih j h1 (by omega)
  exact key T (by by_contra h; exact hS fun j h1 h2 => absurd (h1.trans h2) h) le_rfl

/-- **Six robots that are not all in one column form a `Pair` within 108 epochs**, for every choice; the window form. -/
theorem sixGoalPair_window (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (hT : EpochsBetween σ 108 r T) : ∃ u, r ≤ u ∧ u ≤ T ∧ ∃ o e f, Pair o (c u) e f := by
  by_contra hno
  push Not at hno
  have hB := run_broad hχ hr hb
  have hK : 4 * n + 3 = 27 := by omega
  obtain ⟨b1, T1, hT⟩ := epochsBetween_split (a := 27) (b := 81) hT
  obtain ⟨b2, T2, hT⟩ := epochsBetween_split (a := 27) (b := 54) hT
  obtain ⟨b3, T3, T4⟩ := epochsBetween_split (a := 27) (b := 27) hT
  have l1 := T1.le
  have l2 := T2.le
  have l3 := T3.le
  have l4 := T4.le
  have dep : ∀ {a b : ℕ}, r ≤ a → b ≤ T → EpochsBetween σ 27 a b → ∀ o : ℝ, (o = 1 ∨ o = -1) → ∃ k, a ≤ k ∧ k < b ∧ FiveLosses.DepartsAt o (c k) (c (k + 1)) :=
    fun {a b} h1 h2 h o ho => sixGoalPair_departs hχ hr (hB a h1) ho (fun k h3 h4 => hno k (h1.trans h3) (h4.trans h2)) (by rw [hK]; exact h)
  obtain ⟨d, d1, d2, e, he, hlt⟩ := dep le_rfl (by omega) T1 1 (Or.inl rfl)
  obtain ⟨x, x1, x2, hx⟩ := dep l1 (by omega) T2 1 (Or.inl rfl)
  obtain ⟨y, y1, y2, hy⟩ := dep l1 (by omega) T2 (-1) (Or.inr rfl)
  obtain ⟨x', x1', x2', hx'⟩ := dep (l1.trans l2) (by omega) T3 1 (Or.inl rfl)
  obtain ⟨y', y1', y2', hy'⟩ := dep (l1.trans l2) (by omega) T3 (-1) (Or.inr rfl)
  obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb d1 (hno d d1 (by omega))
  have td := (sixGoalPair_falls V (Or.inl rfl) he hlt).2
  obtain ⟨k, dk, kb, S, drop⟩ := sixGoalPair_drops (T := b3) hχ hr (hB d d1) (fun j h1 h2 => hno j (by omega) (by omega)) ⟨e, rfl⟩ td fun S =>
    sixGoalPair_same n6.le hχ hr (hB d d1) S (fun j h1 h2 => hno j (by omega) (by omega)) (a := x) (a' := x') (b := y) (b' := y') (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hx hx' hy hy'
  obtain ⟨o, ho, K⟩ := sixGoalPair_first n6 hχ hr (hB d d1) dk S (fun j h1 h2 => hno j (by omega) (by omega)) ⟨1, e, Or.inl rfl, he, hlt⟩ drop
  obtain ⟨w, w1, w2, hw⟩ := dep (by omega) le_rfl T4 o ho
  exact sixGoalPair_forever n6 hχ hr (hB (k + 1) (by omega)) ho (fun j h1 h2 => hno j (by omega) (by omega)) K w (by omega) w2 hw

/-- **From one column the robots are not in one column after one epoch**, for every number of robots: the lowest robot leaves the column when it is active. -/
theorem sixGoalPair_column (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (i0 : Fin n) (hσ : RoundEpoch σ r T) : ∃ u, r ≤ u ∧ u ≤ T ∧ Broad (c u) := by
  by_contra hno
  push Not at hno
  have hcol : ∀ k, r ≤ k → k ≤ T → ∀ i j, c k i 0 = c k j 0 := fun k h1 h2 i j =>
    le_antisymm (not_lt.1 fun h => hno k h1 h2 ⟨_, _, h⟩) (not_lt.1 fun h => hno k h1 h2 ⟨_, _, h⟩)
  obtain ⟨e, he⟩ := exists_outer (hr.inj r) i0 (o := 1) (Or.inl rfl)
  -- up to the first round of `e` nobody else moves either
  have key : ∀ k, r ≤ k → k ≤ T → Outer 1 (c k) e := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => he
    | succ k hk ih =>
      intro h
      have hk' := ih (by omega)
      have R := run_rounds hχ hr k
      have nb := hno k hk (by omega)
      by_cases hs : e ∈ σ k
      · exfalso
        obtain ⟨j, hj, -⟩ := hr.twice e
        have ov : Over (c k) e := ⟨j, by
          rcases hk' j hj with h' | h'
          · rw [hcol k hk (by omega) j e] at h'; exact absurd h' (lt_irrefl _)
          · exact h'.2⟩
        have h1 := (R.thin nb).2 e hk' hs ov
        have h2 := (R.thin nb).1 j fun h => hj (outer_unique h hk')
        rw [hcol (k + 1) (by omega) h e j, h2] at h1
        exact h1 (hcol k hk (by omega) j e)
      · have same : c (k + 1) = c k := funext fun i => by
          by_cases h' : i = e
          · rw [h']; exact R.idle e hs
          · exact (R.thin nb).1 i fun h'' => h' (outer_unique h'' hk')
        rw [same]; exact hk'
  obtain ⟨x, x1, x2, hs⟩ := hσ.2 e
  have hx := key x x1 x2.le
  have R := run_rounds hχ hr x
  have nb := hno x x1 x2.le
  obtain ⟨j, hj, -⟩ := hr.twice e
  have ov : Over (c x) e := ⟨j, by
    rcases hx j hj with h' | h'
    · rw [hcol x x1 x2.le j e] at h'; exact absurd h' (lt_irrefl _)
    · exact h'.2⟩
  have h1 := (R.thin nb).2 e hx hs ov
  have h2 := (R.thin nb).1 j fun h => hj (outer_unique h hx)
  rw [hcol (x + 1) (by omega) x2 e j, h2] at h1
  exact h1 (hcol x x1 x2.le j e)

/-- **(2) From every start of six robots that are not all in one column, a `Pair` within 108 epochs**, for every choice. -/
theorem sixGoalPair_broad (hχ : Chooser χ) : FiveCircleFlagLeads χ 6 108 (fun _ _ _ p => Broad p) fun _ _ _ p => ∃ o e f, Pair o p e f :=
  fun _ _ _ _ hr _ _ hb hT => sixGoalPair_window rfl hχ hr hb hT

/-- **(1) From every start of six robots with level ends, a `Pair` within 108 epochs**, for every choice.  Level ends are never all in one column. -/
theorem sixGoalPair_level (hχ : Chooser χ) : FiveCircleFlagLeads χ 6 108 (fun _ _ _ p => Level p) fun _ _ _ p => ∃ o e f, Pair o p e f :=
  fun _ _ _ _ hr _ _ hL hT => sixGoalPair_window rfl hχ hr (broad_of_level hL) hT

/-- **(3) From every start of six robots, also from one column, a `Pair` within 109 epochs**, for every choice. -/
theorem sixGoalPair_all (hχ : Chooser χ) : FiveCircleFlagLeads χ 6 109 (fun _ _ _ _ => True) fun _ _ _ p => ∃ o e f, Pair o p e f := fun _ _ _ _ hr _ _ _ hT => by
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split (a := 1) (b := 108) hT
  obtain ⟨w, hσ, hw⟩ := hT1
  obtain ⟨u, u1, u2, hu⟩ := sixGoalPair_column hχ hr 0 hσ
  obtain ⟨x, x1, x2, hx⟩ := sixGoalPair_window rfl hχ hr hu (epochsBetween_start (u2.trans hw) hT2)
  exact ⟨x, u1.trans x1, x2, hx⟩

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalPair
