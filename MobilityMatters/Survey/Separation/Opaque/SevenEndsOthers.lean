module

public import MobilityMatters.Survey.Separation.Opaque.SevenEndsLandings

/-!
# Nobody lands outside for ANY schedule, from the starts of `SixGoalEndsThree`, with the changed rule for the ends

Row of [Pyati2026Separation] Theorem 1, separation/v-opaque; continues `SevenEndsLandings` (hub task #7888), which needs that only the right end is active in round `0`.  Here this hypothesis is gone: other robots may be active before the
right end or together with it, both ends may go out in one round, or the left end first.  The bound is the same: while no end goes in, nobody lands outside and an end moves in at most one round.  It is about OUR changed program
`sevenEndsRuleStep`, neither `step5` nor the algorithm as printed.  No rule is edited.  No survey row is booked.

`Chooser χ`: the numbers chosen are in `(0, 1)` and have the wanted property if some such numbers have it.  `Twice col`: every colour is on two robots.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others strictly lower.
"The disc" and "the circle" are those over the segment of the ends.  `Circle p`: all robots are on this circle.  `Departure`: an end goes inside.  `SixGoalEndsExitNoExit c 0 1 0 T`: no robot between the ends that moves in a round before `T` lands
outside the disc over the new ends.  `sevenEndsRuleBusy c 0 T`: the rounds before `T` in which an end moves.  `SevenEndsRuleFollows χ col σ c 0 T`: `c` follows the changed program in the rounds before `T`, with frames of sign `1` or `-1`.
`SixGoalEndsThreeInv M Y k W X`: the numbers of the starts `sixGoalEndsThreeA M Y W X`: the ends at `(0,0)`, `(W,0)`, then `2` at `(1,-M)`, `3` and `4` in the column `X ≤ 2`, `4` on the circle, `5` at `(Y,-MY)`, outside.

## The proof

From `10 M² ≤ W` and `W + M Y ≤ M² Y` (both in `SixGoalEndsThreeInv`): `Y > 10`.  "The first circle" is the one over `(0,0)`, `(W,0)`.

* **Before an end has moved** (`SevenEndsOthersFst`).  `5` is outside and rests.  `2` goes to the first circle once; `4` moves on it at most once, from a rational place; `3` sinks only while it shares the column of `4`, so at most twice, and then goes to the
  circle.  Nobody on the circle takes it for a full one, because he sees `5`: no line through two places of the first circle in the columns in question passes through `5` (`sevenEndsOthers_chord`), or `3` has avoided the line through `4` and `5` when it landed.
  Nobody there is on a line through an end and `5` (`sevenEndsOthers_slope`).  So the robots of the circle at no rational place rest.
* **The first move of an end** (`sevenEndsOthers_step`).  An end goes out only because of `5`, by at least `3 W` and so far that `5` is strictly inside.  So are all the others.
* **Up to the first full circle** (`SevenEndsOthersSnd`).  Everybody goes from inside to the new circle once, `3` after some more small sinks.  A robot that sees neither end rests (`SevenEndsOthersSnd.blind`): it would move only below two level robots in
  sight, one on each side; the two robots that hide the ends are strictly inside, and the depths (`2` at `M`, `3` above `2 M`, the first circle between `2 M` and `M Y`, `5` at least at `M Y`) exclude all cases.  A robot that sees an end lands in the disc.
  A sink between two robots of one level, the only kind that could leave the disc, is excluded in the same way (`SevenEndsOthersSnd.reason`).
* **From the first full circle on**: nobody is at a rational place, so the states `SevenEndsLandingsAfter` of `SevenEndsLandings` hold.

## Status

All names start with `sevenEndsOthers` or `SevenEndsOthers`.  PROVED means: a complete Lean proof with the axioms `propext`, `Classical.choice`, `Quot.sound` only.

"The runs" below: `Chooser χ`, `Twice col`, `SixGoalEndsThreeInv M Y k W X`, `c 0 = sixGoalEndsThreeA M Y W X`, `SevenEndsRuleFollows χ col σ c 0 T`, and no `Departure` in the rounds before `T`.  "Signs": every frame has sign `1` or `-1`.

| Statement | Name | Status, hypotheses |
|---|---|---|
| **item (1) of the brief, ANY schedule `σ`: nobody lands outside** | `sevenEndsOthers_noExit` | PROVED; the runs |
| **the same: an end moves in at most one round** | `sevenEndsOthers_busy` | PROVED; the runs |
| at every time one of the three kinds of states holds | `sevenEndsOthers_states` | PROVED; `Chooser χ`, `Twice col`, `SevenEndsOthersFst` at time `0`, `SevenEndsRuleFollows`, no `Departure` in the window |
| the numbers; the first circle and its rational places | `SevenEndsOthersNum`; `SevenEndsOthersArc`, `SevenEndsOthersRat` | DEFINED |
| the places before an end has moved, and with the ends; the state after an end has moved | `SevenEndsOthersMid`, `SevenEndsOthersFst`; `SevenEndsOthersSnd` | DEFINED |
| the starts have the numbers and are states of the first kind | `sevenEndsOthers_num`, `sevenEndsOthers_start` | PROVED; `SixGoalEndsThreeInv M Y k W X` |
| one round before an end has moved: this state or the next kind, and `5` rests | `sevenEndsOthers_step` | PROVED; `Chooser χ`, `Twice col`, signs, `SevenEndsOthersFst`, a round of the changed program, no `Departure` in it |
| the same for the places only | `SevenEndsOthersFst.mid` | PROVED; `SevenEndsOthersFst`, `Chooser χ`, signs; after the round distinct places, the robots between the ends did a round of `step5` and are below level `0` |
| what one robot does in this round | `SevenEndsOthersFst.does` | PROVED; `SevenEndsOthersFst`, `Chooser χ`, signs, the robot is no end and did a round of `step5` |
| every robot between the ends sees an end | `SevenEndsOthersFst.sees` | PROVED; `SevenEndsOthersFst`, the robot is no end |
| who sees `5`; no line through two robots of the first circle and `5` | `SevenEndsOthersFst.sees5`; `.noLine` | PROVED; `SevenEndsOthersFst`; `.sees5`: the robot is `2`, `3` or `4`, and it is on the first circle or it is `3`; `.noLine`: two of `2`, `3`, `4`, both on the first circle, the first one further left |
| coordinates, circle and disc; `5` is outside, the others are inside | `SevenEndsOthersFst.ab`, `.low`, `.onc`, `.ind`, `.ratio`; `.out`, `.inside` | PROVED; `SevenEndsOthersFst`; `.low`: the robot is no end; `.inside`: it is no end and not `5` |
| columns, disc and depth from the places only | `SevenEndsOthersMid.cols`, `.small`, `.disc`, `.deep` | PROVED; `SevenEndsOthersMid`, `SevenEndsOthersNum`; the last three: the robot is no end and not `5`; the last two: it is below level `0`; `.deep`: it is on the first circle |
| **one round after an end has moved keeps the state** | `SevenEndsOthersSnd.next` | PROVED; `SevenEndsOthersSnd`, `Chooser χ`, `Twice col`, signs, not `Circle p`, a round of the changed program |
| what one robot does in this round | `SevenEndsOthersSnd.does` | PROVED; `SevenEndsOthersSnd`, `Chooser χ`, signs, not `Circle p`, the robot is no end and did a round of `step5`, the ends rest |
| **a robot that sees neither end rests** | `SevenEndsOthersSnd.blind` | PROVED; `SevenEndsOthersSnd`, signs, the robot is no end and sees no end |
| only `3` has a reason to sink, with `4` below it in its column | `SevenEndsOthersSnd.reason` | PROVED; `SevenEndsOthersSnd`, the robot is no end, not on the circle, and has a `FiveQuietReason` |
| everybody is in the disc; places of the circle are not rational | `SevenEndsOthersSnd.disc`; `.irr` | PROVED; `SevenEndsOthersSnd`, the robot is no end; `.irr`: it is on the circle |
| kinds of places, depth of `5`, who is as deep as the first place of `5` | `SevenEndsOthersSnd.kinds`, `.deep5`, `.level` | PROVED; `SevenEndsOthersSnd`; `.kinds`, `.level`: the robot is no end and not `5`; `.level`: its height is `-(M Y)` |
| coordinates of the ends, columns, the two circles | `SevenEndsOthersSnd.low`, `.b1`, `.wide`, `.onc`, `.ind`, `.cols`, `.small`, `.more` | PROVED; `SevenEndsOthersSnd`; `.low`: the robot is no end; `.small`, `.more`: it is no end and not `5` |
| the drop of a robot that sinks, against all columns | `sevenEndsOthers_sink` | PROVED, any number of robots; `Chooser χ`, distinct places, a `Pair`, signs, the robot is no end, sees both ends, is not on the circle, moves, and somebody in sight is below it in its column; `r` is in another column |
| an end rests, or goes out by three times the width and a cover of a robot outside | `sevenEndsOthers_end` | PROVED, any number of robots; `Chooser χ`, `Twice col`, distinct places, signs, a `Pair`, a round of the changed program, this end does not go in |
| who hides an end; he is strictly inside; short steps keep the order | `sevenEndsOthers_hidL`, `_hidR`; `_strict`; `_ord` | PROVED, any number of robots; `_hidL`, `_hidR`: distinct places, a `Pair` on level `0`, the robot is no end and does not see this end; `_strict` (numbers): a place in the disc strictly between the ends and one on the way to an end; `_ord`: the two steps are short, the first robot is further left |
| numbers: depth of the first circle; no chord through `5`; the line through the left end and `2`; levels; a ray to the left end | `sevenEndsOthers_floor`, `_ceil`, `_below`, `_above`; `_chord`, `_chords`; `_slope`, `_two`; `_five`, `_three`; `_ray` | PROVED; `SevenEndsOthersNum` (not for `_below`, `_above`, `_ray`) and the bounds and equations written in each statement |

No computation was run for this file.  `sevenEndsOthers_sink` is `sevenEndsLandings_sink` with any other column in the place of that of the left end; the frame part is reused.

## What is not covered

* **Item (2): the window after an end has gone in.**  All statements on runs speak of windows without a `Departure`.  How many of them a run has, and what follows, is OPEN.  That there is none before the first full circle is proved here only for the rounds after an
  end has moved (inside `SevenEndsOthersSnd.next`), not for the rounds before; `sevenEndsLandings_early` has it if only the right end is active in round `0`.
* **Item (3): that a full circle is reached**, for fair schedules, and in how many epochs; a bound on the epochs until `Goal3`, or that `Goal3` is reached: OPEN for the changed program.
* That some end ever moves: `_busy` is an upper bound only.
* Other starts than those of `SixGoalEndsThree`, and other numbers of robots: no bound on the landings.
* The correctness of the changed program and Theorem 1 for it.  The other open points of `SevenEndsRule` (versions of `Widenings5` and `FiveCircleFlagGoal` for the changed program, the failure of the rule "wait", whether `4` in `sevenEndsRule_six` is best possible) are not touched.
  For `step5` itself `Widenings5 k` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`), and for one `χ` with `Chooser χ` every `FiveCircleFlagGoal χ 6 K` fails (`sixGoalEndsThree_goal`); other single choices are not refuted.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23), the stages of its proof (pp. 17-23), Lemma 3 (pp. 18-19): the robots reach the semicircle; p. 3 for the frames; arXiv 2510.22434.  Both programs and the runs are ours.
Library: `SevenEndsLandings` (`_sinkFrame`, `_sink`, `_same`, `_circle`, `SevenEndsLandingsOn`, `SevenEndsLandingsAfter` with `_afterStart`, `_afterNext`, `_afterDisc`; `SevenEndsLandingsSit` is the pattern of the states here), `SevenEndsRule` (`_round`, `_end`,
`_rest`, `_starts`), `SixGoalEndsThree` (the starts), `SixGoalEndsEpochs` (`sixGoalEndsEpochs_circleRests`), `FiveQuiet` (`fiveQuiet_move`, `fiveQuiet_hider`), `FiveWidenings` (`blind_pair`), `FiveBills` (`fiveBills_end`), `FiveHidden` (`fiveHidden_outSeen`).
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SevenEndsOthers
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.Opaque.SevenEndsRule
open MobilityMatters.Survey.Separation.Opaque.SevenEndsLandings
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind (FiveSingleBlindRat)

noncomputable section

open Classical

/-! ## One round, any number of robots -/

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f j : Fin n}

/-- **How far down a robot sinks**, against the columns of ALL robots: `sevenEndsLandings_sink` with any robot `r` of another column in the place of the left end. -/
theorem sevenEndsOthers_sink (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ∈ fiveQuietInner a b) (sa : SeesOpaque p j a) (sb : SeesOpaque p j b)
    (hC : ¬ OnCirc (p a) (p b) (p j)) {v : Fin n} (vj : v ≠ j) (sv : SeesOpaque p j v) (v0 : p v 0 = p j 0) (v1 : p v 1 < p j 1) (hm : step5 χ n m col τ s p j ≠ p j) (r : Fin n) (hr : p r 0 ≠ p j 0) :
    3 * (p j 1 - step5 χ n m col τ s p j 1) < |p r 0 - p j 0| := by
  have hσ : j ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hj
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by
    rw [e1]; exact Program.flip_flip (hs j) _
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs j)
  have hq := fl_inj (hs j) hp
  have ja : j ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv' : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have sa' : SeesOpaque p j a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb' : SeesOpaque p j b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hr' := (FiveFresh.mid5_sees (col := col) (χ := χ) B ja jb ((sv' a').2 sa') ((sv' b').2 sb')).1
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have cv : OnCirc (fl (s j) p a') (fl (s j) p b') (fl (s j) p j) ↔ OnCirc (p a) (p b) (p j) := by
    rw [k0, k0, k0, FiveEndlessRun.fiveEndlessRun_circ_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact FiveEndlessRun.fiveEndlessRun_circ_swap H.lev
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv' i).2 h', rfl⟩
  have F := sevenEndsLandings_sinkFrame (V := globalView col (fl (s j) p) j) hχ B.level B.lt (mem a' ja.symm sa') (own_not hq) (low j ja jb) (mem v vj sv) (by simp only [flip_zero', v0]) (by simpa only [flip_one'] using v1)
    (B.left j ja) (fun h => hC (cv.1 h)) (by rw [← hr']; intro h; refine hm ?_; rw [e1, h]; exact Program.flip_flip (hs j) _)
  rw [← hr', ← hx] at F
  simp only [flip_one'] at F
  have s0 : s j ≠ 0 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have sabs : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have ho : horiz (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst) ≤ |p r 0 - p j 0| := by
    have h3 := FiveDistinct.horiz_all (col := col) hq (i := j) (r := r) (by simp only [flip_zero']; exact fun h => hr (mul_left_cancel₀ s0 h))
    simpa only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] using h3
  have := min_le_right (near (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst)) (horiz (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst))
  linarith

/-- **An end that does not go in rests, or it goes out** by three times the width and by a further `R` that covers a robot outside the disc. -/
theorem sevenEndsOthers_end (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair o p e f) (hq : q = sevenEndsRuleStep χ n m col τ s p) (out : o * p e 0 ≤ o * q e 0) :
    q e = p e ∨ ∃ j, j ≠ e ∧ j ≠ f ∧ ¬ Cap (p e) (p f) (p j) ∧ ∃ R, 0 ≤ R ∧ (p j 1 - p f 1) ^ 2 ≤ R * |p j 0 - p f 0| ∧ 3 * fiveFarWidth o p e f + R ≤ o * q e 0 - o * p e 0 := by
  by_cases hσ : e ∈ τ
  swap
  · left; rw [hq]; exact ite_eq_right hσ
  obtain ⟨σ, c, hr, c0, c1⟩ := sevenEndsRule_asRun (χ := χ) (s := s) hχ tw ⟨e, hσ⟩ hp hs
  have HR : Pair o (c 0) e f := by rw [c0]; exact H
  have E := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) hp H hs
  rw [← hq] at E
  rcases E with ⟨h, h'⟩ | ⟨-, ⟨j, je, jf, sj, oj⟩, -, h2, R, R0, h3, h4⟩
  · left
    rcases fiveBills_end hχ hr HR (by rw [c0, c1, ← h]; exact out) with k | ⟨-, k, -⟩
    · rw [c0, c1] at k; exact h.trans k
    · exfalso
      have w := fiveFarWidth_pos HR
      rw [c0, c1] at k
      rw [c0] at w
      obtain ⟨j, je, jf, sj, oj⟩ := fiveHidden_outSeen (χ := χ) (col := col) (τ := τ) hp H hs (by linarith)
      exact oj (h' hσ j je jf sj)
  · right
    have st : step5 χ n m col τ s p e ≠ p e := fun k => oj ((pair_round (χ := χ) (col := col) hp H hs (σ := τ) hσ).1 k j je jf sj)
    refine ⟨j, je, jf, oj, R, R0, h4 j je jf sj, ?_⟩
    rcases fiveBills_end hχ hr HR (by rw [c0, c1]; exact h2) with k | ⟨-, k, -⟩
    · rw [c0, c1] at k; exact absurd k st
    · rw [c0, c1] at k; linarith

/-- Who hides the left end from a robot between the ends. -/
theorem sevenEndsOthers_hidL (hp : Function.Injective p) (H : Pair (-1) p a b) (a1 : p a 1 = 0) (hj : j ∈ fiveQuietInner a b) (h : ¬ SeesOpaque p j a) :
    ∃ l, l ≠ a ∧ l ≠ b ∧ l ≠ j ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p l 0 = p j 0 + t * (p a 0 - p j 0) ∧ p l 1 = p j 1 + t * (0 - p j 1) ∧ p l 0 < p j 0 := by
  obtain ⟨l, hl, lj, -, ⟨t, t0, t1, e0, e1⟩, -⟩ := fiveQuiet_hider hp H (Or.inl (fiveQuiet_low H hj)) h
  have pos := (fiveQuiet_strict H hj).1
  rw [a1] at e1
  exact ⟨l, (fiveQuiet_inner.1 hl).1, (fiveQuiet_inner.1 hl).2, lj, t, t0, t1, e0, e1, by rw [e0]; linarith [mul_pos t0 (sub_pos.2 pos)]⟩

/-- Who hides the right end from a robot between the ends. -/
theorem sevenEndsOthers_hidR (hp : Function.Injective p) (H : Pair (-1) p a b) (a1 : p a 1 = 0) (hj : j ∈ fiveQuietInner a b) (h : ¬ SeesOpaque p j b) :
    ∃ l, l ≠ a ∧ l ≠ b ∧ l ≠ j ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p l 0 = p j 0 + t * (p b 0 - p j 0) ∧ p l 1 = p j 1 + t * (0 - p j 1) ∧ p j 0 < p l 0 := by
  obtain ⟨l, hl, lj, -, ⟨t, t0, t1, e0, e1⟩, -⟩ := fiveQuiet_hider hp H (Or.inl (fiveQuiet_low H hj)) h
  have pos := (fiveQuiet_strict H hj).2
  rw [H.lev, a1] at e1
  exact ⟨l, (fiveQuiet_inner.1 hl).1, (fiveQuiet_inner.1 hl).2, lj, t, t0, t1, e0, e1, by rw [e0]; linarith [mul_pos t0 (sub_pos.2 pos)]⟩

/-- **Who hides an end from a robot of the disc is strictly inside.** -/
theorem sevenEndsOthers_strict {x y a v t c' y' : ℝ} (h : y ^ 2 ≤ (x - a) * (v - x)) (ax : a < x) (xv : x < v) (t0 : 0 < t) (t1 : t < 1)
    (e : (c' = x + t * (a - x) ∨ c' = x + t * (v - x)) ∧ y' = y + t * (0 - y)) : y' ^ 2 < (c' - a) * (v - c') := by
  have s0 := sub_pos.2 t1
  have k : (1 - t) ^ 2 * y ^ 2 ≤ (1 - t) ^ 2 * ((x - a) * (v - x)) := mul_le_mul_of_nonneg_left h (by positivity)
  obtain ⟨e | e, e'⟩ := e <;> rw [e, e']
  · have : 0 < (1 - t) * t * ((x - a) * (v - a)) := mul_pos (mul_pos s0 t0) (mul_pos (sub_pos.2 ax) (by linarith))
    linarith
  · have : 0 < (1 - t) * t * ((v - x) * (v - a)) := mul_pos (mul_pos s0 t0) (mul_pos (sub_pos.2 xv) (by linarith))
    linarith

/-- Short steps keep two robots of different columns in their order. -/
theorem sevenEndsOthers_ord {i j : Fin n} (hi : ∀ r, p r 0 ≠ p i 0 → 3 * |q i 0 - p i 0| < |p r 0 - p i 0|) (hj : ∀ r, p r 0 ≠ p j 0 → 3 * |q j 0 - p j 0| < |p r 0 - p j 0|) (h : p i 0 < p j 0) : q i 0 < q j 0 := by
  have h1 := hi j h.ne'
  have h2 := hj i h.ne
  rw [abs_of_pos (by linarith : 0 < p j 0 - p i 0)] at h1
  rw [abs_of_neg (by linarith : p i 0 - p j 0 < 0)] at h2
  have h3 := le_abs_self (q i 0 - p i 0)
  have h4 := neg_abs_le (q j 0 - p j 0)
  linarith

end Round

/-! ## The numbers -/

/-- The numbers of the starts, without the number of epochs. -/
structure SevenEndsOthersNum (M Y W X d : ℝ) : Prop where
  M7 : 7 ≤ M
  Y10 : 10 < Y
  YW : Y < W
  W10 : 10 * M ^ 2 ≤ W
  WY : W + M * Y ≤ M ^ 2 * Y
  X1 : 1 < X
  X2 : X ≤ 2
  d0 : 2 * M < d
  dsq : d ^ 2 = X * (W - X)

/-- The place `x` is on the circle over the first ends `(0, 0)`, `(W, 0)`. -/
def SevenEndsOthersArc (W : ℝ) (x : P) : Prop := x 1 ^ 2 = x 0 * (W - x 0)

/-- The place `x` is at a rational multiple of `π` for the first ends. -/
def SevenEndsOthersRat (W : ℝ) (x : P) : Prop := FiveSingleBlindRat !₂[0, 0] !₂[W, 0] x

section Numbers

variable {M Y W X d a v c c' y y' t : ℝ} (N : SevenEndsOthersNum M Y W X d)
include N

theorem SevenEndsOthersNum.big : 490 ≤ W ∧ 49 ≤ M ^ 2 ∧ 49 * Y ≤ M ^ 2 * Y ∧ 0 < M * Y := by
  have h : 49 ≤ M ^ 2 := by nlinarith [N.M7]
  exact ⟨by linarith [N.W10], h, mul_le_mul_of_nonneg_right h (by linarith [N.Y10]), mul_pos (by linarith [N.M7]) (by linarith [N.Y10])⟩

/-- The first circle is deep in the columns in question. -/
theorem sevenEndsOthers_floor (c1 : 4 / 9 < c) (c2 : c < 13 / 2) : 4 * M ^ 2 < c * (W - c) := by
  obtain ⟨B, B2, -, -⟩ := N.big
  have := N.W10
  nlinarith [mul_pos (sub_pos.2 c1) (show 0 < W - c - 4 / 9 by linarith)]

/-- The first circle is less deep than `5`. -/
theorem sevenEndsOthers_ceil (c1 : 0 < c) (c2 : c < 13 / 2) : c * (W - c) < (M * Y) ^ 2 := by
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have h1 : c * (W - c) ≤ 13 / 2 * W := by nlinarith
  have h2 : 10 * (M ^ 2 * Y) < Y * (M ^ 2 * Y) := mul_lt_mul_of_pos_right N.Y10 (by linarith [N.Y10])
  have := N.WY
  nlinarith

omit N in
theorem sevenEndsOthers_below {A : ℝ} (A0 : 0 ≤ A) (y0 : y < 0) (h : A ^ 2 < y ^ 2) : y < -A := by
  by_contra h'; nlinarith

omit N in
theorem sevenEndsOthers_above {A : ℝ} (h : y ^ 2 < A ^ 2) (A0 : 0 ≤ A) : -A < y := (abs_lt.1 (abs_lt_of_sq_lt_sq h A0)).1

/-- **No chord of the first circle in small columns passes through `5`.** -/
theorem sevenEndsOthers_chord {α β : ℝ} (hc : c < c') (c0 : 0 < c) (hy : y ^ 2 = c * (W - c)) (hy' : y' ^ 2 = c' * (W - c')) (y0 : y < 0) (y0' : y' < 0)
    (α0 : 0 ≤ α) (β0 : 0 ≤ β) (hα : c ≤ 10 * α ^ 2) (hβ : c' ≤ 10 * β ^ 2) (sum : α + β ≤ 989 / 1000) (cc : c + c' ≤ 5) : (Y - c) * (y' - y) - (-(M * Y) - y) * (c' - c) ≠ 0 := fun h => by
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have M7 := N.M7
  have W10 := N.W10
  have Y10 := N.Y10
  have key : (c' - c) * ((M * Y + y') * (-y - y') - (W - c - c') * (Y - c')) = 0 := by linear_combination (-y - y') * h + (Y - c') * hy' - (Y - c') * hy
  have key' := (mul_eq_zero.1 key).resolve_left (sub_pos.2 hc).ne'
  have bound : ∀ {c y α : ℝ}, 0 < c → y ^ 2 = c * (W - c) → 0 ≤ α → c ≤ 10 * α ^ 2 → M * -y ≤ α * W := fun {c y α} c0 hy α0 hα => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h1 : c * (W - c) ≤ 10 * α ^ 2 * W := by nlinarith
    calc (M * -y) ^ 2 = M ^ 2 * (c * (W - c)) := by rw [← hy]; ring
      _ ≤ M ^ 2 * (10 * α ^ 2 * W) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (10 * M ^ 2) * (α ^ 2 * W) := by ring
      _ ≤ W * (α ^ 2 * W) := mul_le_mul_of_nonneg_right W10 (by positivity)
      _ = (α * W) ^ 2 := by ring
  have b1 := bound c0 hy α0 hα
  have b2 := bound (c0.trans hc) hy' β0 hβ
  have deep : M * c' ≤ -y' := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have : M ^ 2 * c' ≤ W - c' := by nlinarith
    have := mul_le_mul_of_nonneg_left this (c0.trans hc).le
    nlinarith
  have yc : 0 < Y - c' := by linarith
  have h1 : (M * Y + y') * (-y - y') ≤ M * (Y - c') * (-y - y') := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : (Y - c') * (M * -y + M * -y') ≤ (Y - c') * (989 / 1000 * W) := mul_le_mul_of_nonneg_left (by nlinarith) yc.le
  have h3 : (Y - c') * (989 / 1000 * W) < (Y - c') * (W - c - c') := mul_lt_mul_of_pos_left (by linarith) yc
  linarith

/-- The same for two places in any order. -/
theorem sevenEndsOthers_chords {α β : ℝ} (hc : c ≠ c') (c0 : 0 < c) (c0' : 0 < c') (hy : y ^ 2 = c * (W - c)) (hy' : y' ^ 2 = c' * (W - c')) (y0 : y < 0) (y0' : y' < 0)
    (α0 : 0 ≤ α) (β0 : 0 ≤ β) (hα : c ≤ 10 * α ^ 2) (hβ : c' ≤ 10 * β ^ 2) (sum : α + β ≤ 989 / 1000) (cc : c + c' ≤ 5) : (Y - c) * (y' - y) - (-(M * Y) - y) * (c' - c) ≠ 0 := by
  rcases lt_or_gt_of_ne hc with h | h
  · exact sevenEndsOthers_chord N h c0 hy hy' y0 y0' α0 β0 hα hβ sum cc
  · exact fun e => sevenEndsOthers_chord N h c0' hy' hy y0' y0 β0 α0 hβ hα (by linarith) (by linarith) (by linear_combination -e)

/-- Nobody on a circle in a small column is on the line through the left end and the first place of `2`, if this end is at `0`. -/
theorem sevenEndsOthers_slope (c0 : 0 < c) (c6 : c < 13 / 2) (hv : W ≤ v) (hy : y ^ 2 = c * (v - c)) (h : y = -(M * c)) : False := by
  obtain ⟨-, B2, -, -⟩ := N.big
  rw [h] at hy
  have : c * (M ^ 2 * c) = c * (v - c) := by linear_combination hy
  have := mul_left_cancel₀ c0.ne' this
  nlinarith [N.W10]

/-- `2` at its first place does not hide the left end from a deep robot of a circle. -/
theorem sevenEndsOthers_two (ends : a = 0 ∨ a ≤ -(3 * W)) (c0 : 0 < c) (c6 : c < 13 / 2) (hv : W ≤ v) (hy : a = 0 → y ^ 2 = c * (v - c)) (deep : y < -(2 * M)) (t0 : 0 < t) (t1 : t < 1)
    (e0 : 1 = c + t * (a - c)) (e1 : -M = y + t * (0 - y)) : False := by
  obtain ⟨B, -, -, -⟩ := N.big
  have M7 := N.M7
  rcases ends with h | h
  · have hy := hy h
    rw [h] at e0
    refine sevenEndsOthers_slope N c0 c6 hv hy ?_
    linear_combination (-c) * e1 + y * e0
  · have h1 : 1 / 2 < t := by
      by_contra h'
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h') (by linarith : 0 ≤ -y)]
    nlinarith

/-- If the left end has gone out, nobody on the new circle is as high as the first place of `5`. -/
theorem sevenEndsOthers_five (h : a ≤ -(3 * W)) (hv : v = W ∨ 4 * W + M ^ 2 * Y ≤ v) (in5 : (M * Y) ^ 2 < (Y - a) * (v - Y)) (c0 : -(2 / 9) < c) (c6 : c < 13 / 2) (hy : (M * Y) ^ 2 = (c - a) * (v - c)) : False := by
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have Y10 := N.Y10
  have YW := N.YW
  rcases hv with hv | hv
  · have : 0 < (Y - c) * (Y + c - a - v) := mul_pos (by linarith) (by linarith)
    nlinarith
  · have h1 : Y * (M ^ 2 * Y) < (c - a) * (v - c) := mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith

/-- A robot of the first circle and two of the new circle are not on one level. -/
theorem sevenEndsOthers_three {z x x' : ℝ} (ends : (a = 0 ∧ 4 * W + M ^ 2 * Y ≤ v) ∨ (a ≤ -(3 * W) ∧ W ≤ v)) (z6 : z < 13 / 2) (x0 : -(2 / 9) < x) (x6 : x < 13 / 2) (x6' : x' < 13 / 2) (ne : x ≠ x')
    (hz : y ^ 2 = z * (W - z)) (hx : y ^ 2 = (x - a) * (v - x)) (hx' : y ^ 2 = (x' - a) * (v - x')) : False := by
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have Y10 := N.Y10
  rcases ends with ⟨h, h'⟩ | ⟨h, h'⟩
  · have : (x - x') * (a + v - x - x') = 0 := by linear_combination hx' - hx
    rcases mul_eq_zero.1 this with k | k
    · exact ne (by linarith)
    · linarith
  · have h1 : 2 * W * (W - 7) ≤ (x - a) * (v - x) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith

omit N in
/-- A place of the first circle on the way from a place of the new circle to the common left end `0`. -/
theorem sevenEndsOthers_ray (c0 : 0 < c) (t1 : t < 1) (hy : y ^ 2 = c * (v - c)) (hy' : y' ^ 2 = c' * (W - c')) (e0 : c' = c + t * (0 - c)) (e1 : y' = y + t * (0 - y)) : c' * v = c * W := by
  rw [e0, e1] at hy'
  have h : (1 - t) * c * ((1 - t) * v) = (1 - t) * c * W := by linear_combination hy' - (1 - t) ^ 2 * hy
  have h2 := mul_left_cancel₀ (mul_pos (sub_pos.2 t1) c0).ne' h
  rw [e0]; linear_combination c * h2

end Numbers

/-! ## Before an end has moved -/

/-- **The places of `2` to `5` before an end has moved**, and right after its first move. -/
structure SevenEndsOthersMid (M Y W X d : ℝ) (p : Config 6) : Prop where
  e5 : p 5 0 = Y ∧ p 5 1 = -(M * Y)
  o23 : p 2 0 < p 3 0
  o24 : p 2 0 < p 4 0
  l2 : 2 / 3 < p 2 0
  r2 : p 2 0 < 4 / 3
  two : (p 2 0 = 1 ∧ p 2 1 = -M) ∨ (SevenEndsOthersArc W (p 2) ∧ ¬ SevenEndsOthersRat W (p 2))
  four : SevenEndsOthersArc W (p 4)
  three : ((p 4 0 = X ∧ p 4 1 = -d) ∧ ((p 3 0 = X ∧ -M < p 3 1) ∨ (p 3 0 ≠ X ∧ |p 3 0 - X| < 4 / 9 ∧ -(M + 4 / 9) < p 3 1) ∨
      ((SevenEndsOthersArc W (p 3) ∧ ¬ SevenEndsOthersRat W (p 3)) ∧ p 3 0 ≠ X ∧ |p 3 0 - X| < 16 / 27))) ∨
    ((¬ SevenEndsOthersRat W (p 4) ∧ p 4 0 < 22 / 9) ∧ ((p 3 0 = p 4 0 ∧ -(M + 4 / 9) < p 3 1) ∨ (p 3 0 ≠ p 4 0 ∧ |p 3 0 - p 4 0| < 8 / 9 ∧ p 3 0 < 82 / 27 ∧ -(M + 28 / 27) < p 3 1) ∨
      ((SevenEndsOthersArc W (p 3) ∧ ¬ SevenEndsOthersRat W (p 3)) ∧ p 3 0 ≠ p 4 0 ∧ p 3 0 < 10 / 3 ∧ turn (p 4) (p 5) (p 3) ≠ 0)))

/-- **The state before an end has moved.** -/
structure SevenEndsOthersFst (M Y W X d : ℝ) (p : Config 6) : Prop extends SevenEndsOthersMid M Y W X d p where
  num : SevenEndsOthersNum M Y W X d
  pair : Pair (-1) p 0 1
  inj : Function.Injective p
  a0 : p 0 = !₂[0, 0]
  b0 : p 1 = !₂[W, 0]

section Mid

variable {m : ℕ} {M Y W X d : ℝ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ} {j : Fin 6}

namespace SevenEndsOthersMid

variable (S : SevenEndsOthersMid M Y W X d p) (N : SevenEndsOthersNum M Y W X d)
include S N

/-- Columns of `3` and `4`, and the two kinds of places of `3`. -/
theorem cols : p 4 0 < 22 / 9 ∧ p 3 0 < 10 / 3 ∧ ((SevenEndsOthersArc W (p 3) ∧ ¬ SevenEndsOthersRat W (p 3)) ∨ -(M + 28 / 27) < p 3 1) := by
  have X2 := N.X2
  rcases S.three with ⟨h, k | k | k⟩ | ⟨h, k | k | k⟩
  · exact ⟨by linarith [h.1], by linarith [k.1], Or.inr (by linarith [k.2])⟩
  · exact ⟨by linarith [h.1], by linarith [(abs_lt.1 k.2.1).2], Or.inr (by linarith [k.2.2])⟩
  · exact ⟨by linarith [h.1], by linarith [(abs_lt.1 k.2.2).2], Or.inl k.1⟩
  · exact ⟨h.2, by linarith [k.1, h.2], Or.inr (by linarith [k.2])⟩
  · exact ⟨h.2, by linarith [k.2.2.1], Or.inr k.2.2.2⟩
  · exact ⟨h.2, k.2.2.1, Or.inl k.1⟩

/-- The columns, for every robot between the ends but `5`. -/
theorem small (h0 : j ≠ 0) (h1 : j ≠ 1) (h5 : j ≠ 5) : 2 / 3 < p j 0 ∧ p j 0 < 10 / 3 := by
  obtain ⟨c4, c3, -⟩ := S.cols N
  have := S.l2; have := S.r2; have := S.o23; have := S.o24
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h5 | constructor <;> linarith

/-- **`2`, `3`, `4` are in the first disc.** -/
theorem disc (y0 : p j 1 < 0) (h0 : j ≠ 0) (h1 : j ≠ 1) (h5 : j ≠ 5) : p j 1 ^ 2 ≤ p j 0 * (W - p j 0) := by
  obtain ⟨c1, c2⟩ := S.small N h0 h1 h5
  have f := sevenEndsOthers_floor N (by linarith) (by linarith : p j 0 < 13 / 2)
  have M7 := N.M7
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rcases S.two with h | h
    · rw [h.2]; nlinarith
    · exact le_of_eq h.1
  · rcases (S.cols N).2.2 with h | h
    · exact le_of_eq h.1
    · nlinarith
  · exact le_of_eq S.four
  · exact absurd rfl h5

/-- A robot of the first circle is deep. -/
theorem deep (y0 : p j 1 < 0) (h0 : j ≠ 0) (h1 : j ≠ 1) (h5 : j ≠ 5) (h : SevenEndsOthersArc W (p j)) : p j 1 < -(2 * M) := by
  obtain ⟨c1, c2⟩ := S.small N h0 h1 h5
  have f := sevenEndsOthers_floor N (by linarith) (by linarith : p j 0 < 13 / 2)
  exact sevenEndsOthers_below (by linarith [N.M7]) y0 (by unfold SevenEndsOthersArc at h; rw [h]; linarith)

end SevenEndsOthersMid

namespace SevenEndsOthersFst

variable (S : SevenEndsOthersFst M Y W X d p)
include S

theorem ab : p 0 0 = 0 ∧ p 0 1 = 0 ∧ p 1 0 = W ∧ p 1 1 = 0 := by rw [S.a0, S.b0]; simp

theorem low (h0 : j ≠ 0) (h1 : j ≠ 1) : p j 1 < 0 := by have := S.pair.low j h0 h1; rwa [S.ab.2.1] at this

theorem onc (x : P) : OnCirc (p 0) (p 1) x ↔ SevenEndsOthersArc W x := by
  obtain ⟨a0, a1, b0, -⟩ := S.ab
  rw [onCirc_iff (fiveQuiet_lt S.pair), a0, a1, b0, sub_zero, sub_zero]; rfl

theorem ind (x : P) : InDisc (p 0) (p 1) x ↔ x 1 ^ 2 ≤ x 0 * (W - x 0) := by
  obtain ⟨a0, a1, b0, -⟩ := S.ab
  rw [inDisc_iff (fiveQuiet_lt S.pair), a0, a1, b0, sub_zero, sub_zero]

theorem ratio (x : P) : FiveSingleBlindRat (p 0) (p 1) x ↔ SevenEndsOthersRat W x := by rw [S.a0, S.b0]; rfl

/-- `5` is outside. -/
theorem out : ¬ InDisc (p 0) (p 1) (p 5) := fun h => by
  have N := S.num
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have := (S.ind _).1 h
  rw [S.e5.1, S.e5.2] at this
  have h2 : Y * (W + M * Y) ≤ Y * (M ^ 2 * Y) := mul_le_mul_of_nonneg_left N.WY (by linarith [N.Y10])
  nlinarith [N.Y10, mul_pos (by linarith [N.Y10] : 0 < Y) B4]

/-- Everybody else is in the disc. -/
theorem inside (h0 : j ≠ 0) (h1 : j ≠ 1) (h5 : j ≠ 5) : InDisc (p 0) (p 1) (p j) := (S.ind _).2 (S.disc S.num (S.low h0 h1) h0 h1 h5)

/-- `2` and `3` or `4` on the first circle are not in line with `5`; nor are `3` and `4`. -/
theorem noLine {i l : Fin 6} (hi : i = 2 ∨ i = 3 ∨ i = 4) (hl : l = 2 ∨ l = 3 ∨ l = 4) (h : p i 0 < p l 0) (ai : SevenEndsOthersArc W (p i)) (al : SevenEndsOthersArc W (p l)) : turn (p i) (p 5) (p l) ≠ 0 := by
  have N := S.num
  have M := S.toSevenEndsOthersMid
  obtain ⟨c4, c3, -⟩ := M.cols N
  have l2 := M.l2
  have r2 := M.r2
  have o3 := M.o23
  have o4 := M.o24
  have y2 := S.low (j := 2) (by decide) (by decide)
  have y3 := S.low (j := 3) (by decide) (by decide)
  have y4 := S.low (j := 4) (by decide) (by decide)
  have X2 := N.X2
  have go34 : SevenEndsOthersArc W (p 3) → p 4 0 ≠ p 3 0 → turn (p 4) (p 5) (p 3) ≠ 0 := fun a3 ne => by
    rcases M.three with ⟨k, k'⟩ | ⟨-, k | k | k⟩
    · unfold turn
      rw [M.e5.1, M.e5.2]
      have c3 : p 3 0 ≤ 26 / 10 := by
        rcases k' with k' | k' | k'
        · linarith [k'.1]
        · linarith [(abs_lt.1 k'.2.1).2]
        · linarith [(abs_lt.1 k'.2.2).2]
      exact sevenEndsOthers_chords N ne (by linarith) (by linarith) M.four a3 y4 y3 (α := 45 / 100) (β := 51 / 100) (by norm_num) (by norm_num) (by linarith [k.1]) (by linarith) (by norm_num) (by linarith [k.1])
    · exact absurd k.1.symm ne
    · have := M.deep N y3 (by decide) (by decide) (by decide) a3
      linarith [k.2.2.2, N.M7]
    · exact k.2.2.2
  have flip : ∀ x y z : P, turn x y z ≠ 0 → turn z y x ≠ 0 := fun x y z h h' => h (by unfold turn at h' ⊢; linarith)
  have go2 : ∀ l : Fin 6, p l 0 < 10 / 3 → 2 / 3 < p l 0 → p l 1 < 0 → p 2 0 < p l 0 → SevenEndsOthersArc W (p 2) → SevenEndsOthersArc W (p l) → turn (p 2) (p 5) (p l) ≠ 0 := fun l h1 h2 h3 h4 a2 al => by
    unfold turn
    rw [M.e5.1, M.e5.2]
    exact sevenEndsOthers_chord N h4 (by linarith) a2 al y2 h3 (α := 366 / 1000) (β := 578 / 1000) (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith)
  rcases hi with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl
  · exact absurd h (lt_irrefl _)
  · exact go2 3 c3 (by linarith) y3 h ai al
  · exact go2 4 (by linarith) (by linarith) y4 h ai al
  · linarith
  · exact absurd h (lt_irrefl _)
  · exact flip _ _ _ (go34 ai h.ne')
  · linarith
  · exact go34 al h.ne
  · exact absurd h (lt_irrefl _)

/-- **`3` inside, and everybody on the first circle, sees `5`.** -/
theorem sees5 (hj : j = 2 ∨ j = 3 ∨ j = 4) (h : SevenEndsOthersArc W (p j) ∨ j = 3) : SeesOpaque p j 5 := by
  by_contra hn
  have N := S.num
  have M' := S.toSevenEndsOthersMid
  obtain ⟨B, B2, B3, B4⟩ := N.big
  obtain ⟨c4, c3, k3⟩ := M'.cols N
  have l2 := M'.l2
  have o3 := M'.o23
  have o4 := M'.o24
  have M7 := N.M7
  have Y10 := N.Y10
  have j0 : j ≠ 0 := by rcases hj with rfl | rfl | rfl <;> decide
  have j1 : j ≠ 1 := by rcases hj with rfl | rfl | rfl <;> decide
  have j5 : j ≠ 5 := by rcases hj with rfl | rfl | rfl <;> decide
  have yj := S.low j0 j1
  have sj := M'.small N j0 j1 j5
  obtain ⟨l, hl, lj, l5, bt, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (by rw [S.ab.2.1]; exact yj)) hn
  obtain ⟨l0, l1⟩ := fiveQuiet_inner.1 hl
  have line := fiveQuiet_between_turn bt
  obtain ⟨t, t0, t1, e0, e1⟩ := bt
  rw [M'.e5.1] at e0
  rw [M'.e5.2] at e1
  have lt : p j 0 < p l 0 := by rw [e0]; linarith [mul_pos t0 (by linarith : 0 < Y - p j 0)]
  have hl' : l = 2 ∨ l = 3 ∨ l = 4 := by rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  have y5 : p j 1 < -(2 * M) → p l 1 < -(2 * M) := fun h => by
    have : 2 * M < M * Y := by nlinarith
    rw [e1]; nlinarith
  have arc_l : (SevenEndsOthersArc W (p l)) ∨ (l = 3 ∧ -(M + 28 / 27) < p l 1) := by
    rcases hl' with rfl | rfl | rfl
    · exfalso; rcases hj with rfl | rfl | rfl <;> linarith
    · exact k3.imp (fun h => h.1) fun h => ⟨rfl, h⟩
    · exact Or.inl M'.four
  by_cases ha : SevenEndsOthersArc W (p j)
  · have d := M'.deep N yj j0 j1 j5 ha
    rcases arc_l with al | ⟨-, al⟩
    · refine S.noLine hj hl' lt ha al ?_
      unfold turn at line ⊢; linarith
    · linarith [y5 d]
  · obtain rfl : j = 3 := h.resolve_left ha
    have k := k3.resolve_left fun h => ha h.1
    have l4 : l = 4 := by
      rcases hl' with rfl | rfl | rfl
      · linarith
      · exact absurd rfl lj
      · rfl
    subst l4
    have gap : p 4 0 - p 3 0 < 8 / 9 ∧ p 3 0 < 82 / 27 := by
      have X2 := N.X2
      rcases M'.three with ⟨h, k | k | k⟩ | ⟨h, k | k | k⟩
      · rw [h.1, k.1]; norm_num; linarith
      · have := abs_lt.1 k.2.1; constructor <;> linarith [h.1]
      · exact absurd k.1.1 ha
      · exact absurd k.1 lt.ne
      · exact ⟨by linarith [(abs_lt.1 k.2.1).1], k.2.2.1⟩
      · exact absurd k.1.1 ha
    have d4 := sevenEndsOthers_below (y := p 4 1) (A := 5 / 2 * M) (by linarith) (S.low (by decide) (by decide)) (by
      have a4 := M'.four
      unfold SevenEndsOthersArc at a4
      rw [a4]
      nlinarith [N.W10, mul_pos (show 0 < p 4 0 - 2 / 3 by linarith) (show 0 < W - p 4 0 - 2 / 3 by linarith)])
    have tb : t * Y ≤ 128 / 100 := by
      have : t * (Y - p 3 0) < 8 / 9 := by linarith [gap.1]
      have : t * (188 / 27) ≤ t * (Y - p 3 0) := mul_le_mul_of_nonneg_left (by linarith [gap.2]) t0.le
      have : t * p 3 0 ≤ t * (82 / 27) := mul_le_mul_of_nonneg_left gap.2.le t0.le
      linarith
    have : t * Y * M ≤ 128 / 100 * M := mul_le_mul_of_nonneg_right tb (by linarith)
    have : t * p 3 1 ≤ 0 := by nlinarith
    nlinarith

/-- **Who is active and moves sees an end.** -/
theorem sees (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) : SeesOpaque p j 0 ∨ SeesOpaque p j 1 := by
  by_contra hn
  obtain ⟨na, nb⟩ := not_or.1 hn
  have N := S.num
  have M' := S.toSevenEndsOthersMid
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  obtain ⟨a0, a1, b0, b1⟩ := S.ab
  obtain ⟨B, -, -, -⟩ := N.big
  have YW := N.YW
  have Y10 := N.Y10
  have e5 := M'.e5.1
  have l2 := M'.l2
  have o3 := M'.o23
  have o4 := M'.o24
  obtain ⟨c4, c3, k3⟩ := M'.cols N
  obtain ⟨l, l0, l1, lj, t, t0, t1, e0, e1, lt⟩ := sevenEndsOthers_hidL S.inj S.pair a1 hj na
  obtain ⟨r, r0, r1, rj, u, u0, u1, g0, g1, gt⟩ := sevenEndsOthers_hidR S.inj S.pair a1 hj nb
  have j5 : j ≠ 5 := by
    rintro rfl
    rcases sixGoalEndsMove_six r with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl r0 | exact absurd rfl r1 | exact absurd rfl rj | linarith
  have dj := M'.disc N (S.low j0 j1) j0 j1 j5
  have sj := M'.small N j0 j1 j5
  rw [a0] at e0
  rw [b0] at g0
  have sl := sevenEndsOthers_strict (a := 0) (v := W) (by rw [sub_zero]; exact dj) (by linarith) (by linarith) t0 t1 ⟨Or.inl e0, e1⟩
  have sr := sevenEndsOthers_strict (a := 0) (v := W) (by rw [sub_zero]; exact dj) (by linarith) (by linarith) u0 u1 ⟨Or.inr g0, g1⟩
  rw [sub_zero] at sl sr
  have nar : ∀ i : Fin 6, p i 1 ^ 2 < p i 0 * (W - p i 0) → ¬ SevenEndsOthersArc W (p i) := fun i h h' => by unfold SevenEndsOthersArc at h'; linarith
  have r3 : r = 3 := by
    rcases sixGoalEndsMove_six r with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl r0
    · exact absurd rfl r1
    · exfalso
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl j0 | exact absurd rfl j1 | exact absurd rfl rj | exact absurd rfl j5 | linarith
    · rfl
    · exact absurd M'.four (nar 4 sr)
    · exact absurd ((S.ind _).2 sr.le) S.out
  subst r3
  have j4 : j = 4 := by
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · exfalso
      rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl l0 | exact absurd rfl l1 | exact absurd rfl lj | linarith
    · exact absurd rfl rj
    · rfl
    · exact absurd rfl j5
  subst j4
  have l2' : l = 2 := by
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl l0
    · exact absurd rfl l1
    · rfl
    · linarith
    · exact absurd rfl lj
    · linarith
  subst l2'
  rcases M'.two with h | h
  · rw [h.1] at e0; rw [h.2] at e1
    exact sevenEndsOthers_two N (Or.inl rfl) (by linarith) (by linarith) le_rfl (fun _ => M'.four) (M'.deep N (S.low j0 j1) j0 j1 j5 M'.four) t0 t1 e0 e1
  · exact nar 2 sl h.1

/-- **What a robot between the ends does in a round before an end has moved**: it rests; or it goes to a new place of the first circle, from inside, or it is `4` at a rational place; or it is `3` and sinks, with `4` below it in its
column.  `5` rests. -/
theorem does (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) (hq : q j = step5 χ 6 m col τ s p j) :
    (∀ r, p r 0 ≠ p j 0 → 3 * |q j 0 - p j 0| < |p r 0 - p j 0|) ∧
      (q j = p j ∨ (j ≠ 5 ∧ q j 0 ≠ p j 0 ∧ SevenEndsOthersArc W (q j) ∧ ¬ SevenEndsOthersRat W (q j) ∧ (SevenEndsOthersArc W (p j) → j = 4 ∧ SevenEndsOthersRat W (p j)) ∧
          ∀ v w, v ≠ j → w ≠ j → v ≠ w → SeesOpaque p j v → SeesOpaque p j w → turn (p v) (p w) (q j) ≠ 0) ∨
        (j = 3 ∧ p 4 0 = p 3 0 ∧ ¬ SevenEndsOthersArc W (p j) ∧ q j 0 ≠ p j 0 ∧ ∀ r, p r 0 ≠ p j 0 → 3 * (p j 1 - q j 1) < |p r 0 - p j 0|)) := by
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  by_cases hm : q j = p j
  · refine ⟨fun r hr => ?_, Or.inl hm⟩
    rw [hm, sub_self, abs_zero, mul_zero]; exact abs_pos.2 (sub_ne_zero.2 hr)
  have hm' : step5 χ 6 m col τ s p j ≠ p j := by rw [← hq]; exact hm
  have N := S.num
  have M' := S.toSevenEndsOthersMid
  obtain ⟨a0, a1, b0, b1⟩ := S.ab
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have five : ¬ OnCirc (p 0) (p 1) (p 5) := fun h => S.out (le_of_eq h)
  have s5 : OnCirc (p 0) (p 1) (p j) → j ≠ 5 ∧ SeesOpaque p j 5 := fun h => by
    have j5 : j ≠ 5 := fun e => five (e ▸ h)
    refine ⟨j5, S.sees5 ?_ (Or.inl ((S.onc _).1 h))⟩
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  obtain ⟨sa, sb, F⟩ := fiveQuiet_move hχ S.inj S.pair hs j0 j1 (S.sees hj) (fun h => ⟨5, (s5 h).1.symm, by decide, by decide, (s5 h).2, five⟩) hm'
  have j5 : j ≠ 5 := fun e => S.out (e ▸ F.disc)
  have short : ∀ r, p r 0 ≠ p j 0 → 3 * |q j 0 - p j 0| < |p r 0 - p j 0| := fun r hr => by
    have := F.short r hr; rw [← hq] at this; linarith
  have ne := F.ne
  have rat := F.rat
  have off := F.off
  have kind := F.kind
  have low := S.low j0 j1
  obtain ⟨c1, c2⟩ := M'.small N j0 j1 j5
  refine ⟨short, Or.inr ?_⟩
  rcases kind with ⟨hC, -, h | ⟨R, -⟩⟩ | ⟨hC, -, h, h'⟩
  · left
    have rat := rat h
    rw [S.ratio, ← hq] at rat
    rw [S.onc, ← hq] at h
    rw [← hq] at ne off
    exact ⟨j5, ne, h, rat, fun h => absurd ((S.onc _).2 h) hC, off⟩
  · right
    have hC' : ¬ SevenEndsOthersArc W (p j) := fun h => hC ((S.onc _).2 h)
    have o3 := M'.o23
    have o4 := M'.o24
    obtain ⟨c4, c3, k3⟩ := M'.cols N
    have e5 := M'.e5
    have Y10 := N.Y10
    have M7 := N.M7
    have M2 : 10 * M < M * Y := by nlinarith
    have d4 := M'.deep N (S.low (by decide) (by decide)) (by decide) (by decide) (by decide) M'.four
    have l2 := M'.l2
    have r2 := M'.r2
    have YW := N.YW
    have main : j = 3 ∧ p 4 0 = p 3 0 ∧ p 4 1 < p 3 1 ∧ SeesOpaque p 3 4 := by
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl j0
      · exact absurd rfl j1
      · exfalso
        rcases R with ⟨k, k1, -, k2, -⟩ | ⟨k, -, -, -, k1, -, k2, -⟩
        · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact k1 rfl | linarith [e5.1]
        · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [e5.1]
      · have k := k3.resolve_left fun h => hC' h.1
        rcases R with ⟨k, k1, sk, k2, k3⟩ | ⟨-, k, -, -, -, k1, -, k2⟩
        · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl
          · linarith
          · linarith
          · linarith
          · exact absurd rfl k1
          · exact ⟨rfl, k2, k3, sk⟩
          · linarith [e5.1]
        · exfalso
          rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl
          · linarith
          · linarith
          · linarith
          · linarith
          · linarith
          · linarith [e5.2]
      · exact absurd M'.four hC'
      · exact absurd rfl j5
    obtain ⟨rfl, k1, k2, k3⟩ := main
    have l := sevenEndsOthers_sink hχ S.inj S.pair hs hj sa sb hC (v := 4) (by decide) k3 k1 k2 hm'
    rw [← hq] at l ne
    exact ⟨rfl, k1, hC', ne, l⟩
  · left
    have h := h.resolve_right fun h => S.out (h 5 (s5 hC).1.symm (s5 hC).2 (by decide) (by decide))
    have rat := rat h
    rw [S.ratio, ← hq] at rat
    rw [S.onc, ← hq] at h
    rw [← hq] at ne off
    have aj := (S.onc _).1 hC
    have rj : SevenEndsOthersRat W (p j) := by
      rcases h' with h' | ⟨u, uj, -, ou, h'⟩
      · exact (S.ratio _).1 h'
      · exfalso
        have u5 : u = 5 := by
          by_contra u5
          have hab := fiveQuiet_onEnds (p := p) (a := 0) (b := 1) (by rw [a1, b1])
          by_cases u0 : u = 0
          · rw [u0] at ou; exact ou (le_of_eq hab.1)
          by_cases u1 : u = 1
          · rw [u1] at ou; exact ou (le_of_eq hab.2)
          exact ou (S.inside u0 u1 u5)
        rw [u5] at h'
        unfold turn at h'
        rw [a0, a1, b0, b1, M'.e5.1, M'.e5.2] at h'
        have Y10 := N.Y10
        have YW := N.YW
        rcases h' with h' | h'
        · refine sevenEndsOthers_slope N (c := p j 0) (y := p j 1) (by linarith) (by linarith) le_rfl aj ?_
          have : Y * p j 1 = Y * -(M * p j 0) := by linarith
          exact mul_left_cancel₀ (by linarith) this
        · refine S.out ((S.ind _).2 ?_)
          have st := sevenEndsOthers_strict (x := p j 0) (y := p j 1) (a := 0) (v := W) (t := (Y - p j 0) / (W - p j 0)) (c' := Y) (y' := -(M * Y)) (by rw [sub_zero]; exact le_of_eq aj) (by linarith) (by linarith)
            (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)) (by
              have : W - p j 0 ≠ 0 := by linarith
              constructor
              · right; field_simp; ring
              · field_simp; linarith)
          rw [M'.e5.1, M'.e5.2]; linarith
    refine ⟨j5, ne, h, rat, fun _ => ⟨?_, rj⟩, off⟩
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rcases M'.two with k | k
      · have := M'.deep N low j0 j1 j5 aj
        linarith [k.2, N.M7]
      · exact absurd rj k.2
    · rcases (M'.cols N).2.2 with k | k
      · exact absurd rj k.2
      · have := M'.deep N low j0 j1 j5 aj
        linarith [N.M7]
    · rfl
    · exact absurd rfl j5

set_option maxHeartbeats 1000000 in
/-- **One round before an end has moved keeps the places** of `SevenEndsOthersMid`, and `5` rests. -/
theorem mid (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (J : Function.Injective q) (hq : ∀ j ∈ fiveQuietInner (0 : Fin 6) 1, q j = step5 χ 6 m col τ s p j) (lw : ∀ j ∈ fiveQuietInner (0 : Fin 6) 1, q j 1 < 0) :
    SevenEndsOthersMid M Y W X d q ∧ q 5 = p 5 := by
  have dd := fun j hj => S.does (j := j) hχ hs hj (hq j hj)
  obtain ⟨s2, m2⟩ := dd 2 (by decide)
  obtain ⟨s3, m3⟩ := dd 3 (by decide)
  obtain ⟨s4, m4⟩ := dd 4 (by decide)
  obtain ⟨-, m5⟩ := dd 5 (by decide)
  have N := S.num
  have M' := S.toSevenEndsOthersMid
  have q5 : q 5 = p 5 := by
    rcases m5 with h | h | h
    · exact h
    · exact absurd rfl h.1
    · exact absurd h.1 (by decide)
  obtain ⟨a0, a1, b0, b1⟩ := S.ab
  obtain ⟨c4, c3, k3⟩ := M'.cols N
  have l2 := M'.l2
  have r2 := M'.r2
  have o3 := M'.o23
  have o4 := M'.o24
  have X1 := N.X1
  have X2 := N.X2
  have n3 := lw 3 (by decide)
  have n4 := lw 4 (by decide)
  have o3' := sevenEndsOthers_ord s2 s3 o3
  have o4' := sevenEndsOthers_ord s2 s4 o4
  have two : (2 / 3 < q 2 0 ∧ q 2 0 < 4 / 3) ∧ ((q 2 0 = 1 ∧ q 2 1 = -M) ∨ (SevenEndsOthersArc W (q 2) ∧ ¬ SevenEndsOthersRat W (q 2))) := by
    rcases m2 with h | h | h
    · rw [h]; exact ⟨⟨l2, r2⟩, M'.two⟩
    · have f := M'.two.resolve_right fun k => absurd (h.2.2.2.2.1 k.1).1 (by decide)
      have := s2 0 (by rw [a0]; linarith)
      rw [a0, f.1] at this
      norm_num at this
      have := abs_lt.1 (by linarith : |q 2 0 - 1| < 1 / 3)
      exact ⟨by constructor <;> linarith, Or.inr ⟨h.2.2.1, h.2.2.2.1⟩⟩
    · exact absurd h.1 (by decide)
  have four : SevenEndsOthersArc W (q 4) := by
    rcases m4 with h | h | h
    · rw [h]; exact M'.four
    · exact h.2.2.1
    · exact absurd h.1 (by decide)
  have w3 : 3 * |q 3 0 - p 3 0| < p 3 0 - p 2 0 := by
    have := s3 2 o3.ne; rwa [show |p 2 0 - p 3 0| = p 3 0 - p 2 0 by rw [abs_of_neg (sub_neg.2 o3), neg_sub]] at this
  have w4 : 3 * |q 4 0 - p 4 0| < p 4 0 - p 2 0 := by
    have := s4 2 o4.ne; rwa [show |p 2 0 - p 4 0| = p 4 0 - p 2 0 by rw [abs_of_neg (sub_neg.2 o4), neg_sub]] at this
  have ne34 : p 3 0 ≠ p 4 0 → q 3 0 ≠ q 4 0 := fun h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact (sevenEndsOthers_ord s3 s4 h).ne
    · exact (sevenEndsOthers_ord s4 s3 h).ne'
  have same : SevenEndsOthersArc W (q 3) → q 3 0 ≠ q 4 0 := fun h e => by
    have : q 3 = q 4 := P_ext e (by
      unfold SevenEndsOthersArc at h four
      rw [e, ← four] at h
      nlinarith)
    exact absurd (J this) (by decide)
  have see34 : SeesOpaque p 3 4 := by
    by_contra h
    obtain ⟨l, hl, l3, l4, ⟨t, t0, t1, e0, -⟩, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (by rw [a1]; exact S.low (by decide) (by decide))) h
    obtain ⟨l0, l1⟩ := fiveQuiet_inner.1 hl
    have h1 : p l 0 = (1 - t) * p 3 0 + t * p 4 0 := by rw [e0]; ring
    have t2 := sub_pos.2 t1
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
    · exact l0 rfl
    · exact l1 rfl
    · nlinarith
    · exact l3 rfl
    · exact l4 rfl
    · rw [M'.e5.1] at h1; nlinarith [N.Y10]
  have b3 := abs_lt.1 (by linarith : |q 3 0 - p 3 0| < (p 3 0 - p 2 0) / 3)
  have b4 := abs_lt.1 (by linarith : |q 4 0 - p 4 0| < (p 4 0 - p 2 0) / 3)
  refine ⟨⟨by rw [q5]; exact M'.e5, o3', o4', two.1.1, two.1.2, two.2, four, ?_⟩, q5⟩
  have num : q 3 0 ≤ 26 / 10 → q 4 0 ≤ 22 / 10 ∨ q 3 0 ≤ 22 / 9 → q 4 0 ≤ 22 / 9 → SevenEndsOthersArc W (q 3) → turn (q 4) (q 5) (q 3) ≠ 0 := fun h1 h2 h3 a3 => by
    have ne := same a3
    unfold turn
    rw [q5, M'.e5.1, M'.e5.2]
    rcases h2 with h2 | h2
    · exact sevenEndsOthers_chords N ne.symm (by linarith [two.1.1]) (by linarith [two.1.1]) four a3 n4 n3 (α := 47 / 100) (β := 51 / 100) (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith)
    · exact sevenEndsOthers_chords N ne.symm (by linarith [two.1.1]) (by linarith [two.1.1]) four a3 n4 n3 (α := 49445 / 100000) (β := 49445 / 100000) (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith)
  rcases M'.three with ⟨h, k⟩ | ⟨h, k⟩
  · -- `4` was at its first place
    have near4 : p 3 0 ≠ X → 3 * |q 4 0 - X| < |p 3 0 - X| ∧ 3 * |q 3 0 - p 3 0| < |p 3 0 - X| := fun hn => by
      have h1 := s4 3 (by rw [h.1]; exact hn)
      have h2 := s3 4 (by rw [h.1]; exact hn.symm)
      rw [h.1] at h1 h2
      rw [abs_sub_comm X] at h2
      exact ⟨h1, h2⟩
    rcases m4 with g | g | g
    · -- it rests
      refine Or.inl ⟨by rw [g]; exact h, ?_⟩
      rcases m3 with f | f | f
      · rw [f]; exact k
      · refine Or.inr (Or.inr ⟨⟨f.2.2.1, f.2.2.2.1⟩, by have := same f.2.2.1; rwa [g, h.1] at this, ?_⟩)
        rcases k with k | k | k
        · rw [k.1] at b3; exact abs_lt.2 ⟨by linarith, by linarith⟩
        · have k5 := (near4 k.1).2
          have k6 := abs_lt.1 k.2.1
          have k7 := abs_lt.1 (by linarith [k.2.1] : |q 3 0 - p 3 0| < 4 / 27)
          exact abs_lt.2 ⟨by linarith, by linarith⟩
        · exact absurd (f.2.2.2.2.1 k.1.1).1 (by decide)
      · obtain ⟨-, f1, f2, f3, f4⟩ := f
        have f5 := f4 2 o3.ne
        rw [abs_of_neg (by linarith)] at f5
        have e3 : p 3 0 = X := f1.symm.trans h.1
        rw [e3] at b3 f3 f5
        refine Or.inr (Or.inl ⟨f3, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩)
        rcases k with k | k | k
        · linarith [k.2]
        · exact absurd e3 k.1
        · exact absurd e3 k.2.1
    · -- it goes to another place of the first circle
      rw [h.1] at b4
      refine Or.inr ⟨⟨g.2.2.2.1, by linarith⟩, ?_⟩
      have g0 : q 4 0 ≠ X := by have := g.2.1; rwa [h.1] at this
      rcases m3 with f | f | f
      · rcases k with k | k | k
        · refine Or.inr (Or.inl ?_)
          rw [f, k.1]
          exact ⟨g0.symm, abs_lt.2 ⟨by linarith, by linarith⟩, by linarith, by linarith [k.2]⟩
        · refine Or.inr (Or.inl ?_)
          have k5 := (near4 k.1).1
          have k6 := abs_lt.1 k.2.1
          have k7 := abs_lt.1 (by linarith [k.2.1] : |q 4 0 - X| < 4 / 27)
          have k8 := ne34 (by rw [h.1]; exact k.1)
          rw [f] at k8 ⊢
          exact ⟨k8, abs_lt.2 ⟨by linarith, by linarith⟩, by linarith, by linarith [k.2.2]⟩
        · refine Or.inr (Or.inr ?_)
          have k5 := (near4 k.2.1).1
          have k6 := abs_lt.1 k.2.2
          have k7 := abs_lt.1 (by linarith [k.2.2] : |q 4 0 - X| < 16 / 81)
          have a3 : SevenEndsOthersArc W (q 3) := by rw [f]; exact k.1.1
          exact ⟨by rw [f]; exact k.1, same a3, by rw [f]; linarith, num (by rw [f]; linarith) (Or.inl (by linarith)) (by linarith) a3⟩
      · refine Or.inr (Or.inr ⟨⟨f.2.2.1, f.2.2.2.1⟩, same f.2.2.1, ?_⟩)
        rcases k with k | k | k
        · rw [k.1] at b3; exact ⟨by linarith, num (by linarith) (Or.inr (by linarith)) (by linarith) f.2.2.1⟩
        · have k5 := near4 k.1
          have k6 := abs_lt.1 k.2.1
          have k7 := abs_lt.1 (by linarith [k.2.1] : |q 4 0 - X| < 4 / 27)
          have k8 := abs_lt.1 (by linarith [k.2.1] : |q 3 0 - p 3 0| < 4 / 27)
          exact ⟨by linarith, num (by linarith) (Or.inl (by linarith)) (by linarith) f.2.2.1⟩
        · exact absurd (f.2.2.2.2.1 k.1.1).1 (by decide)
      · obtain ⟨-, f1, f2, f3, f4⟩ := f
        have f5 := f4 2 o3.ne
        rw [abs_of_neg (by linarith)] at f5
        have e3 : p 3 0 = X := f1.symm.trans h.1
        rw [e3] at b3 f5
        have y3 : -M < p 3 1 := by
          rcases k with k | k | k
          · exact k.2
          · exact absurd e3 k.1
          · exact absurd e3 k.2.1
        by_cases e : q 3 0 = q 4 0
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr (Or.inl ⟨e, abs_lt.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    · exact absurd g.1 (by decide)
  · -- `4` rests on the first circle
    have g : q 4 = p 4 := by
      rcases m4 with g | g | g
      · exact g
      · exact absurd (g.2.2.2.2.1 M'.four).2 h.1
      · exact absurd g.1 (by decide)
    refine Or.inr ⟨by rw [g]; exact h, ?_⟩
    rcases m3 with f | f | f
    · rw [f, g, q5]; exact k
    · refine Or.inr (Or.inr ⟨⟨f.2.2.1, f.2.2.2.1⟩, same f.2.2.1, ?_, ?_⟩)
      · rcases k with k | k | k
        · linarith [h.2, k.1]
        · have := s3 4 k.1.symm
          rw [abs_sub_comm (p 4 0)] at this
          have := abs_lt.1 (by linarith [k.2.1] : |q 3 0 - p 3 0| < 8 / 27)
          linarith [k.2.2.1]
        · exact absurd (f.2.2.2.2.1 k.1.1).1 (by decide)
      · rw [g, q5]; exact f.2.2.2.2.2 4 5 (by decide) (by decide) (by decide) see34 (S.sees5 (Or.inr (Or.inl rfl)) (Or.inr rfl))
    · obtain ⟨-, f1, f2, f3, f4⟩ := f
      have f5 := f4 2 o3.ne
      rw [abs_of_neg (by linarith)] at f5
      rcases k with k | k | k
      · refine Or.inr (Or.inl ⟨by rw [g, f1]; exact f3, by rw [g, f1]; exact abs_lt.2 ⟨by linarith [h.2], by linarith [h.2]⟩, by linarith [h.2], by linarith [h.2, k.2]⟩)
      · exact absurd f1.symm k.1
      · exact absurd k.1.1 f2

end SevenEndsOthersFst

end Mid

/-! ## After an end has moved, before the first full circle -/

/-- **The state after an end has moved**, up to the first full circle.  `2`, `4`, `5` are at places from before, all strictly inside now, or on the new circle (`SevenEndsLandingsOn`); so is `3`, or it has sunk, by little. -/
structure SevenEndsOthersSnd (M Y W X d : ℝ) (p : Config 6) : Prop where
  num : SevenEndsOthersNum M Y W X d
  pair : Pair (-1) p 0 1
  inj : Function.Injective p
  a1 : p 0 1 = 0
  ends : (p 0 0 = 0 ∧ 4 * W + M ^ 2 * Y ≤ p 1 0) ∨ (p 0 0 ≤ -(3 * W) ∧ (p 1 0 = W ∨ 4 * W + M ^ 2 * Y ≤ p 1 0))
  in5 : (M * Y) ^ 2 < (Y - p 0 0) * (p 1 0 - Y)
  o23 : p 2 0 < p 3 0
  o24 : p 2 0 < p 4 0
  o35 : p 3 0 < p 5 0
  o45 : p 4 0 < p 5 0
  l2 : -(2 / 9) < p 2 0
  l0 : p 0 0 = 0 → 4 / 9 < p 2 0
  two : (2 / 3 < p 2 0 ∧ p 2 0 < 4 / 3 ∧ ((p 2 0 = 1 ∧ p 2 1 = -M) ∨ SevenEndsOthersArc W (p 2))) ∨ SevenEndsLandingsOn p 2
  four : (SevenEndsOthersArc W (p 4) ∧ 4 / 9 < p 4 0 ∧ p 4 0 < 22 / 9) ∨ (SevenEndsLandingsOn p 4 ∧ p 4 0 < 10 / 3 ∧ (p 0 0 = 0 → p 4 0 < 28 / 9))
  five : (p 5 0 = Y ∧ p 5 1 = -(M * Y)) ∨ (SevenEndsLandingsOn p 5 ∧ p 5 1 < -(M * Y))
  three : (p 3 0 = p 4 0 ∧ ((SevenEndsOthersArc W (p 4) ∧ p 3 0 < 22 / 9 ∧ -(M + 4 / 9) < p 3 1) ∨ (SevenEndsLandingsOn p 4 ∧ -(M + 4 / 3) < p 3 1))) ∨
    (p 3 0 ≠ p 4 0 ∧ ((p 3 0 < 14 / 3 ∧ -(M + 13 / 5) < p 3 1) ∨ (SevenEndsOthersArc W (p 3) ∧ 4 / 9 < p 3 0 ∧ p 3 0 < 10 / 3) ∨ (SevenEndsLandingsOn p 3 ∧ p 3 0 < 13 / 2)))

section Snd

variable {m : ℕ} {M Y W X d : ℝ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ} {j : Fin 6}

namespace SevenEndsOthersSnd

variable (S : SevenEndsOthersSnd M Y W X d p)
include S

theorem low (h0 : j ≠ 0) (h1 : j ≠ 1) : p j 1 < 0 := by have := S.pair.low j h0 h1; rwa [S.a1] at this

theorem b1 : p 1 1 = 0 := by rw [S.pair.lev, S.a1]

/-- The ends are at least as far out as the first ones. -/
theorem wide : p 0 0 ≤ 0 ∧ W ≤ p 1 0 ∧ (p 0 0 = 0 ∨ p 0 0 ≤ -(3 * W)) := by
  obtain ⟨B, B2, B3, B4⟩ := S.num.big
  have := S.num.Y10
  rcases S.ends with h | ⟨h, h' | h'⟩
  · exact ⟨h.1.le, by linarith, Or.inl h.1⟩
  · exact ⟨by linarith, h'.ge, Or.inr h⟩
  · exact ⟨by linarith, by linarith, Or.inr h⟩

theorem onc : OnCirc (p 0) (p 1) (p j) ↔ p j 1 ^ 2 = (p j 0 - p 0 0) * (p 1 0 - p j 0) := by rw [onCirc_iff (fiveQuiet_lt S.pair), S.a1, sub_zero]

theorem ind : InDisc (p 0) (p 1) (p j) ↔ p j 1 ^ 2 ≤ (p j 0 - p 0 0) * (p 1 0 - p j 0) := by rw [inDisc_iff (fiveQuiet_lt S.pair), S.a1, sub_zero]

/-- The columns of `2`, `3`, `4`. -/
theorem cols : p 3 0 < 13 / 2 ∧ p 4 0 < 10 / 3 ∧ (p 0 0 = 0 → p 4 0 < 28 / 9) := by
  have c4 : p 4 0 < 10 / 3 ∧ (p 0 0 = 0 → p 4 0 < 28 / 9) := by
    rcases S.four with h | h
    · exact ⟨by linarith [h.2.2], fun _ => by linarith [h.2.2]⟩
    · exact h.2
  refine ⟨?_, c4⟩
  rcases S.three with ⟨h, -⟩ | ⟨-, h | h | h⟩
  · linarith [c4.1]
  · linarith [h.1]
  · linarith [h.2.2]
  · exact h.2

theorem small (h0 : j ≠ 0) (h1 : j ≠ 1) (h5 : j ≠ 5) : -(2 / 9) < p j 0 ∧ p j 0 < 13 / 2 ∧ (p 0 0 = 0 → 4 / 9 < p j 0) := by
  obtain ⟨c3, c4, -⟩ := S.cols
  have := S.l2; have o1 := S.o23; have o2 := S.o24; have l0 := S.l0
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h5 | exact ⟨by linarith, by linarith, fun h => by linarith [l0 h]⟩

/-- The new circle is outside the first one, and deep. -/
theorem more (h0 : j ≠ 0) (h1 : j ≠ 1) (h5 : j ≠ 5) : p j 0 * (W - p j 0) < (p j 0 - p 0 0) * (p 1 0 - p j 0) ∧ 4 * M ^ 2 < (p j 0 - p 0 0) * (p 1 0 - p j 0) := by
  obtain ⟨B, B2, B3, B4⟩ := S.num.big
  obtain ⟨c1, c2, c0⟩ := S.small h0 h1 h5
  have := S.num.Y10
  have W10 := S.num.W10
  rcases S.ends with h | h
  · have c0 := c0 h.1
    have f := sevenEndsOthers_floor S.num c0 c2
    have g : p j 0 * (W - p j 0) < (p j 0 - p 0 0) * (p 1 0 - p j 0) := by
      rw [h.1, sub_zero]; exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
    exact ⟨g, f.trans g⟩
  · have := S.wide.2.1
    have g : 2 * W * (W - 7) ≤ (p j 0 - p 0 0) * (p 1 0 - p j 0) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    constructor <;> nlinarith

/-- **The kinds of places of `2`, `3`, `4`**: on the new circle; on the first circle; or high, and then it is `2` at its first place or `3`. -/
theorem kinds (h0 : j ≠ 0) (h1 : j ≠ 1) (h5 : j ≠ 5) :
    (SevenEndsLandingsOn p j ∧ p j 1 < -(2 * M)) ∨ (¬ OnCirc (p 0) (p 1) (p j) ∧ InDisc (p 0) (p 1) (p j) ∧ -(M * Y) < p j 1 ∧
      ((SevenEndsOthersArc W (p j) ∧ p j 1 < -(2 * M)) ∨ ((j = 2 ∧ p 2 0 = 1 ∧ p 2 1 = -M) ∨ j = 3) ∧ -(M + 13 / 5) < p j 1)) := by
  have N := S.num
  obtain ⟨B, B2, B3, B4⟩ := N.big
  obtain ⟨c1, c2, -⟩ := S.small h0 h1 h5
  obtain ⟨mo, mo'⟩ := S.more h0 h1 h5
  have M7 := N.M7
  have lo := S.low h0 h1
  have M2 : 10 * M < M * Y := by nlinarith [N.Y10]
  have on : SevenEndsLandingsOn p j → SevenEndsLandingsOn p j ∧ p j 1 < -(2 * M) := fun h => ⟨h, sevenEndsOthers_below (by linarith) lo (by rw [S.onc.1 h.1]; linarith)⟩
  have arc : SevenEndsOthersArc W (p j) → 4 / 9 < p j 0 → (¬ OnCirc (p 0) (p 1) (p j) ∧ InDisc (p 0) (p 1) (p j) ∧ -(M * Y) < p j 1) ∧ p j 1 < -(2 * M) := fun h c0 => by
    have f := sevenEndsOthers_floor N c0 c2
    have g := sevenEndsOthers_ceil N (by linarith) c2
    unfold SevenEndsOthersArc at h
    exact ⟨⟨fun h' => by have := S.onc.1 h'; linarith, S.ind.2 (by linarith), sevenEndsOthers_above (by linarith) B4.le⟩, sevenEndsOthers_below (by linarith) lo (by linarith)⟩
  have high : -(M + 13 / 5) < p j 1 → ¬ OnCirc (p 0) (p 1) (p j) ∧ InDisc (p 0) (p 1) (p j) ∧ -(M * Y) < p j 1 := fun h => by
    have : p j 1 ^ 2 < 4 * M ^ 2 := by nlinarith
    exact ⟨fun h' => by have := S.onc.1 h'; linarith, S.ind.2 (by linarith), by linarith⟩
  have ar : SevenEndsOthersArc W (p j) → 4 / 9 < p j 0 → (SevenEndsLandingsOn p j ∧ p j 1 < -(2 * M)) ∨ (¬ OnCirc (p 0) (p 1) (p j) ∧ InDisc (p 0) (p 1) (p j) ∧ -(M * Y) < p j 1 ∧
      ((SevenEndsOthersArc W (p j) ∧ p j 1 < -(2 * M)) ∨ ((j = 2 ∧ p 2 0 = 1 ∧ p 2 1 = -M) ∨ j = 3) ∧ -(M + 13 / 5) < p j 1)) := fun h c0 => Or.inr ⟨(arc h c0).1.1, (arc h c0).1.2.1, (arc h c0).1.2.2, Or.inl ⟨h, (arc h c0).2⟩⟩
  have hi : ((j = 2 ∧ p 2 0 = 1 ∧ p 2 1 = -M) ∨ j = 3) → -(M + 13 / 5) < p j 1 → (SevenEndsLandingsOn p j ∧ p j 1 < -(2 * M)) ∨ (¬ OnCirc (p 0) (p 1) (p j) ∧ InDisc (p 0) (p 1) (p j) ∧ -(M * Y) < p j 1 ∧
      ((SevenEndsOthersArc W (p j) ∧ p j 1 < -(2 * M)) ∨ ((j = 2 ∧ p 2 0 = 1 ∧ p 2 1 = -M) ∨ j = 3) ∧ -(M + 13 / 5) < p j 1)) := fun h y => Or.inr ⟨(high y).1, (high y).2.1, (high y).2.2, Or.inr ⟨h, y⟩⟩
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rcases S.two with ⟨c0, -, h | h⟩ | h
    · exact hi (Or.inl ⟨rfl, h⟩) (by rw [h.2]; linarith)
    · exact ar h (by linarith)
    · exact Or.inl (on h)
  · rcases S.three with ⟨-, h | h⟩ | ⟨-, h | h | h⟩
    · exact hi (Or.inr rfl) (by linarith [h.2.2])
    · exact hi (Or.inr rfl) (by linarith [h.2])
    · exact hi (Or.inr rfl) h.2
    · exact ar h.1 h.2.1
    · exact Or.inl (on h.1)
  · rcases S.four with h | h
    · exact ar h.1 h.2.1
    · exact Or.inl (on h.1)
  · exact absurd rfl h5

/-- `5` is at least as deep as its first place; at its first place it is strictly inside. -/
theorem deep5 : p 5 1 ≤ -(M * Y) ∧ InDisc (p 0) (p 1) (p 5) ∧ (OnCirc (p 0) (p 1) (p 5) → SevenEndsLandingsOn p 5) := by
  rcases S.five with h | h
  · refine ⟨h.2.le, S.ind.2 ?_, fun h' => ?_⟩
    · rw [h.1, h.2, neg_sq]; exact S.in5.le
    · have := S.onc.1 h'
      rw [h.1, h.2, neg_sq] at this
      linarith [S.in5]
  · exact ⟨h.2.le, le_of_eq h.1.1, fun _ => h.1⟩

/-- **Everybody is in the disc.** -/
theorem disc : ∀ z ∈ fiveQuietInner (0 : Fin 6) 1, InDisc (p 0) (p 1) (p z) := fun z hz => by
  obtain ⟨z0, z1⟩ := fiveQuiet_inner.1 hz
  by_cases z5 : z = 5
  · rw [z5]; exact S.deep5.2.1
  rcases S.kinds z0 z1 z5 with h | h
  · exact le_of_eq h.1.1
  · exact h.2.1

/-- A robot of the circle is there at no rational multiple of `π`. -/
theorem irr (h0 : j ≠ 0) (h1 : j ≠ 1) (hC : OnCirc (p 0) (p 1) (p j)) : SevenEndsLandingsOn p j := by
  by_cases h5 : j = 5
  · rw [h5] at hC ⊢; exact S.deep5.2.2 hC
  rcases S.kinds h0 h1 h5 with h | h
  · exact h.1
  · exact absurd hC h.1

/-- Nobody but `5` and robots of the new circle is as deep as the first place of `5`; and if such a robot of the circle is exactly as deep, the left end is still at `0`. -/
theorem level (h0 : j ≠ 0) (h1 : j ≠ 1) (h5 : j ≠ 5) (h : p j 1 = -(M * Y)) : OnCirc (p 0) (p 1) (p j) ∧ p 0 0 = 0 ∧ 4 * W + M ^ 2 * Y ≤ p 1 0 ∧ (M * Y) ^ 2 = p j 0 * (p 1 0 - p j 0) := by
  have on : OnCirc (p 0) (p 1) (p j) := by
    rcases S.kinds h0 h1 h5 with k | k
    · exact k.1.1
    · linarith [k.2.2.1]
  have e := S.onc.1 on
  rw [h, neg_sq] at e
  obtain ⟨c1, c2, -⟩ := S.small h0 h1 h5
  rcases S.ends with k | k
  · refine ⟨on, k.1, k.2, ?_⟩
    rw [e, k.1, sub_zero]
  · exact (sevenEndsOthers_five S.num k.1 k.2 S.in5 c1 c2 e).elim

set_option maxHeartbeats 1000000 in
/-- **A robot that sees neither end rests.** -/
theorem blind (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) (na : ¬ SeesOpaque p j 0) (nb : ¬ SeesOpaque p j 1) : step5 χ 6 m col τ s p j = p j := by
  by_contra hm
  have N := S.num
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have M7 := N.M7
  have Y10 := N.Y10
  have YW := N.YW
  have WY := N.WY
  have a1 := S.a1
  have b1 := S.b1
  have M2 : 10 * M < M * Y := by nlinarith
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  have l2 := S.l2
  have o1 := S.o23
  have o2 := S.o24
  have o3 := S.o35
  have o4 := S.o45
  obtain ⟨wa, wb, wc⟩ := S.wide
  obtain ⟨c3, c4, c2⟩ := S.cols
  have jp := fiveQuiet_strict S.pair hj
  have lj := S.low j0 j1
  have dj := S.ind.1 (S.disc j hj)
  obtain ⟨l, l0, l1, lj', t, t0, t1, e0, e1, lt⟩ := sevenEndsOthers_hidL S.inj S.pair a1 hj na
  obtain ⟨r, r0, r1, rj', u, u0, u1, g0, g1, gt⟩ := sevenEndsOthers_hidR S.inj S.pair a1 hj nb
  have nl : ¬ OnCirc (p 0) (p 1) (p l) := fun h => (sevenEndsOthers_strict dj jp.1 jp.2 t0 t1 ⟨Or.inl e0, e1⟩).ne (S.onc.1 h)
  have nr : ¬ OnCirc (p 0) (p 1) (p r) := fun h => (sevenEndsOthers_strict dj jp.1 jp.2 u0 u1 ⟨Or.inr g0, g1⟩).ne (S.onc.1 h)
  obtain ⟨v, w, vj, wj, sv, sw, lev, hv, hw, below⟩ := (blind_pair (m := m) (col := col) (χ := χ) (τ := τ) S.inj S.pair hs j0 j1 na nb).resolve_left hm
  have below : p j 1 ≤ p v 1 := by rcases below with h | h; exacts [h.le, h.1.le]
  have v0 : v ≠ 0 := fun h => na (h ▸ sv)
  have v1 : v ≠ 1 := fun h => nb (h ▸ sv)
  have w0 : w ≠ 0 := fun h => na (h ▸ sw)
  have w1 : w ≠ 1 := fun h => nb (h ▸ sw)
  -- the robot is `3` or `4`; call the other one `k`
  obtain ⟨k, jk⟩ : ∃ k : Fin 6, (j = 3 ∧ k = 4) ∨ (j = 4 ∧ k = 3) := by
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · exfalso
      rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl l0 | exact absurd rfl l1 | exact absurd rfl lj' | linarith
    · exact ⟨4, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    · exfalso
      rcases sixGoalEndsMove_six r with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl r0 | exact absurd rfl r1 | exact absurd rfl rj' | linarith
  have j5 : j ≠ 5 := by rcases jk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have k0 : k ≠ 0 := by rcases jk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have k1 : k ≠ 1 := by rcases jk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have k5 : k ≠ 5 := by rcases jk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have o2j : p 2 0 < p j 0 := by rcases jk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have o2k : p 2 0 < p k 0 := by rcases jk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have oj5 : p j 0 < p 5 0 := by rcases jk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  obtain ⟨sj1, sj2, sj0⟩ := S.small j0 j1 j5
  obtain ⟨sk1, sk2, -⟩ := S.small k0 k1 k5
  have who : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → i ≠ j → i = 2 ∨ i = k ∨ i = 5 := fun i i0 i1 ij => by
    rcases jk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  have hl : l = 2 ∨ l = k := by
    rcases who l l0 l1 lj' with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at lt; linarith
  have hr : r = k ∨ r = 5 := by
    rcases who r r0 r1 rj' with h | h | h
    · rw [h] at gt; linarith
    · exact Or.inl h
    · exact Or.inr h
  have hv' : v = 2 ∨ v = k := by
    rcases who v v0 v1 vj with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hv; linarith
  have hw' : w = k ∨ w = 5 := by
    rcases who w w0 w1 wj with h | h | h
    · rw [h] at hw; linarith
    · exact Or.inl h
    · exact Or.inr h
  have K2 := S.kinds (j := 2) (by decide) (by decide) (by decide)
  have Kk := S.kinds k0 k1 k5
  have Kj := S.kinds j0 j1 j5
  -- a robot between the ends with `2` at its first place before the left end
  have slope : l = 2 → p 2 0 = 1 → p 2 1 = -M → p j 1 < -(2 * M) → False := fun h x y dp => by
    rw [h, x] at e0; rw [h, y] at e1
    rw [x] at o2j
    rcases Kj with ⟨h, -⟩ | ⟨-, -, -, ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact sevenEndsOthers_two N wc (by linarith [x]) sj2 wb (fun a0 => by have := S.onc.1 h.1; rwa [a0, sub_zero] at this) dp t0 t1 e0 e1
    · exact sevenEndsOthers_two (v := W) N wc (by linarith [x]) sj2 le_rfl (fun _ => h) dp t0 t1 e0 e1
    · linarith
  rcases hv' with rfl | rfl
  · rcases hw' with rfl | rfl
    · -- `2` and `k` on one level
      have l2' : l = 2 := hl.resolve_right fun h => by rw [h] at lt; linarith
      rw [l2'] at nl
      obtain ⟨-, -, d2, K2⟩ := K2.resolve_left fun h => nl h.1.1
      rcases K2 with ⟨a2, d2'⟩ | ⟨a2, d2'⟩
      · rcases Kk with ⟨h, -⟩ | ⟨-, -, -, ⟨h, -⟩ | ⟨-, h⟩⟩
        · have := (S.more k0 k1 k5).1
          have e := S.onc.1 h.1
          unfold SevenEndsOthersArc at a2
          rw [← lev, a2] at e
          nlinarith [mul_pos (sub_pos.2 o2k) (show 0 < W - p 2 0 - p w 0 by linarith)]
        · unfold SevenEndsOthersArc at a2 h
          rw [← lev, a2] at h
          nlinarith [mul_pos (sub_pos.2 o2k) (show 0 < W - p 2 0 - p w 0 by linarith)]
        · linarith
      · have a2 := (a2.resolve_right (by simp)).2
        rcases Kk with ⟨-, h⟩ | ⟨-, -, -, ⟨-, h⟩ | ⟨h, -⟩⟩
        · linarith
        · linarith
        · have k3 : w = 3 := h.resolve_left fun h => absurd (h.1 ▸ o2k) (lt_irrefl _)
          have j4 : j = 4 := by
            rcases jk with ⟨-, h⟩ | ⟨h, -⟩
            · rw [h] at k3; exact absurd k3 (by decide)
            · exact h
          refine slope l2' a2.1 a2.2 ?_
          rcases Kj with ⟨-, h⟩ | ⟨-, -, -, ⟨-, h⟩ | ⟨h, -⟩⟩
          · exact h
          · exact h
          · rw [j4] at h; exact absurd h (by simp)
    · -- `2` and `5` on one level
      have on2 : ¬ (¬ OnCirc (p 0) (p 1) (p 2)) := fun h => by
        have := (K2.resolve_left fun h' => h h'.1.1).2.2.1
        linarith [S.deep5.1]
      have lk : l = k := hl.resolve_left fun h => on2 (h ▸ nl)
      have r5 : r = 5 := hr.resolve_left fun h => by rw [h] at gt; rw [lk] at lt; linarith
      rw [r5] at nr
      have f5 := S.five.resolve_right fun h => nr h.1.1
      rw [f5.2] at lev
      obtain ⟨-, a0, big, e2⟩ := S.level (j := 2) (by decide) (by decide) (by decide) lev
      rw [lk] at nl e0 e1 lt
      rw [a0] at e0
      have sj0 := sj0 a0
      have l0' := S.l0 a0
      have onj : OnCirc (p 0) (p 1) (p j) := by
        rcases Kj with h | h
        · exact h.1.1
        · linarith [h.2.2.1]
      have ej := S.onc.1 onj
      rw [a0, sub_zero] at ej
      obtain ⟨-, -, -, h⟩ := Kk.resolve_left fun h => nl h.1.1
      rcases h with ⟨h, -⟩ | ⟨h, h'⟩
      · have ry := sevenEndsOthers_ray (by linarith) t1 ej h e0 e1
        have h1 : p 2 0 * p 1 0 < p k 0 * p 1 0 := mul_lt_mul_of_pos_right o2k (by linarith)
        have h2 : p j 0 * W ≤ 13 / 2 * W := mul_le_mul_of_nonneg_right sj2.le (by linarith)
        have h3 : 10 * (M ^ 2 * Y) < Y * (M ^ 2 * Y) := mul_lt_mul_of_pos_right Y10 (by linarith)
        nlinarith [sq_nonneg (p 2 0)]
      · have j4 : p j 0 < 28 / 9 := by
          rcases jk with ⟨-, h2⟩ | ⟨h2, -⟩
          · rw [h2] at h; exact absurd h (by simp)
          · rw [h2]; exact c2 a0
        have h1 : (1 - t) * (10 * M) ≤ (1 - t) * -p j 1 := mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 t1).le
        have h2 : 1 - t < 24 / 175 := by
          by_contra h'
          have := mul_le_mul_of_nonneg_right (not_lt.1 h') (by linarith : 0 ≤ 10 * M)
          linarith
        have h3 : p k 0 = (1 - t) * p j 0 := by rw [e0]; ring
        have h4 : (1 - t) * p j 0 ≤ (1 - t) * (28 / 9) := mul_le_mul_of_nonneg_left j4.le (sub_pos.2 t1).le
        linarith
  · rcases hw' with rfl | rfl
    · linarith
    · -- `k` and `5` on one level
      have r5 : r = 5 := hr.resolve_left fun h => by rw [h] at gt; linarith
      rw [r5] at nr g0 g1
      have f5 := S.five.resolve_right fun h => nr h.1.1
      rw [f5.2] at lev g1
      rw [f5.1] at g0
      obtain ⟨onk, a0, big, ek⟩ := S.level k0 k1 k5 lev
      have l2' : l = 2 := hl.resolve_right fun h => nl (h ▸ onk)
      rw [l2'] at nl e0 e1
      have onj : OnCirc (p 0) (p 1) (p j) := by
        rcases Kj with h | h
        · exact h.1.1
        · linarith [h.2.2.1]
      have ej := S.onc.1 onj
      rw [a0, sub_zero] at ej
      rw [a0] at e0
      have sj0 := sj0 a0
      have l0' := S.l0 a0
      obtain ⟨-, -, -, h⟩ := K2.resolve_left fun h => nl h.1.1
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · have ry := sevenEndsOthers_ray (by linarith) t1 ej h e0 e1
        have c2' : 2 / 3 < p 2 0 := by
          rcases S.two with k | k
          · exact k.1
          · exact absurd k.1 nl
        have cj : 10 / 3 < p j 0 := by
          have h1 : 2 / 3 * (5 * W) ≤ p 2 0 * p 1 0 := mul_le_mul c2'.le (by linarith) (by linarith) (by linarith)
          have h2 : 2 / 3 * p 1 0 < p 2 0 * p 1 0 := mul_lt_mul_of_pos_right c2' (by linarith)
          by_contra h'
          have := mul_le_mul_of_nonneg_right (not_lt.1 h') (by linarith : 0 ≤ W)
          linarith
        have j3 : p v 0 < 28 / 9 := by
          rcases jk with ⟨-, h2⟩ | ⟨h2, -⟩
          · rw [h2]; exact c2 a0
          · rw [h2] at cj; linarith
        have h1 : (1 - u) * (p 1 0 - p j 0) = p 1 0 - Y := by linear_combination g0
        have h2 : (M * Y) ^ 2 * (p 1 0 - p j 0) = p j 0 * (p 1 0 - Y) ^ 2 := by
          have : (M * Y) ^ 2 = (1 - u) ^ 2 * p j 1 ^ 2 := by
            rw [show M * Y = -((1 - u) * p j 1) by linear_combination -g1]; ring
          rw [this, ej, ← h1]; ring
        rw [ek] at h2
        have V : 49 * Y ≤ p 1 0 := by linarith
        have h3 : (48 / 49 * p 1 0) ^ 2 ≤ (p 1 0 - Y) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h4 : p v 0 * (p 1 0 - p v 0) * (p 1 0 - p j 0) ≤ p v 0 * p 1 0 * p 1 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
        have h5 : 10 / 3 * (48 / 49 * p 1 0) ^ 2 ≤ p j 0 * (p 1 0 - Y) ^ 2 := mul_le_mul cj.le h3 (sq_nonneg _) (by linarith)
        have h6 : p v 0 * (p 1 0 * p 1 0) ≤ 28 / 9 * (p 1 0 * p 1 0) := mul_le_mul_of_nonneg_right j3.le (mul_self_nonneg _)
        have h7 : 0 < p 1 0 * p 1 0 := mul_pos (by linarith) (by linarith)
        nlinarith
      · have h := (h.resolve_right (by simp)).2
        exact slope l2' h.1 h.2 (by linarith)

/-- **Only `3` has a reason to sink**, and only with `4` in its column. -/
theorem reason (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) (hC : ¬ OnCirc (p 0) (p 1) (p j)) (R : FiveQuietReason p j) : j = 3 ∧ p 4 0 = p 3 0 ∧ p 4 1 < p 3 1 ∧ SeesOpaque p 3 4 := by
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  have N := S.num
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have M7 := N.M7
  have a1 := S.a1
  have b1 := S.b1
  have o1 := S.o23
  have o2 := S.o24
  have o3 := S.o35
  have o4 := S.o45
  have l2 := S.l2
  obtain ⟨wa, wb, wc⟩ := S.wide
  obtain ⟨c3, c4, c2⟩ := S.cols
  have lj := S.low j0 j1
  have jp := (fiveQuiet_strict S.pair hj).1
  have b0 := (fiveQuiet_strict S.pair (fiveQuiet_inner.2 ⟨by decide, by decide⟩ : (5 : Fin 6) ∈ fiveQuietInner 0 1)).2
  have d5 := S.deep5.1
  have d4 : p 4 1 < -(2 * M) := by
    rcases S.kinds (j := 4) (by decide) (by decide) (by decide) with h | ⟨-, -, -, h | h⟩
    · exact h.2
    · exact h.2
    · exact absurd h.1 (by simp)
  have ends : (p 0 0 = 0 ∧ 4 * W + M ^ 2 * Y ≤ p 1 0) ∨ (p 0 0 ≤ -(3 * W) ∧ W ≤ p 1 0) := S.ends.imp id fun h => ⟨h.1, wb⟩
  -- `2` is not on one level with two robots further right, one of them inside
  have flat : ∀ i k : Fin 6, i ≠ 0 → i ≠ 1 → i ≠ 5 → k ≠ 0 → k ≠ 1 → k ≠ 5 → ¬ OnCirc (p 0) (p 1) (p i) → p 2 0 < p i 0 → p i 0 ≠ p k 0 → p 2 0 < p k 0 → p i 1 < -(2 * M) → p 2 1 = p i 1 → p k 1 = p i 1 → False :=
      fun i k i0 i1 i5 k0 k1 k5 hi h2i ik h2k di e2 ek => by
    have Ki := (S.kinds i0 i1 i5).resolve_left fun h => hi h.1.1
    have ai : SevenEndsOthersArc W (p i) := by
      rcases Ki.2.2.2 with h | h
      · exact h.1
      · linarith [h.2]
    have no : ∀ z : Fin 6, z ≠ 0 → z ≠ 1 → z ≠ 5 → p z 0 ≠ p i 0 → p z 1 = p i 1 → OnCirc (p 0) (p 1) (p z) := fun z z0 z1 z5 zi e => by
      rcases S.kinds z0 z1 z5 with h | ⟨-, -, -, h | h⟩
      · exact h.1.1
      · exfalso
        have h := h.1
        unfold SevenEndsOthersArc at h ai
        rw [e, ai] at h
        have : (p z 0 - p i 0) * (W - p z 0 - p i 0) = 0 := by linear_combination -h
        rcases mul_eq_zero.1 this with k | k
        · exact zi (by linarith)
        · linarith [(S.small z0 z1 z5).2.1, (S.small i0 i1 i5).2.1]
      · linarith [h.2]
    have n2 := S.onc.1 (no 2 (by decide) (by decide) (by decide) h2i.ne e2)
    have nk := S.onc.1 (no k k0 k1 k5 ik.symm ek)
    rw [e2] at n2; rw [ek] at nk
    exact sevenEndsOthers_three N ends (S.small i0 i1 i5).2.1 l2 (by linarith) (S.small k0 k1 k5).2.1 h2k.ne ai n2 nk
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl j0
  · exact absurd rfl j1
  · exfalso
    rcases R with ⟨k, k1, -, k2, -⟩ | ⟨k, -, -, -, k1, -, k2, -⟩
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact k1 rfl | linarith
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · rcases R with ⟨k, k1, sk, k2, k3⟩ | ⟨i, k, -, -, i1, k1, i2, k2⟩
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
      · exact absurd rfl k1
      · exact ⟨rfl, k2, k3, sk⟩
      · linarith
    · exfalso
      have d3 := ((S.kinds j0 j1 (by decide)).resolve_left fun h => hC h.1.1).2.2.1
      have k4 : k = 4 := by
        rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)
      subst k4
      have i2' : i = 2 := by
        rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)
      subst i2'
      exact flat 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hC o1 k2.ne o2 (by linarith) i1 k1
  · exfalso
    have d4' := ((S.kinds j0 j1 (by decide)).resolve_left fun h => hC h.1.1).2.2.1
    rcases R with ⟨k, k1, -, k2, k3⟩ | ⟨i, k, -, -, i1, k1, i2, k2⟩
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
      · rcases S.three with ⟨-, h | h⟩ | ⟨h, -⟩
        · linarith [h.2.2]
        · linarith [h.2]
        · exact h k2
      · exact k1 rfl
      · linarith
    · have k4 : k = 3 := by
        rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)
      subst k4
      have i2' : i = 2 := by
        rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)
      subst i2'
      exact flat 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hC o2 k2.ne o1 d4 i1 k1
  · exfalso
    rcases R with ⟨k, k1, -, k2, -⟩ | ⟨-, k, -, -, -, k1, -, k2⟩
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact k1 rfl | linarith
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- **What a robot between the ends does in a round** after an end has moved and before the first full circle: it rests; or it goes from inside to a place of the new circle, deeper; or it is `3` and sinks, with `4` below it in its column. -/
theorem does (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (nC : ¬ Circle p) (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) (hq : q j = step5 χ 6 m col τ s p j) (e0 : q 0 = p 0) (e1 : q 1 = p 1) :
    (∀ r, p r 0 ≠ p j 0 → 3 * |q j 0 - p j 0| < |p r 0 - p j 0|) ∧
      (q j = p j ∨ (¬ OnCirc (p 0) (p 1) (p j) ∧ q j 0 ≠ p j 0 ∧ q j 1 < p j 1 ∧ SevenEndsLandingsOn q j) ∨
        (j = 3 ∧ p 4 0 = p 3 0 ∧ ¬ OnCirc (p 0) (p 1) (p j) ∧ q j 0 ≠ p j 0 ∧ ∀ r, p r 0 ≠ p j 0 → 3 * (p j 1 - q j 1) < |p r 0 - p j 0|)) := by
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  by_cases hm : q j = p j
  · refine ⟨fun r hr => ?_, Or.inl hm⟩
    rw [hm, sub_self, abs_zero, mul_zero]; exact abs_pos.2 (sub_ne_zero.2 hr)
  have hm' : step5 χ 6 m col τ s p j ≠ p j := by rw [← hq]; exact hm
  have so : SeesOpaque p j 0 ∨ SeesOpaque p j 1 := by
    by_contra h
    exact hm' (S.blind hs hj (not_or.1 h).1 (not_or.1 h).2)
  have hC : ¬ OnCirc (p 0) (p 1) (p j) := fun hC => hm' (sixGoalEndsEpochs_circleRests hχ S.inj hs S.pair nC S.disc hj hC (S.irr j0 j1 hC).2 so)
  obtain ⟨sa, sb, F⟩ := fiveQuiet_move hχ S.inj S.pair hs j0 j1 so (fun h => absurd h hC) hm'
  refine ⟨fun r hr => by have := F.short r hr; rw [← hq] at this; linarith, Or.inr ?_⟩
  have ne := F.ne
  rcases F.kind with ⟨-, lw, h | ⟨R, -⟩⟩ | ⟨h, -⟩
  · left
    have rat := F.rat h
    rw [← hq] at h ne rat lw
    exact ⟨hC, ne, lw, by rw [e0, e1]; exact h, by rw [e0, e1]; exact rat⟩
  · right
    obtain ⟨rfl, k1, k2, k3⟩ := S.reason hj hC R
    have l := sevenEndsOthers_sink hχ S.inj S.pair hs hj sa sb hC (v := 4) (by decide) k3 k1 k2 hm'
    rw [← hq] at l ne
    exact ⟨rfl, k1, hC, ne, l⟩
  · exact absurd h hC

set_option maxHeartbeats 1000000 in
/-- **One round before the first full circle keeps the state**, for every choice, schedule and frames. -/
theorem next (hχ : Chooser χ) (tw : Twice col) (hs : ∀ i, s i = 1 ∨ s i = -1) (nC : ¬ Circle p) (hq : q = sevenEndsRuleStep χ 6 m col τ s p) : SevenEndsOthersSnd M Y W X d q := by
  have D := (sevenEndsRule_rest hχ tw S.inj hs S.pair hq S.disc nC).1
  obtain ⟨Q, J, e0, e1, e⟩ := sevenEndsLandings_same hχ tw S.inj hs S.pair hq D S.disc
  have dd := fun j hj => S.does (j := j) hχ hs nC hj (congrFun e j) e0 e1
  obtain ⟨s2, m2⟩ := dd 2 (by decide)
  obtain ⟨s3, m3⟩ := dd 3 (by decide)
  obtain ⟨s4, m4⟩ := dd 4 (by decide)
  obtain ⟨s5, m5⟩ := dd 5 (by decide)
  have N := S.num
  have l2 := S.l2
  have o1 := S.o23
  have o2 := S.o24
  obtain ⟨c3, c4, c2⟩ := S.cols
  have on : ∀ {j : Fin 6}, SevenEndsLandingsOn p j → q j = p j → SevenEndsLandingsOn q j := fun {j} h h' => by unfold SevenEndsLandingsOn; rw [e0, e1, h']; exact h
  have r4 : SevenEndsLandingsOn p 4 → q 4 = p 4 := fun h => by
    rcases m4 with k | k | k
    · exact k
    · exact absurd h.1 k.1
    · exact absurd k.1 (by decide)
  have w3 : 3 * |q 3 0 - p 3 0| < p 3 0 - p 2 0 := by
    have := s3 2 o1.ne; rwa [show |p 2 0 - p 3 0| = p 3 0 - p 2 0 by rw [abs_of_neg (sub_neg.2 o1), neg_sub]] at this
  have w4 : 3 * |q 4 0 - p 4 0| < p 4 0 - p 2 0 := by
    have := s4 2 o2.ne; rwa [show |p 2 0 - p 4 0| = p 4 0 - p 2 0 by rw [abs_of_neg (sub_neg.2 o2), neg_sub]] at this
  have b3 := abs_lt.1 (by linarith : |q 3 0 - p 3 0| < (p 3 0 - p 2 0) / 3)
  have b4 := abs_lt.1 (by linarith : |q 4 0 - p 4 0| < (p 4 0 - p 2 0) / 3)
  have ne34 : p 3 0 ≠ p 4 0 → q 3 0 ≠ q 4 0 := fun h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact (sevenEndsOthers_ord s3 s4 h).ne
    · exact (sevenEndsOthers_ord s4 s3 h).ne'
  have a1' : q 0 1 = 0 := by rw [e0]; exact S.a1
  have two : (-(2 / 9) < q 2 0 ∧ (q 0 0 = 0 → 4 / 9 < q 2 0)) ∧ ((2 / 3 < q 2 0 ∧ q 2 0 < 4 / 3 ∧ ((q 2 0 = 1 ∧ q 2 1 = -M) ∨ SevenEndsOthersArc W (q 2))) ∨ SevenEndsLandingsOn q 2) := by
    rcases m2 with k | k | k
    · rw [e0, k]
      exact ⟨⟨l2, S.l0⟩, S.two.imp id fun h => on h k⟩
    · have f := S.two.resolve_right fun h => k.1 h.1
      refine ⟨⟨?_, fun h => ?_⟩, Or.inr k.2.2.2⟩
      · have := s2 4 o2.ne'
        rw [abs_of_pos (sub_pos.2 o2)] at this
        have := abs_lt.1 (by linarith : |q 2 0 - p 2 0| < (p 4 0 - p 2 0) / 3)
        linarith [f.1]
      · rw [e0] at h
        have := s2 0 (by rw [h]; linarith [f.1])
        rw [show |p 0 0 - p 2 0| = p 2 0 by rw [h, zero_sub, abs_neg, abs_of_pos (by linarith [f.1])]] at this
        have := abs_lt.1 (by linarith : |q 2 0 - p 2 0| < p 2 0 / 3)
        linarith [f.1]
    · exact absurd k.1 (by decide)
  have four : (SevenEndsOthersArc W (q 4) ∧ 4 / 9 < q 4 0 ∧ q 4 0 < 22 / 9) ∨ (SevenEndsLandingsOn q 4 ∧ q 4 0 < 10 / 3 ∧ (q 0 0 = 0 → q 4 0 < 28 / 9)) := by
    rcases m4 with k | k | k
    · refine S.four.imp (fun h => by rw [k]; exact h) fun h => ⟨on h.1 k, by rw [k, e0]; exact h.2⟩
    · have := S.four.resolve_right fun h => k.1 h.1.1
      exact Or.inr ⟨k.2.2.2, by linarith [this.2.2], fun h => by rw [e0] at h; linarith [this.2.2, S.l0 h]⟩
    · exact absurd k.1 (by decide)
  have five : (q 5 0 = Y ∧ q 5 1 = -(M * Y)) ∨ (SevenEndsLandingsOn q 5 ∧ q 5 1 < -(M * Y)) := by
    rcases m5 with k | k | k
    · refine S.five.imp (fun h => by rw [k]; exact h) fun h => ⟨on h.1 k, by rw [k]; exact h.2⟩
    · exact Or.inr ⟨k.2.2.2, by linarith [k.2.2.1, S.deep5.1]⟩
    · exact absurd k.1 (by decide)
  refine ⟨N, Q, J, a1', by rw [e0, e1]; exact S.ends, by rw [e0, e1]; exact S.in5, sevenEndsOthers_ord s2 s3 o1, sevenEndsOthers_ord s2 s4 o2, sevenEndsOthers_ord s3 s5 S.o35, sevenEndsOthers_ord s4 s5 S.o45,
    two.1.1, two.1.2, two.2, four, five, ?_⟩
  have same : SevenEndsLandingsOn q 3 → SevenEndsLandingsOn q 4 → q 3 0 ≠ q 4 0 := fun h h' k => by
    have g := (onCirc_iff (fiveQuiet_lt Q)).1 h.1
    have g' := (onCirc_iff (fiveQuiet_lt Q)).1 h'.1
    rw [a1', sub_zero] at g g'
    have n3 := Q.low 3 (by decide) (by decide)
    have n4 := Q.low 4 (by decide) (by decide)
    rw [a1'] at n3 n4
    rw [k, ← g'] at g
    exact absurd (J (P_ext k (by nlinarith) : q 3 = q 4)) (by decide)
  have y34 : p 3 0 = p 4 0 → SevenEndsLandingsOn p 3 → False := fun h h3 => by
    have k := (S.kinds (j := 3) (by decide) (by decide) (by decide)).resolve_right fun k => k.1 h3.1
    rcases S.three with ⟨-, g | g⟩ | ⟨g, -⟩
    · linarith [g.2.2, k.2, N.M7]
    · linarith [g.2, k.2, N.M7]
    · exact g h
  rcases S.three with ⟨h, k⟩ | ⟨h, k⟩
  · -- one column
    have c34 : p 3 0 < 10 / 3 := by rw [h]; exact c4
    have sink3 : -(M + 4 / 3) < p 3 1 := by rcases k with k | k; exacts [by linarith [k.2.2], k.2]
    rcases m3 with f | f | f
    · rcases m4 with g | g | g
      · refine Or.inl ⟨by rw [f, g]; exact h, ?_⟩
        rw [f, g]
        exact k.imp id fun k => ⟨by unfold SevenEndsLandingsOn; rw [e0, e1, g]; exact k.1, k.2⟩
      · exact Or.inr ⟨by rw [f, h]; exact g.2.1.symm, Or.inl ⟨by rw [f]; linarith, by rw [f]; linarith⟩⟩
      · exact absurd g.1 (by decide)
    · refine Or.inr ⟨?_, Or.inr (Or.inr ⟨f.2.2.2, by linarith⟩)⟩
      rcases m4 with g | g | g
      · rw [g, ← h]; exact f.2.1
      · exact same f.2.2.2 g.2.2.2
      · exact absurd g.1 (by decide)
    · obtain ⟨-, f1, f2, f3, f4⟩ := f
      have f5 := f4 2 o1.ne
      rw [abs_of_neg (sub_neg.2 o1)] at f5
      by_cases e : q 3 0 = q 4 0
      · refine Or.inl ⟨e, Or.inr ?_⟩
        rcases m4 with g | g | g
        · rw [g, f1] at e; exact absurd e f3
        · rcases k with k | k
          · exact ⟨g.2.2.2, by linarith [k.2.1, k.2.2]⟩
          · exact absurd k.1.1 g.1
        · exact absurd g.1 (by decide)
      · exact Or.inr ⟨e, Or.inl ⟨by linarith, by linarith⟩⟩
  · refine Or.inr ⟨ne34 h, ?_⟩
    rcases m3 with f | f | f
    · rw [f]
      exact k.imp id fun k => k.imp id fun k => ⟨on k.1 f, k.2⟩
    · refine Or.inr (Or.inr ⟨f.2.2.2, ?_⟩)
      rcases k with k | k | k
      · linarith [k.1]
      · linarith [k.2.2]
      · exact absurd k.1.1 f.1
    · exact absurd f.2.1.symm h

end SevenEndsOthersSnd

end Snd

/-! ## The round in which an end moves for the first time -/

section Move

variable {m : ℕ} {M Y W X d : ℝ} {k : ℕ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {T : ℕ}

/-- **One round before an end has moved**: the state stays, or an end has moved now (or both) and `SevenEndsOthersSnd` holds.  In both cases `5` rests, and everybody else is in the disc over the new ends. -/
theorem sevenEndsOthers_step (hχ : Chooser χ) (tw : Twice col) (hs : ∀ i, s i = 1 ∨ s i = -1) (S : SevenEndsOthersFst M Y W X d p) (hq : q = sevenEndsRuleStep χ 6 m col τ s p) (D : ¬ Departure p q) :
    (SevenEndsOthersFst M Y W X d q ∨ SevenEndsOthersSnd M Y W X d q) ∧ q 5 = p 5 := by
  obtain ⟨Q, J, lv, -, -, inner, -⟩ := sevenEndsRule_round hχ tw S.inj hs S.pair hq D
  obtain ⟨a0, a1, b0, b1⟩ := S.ab
  have q1 : q 0 1 = 0 := lv.trans a1
  have N := S.num
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have Y10 := N.Y10
  have YW := N.YW
  have WY := N.WY
  obtain ⟨M', q5⟩ := S.mid hχ hs J inner fun j hj => by have := fiveQuiet_low Q hj; rwa [q1] at this
  refine ⟨?_, q5⟩
  have H1 := fiveSettledRun_right S.pair
  have da : q 0 0 ≤ p 0 0 := not_lt.1 fun h => D ⟨-1, 0, Or.inr rfl, S.pair.he, by linarith⟩
  have db : p 1 0 ≤ q 1 0 := not_lt.1 fun h => D ⟨1, 1, Or.inl rfl, H1.he, by linarith⟩
  have five : ∀ e f j : Fin 6, (e = 0 ∧ f = 1) ∨ (e = 1 ∧ f = 0) → j ≠ e → j ≠ f → ¬ Cap (p e) (p f) (p j) → j = 5 := fun e f j h je jf nc => by
    by_contra j5
    have hd : ∀ h0 : j ≠ 0, ∀ h1 : j ≠ 1, p j 1 ^ 2 ≤ p j 0 * (W - p j 0) := fun h0 h1 => (S.ind _).1 (S.inside h0 h1 j5)
    refine nc ?_
    unfold Cap
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [a0, a1, b0]; have := hd je jf; linarith
    · rw [a0, b1, b0]; have := hd jf je; linarith
  have Ea : q 0 = p 0 ∨ ∃ R, 0 ≤ R ∧ (M * Y) ^ 2 ≤ R * (W - Y) ∧ q 0 0 ≤ -(3 * W + R) := by
    rcases sevenEndsOthers_end hχ tw S.inj hs S.pair hq (by linarith) with h | ⟨j, je, jf, nc, R, R0, h1, h2⟩
    · exact Or.inl h
    · obtain rfl := five 0 1 j (Or.inl ⟨rfl, rfl⟩) je jf nc
      unfold fiveFarWidth at h2
      rw [a0, b0] at h2
      rw [S.e5.1, S.e5.2, b1, b0, abs_of_neg (by linarith)] at h1
      exact Or.inr ⟨R, R0, by linarith, by linarith⟩
  have Eb : q 1 = p 1 ∨ 4 * W + M ^ 2 * Y ≤ q 1 0 := by
    rcases sevenEndsOthers_end hχ tw S.inj hs H1 hq (by linarith) with h | ⟨j, je, jf, nc, R, R0, h1, h2⟩
    · exact Or.inl h
    · obtain rfl := five 1 0 j (Or.inr ⟨rfl, rfl⟩) je jf nc
      unfold fiveFarWidth at h2
      rw [a0, b0] at h2
      rw [S.e5.1, S.e5.2, a1, a0, abs_of_pos (by linarith)] at h1
      have : M ^ 2 * Y * Y ≤ R * Y := by linarith
      have := le_of_mul_le_mul_right this (by linarith)
      exact Or.inr (by linarith)
  by_cases both : q 0 = p 0 ∧ q 1 = p 1
  · exact Or.inl ⟨M', N, Q, J, both.1.trans S.a0, both.2.trans S.b0⟩
  right
  obtain ⟨c4, c3, k3⟩ := M'.cols N
  have l2 := M'.l2
  have r2 := M'.r2
  have o3 := M'.o23
  have o4 := M'.o24
  have e5 := M'.e5
  have ends : (q 0 0 = 0 ∧ 4 * W + M ^ 2 * Y ≤ q 1 0) ∨ (q 0 0 ≤ -(3 * W) ∧ (q 1 0 = W ∨ 4 * W + M ^ 2 * Y ≤ q 1 0)) := by
    rcases Ea with h | ⟨R, R0, -, h⟩
    · exact Or.inl ⟨by rw [h, a0], Eb.resolve_left fun h' => both ⟨h, h'⟩⟩
    · exact Or.inr ⟨by linarith, Eb.imp (fun h => by rw [h, b0]) id⟩
  have in5 : (M * Y) ^ 2 < (Y - q 0 0) * (q 1 0 - Y) := by
    rw [a0] at da
    rw [b0] at db
    rcases Ea with h | ⟨R, R0, h, h'⟩
    · have h2 := Eb.resolve_left fun h' => both ⟨h, h'⟩
      rw [h, a0, sub_zero]
      have : Y * (M ^ 2 * Y) < Y * (q 1 0 - Y) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      linarith
    · have h1 : R * (W - Y) < (Y - q 0 0) * (W - Y) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
      have h2 : (Y - q 0 0) * (W - Y) ≤ (Y - q 0 0) * (q 1 0 - Y) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  refine ⟨N, Q, J, q1, ends, in5, o3, o4, by linarith [e5.1], by linarith [e5.1], by linarith, fun _ => by linarith, Or.inl ⟨l2, r2, M'.two.imp id fun h => h.1⟩, Or.inl ⟨M'.four, by linarith, c4⟩, Or.inl e5, ?_⟩
  have X2 := N.X2
  rcases M'.three with ⟨h, k⟩ | ⟨h, k⟩
  · rcases k with k | k | k
    · exact Or.inl ⟨k.1.trans h.1.symm, Or.inl ⟨M'.four, by linarith [k.1], by linarith [k.2]⟩⟩
    · exact Or.inr ⟨by rw [h.1]; exact k.1, Or.inl ⟨by linarith, by linarith [k.2.2]⟩⟩
    · exact Or.inr ⟨by rw [h.1]; exact k.2.1, Or.inr (Or.inl ⟨k.1.1, by linarith, c3⟩)⟩
  · rcases k with k | k | k
    · exact Or.inl ⟨k.1, Or.inl ⟨M'.four, by linarith [k.1], k.2⟩⟩
    · exact Or.inr ⟨k.1, Or.inl ⟨by linarith, by linarith [k.2.2.2]⟩⟩
    · exact Or.inr ⟨k.2.1, Or.inr (Or.inl ⟨k.1.1, by linarith, c3⟩)⟩

/-! ## The runs -/

/-- The starts of `SixGoalEndsThree` have the numbers. -/
theorem sevenEndsOthers_num (I : SixGoalEndsThreeInv M Y k W X) : SevenEndsOthersNum M Y W X √(X * (W - X)) := by
  obtain ⟨d1, -, d3⟩ := I.depth
  have WY := I.WY
  have M7 := I.M7
  have W10 := I.W10
  refine ⟨M7, ?_, I.YW, W10, WY, I.X1, I.X2, d1, d3⟩
  have : 0 < M * Y := mul_pos (by linarith) (by linarith [I.Y3])
  by_contra h
  have := mul_le_mul_of_nonneg_left (not_lt.1 h) (sq_nonneg M)
  linarith

/-- **The starts of `SixGoalEndsThree` are states before an end has moved.** -/
theorem sevenEndsOthers_start (I : SixGoalEndsThreeInv M Y k W X) : SevenEndsOthersFst M Y W X √(X * (W - X)) (sixGoalEndsThreeA M Y W X) := by
  have N := sevenEndsOthers_num I
  have H := sixGoalEndsThree_pair I.numA
  have hp := sixGoalEndsThree_inj I.numA
  obtain ⟨-, h2, -⟩ := sixGoalEndsThree_depthThree I.M7 I.X1 I.X2 (by linarith [I.next, I.big] : 4 < sixGoalEndsThreeW M Y W)
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  change Pair (-1) (sixGoalEndsThreeA M Y W X) 0 1 at H
  change Function.Injective (sixGoalEndsThreeA M Y W X) at hp
  unfold sixGoalEndsThreeA at *
  generalize sixGoalEndsThreeCfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X)) = p at *
  have X1 := I.X1
  refine ⟨⟨⟨y0, y1⟩, by rw [q0, l0]; exact X1, by rw [q0, k0]; exact X1, by rw [q0]; norm_num, by rw [q0]; norm_num, Or.inl ⟨q0, q1⟩, ?_, Or.inl ⟨⟨k0, k1⟩, Or.inl ⟨l0, by rw [l1]; linarith⟩⟩⟩, N, H, hp,
    P_ext (by rw [a0]; simp) (by rw [a1]; simp), P_ext (by rw [b0]; simp) (by rw [b1]; simp)⟩
  unfold SevenEndsOthersArc
  rw [k0, k1, neg_sq]; exact N.dsq

/-- **The state of a run at every time**, as long as no end goes in: before an end has moved; after it; or from the first full circle on. -/
theorem sevenEndsOthers_states (hχ : Chooser χ) (tw : Twice col) (S : SevenEndsOthersFst M Y W X d (c 0)) (F : SevenEndsRuleFollows χ col σ c 0 T) (D : ∀ r, r < T → ¬ Departure (c r) (c (r + 1))) :
    ∀ r, r ≤ T → SevenEndsOthersFst M Y W X d (c r) ∨ SevenEndsOthersSnd M Y W X d (c r) ∨ (Pair (-1) (c r) 0 1 ∧ Function.Injective (c r) ∧ SevenEndsLandingsAfter col 0 1 (c r)) := by
  intro r
  induction r with
  | zero => exact fun _ => Or.inl S
  | succ r ih =>
    intro hT
    obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
    have Dr := D r (by omega)
    have go : Pair (-1) (c r) 0 1 → Function.Injective (c r) → SevenEndsLandingsAfter col 0 1 (c r) → Pair (-1) (c (r + 1)) 0 1 ∧ Function.Injective (c (r + 1)) ∧ SevenEndsLandingsAfter col 0 1 (c (r + 1)) := fun H J A => by
      obtain ⟨Q, J', e0, e1, e'⟩ := sevenEndsLandings_same hχ tw J hs H e Dr fun z _ => sevenEndsLandings_afterDisc J H A z
      exact ⟨Q, J', sevenEndsLandings_afterNext hχ tw J hs H e' J' e0 e1 A⟩
    rcases ih (by omega) with G | G | ⟨H, J, A⟩
    · exact (sevenEndsOthers_step hχ tw hs G e Dr).1.imp id Or.inl
    · by_cases C : Circle (c r)
      · have hC := (sevenEndsLandings_circle G.pair C).2
        exact Or.inr (Or.inr (go G.pair G.inj (sevenEndsLandings_afterStart tw G.inj G.pair hC fun i hi => (G.irr (fiveQuiet_inner.1 hi).1 (fiveQuiet_inner.1 hi).2 (hC i)).2)))
      · exact Or.inr (Or.inl (G.next hχ tw hs C e))
    · exact Or.inr (Or.inr (go H J A))

/-- **Nobody lands outside, for ANY schedule**: the starts of `SixGoalEndsThree`, every choice and all frames, in every window in which no end goes in.  Nothing is assumed on who is active in round `0`. -/
theorem sevenEndsOthers_noExit (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 T)
    (D : ∀ r, r < T → ¬ Departure (c r) (c (r + 1))) : SixGoalEndsExitNoExit c 0 1 0 T := by
  have S := sevenEndsOthers_states hχ tw (by rw [c0]; exact sevenEndsOthers_start I) F D
  intro r _ hr z hz mz
  rcases S (r + 1) hr with G | G | ⟨H, J, A⟩
  · obtain ⟨z0, z1⟩ := fiveQuiet_inner.1 hz
    refine G.inside z0 z1 fun z5 => mz ?_
    rcases S r hr.le with G' | G' | ⟨H', J', A'⟩
    · obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) hr
      rw [z5]; exact (sevenEndsOthers_step hχ tw hs G' e (D r hr)).2
    · obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) hr
      obtain ⟨-, -, e0, e1, -⟩ := sevenEndsLandings_same hχ tw G'.inj hs G'.pair e (D r hr) G'.disc
      have w := G'.wide
      have B := G'.num.big
      have := G'.num.Y10
      obtain ⟨a0, -, b0, -⟩ := G.ab
      rw [e0] at a0
      rw [e1] at b0
      rcases G'.ends with h | h
      · linarith [h.2]
      · linarith [h.1]
    · obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) hr
      obtain ⟨-, -, e0, e1, e'⟩ := sevenEndsLandings_same hχ tw J' hs H' e (D r hr) fun z _ => sevenEndsLandings_afterDisc J' H' A' z
      have A := sevenEndsLandings_afterNext hχ tw J' hs H' e' G.inj e0 e1 A'
      exact absurd (sevenEndsLandings_afterDisc G.inj G.pair A 5) G.out
  · exact G.disc z hz
  · exact sevenEndsLandings_afterDisc J H A z

/-- **The absolute bound, for ANY schedule**: in such a window an end moves in at most one round. -/
theorem sevenEndsOthers_busy (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 T)
    (D : ∀ r, r < T → ¬ Departure (c r) (c (r + 1))) : (sevenEndsRuleBusy c 0 T).card ≤ 1 := by
  have h := sevenEndsRule_starts hχ tw I c0 F D
  rwa [sevenEndsRule_noLand (sevenEndsOthers_noExit hχ tw I c0 F D)] at h

end Move

end

end MobilityMatters.Survey.Separation.Opaque.SevenEndsOthers
