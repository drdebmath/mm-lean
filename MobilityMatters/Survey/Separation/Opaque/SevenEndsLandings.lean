module

public import MobilityMatters.Survey.Separation.Opaque.SevenEndsRule

/-!
# Nobody lands outside after the first round of `SixGoalEndsThree`, with the changed rule for the ends

Row of [Pyati2026Separation] Theorem 1, separation/v-opaque; continues `SevenEndsRule`.  There an end that goes out goes far enough to cover all it sees, and `sevenEndsRule_starts` proves for the starts of `SixGoalEndsThree` (hub task #7859): until an end
goes in, the rounds in which an end moves are at most `1 +` the landings outside.  This file bounds the landings: if only the right end is active in round `0`, there are NONE, for every choice, all frames and ANY schedule after round `0`.  So an end
moves in at most one round.  It is about OUR changed program, neither `step5` nor the algorithm as printed.  Nothing in the two rules is edited.  No survey row is booked.

`Chooser χ`: the numbers chosen are in `(0, 1)` and have the wanted property if some such numbers have it.  `Twice col`: every colour is on two robots.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others strictly lower.
"The disc" and "the circle" are those over the segment of the ends.  `Circle p`: all robots are on this circle.  `Departure`: an end goes inside.  `SixGoalEndsExitNoExit c 0 1 0 T`: no robot between the ends that moves in a round before `T` lands
outside the disc over the new ends.  `sevenEndsRuleBusy c 0 T`: the rounds before `T` in which an end moves.  `SevenEndsRuleFollows χ col σ c u T`: `c` follows the changed program from round `u` to `T - 1`, with frames of sign `1` or `-1`.
`SixGoalEndsThreeInv M Y k W X`: the numbers of the starts `sixGoalEndsThreeA M Y W X`: the ends at `(0,0)`, `(W,0)`, then `2` at `(1,-M)`, `3` and `4` in the column `X ≤ 2`, `5` at `(Y,-MY)`.

## Who could land outside (item (1) of the brief)

With everybody in the disc the changed program does what `step5` does (`sevenEndsLandings_same`).  A robot that sees an end then lands in the disc (`fiveQuiet_move`, `fiveQuiet_circle`).  So only a robot that sees NEITHER end could land outside.
Its view would be: a robot `u` on its segment to the left end and a robot `w` on its segment to the right end, and two robots in sight on one level which it takes for the ends.  Here this never happens before the first full circle: every robot between
the ends sees an end (`SevenEndsLandingsSit.sees`).  By hand, the reasons: `2` has nobody on its left and `5` nobody on its right; `3` inside is higher than all robots on its right, and `4` at its first place is hidden by nobody there; and from a place on the circle in a small
column the segment to the left end is steeper than those to the places inside.

## The proof

* **Up to the first full circle** (`SevenEndsLandingsSit`).  `2`, `4`, `5` rest at their first places until they go to the circle, once, to a place at no rational multiple of `π`; then they rest.  `3` sinks at most twice, each time by less than a third of its
  column (`sevenEndsLandings_sink`), only with `4` below it in its column (`SevenEndsLandingsSit.reason`); then it goes to the circle too.
* **From the first full circle on** (`SevenEndsLandingsAfter`).  With ends of two colours nobody between the ends leaves the circle (`sevenEndsLandings_split`); with one colour only nobody moves; with ends of one colour and two colours in all the states are those of `FiveLemma5.Kp`
  and then `ThreeInside.Phase`.  In all of them everybody is in the disc.

## Status

All names start with `sevenEndsLandings` or `SevenEndsLandings`.  PROVED means: a complete Lean proof with the axioms `propext`, `Classical.choice`, `Quot.sound` only.

"The runs" below: `Chooser χ`, `Twice col`, `SixGoalEndsThreeInv M Y k W X`, `c 0 = sixGoalEndsThreeA M Y W X`, `SevenEndsRuleFollows χ col σ c 0 T`.

| Statement | Name | Status, hypotheses |
|---|---|---|
| **item (2): with the schedule `sixGoalEndsThreeSched` nobody lands outside, and an end moves in at most one round** | `sevenEndsLandings_sched` | PROVED; the runs with `σ = sixGoalEndsThreeSched`, no `Departure` in the window |
| **any schedule with `σ 0 = {1}`: nobody lands outside** | `sevenEndsLandings_noExit` | PROVED; the runs, `σ 0 = {1}`, no `Departure` in the window |
| **the same runs: at most one round in which an end moves, and it is round `0`** | `sevenEndsLandings_busy` | PROVED; as `_noExit` |
| **before the first full circle: nobody lands outside, no end goes in, an end moves in round `0` only** | `sevenEndsLandings_early` | PROVED; the runs, `σ 0 = {1}`, `0 < T`, not `Circle (c r)` for `0 < r < T`; no hypothesis on `Departure` |
| from a state of the first phase on everybody stays in the disc and the ends rest | `sevenEndsLandings_inside` | PROVED; `Chooser χ`, `Twice col`, `SevenEndsLandingsSit` at `u`, `SevenEndsRuleFollows` from `u` to `T`, no `Departure` in it |
| the state holds after round `0` | `sevenEndsLandings_first` | PROVED; `Chooser χ`, `Twice col`, signs `1` or `-1`, `SixGoalEndsThreeInv`, only robot `1` active |
| the numbers, a place of the circle, the state of the first phase | `SevenEndsLandingsNum`, `SevenEndsLandingsOn`, `SevenEndsLandingsSit` | DEFINED |
| **in this state everybody sees an end** | `SevenEndsLandingsSit.sees` (`.sees3`, `.sees4`, `.sees4'`, `.two_no`, `.hidL`, `.hidR`) | PROVED; the state; the robot is no end; the auxiliary ones also the place of the robot (on the circle, first place) or that the end is hidden |
| everybody is in the disc; only `3` has a reason to sink; places and depths | `.disc`; `.reason`; `.sq`, `.low`, `.b1`, `.not2`, `.not4`, `.not5`, `.cols`, `.circDeep`, `.deep`, `.three_high`, `.irr` | PROVED; the state; for `.reason` the robot is no end and off the circle; for the others what their statement names |
| one round: what each robot does, and the state stays | `.does`, `.next` | PROVED; the state, `Chooser χ`, signs, not `Circle p`; `.does`: a round of `step5` in which the ends rest, the robot is no end; `.next`: a round of the changed program, `Twice col` |
| everybody in the disc: the changed round is a round of `step5` and the ends rest | `sevenEndsLandings_same` | PROVED, any number of robots; `Chooser χ`, `Twice col`, distinct places, signs, a `Pair`, no `Departure` in the round, all in the disc |
| the drop of a robot that sinks; the same in its frame | `sevenEndsLandings_sink`, `sevenEndsLandings_sinkFrame` | PROVED, any number of robots; `Chooser χ`, distinct places, a `Pair`, signs, it sees both ends, is not on the circle, moves, and somebody in sight is below it in its column; `_sinkFrame`: the same for a view |
| the states from the first full circle on | `SevenEndsLandingsAfter` | DEFINED |
| they start at a full circle; a round keeps them; everybody is in the disc | `sevenEndsLandings_afterStart`, `_afterNext`, `_afterDisc` | PROVED, any number of robots; distinct places, a `Pair`; `_afterStart`: `Twice col`, all on the circle, nobody between the ends at a rational multiple of `π`; `_afterNext`: `Chooser χ`, `Twice col`, signs, a round of `step5`, distinct places after it, the ends rest |
| ends of two colours: nobody between them leaves a full circle; the rule of one robot there | `sevenEndsLandings_split`, `sevenEndsLandings_full` | PROVED, any number of robots; `_split`: `Twice col`, distinct places, signs, a `Pair`, all on the circle; `_full`: the robot sees both ends and only robots of the circle, and its rule does not say "dive" |
| a full circle of a `Pair`; numbers | `sevenEndsLandings_circle`, `_ring`; `_deep`, `_ray`, `_chord` | PROVED; a `Pair` and `Circle p`, or all on the circle; what their statements name |

No computation was run for this file.  The simulation of `SevenEndsRule` (about 550 runs from these starts, five kinds of schedule, no landing outside met) is a computation, not a proof, and nothing here uses it.

## What is not covered

* **Item (3) in full: the starts with other first rounds.**  All statements on runs assume `σ 0 = {1}`.  OPEN: schedules in which another robot is active before the right end or together with its first round.  (Empty rounds at the start only shift the run; this is not stated.)  Then `2`, `3`, `4` can move while `5` is still
  outside and the disc is small; `3` can hide `5` from `4`; and `4` starts on the first circle, perhaps at a rational multiple of `π`.  No run with many landings is known either, so the change is neither confirmed nor refuted for these schedules.
* What happens after an end goes in: `_sched`, `_noExit`, `_busy` and `_inside` speak of windows without a `Departure`; how many of them a run has is OPEN.  `_early` proves that there is none before the first full circle.
* That a full circle is reached, for fair schedules, and in how many epochs; a bound on the epochs until `Goal3`, or that `Goal3` is reached: OPEN for the changed program.
* Other starts than those of `SixGoalEndsThree`, and other numbers of robots: no bound on the landings.  The lemmas for any number of robots are about one round with everybody in the disc.
* The correctness of the changed program and Theorem 1 for it.  The other open points of `SevenEndsRule` (versions of `Widenings5` and `FiveCircleFlagGoal` for the changed program, the failure of the rule "wait", whether `4` in `sevenEndsRule_six` is best possible) are not touched.
  For `step5` itself `Widenings5 k` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`), and for one `χ` with `Chooser χ` every `FiveCircleFlagGoal χ 6 K` fails (`sixGoalEndsThree_goal`); other single choices are not refuted.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23), the stages of its proof (pp. 17-23), Lemma 3 (pp. 18-19): the robots reach the semicircle; p. 3 for the frames; arXiv 2510.22434.  Both programs and the runs are ours.
Library: `SevenEndsRule` (`_first`, `_round`, `_rest`, `_end`, `_starts`, `_once`, `_count`), `SixGoalEndsThree` (the starts), `SixGoalEndsEpochs` (`sixGoalEndsEpochs_circleRests`, and `_sinkFrame`, the pattern of `_sinkFrame` here), `FiveQuiet` (`fiveQuiet_move`,
`fiveQuiet_hider`, `fiveQuiet_base`, and `fiveQuiet_full`, the pattern of `_full`), `FiveUnled` (`exists_num`, `irr_facts`), `FiveLemma5` (`kp_step`), `ThreeInside` (`last_phase`, `Phase.step`), `RevisedFive` (`phase_step5`, `oneColour_step5`), `FiveLoudLosses` (`fiveLoudLosses_diam`).
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SevenEndsLandings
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
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind (FiveSingleBlindRat)

noncomputable section

open Classical

/-! ## One round with everybody in the disc -/

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b j : Fin n} {x : P}

/-- **With everybody in the disc a round of the changed program is a round of `step5`, and the ends rest**, unless an end goes in. -/
theorem sevenEndsLandings_same (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (hq : q = sevenEndsRuleStep χ n m col τ s p) (D : ¬ Departure p q)
    (all : ∀ z ∈ fiveQuietInner a b, InDisc (p a) (p b) (p z)) : Pair (-1) q a b ∧ Function.Injective q ∧ q a = p a ∧ q b = p b ∧ q = step5 χ n m col τ s p := by
  obtain ⟨Q, J, -, -, -, inner, mv⟩ := sevenEndsRule_round hχ tw hp hs H hq D
  have no : ¬ SixGoalEndsMoveRound p q := fun h => by obtain ⟨j, hj, h1, -⟩ := mv h; exact h1 (all j hj)
  rw [sixGoalEndsMove_who H, not_or, not_not, not_not] at no
  have hab := fiveQuiet_lt H
  refine ⟨Q, J, no.1, no.2, funext fun j => ?_⟩
  by_cases ja : j = a
  · rcases sevenEndsRule_end (χ := χ) (col := col) (τ := τ) hp H hs with ⟨h, -⟩ | ⟨-, ⟨k, k1, k2, -, k3⟩, -⟩
    · rw [ja, hq]; exact h
    · refine absurd ?_ k3
      have := (inDisc_iff hab).1 (all k (fiveQuiet_inner.2 ⟨k1, k2⟩))
      exact this
  by_cases jb : j = b
  · rcases sevenEndsRule_end (χ := χ) (col := col) (τ := τ) hp (fiveSettledRun_right H) hs with ⟨h, -⟩ | ⟨-, ⟨k, k1, k2, -, k3⟩, -⟩
    · rw [jb, hq]; exact h
    · refine absurd ?_ k3
      have := (inDisc_iff hab).1 (all k (fiveQuiet_inner.2 ⟨k2, k1⟩))
      unfold Cap; rw [H.lev]; linarith
  exact inner j (fiveQuiet_inner.2 ⟨ja, jb⟩)

/-- The drop of a sink, in the frame of the robot. -/
theorem sevenEndsLandings_sinkFrame {A B y v : P} {V : Finset (P × Fin m)} (hχ : Chooser χ) (hl : A 1 = B 1) (hab : A 0 < B 0) (ha : A ∈ V.image Prod.fst) (hy : y ∉ V.image Prod.fst) (hlt : y 1 < A 1)
    (hv : v ∈ V.image Prod.fst) (v0 : v 0 = y 0) (v1 : v 1 < y 1) (y0 : A 0 < y 0) (hC : ¬ OnCirc A B y) (hne : midRule5By χ A B y V (V.image Prod.fst) ≠ y) :
    y 1 - min (near y (V.image Prod.fst)) (horiz y (V.image Prod.fst)) / 3 < midRule5By χ A B y V (V.image Prod.fst) 1 := by
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ y 0 := ⟨A, ha, y0.ne⟩
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : A 1 < y 1 ∨ ∃ q, Above A B (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1, ite_eq_right hC] at hne ⊢
  unfold looseRule5By at hne ⊢
  by_cases d1 : InDisc A B y
  swap
  · rw [ite_eq_left d1] at hne; exact absurd rfl hne
  rw [ite_eq_right (not_not.2 d1)] at hne ⊢
  split_ifs at hne ⊢ with d2 d3
  · exact absurd rfl hne
  · exact (sink_low (a := A) (b := B) hχ hc hy).2
  · exact absurd (Or.inl ⟨v, hv, v0, v1⟩) d3

/-- **How far down a robot sinks** that sees both ends, is not on the circle and has somebody below it in its column: by less than a third of its column distance to the left end. -/
theorem sevenEndsLandings_sink (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ∈ fiveQuietInner a b) (sa : SeesOpaque p j a) (sb : SeesOpaque p j b)
    (hC : ¬ OnCirc (p a) (p b) (p j)) {v : Fin n} (vj : v ≠ j) (sv : SeesOpaque p j v) (v0 : p v 0 = p j 0) (v1 : p v 1 < p j 1) (hm : step5 χ n m col τ s p j ≠ p j) :
    3 * (p j 1 - step5 χ n m col τ s p j 1) < p j 0 - p a 0 := by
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
  have hr := (FiveFresh.mid5_sees (col := col) (χ := χ) B ja jb ((sv' a').2 sa') ((sv' b').2 sb')).1
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have cv : OnCirc (fl (s j) p a') (fl (s j) p b') (fl (s j) p j) ↔ OnCirc (p a) (p b) (p j) := by
    rw [k0, k0, k0, FiveEndlessRun.fiveEndlessRun_circ_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact FiveEndlessRun.fiveEndlessRun_circ_swap H.lev
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv' i).2 h', rfl⟩
  have F := sevenEndsLandings_sinkFrame (V := globalView col (fl (s j) p) j) hχ B.level B.lt (mem a' ja.symm sa') (own_not hq) (low j ja jb) (mem v vj sv) (by simp only [flip_zero', v0]) (by simpa only [flip_one'] using v1)
    (B.left j ja) (fun h => hC (cv.1 h)) (by rw [← hr]; intro h; refine hm ?_; rw [e1, h]; exact Program.flip_flip (hs j) _)
  rw [← hr, ← hx] at F
  simp only [flip_one'] at F
  have s0 : s j ≠ 0 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have sabs : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have pos := (fiveQuiet_strict H hj).1
  have ho : horiz (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst) ≤ p j 0 - p a 0 := by
    have h3 := FiveDistinct.horiz_all (col := col) hq (i := j) (r := a) (by simp only [flip_zero']; exact fun h => pos.ne (mul_left_cancel₀ s0 h))
    simp only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] at h3
    rwa [abs_of_neg (by linarith), neg_sub] at h3
  have := min_le_right (near (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst)) (horiz (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst))
  linarith

/-- On a full circle everybody is on the circle over the ends of the `Pair`. -/
theorem sevenEndsLandings_circle (H : Pair (-1) p a b) (h : Circle p) : InnerPoint.Diam p a b ∧ ∀ i, OnCirc (p a) (p b) (p i) := by
  obtain ⟨a', b', D, hC⟩ := h
  have e := (FiveLoudLosses.fiveLoudLosses_diam H D).1
  have hab := fiveQuiet_lt H
  have : a' = a ∧ b' = b := by
    rcases e with e | ⟨e1, e2⟩
    · exact e
    · have := D.left; rw [e1, e2] at this; exact absurd hab (not_lt.2 this.le)
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨D, fun i => onCirc_of_onC D (hC i)⟩

end Round

/-! ## The places before the first full circle -/

/-- The numbers: the depths and columns of the starts, and the distance `E` of the ends after the first round. -/
structure SevenEndsLandingsNum (M Y W X d E : ℝ) : Prop where
  M7 : 7 ≤ M
  Y3 : 3 ≤ Y
  YW : Y < W
  W4 : 490 ≤ W
  X1 : 1 < X
  X2 : X ≤ 2
  d0 : 2 * M < d
  dY : d < M * Y
  dsq : d ^ 2 = X * (W - X)
  E4 : 4 * W ≤ E
  E40 : 40 * M ^ 2 ≤ E
  E5 : M ^ 2 * Y + Y < E

/-- Robot `j` is on the circle over `0` and `1`, at no rational multiple of `π`. -/
def SevenEndsLandingsOn (p : Config 6) (j : Fin 6) : Prop := OnCirc (p 0) (p 1) (p j) ∧ ¬ FiveSingleBlindRat (p 0) (p 1) (p j)

/-- **Where the robots are before the first full circle**: `2`, `4`, `5` are at their first places or on the circle.  Robot `3` is in its first column above the level of `2`; or it has sunk once or twice, by little; or it is on the
circle. -/
structure SevenEndsLandingsSit (M Y W X d : ℝ) (p : Config 6) : Prop where
  num : SevenEndsLandingsNum M Y W X d (p 1 0)
  pair : Pair (-1) p 0 1
  inj : Function.Injective p
  a0 : p 0 0 = 0
  a1 : p 0 1 = 0
  o23 : p 2 0 < p 3 0
  o24 : p 2 0 < p 4 0
  o35 : p 3 0 < p 5 0
  o45 : p 4 0 < p 5 0
  left : 2 / 3 < p 2 0
  two : (p 2 0 = 1 ∧ p 2 1 = -M) ∨ (SevenEndsLandingsOn p 2 ∧ p 2 0 < 4 / 3)
  four : (p 4 0 = X ∧ p 4 1 = -d) ∨ (SevenEndsLandingsOn p 4 ∧ p 4 0 < 8 / 3)
  five : (p 5 0 = Y ∧ p 5 1 = -(M * Y)) ∨ (SevenEndsLandingsOn p 5 ∧ p 5 0 < 4 / 3 * Y)
  three : (p 3 0 = X ∧ -M < p 3 1) ∨ (p 3 0 < 8 / 3 ∧ -(M + 2 / 3) < p 3 1 ∧ (p 4 0 = X ∧ p 4 1 = -d → p 3 0 ≠ X)) ∨
    (p 3 0 < 32 / 9 ∧ -(M + 14 / 9) < p 3 1 ∧ SevenEndsLandingsOn p 4 ∧ p 3 0 ≠ p 4 0) ∨
    (SevenEndsLandingsOn p 3 ∧ p 3 0 < 128 / 27 ∧ (p 4 0 = X ∧ p 4 1 = -d → p 3 0 < 32 / 9 ∧ p 3 0 ≠ X))

section Numbers

variable {M Y W X d E c y : ℝ}

/-- A place of the circle that is not near an end is deep. -/
theorem sevenEndsLandings_deep (N : SevenEndsLandingsNum M Y W X d E) (h : y ^ 2 = c * (E - c)) (y0 : y < 0) (c1 : 2 / 3 < c) (c2 : c ≤ E / 2) : y < -d ∧ y < -(M + 14 / 9) := by
  obtain ⟨M7, -, -, W4, X1, X2, d0, -, dsq, E4, E40, -⟩ := N
  have key : 2 / 3 * (E - 2 / 3) < y ^ 2 := by rw [h]; nlinarith [mul_pos (sub_pos.2 c1) (show 0 < E - c - 2 / 3 by linarith)]
  have hd : d ^ 2 < 2 / 3 * (E - 2 / 3) := by rw [dsq]; nlinarith
  have hM : (M + 14 / 9) ^ 2 < 2 / 3 * (E - 2 / 3) := by nlinarith
  constructor
  · by_contra h'; nlinarith
  · by_contra h'; nlinarith

/-- The ray from the left end to a place of the circle is steep. -/
theorem sevenEndsLandings_ray {t c' y' : ℝ} (h : y ^ 2 = c * (E - c)) (e0 : c' = c + t * (0 - c)) (e1 : y' = y + t * (0 - y)) : y' ^ 2 * c = c' ^ 2 * (E - c) := by
  rw [e0, e1]; linear_combination c * (1 - t) ^ 2 * h

/-- No place of the circle is strictly between the left end and another one. -/
theorem sevenEndsLandings_chord {t c' y' : ℝ} (h : y ^ 2 = c * (E - c)) (h' : y' ^ 2 = c' * (E - c')) (c0 : 0 < c) (E0 : 0 < E) (t0 : 0 < t) (t1 : t < 1) (e0 : c' = c + t * (0 - c)) (e1 : y' = y + t * (0 - y)) : False := by
  have r := sevenEndsLandings_ray h e0 e1
  rw [h', e0] at r
  have : (1 - t) * c ^ 2 * E * t = 0 := by linear_combination r
  have : 0 < (1 - t) * c ^ 2 * E * t := by have := sub_pos.2 t1; positivity
  linarith

end Numbers

section Sit

variable {m : ℕ} {M Y W X d : ℝ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ} {j : Fin 6}

namespace SevenEndsLandingsSit

variable (S : SevenEndsLandingsSit M Y W X d p)
include S

/-- The circle over the ends, in coordinates. -/
theorem sq : OnCirc (p 0) (p 1) (p j) ↔ p j 1 ^ 2 = p j 0 * (p 1 0 - p j 0) := by
  rw [onCirc_iff (fiveQuiet_lt S.pair), S.a0, S.a1, sub_zero, sub_zero]

/-- The robots between the ends are lower than the ends. -/
theorem low (h0 : j ≠ 0) (h1 : j ≠ 1) : p j 1 < 0 := by have := S.pair.low j h0 h1; rwa [S.a1] at this

/-- The right end is on level `0`. -/
theorem b1 : p 1 1 = 0 := by rw [S.pair.lev, S.a1]

/-- The first place of `2` is not on the circle. -/
theorem not2 (h : p 2 0 = 1 ∧ p 2 1 = -M) : ¬ OnCirc (p 0) (p 1) (p 2) := fun hC => by
  have := S.sq.1 hC
  rw [h.1, h.2] at this; nlinarith [S.num.E40, S.num.M7]

/-- The first place of `4` is not on the circle after the first round. -/
theorem not4 (h : p 4 0 = X ∧ p 4 1 = -d) : ¬ OnCirc (p 0) (p 1) (p 4) := fun hC => by
  have := S.sq.1 hC
  rw [h.1, h.2, neg_sq, S.num.dsq] at this
  have h2 := mul_left_cancel₀ (by linarith [S.num.X1] : X ≠ 0) this
  linarith [S.num.E4, S.num.W4]

/-- The first place of `5` is not on the circle after the first round. -/
theorem not5 (h : p 5 0 = Y ∧ p 5 1 = -(M * Y)) : ¬ OnCirc (p 0) (p 1) (p 5) := fun hC => by
  have := S.sq.1 hC
  rw [h.1, h.2, neg_sq] at this
  have h2 : Y * (M ^ 2 * Y) = Y * (p 1 0 - Y) := by linarith
  have h3 := mul_left_cancel₀ (by linarith [S.num.Y3] : Y ≠ 0) h2
  linarith [S.num.E5]

/-- Bounds for the columns. -/
theorem cols : p 4 0 < 8 / 3 ∧ p 5 0 < 4 / 3 * Y ∧ p 3 0 < 128 / 27 ∧ p 5 0 ≤ p 1 0 / 2 := by
  have N := S.num
  have h5 : p 5 0 < 4 / 3 * Y := by rcases S.five with h | h; · rw [h.1]; linarith [N.Y3]
                                    · exact h.2
  refine ⟨?_, h5, ?_, by linarith [N.YW, N.E4, N.W4]⟩
  · rcases S.four with h | h
    · rw [h.1]; linarith [N.X2]
    · exact h.2
  · rcases S.three with h | h | h | h
    · rw [h.1]; linarith [N.X2]
    · linarith [h.1]
    · linarith [h.1]
    · exact h.2.1

/-- A robot on the circle is deeper than the first place of `4` and than `3` while `3` is inside. -/
theorem circDeep (h0 : j ≠ 0) (h1 : j ≠ 1) (hC : OnCirc (p 0) (p 1) (p j)) : p j 1 < -d ∧ p j 1 < -(M + 14 / 9) := by
  obtain ⟨-, -, -, c5⟩ := S.cols
  refine sevenEndsLandings_deep S.num (S.sq.1 hC) (S.low h0 h1) ?_ ?_ <;>
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h0 | exact absurd rfl h1 | linarith [S.left, S.o23, S.o24, S.o35, S.o45]

/-- `4` and `5` are deeper than `3` can be while it is inside. -/
theorem deep : p 4 1 ≤ -d ∧ p 4 1 < -(M + 14 / 9) ∧ p 5 1 < -d ∧ p 5 1 < -(M + 14 / 9) := by
  have N := S.num
  have e4 : p 4 1 ≤ -d ∧ p 4 1 < -(M + 14 / 9) := by
    rcases S.four with h | h
    · rw [h.2]; exact ⟨le_rfl, by linarith [N.d0, N.M7]⟩
    · have := S.circDeep (by decide) (by decide) h.1.1; exact ⟨this.1.le, this.2⟩
  have e5 : p 5 1 < -d ∧ p 5 1 < -(M + 14 / 9) := by
    rcases S.five with h | h
    · rw [h.2]; exact ⟨by linarith [N.dY], by linarith [N.d0, N.M7, N.dY]⟩
    · exact S.circDeep (by decide) (by decide) h.1.1
  exact ⟨e4.1, e4.2, e5⟩

/-- Robot `3` off the circle is higher than `4`, `5` and all places of the circle. -/
theorem three_high (h : ¬ OnCirc (p 0) (p 1) (p 3)) : -(M + 14 / 9) < p 3 1 ∧ p 3 0 < 32 / 9 := by
  have N := S.num
  rcases S.three with k | k | k | k
  · rw [k.1]; exact ⟨by linarith [k.2], by linarith [N.X2]⟩
  · exact ⟨by linarith [k.2.1], by linarith [k.1]⟩
  · exact ⟨k.2.1, k.1⟩
  · exact absurd k.1.1 h

/-- A robot on the circle is at no rational multiple of `π`. -/
theorem irr (h0 : j ≠ 0) (h1 : j ≠ 1) (hC : OnCirc (p 0) (p 1) (p j)) : ¬ FiveSingleBlindRat (p 0) (p 1) (p j) := by
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rcases S.two with h | h
    exacts [absurd hC (S.not2 h), h.1.2]
  · have hd := (S.circDeep h0 h1 hC).2
    rcases S.three with k | k | k | k
    · linarith [k.2]
    · linarith [k.2.1]
    · linarith [k.2.1]
    · exact k.1.2
  · rcases S.four with h | h
    exacts [absurd hC (S.not4 h), h.1.2]
  · rcases S.five with h | h
    exacts [absurd hC (S.not5 h), h.1.2]

/-- **Everybody is in the disc.** -/
theorem disc : ∀ z ∈ fiveQuietInner (0 : Fin 6) 1, InDisc (p 0) (p 1) (p z) := fun z hz => by
  obtain ⟨z0, z1⟩ := fiveQuiet_inner.1 hz
  have N := S.num
  by_cases hC : OnCirc (p 0) (p 1) (p z)
  · exact le_of_eq hC
  rw [inDisc_iff (fiveQuiet_lt S.pair), S.a0, S.a1, sub_zero, sub_zero]
  obtain ⟨M7, Y3, YW, W4, X1, X2, d0, dY, dsq, E4, E40, E5⟩ := N
  rcases sixGoalEndsMove_six z with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl z0
  · exact absurd rfl z1
  · rcases S.two with h | h
    · rw [h.1, h.2]; nlinarith
    · exact absurd h.1.1 hC
  · obtain ⟨h1, h2⟩ := S.three_high hC
    have l := S.low z0 z1
    have c := S.left.trans S.o23
    have e1 : p 3 1 ^ 2 ≤ (M + 14 / 9) ^ 2 := by nlinarith
    have e2 : (M + 14 / 9) ^ 2 ≤ 2 * M ^ 2 := by nlinarith
    have e3 : 2 / 3 * (p 1 0 - 32 / 9) ≤ p 3 0 * (p 1 0 - p 3 0) := by nlinarith
    nlinarith
  · rcases S.four with h | h
    · rw [h.1, h.2, neg_sq, dsq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · exact absurd h.1.1 hC
  · rcases S.five with h | h
    · rw [h.1, h.2]; nlinarith
    · exact absurd h.1.1 hC

/-- Who hides the left end from a robot between the ends. -/
theorem hidL (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) (h : ¬ SeesOpaque p j 0) : ∃ l : Fin 6, l ≠ 0 ∧ l ≠ 1 ∧ l ≠ j ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p l 0 = p j 0 + t * (0 - p j 0) ∧ p l 1 = p j 1 + t * (0 - p j 1) ∧ p l 0 < p j 0 := by
  obtain ⟨l, hl, lj, -, ⟨t, t0, t1, e0, e1⟩, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (fiveQuiet_low S.pair hj)) h
  have pos := (fiveQuiet_strict S.pair hj).1
  rw [S.a0] at e0 pos; rw [S.a1] at e1
  exact ⟨l, (fiveQuiet_inner.1 hl).1, (fiveQuiet_inner.1 hl).2, lj, t, t0, t1, e0, e1, by rw [e0]; linarith [mul_pos t0 pos]⟩

/-- Who hides the right end from a robot between the ends: it is further right and higher. -/
theorem hidR (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) (h : ¬ SeesOpaque p j 1) :
    ∃ l : Fin 6, l ≠ 0 ∧ l ≠ 1 ∧ l ≠ j ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p l 0 = p j 0 + t * (p 1 0 - p j 0) ∧ p l 1 = p j 1 + t * (0 - p j 1) ∧ p j 0 < p l 0 ∧ p j 1 < p l 1 := by
  obtain ⟨l, hl, lj, -, ⟨t, t0, t1, e0, e1⟩, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (fiveQuiet_low S.pair hj)) h
  have pos := (fiveQuiet_strict S.pair hj).2
  have low := fiveQuiet_low S.pair hj
  rw [S.a1] at low
  rw [S.b1] at e1
  exact ⟨l, (fiveQuiet_inner.1 hl).1, (fiveQuiet_inner.1 hl).2, lj, t, t0, t1, e0, e1, by rw [e0]; linarith [mul_pos t0 (sub_pos.2 pos)], by rw [e1]; linarith [mul_pos t0 (neg_pos.2 low)]⟩

/-- `2` does not hide the left end from a robot of the circle in a small column. -/
theorem two_no {t : ℝ} (hC : OnCirc (p 0) (p 1) (p j)) (pj : 0 < p j 0) (hc : p j 0 < 128 / 27) (t0 : 0 < t) (t1 : t < 1) (e0 : p 2 0 = p j 0 + t * (0 - p j 0)) (e1 : p 2 1 = p j 1 + t * (0 - p j 1)) : False := by
  have N := S.num
  have E0 : 0 < p 1 0 := by linarith [N.E4, N.W4]
  rcases S.two with h | h
  · have r := sevenEndsLandings_ray (S.sq.1 hC) e0 e1
    rw [h.1, h.2] at r
    have M49 : 49 ≤ M ^ 2 := by nlinarith [N.M7]
    have : M ^ 2 * p j 0 ≤ M ^ 2 * (128 / 27) := mul_le_mul_of_nonneg_left hc.le (by positivity)
    linarith [N.E40]
  · exact sevenEndsLandings_chord (S.sq.1 hC) (S.sq.1 h.1.1) pj E0 t0 t1 e0 e1

/-- `3` on the circle sees the left end. -/
theorem sees3 (hC : OnCirc (p 0) (p 1) (p 3)) : SeesOpaque p 3 0 := by
  by_contra h
  have N := S.num
  obtain ⟨-, -, c3, -⟩ := S.cols
  have E0 : 0 < p 1 0 := by linarith [N.E4, N.W4]
  have pj : 0 < p 3 0 := by linarith [S.left, S.o23]
  obtain ⟨l, l0, l1, lj, t, t0, t1, e0, e1, lt⟩ := S.hidL (by decide) h
  rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
  · exact l0 rfl
  · exact l1 rfl
  · exact S.two_no hC pj c3 t0 t1 e0 e1
  · exact lj rfl
  · rcases S.four with k | k
    · have r := sevenEndsLandings_ray (S.sq.1 hC) e0 e1
      rw [k.1, k.2, neg_sq, N.dsq] at r
      have c : p 3 0 < 32 / 9 := by
        rcases S.three with k' | k' | k' | k'
        · rw [k'.1]; linarith [N.X2]
        · linarith [k'.1]
        · exact k'.1
        · exact (k'.2.2 k).1
      have r' : X * ((W - X) * p 3 0) = X * (X * (p 1 0 - p 3 0)) := by linear_combination r
      have r2 := mul_left_cancel₀ (by linarith [N.X1] : X ≠ 0) r'
      have r3 : W * p 3 0 = X * p 1 0 := by linear_combination r2
      have r4 : W * p 3 0 ≤ W * (32 / 9) := mul_le_mul_of_nonneg_left c.le (by linarith [N.W4])
      have r5 : 1 * p 1 0 ≤ X * p 1 0 := mul_le_mul_of_nonneg_right N.X1.le E0.le
      linarith [N.E4, N.W4]
    · exact sevenEndsLandings_chord (S.sq.1 hC) (S.sq.1 k.1.1) pj E0 t0 t1 e0 e1
  · linarith [S.o35]

/-- `4` on the circle sees the left end. -/
theorem sees4 (hC : OnCirc (p 0) (p 1) (p 4)) : SeesOpaque p 4 0 := by
  by_contra h
  have N := S.num
  obtain ⟨c4, -, -, -⟩ := S.cols
  have E0 : 0 < p 1 0 := by linarith [N.E4, N.W4]
  have pj : 0 < p 4 0 := by linarith [S.left, S.o24]
  obtain ⟨l, l0, l1, lj, t, t0, t1, e0, e1, lt⟩ := S.hidL (by decide) h
  rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
  · exact l0 rfl
  · exact l1 rfl
  · exact S.two_no hC pj (by linarith) t0 t1 e0 e1
  · by_cases h3 : OnCirc (p 0) (p 1) (p 3)
    · exact sevenEndsLandings_chord (S.sq.1 hC) (S.sq.1 h3) pj E0 t0 t1 e0 e1
    · obtain ⟨h1, -⟩ := S.three_high h3
      have r := sevenEndsLandings_ray (S.sq.1 hC) e0 e1
      have l3 := S.low (j := 3) (by decide) (by decide)
      have M7 := N.M7
      have M49 : 49 ≤ M ^ 2 := by nlinarith
      have e2 : p 3 1 ^ 2 ≤ 2 * M ^ 2 := by
        have : p 3 1 ^ 2 ≤ (M + 14 / 9) ^ 2 := by nlinarith
        nlinarith
      have e3 : 4 / 9 < p 3 0 ^ 2 := by nlinarith [S.left, S.o23]
      have e4 : 4 / 9 * (p 1 0 - p 4 0) ≤ p 3 0 ^ 2 * (p 1 0 - p 4 0) := mul_le_mul_of_nonneg_right e3.le (by linarith [N.E4, N.W4])
      have e5 : p 3 1 ^ 2 * p 4 0 ≤ 2 * M ^ 2 * (8 / 3) := mul_le_mul e2 c4.le pj.le (by positivity)
      linarith [N.E40]
  · exact lj rfl
  · linarith [S.o45]

/-- `4` at its first place sees the right end. -/
theorem sees4' (k : p 4 0 = X ∧ p 4 1 = -d) : SeesOpaque p 4 1 := by
  by_contra h
  have N := S.num
  obtain ⟨-, -, d5, -⟩ := S.deep
  obtain ⟨l, l0, l1, lj, t, t0, t1, e0, e1, gt, hi⟩ := S.hidR (by decide) h
  rw [k.2] at hi
  rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
  · exact l0 rfl
  · exact l1 rfl
  · linarith [S.o24]
  · by_cases hC : OnCirc (p 0) (p 1) (p 3)
    · linarith [(S.circDeep (by decide) (by decide) hC).1]
    · obtain ⟨h1, h2⟩ := S.three_high hC
      rw [k.1] at e0; rw [k.2] at e1
      have M7 := N.M7
      have d0 := N.d0
      have ht : t < 1 / 4 := by
        by_contra h'
        have : 1 / 4 * (p 1 0 - X) ≤ t * (p 1 0 - X) := mul_le_mul_of_nonneg_right (not_lt.1 h') (by linarith [N.X2, N.E4, N.W4])
        linarith [N.X1, N.X2, N.E4, N.W4]
      have : t * d ≤ 1 / 4 * d := mul_le_mul_of_nonneg_right ht.le (by linarith)
      linarith
  · exact lj rfl
  · linarith

/-- **Every robot between the ends sees an end.** -/
theorem sees (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) : SeesOpaque p j 0 ∨ SeesOpaque p j 1 := by
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  obtain ⟨-, d4, -, d5⟩ := S.deep
  have o2 := S.o23
  have o3 := S.o24
  have o4 := S.o35
  have o5 := S.o45
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl j0
  · exact absurd rfl j1
  · refine Or.inl (by_contra fun h => ?_)
    obtain ⟨l, l0, l1, lj, -, -, -, -, -, lt⟩ := S.hidL hj h
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact l0 rfl | exact l1 rfl | exact lj rfl | linarith
  · by_cases hC : OnCirc (p 0) (p 1) (p 3)
    · exact Or.inl (S.sees3 hC)
    · refine Or.inr (by_contra fun h => ?_)
      obtain ⟨l, l0, l1, lj, -, -, -, -, -, gt, hi⟩ := S.hidR hj h
      obtain ⟨h1, -⟩ := S.three_high hC
      rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact l0 rfl | exact l1 rfl | exact lj rfl | linarith
  · rcases S.four with k | k
    · exact Or.inr (S.sees4' k)
    · exact Or.inl (S.sees4 k.1.1)
  · refine Or.inr (by_contra fun h => ?_)
    obtain ⟨l, l0, l1, lj, -, -, -, -, -, gt, -⟩ := S.hidR hj h
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact l0 rfl | exact l1 rfl | exact lj rfl | linarith

/-- **Only `3` has a reason to sink**, and only with `4` in its column. -/
theorem reason (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) (hC : ¬ OnCirc (p 0) (p 1) (p j)) (R : FiveQuietReason p j) : j = 3 ∧ p 4 0 = p 3 0 ∧ p 4 1 < p 3 1 ∧ SeesOpaque p 3 4 := by
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  have N := S.num
  obtain ⟨d4, d4', d5, d5'⟩ := S.deep
  obtain ⟨o1, o2, o3, o4, o5⟩ := And.intro S.left (And.intro S.o23 (And.intro S.o24 (And.intro S.o35 S.o45)))
  have lj := S.low j0 j1
  have a0 := S.a0
  have a1 := S.a1
  have b1 := S.b1
  have b0 : p 5 0 < p 1 0 := (fiveQuiet_strict S.pair (fiveQuiet_inner.2 ⟨by decide, by decide⟩)).2
  have M7 := N.M7
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl j0
  · exact absurd rfl j1
  · exfalso
    rcases R with ⟨k, k1, -, k2, -⟩ | ⟨k, -, -, -, k1, -, k2, -⟩
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact k1 rfl | linarith
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · obtain ⟨h1, -⟩ := S.three_high hC
    rcases R with ⟨k, k1, sk, k2, k3⟩ | ⟨-, k, -, -, -, k1, -, k2⟩
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
      · exact absurd rfl k1
      · exact ⟨rfl, k2, k3, sk⟩
      · linarith
    · exfalso
      rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · exfalso
    have k4 := S.four.resolve_right fun h => hC h.1.1
    have k3 : p 3 1 ≠ -d ∧ (p 3 0 = X → -d < p 3 1) := by
      by_cases hC3 : OnCirc (p 0) (p 1) (p 3)
      · refine ⟨(S.circDeep (by decide) (by decide) hC3).1.ne, fun h => ?_⟩
        rcases S.three with k | k | k | k
        · linarith [k.2, N.d0]
        · linarith [k.2.1, N.d0]
        · linarith [k.2.1, N.d0]
        · exact absurd h (k.2.2 k4).2
      · have := (S.three_high hC3).1
        have : -d < p 3 1 := by linarith [N.d0]
        exact ⟨this.ne', fun _ => this⟩
    rcases R with ⟨k, k1, -, k2, k5⟩ | ⟨-, k, -, -, -, k1, -, k2⟩
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
      · have := k3.2 (k2.trans k4.1); rw [k4.2] at k5; linarith
      · exact k1 rfl
      · linarith
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
      · exact k3.1 (k1.trans k4.2)
      · linarith
      · rw [k4.2] at k1; linarith
  · exfalso
    rcases R with ⟨k, k1, -, k2, -⟩ | ⟨-, k, -, -, -, k1, -, k2⟩
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact k1 rfl | linarith
    · rcases sixGoalEndsMove_six k with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- **What a robot between the ends does in a round** before the first full circle: it rests; or it leaves the inside for a place of the circle; or it is `3` and sinks, with `4` below it in its column. -/
theorem does (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (nC : ¬ Circle p) (hq : q = step5 χ 6 m col τ s p) (e0 : q 0 = p 0) (e1 : q 1 = p 1) (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) :
    (∀ r, p r 0 ≠ p j 0 → 3 * |q j 0 - p j 0| < |p r 0 - p j 0|) ∧
      (q j = p j ∨ (¬ OnCirc (p 0) (p 1) (p j) ∧ q j 0 ≠ p j 0 ∧ SevenEndsLandingsOn q j) ∨ (j = 3 ∧ p 4 0 = p 3 0 ∧ ¬ OnCirc (p 0) (p 1) (p j) ∧ q j 0 ≠ p j 0 ∧ 3 * (p j 1 - q j 1) < p j 0)) := by
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  by_cases hm : q j = p j
  · refine ⟨fun r hr => ?_, Or.inl hm⟩
    rw [hm, sub_self, abs_zero, mul_zero]; exact abs_pos.2 (sub_ne_zero.2 hr)
  have hm' : step5 χ 6 m col τ s p j ≠ p j := by rw [← hq]; exact hm
  have so := S.sees hj
  have hC : ¬ OnCirc (p 0) (p 1) (p j) := fun hC => hm' (sixGoalEndsEpochs_circleRests hχ S.inj hs S.pair nC S.disc hj hC (S.irr j0 j1 hC) so)
  obtain ⟨sa, sb, F⟩ := fiveQuiet_move hχ S.inj S.pair hs j0 j1 so (fun h => absurd h hC) hm'
  refine ⟨fun r hr => ?_, Or.inr ?_⟩
  · have := F.short r hr; rw [← hq] at this; linarith
  rcases F.kind with ⟨-, -, h | ⟨R, -⟩⟩ | ⟨h, -⟩
  · left
    have ne := F.ne
    have rat := F.rat h
    rw [← hq] at h ne rat
    exact ⟨hC, ne, by rw [e0, e1]; exact h, by rw [e0, e1]; exact rat⟩
  · right
    obtain ⟨rfl, k1, k2, k3⟩ := S.reason hj hC R
    have l := sevenEndsLandings_sink hχ S.inj S.pair hs hj sa sb hC (v := 4) (by decide) k3 k1 k2 hm'
    have ne := F.ne
    rw [← hq] at l ne
    rw [S.a0, sub_zero] at l
    exact ⟨rfl, k1, hC, ne, l⟩
  · exact absurd h hC

/-- **One round before the first full circle keeps the state**, for every choice, schedule and frames. -/
theorem next (hχ : Chooser χ) (tw : Twice col) (hs : ∀ i, s i = 1 ∨ s i = -1) (nC : ¬ Circle p) (hq : q = sevenEndsRuleStep χ 6 m col τ s p) : SevenEndsLandingsSit M Y W X d q := by
  have D := (sevenEndsRule_rest hχ tw S.inj hs S.pair hq S.disc nC).1
  obtain ⟨Q, J, e0, e1, e⟩ := sevenEndsLandings_same hχ tw S.inj hs S.pair hq D S.disc
  have dd := fun j hj => S.does (j := j) hχ hs nC e e0 e1 hj
  obtain ⟨s2, m2⟩ := dd 2 (by decide)
  obtain ⟨s3, m3⟩ := dd 3 (by decide)
  obtain ⟨s4, m4⟩ := dd 4 (by decide)
  obtain ⟨s5, m5⟩ := dd 5 (by decide)
  have N := S.num
  have ord : ∀ {i j : Fin 6}, (∀ r, p r 0 ≠ p i 0 → 3 * |q i 0 - p i 0| < |p r 0 - p i 0|) → (∀ r, p r 0 ≠ p j 0 → 3 * |q j 0 - p j 0| < |p r 0 - p j 0|) → p i 0 < p j 0 → q i 0 < q j 0 := fun {i j} hi hj h => by
    have h1 := hi j h.ne'
    have h2 := hj i h.ne
    rw [abs_of_pos (by linarith : 0 < p j 0 - p i 0)] at h1
    rw [abs_of_neg (by linarith : p i 0 - p j 0 < 0)] at h2
    have h3 := le_abs_self (q i 0 - p i 0)
    have h4 := neg_abs_le (q j 0 - p j 0)
    linarith
  have a0 := S.a0
  have o1 := S.left
  have o2 := S.o23
  have o3 := S.o24
  have o4 := S.o35
  have wide : ∀ {j : Fin 6}, (∀ r, p r 0 ≠ p j 0 → 3 * |q j 0 - p j 0| < |p r 0 - p j 0|) → 0 < p j 0 → 3 * q j 0 < 4 * p j 0 ∧ 2 * p j 0 < 3 * q j 0 := fun {j} hj h => by
    have h1 := hj 0 (by rw [a0]; exact h.ne)
    rw [a0, zero_sub, abs_neg, abs_of_pos h] at h1
    have h3 := le_abs_self (q j 0 - p j 0)
    have h4 := neg_abs_le (q j 0 - p j 0)
    constructor <;> linarith
  have w2 := wide s2 (by linarith)
  have w3 := wide s3 (by linarith)
  have w4 := wide s4 (by linarith)
  have w5 := wide s5 (by linarith)
  have on : ∀ {j : Fin 6}, SevenEndsLandingsOn p j → q j = p j → SevenEndsLandingsOn q j := fun {j} h h' => by unfold SevenEndsLandingsOn; rw [e0, e1, h']; exact h
  have r4 : SevenEndsLandingsOn p 4 → q 4 = p 4 := fun h => by
    rcases m4 with k | k | k
    · exact k
    · exact absurd h.1 k.1
    · exact absurd k.1 (by decide)
  have N' : SevenEndsLandingsNum M Y W X d (q 1 0) := by rw [e1]; exact N
  have a0' : q 0 0 = 0 := by rw [e0]; exact a0
  have a1' : q 0 1 = 0 := by rw [e0]; exact S.a1
  have old4 : q 4 0 = X ∧ q 4 1 = -d → p 4 0 = X ∧ p 4 1 = -d := fun h => by
    rcases m4 with k | k | k
    · rwa [k] at h
    · exfalso
      have h1 := (onCirc_iff (fiveQuiet_lt Q)).1 k.2.2.1
      rw [a0', a1', h.1, h.2, sub_zero, sub_zero, neg_sq, N.dsq] at h1
      have h2 := mul_left_cancel₀ (by linarith [N.X1] : X ≠ 0) h1
      linarith [N'.E4, N.W4]
    · exact absurd k.1 (by decide)
  refine ⟨N', Q, J, a0', a1', ord s2 s3 o2, ord s2 s4 o3, ord s3 s5 o4, ord s4 s5 S.o45, ?_, ?_, ?_, ?_, ?_⟩
  · rcases m2 with k | k | k
    · rw [k]; exact o1
    · have := S.two.resolve_right fun h => k.1 h.1.1
      rw [this.1] at w2; linarith
    · exact absurd k.1 (by decide)
  · rcases m2 with k | k | k
    · refine S.two.imp (fun h => by rw [k]; exact h) fun h => ⟨on h.1 k, by rw [k]; exact h.2⟩
    · have := S.two.resolve_right fun h => k.1 h.1.1
      rw [this.1] at w2; exact Or.inr ⟨k.2.2, by linarith⟩
    · exact absurd k.1 (by decide)
  · rcases m4 with k | k | k
    · refine S.four.imp (fun h => by rw [k]; exact h) fun h => ⟨on h.1 k, by rw [k]; exact h.2⟩
    · have := S.four.resolve_right fun h => k.1 h.1.1
      rw [this.1] at w4; exact Or.inr ⟨k.2.2, by linarith [N.X2]⟩
    · exact absurd k.1 (by decide)
  · rcases m5 with k | k | k
    · refine S.five.imp (fun h => by rw [k]; exact h) fun h => ⟨on h.1 k, by rw [k]; exact h.2⟩
    · have := S.five.resolve_right fun h => k.1 h.1.1
      rw [this.1] at w5; exact Or.inr ⟨k.2.2, by linarith⟩
    · exact absurd k.1 (by decide)
  · -- robot `3`
    have ne4 : p 4 0 ≠ p 3 0 → q 3 0 ≠ p 4 0 := fun h h' => by
      have := s3 4 h
      rw [h'] at this
      linarith [abs_nonneg (p 4 0 - p 3 0)]
    rcases m3 with k | ⟨k1, k2, k3⟩ | ⟨-, k1, k2, k3, k4⟩
    · rw [k]
      rcases S.three with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h.1, h.2.1, fun h' => h.2.2 (old4 h')⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, on h.2.2.1 (r4 h.2.2.1), by rw [r4 h.2.2.1]; exact h.2.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨on h.1 k, h.2.1, fun h' => h.2.2 (old4 h')⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨k3, ?_⟩))
      have hi := (S.three_high k1).2
      refine ⟨by linarith, fun h' => ?_⟩
      have o := old4 h'
      rcases S.three with h | h | h | h
      · rw [h.1] at w3 k2; exact ⟨by linarith [N.X2], k2⟩
      · refine ⟨by linarith [h.1], ?_⟩
        have := ne4 (by rw [o.1]; exact (h.2.2 o).symm)
        rwa [o.1] at this
      · exact absurd h.2.2.1.1 (S.not4 o)
      · exact absurd h.1.1 k1
    · rcases S.three with h | h | h | h
      · rw [h.1] at w3 k3 k4
        exact Or.inr (Or.inl ⟨by linarith [N.X2], by linarith [N.X2, h.2], fun _ => k3⟩)
      · have o : SevenEndsLandingsOn p 4 := by
          rcases S.four with o | o
          · exact absurd (k1.symm.trans o.1) (h.2.2 o)
          · exact o.1
        refine Or.inr (Or.inr (Or.inl ⟨by linarith [h.1], by linarith [h.1, h.2.1], on o (r4 o), ?_⟩))
        rw [r4 o, k1]; exact k3
      · exact absurd k1.symm h.2.2.2
      · exact absurd h.1.1 k2

end SevenEndsLandingsSit

end Sit

/-! ## From the first full circle on -/

section After

open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam unitOf)
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (pl Base)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (Fix Phase last_phase disc_all)
open MobilityMatters.Survey.Separation.Opaque.FiveLemma5 (Kp kp_step pl_zero irr_side)

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b i j : Fin n}

/-- **The move from a full circle**: the robot stays, or it lands on the circle, or its rule says "dive".  This is `fiveQuiet_full` with the reason for the third case. -/
theorem sevenEndsLandings_full {q : Config n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i)) (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst))
    (nj : ∀ r, act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) ≠ .jump r) :
    OnCirc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hA : ∀ y, ¬ Above (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, h4⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact absurd h.2 (not_lt.2 h4)
  have hL : ∀ y, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, _, h5⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact h5 h.1
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC]
  unfold circleRule5By
  rw [ite_eq_left (Or.inl hL)]
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => exact hC
  | project =>
    obtain ⟨w, hw, e⟩ : ∃ w : ℝ × ℝ, Unit2 w ∧ slide (q a) (q b) (q i) ((globalView col q i).image Prod.fst) =
        lower (q a) (q b) (q i 0 + away (q a) (q b) (q i) * w.1 * slideStep (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := FiveQuiet.fiveQuiet_slide _ _ _ _
    show OnCirc _ _ (slide _ _ _ _)
    rw [e]; exact (FourRise.slide_place hab ha hb hz hC hlt hw.1.1 hw.1.2).1
  | jump r => exact absurd h (nj r)
  | go u =>
    obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
    have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, hC⟩
    have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
      rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
      · rw [h]; exact ca
      · rw [h]; exact cb
      · exact h.1
    have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
      by_cases e : j = i
      · rw [e]; exact hlt
      obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
      rcases hall _ (mem_vis.2 ⟨j, e, long_sees_circ hq hC si j3 e, rfl⟩) with h | h | h
      · exact absurd (hq h) j1
      · exact absurd (hq h) j2
      · exact h.2
    have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hC si)
    have H := reads_cv (col := col) hm hq hl hab hi si hlow
    have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 := fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
    have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
    rcases H.act_prot hm hN0 hB h with h' | ⟨hT, -, -⟩
    · replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have hR := (radius_pos' hab).ne'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      have e : Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst) (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i := by
        rw [h3]
        refine P_ext ?_ ?_
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      show OnCirc _ _ (Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst) (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)))
      rw [e]; exact hC
    · exact (go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT).1

/-- All on the circle over the ends of the `Pair`: a full circle. -/
theorem sevenEndsLandings_ring (H : Pair (-1) p a b) (hC : ∀ i, OnCirc (p a) (p b) (p i)) : Ring p a b :=
  ⟨⟨H.lev.symm, fiveQuiet_lt H, fun i ia ib => ⟨H.low i ia ib, le_of_eq (hC i)⟩⟩, fun i => (unit_onC (fiveQuiet_lt H)).2 (hC i)⟩

/-- **With ends of two colours nobody leaves a full circle** between the ends: a dive needs ends of one colour. -/
theorem sevenEndsLandings_split (tw : Twice col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (hC : ∀ i, OnCirc (p a) (p b) (p i)) (hab : col a ≠ col b) (hj : j ∈ fiveQuietInner a b) :
    OnCirc (p a) (p b) (step5 χ n m col τ s p j) := by
  by_cases hσ : j ∈ τ
  swap
  · have e : step5 χ n m col τ s p j = p j := ite_eq_right hσ
    rw [e]; exact hC j
  have hm : 0 < m := (col a).pos
  have R := sevenEndsLandings_ring H hC
  obtain ⟨a', b', hf, D, hun, hch⟩ := ThreeWaiting.frame (col := col) hm R.diam hp (hs j)
  have hq := fl_inj (hs j) hp
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hj
  have ja : j ≠ a' := by rcases hf with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b' := by rcases hf with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> assumption
  have hsee : ∀ i, i ≠ j → SeesOpaque (fl (s j) p) j i := fun i hi => (sees_flip (hs j) p j i).2 (R.circle.sees hp hi.symm)
  have B : Base (fl (s j) p) a' b' := ⟨D.level, fun r hr => StageInside.left_lt D hr, fun r hr => StageInside.lt_right D hr, fun r h1 h2 => (D.below r h1 h2).1.ne, fun h => by have := D.left; rw [h] at this; exact lt_irrefl _ this⟩
  have hv : globalView col (fl (s j) p) j = InnerPoint.allOthers (fl (s j) p) col j := by
    unfold globalView InnerPoint.allOthers
    congr 1
    exact Finset.filter_congr fun i _ => ⟨fun h => h.1, fun h => ⟨h, hsee i h⟩⟩
  have cv : ∀ y, OnCirc (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ OnCirc (p a) (p b) y := fun y => by
    show OnCirc (Program.flip (s j) (p a')) (Program.flip (s j) (p b')) (Program.flip (s j) y) ↔ _
    rw [FiveEndlessRun.fiveEndlessRun_circ_flip (hs j)]
    rcases hf with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
    exact FiveEndlessRun.fiveEndlessRun_circ_swap H.lev
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  rw [← cv, e1, Program.flip_flip (hs j), (FiveFresh.mid5_sees (col := col) (χ := χ) B ja jb (hsee _ ja.symm) (hsee _ jb.symm)).1]
  refine sevenEndsLandings_full hm hq B.level B.lt ja jb (hsee _ ja.symm) (hsee _ jb.symm) (D.below j ja jb).1 ((cv _).2 (hC j)) (fun y hy => ?_) fun r h => ?_
  · obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a'
    · left; rw [ka]
    by_cases kb : k = b'
    · right; left; rw [kb]
    exact Or.inr (Or.inr ⟨(cv _).2 (hC k), (D.below k ka kb).1⟩)
  · have L := (act3_jump h).1
    have e2 : viewAt (fl (s j) p a') (fl (s j) p b') (fl (s j) p j) (InnerPoint.allOthers (fl (s j) p) col j) = Revised.viewIn (fun i => Program.flip (s j) (p i)) a' b' col j := viewAt_all _ _ _ _
    rw [hv, e2, hch j] at L
    exact hab ((Codes.sameEnds_iff (ThreeWaiting.pl_world hm R.diam hp tw) (hs j) ja0 jb0).1 L.1.2.1)

/-- **The states from the first full circle on**: all on the circle, with ends of two colours or with one colour only; or a state of `FiveLemma5.Kp`; or the end phase `ThreeInside.Phase`. -/
def SevenEndsLandingsAfter (col : Fin n → Fin m) (a b : Fin n) (p : Config n) : Prop :=
  ((∀ i, OnCirc (p a) (p b) (p i)) ∧ (col a ≠ col b ∨ ¬ TwoColours col)) ∨ (∃ R : View m, FiveLed.Nums R col a b ∧ Kp R col a b p) ∨ ∃ (c d : Fin n) (R : View m), Fix R col c d ∧ Phase R col c d p

/-- In these states everybody is in the disc. -/
theorem sevenEndsLandings_afterDisc (hp : Function.Injective p) (H : Pair (-1) p a b) (A : SevenEndsLandingsAfter col a b p) (i : Fin n) : InDisc (p a) (p b) (p i) := by
  rcases A with ⟨h, -⟩ | ⟨R, M, K⟩ | ⟨c, d, R, F, I⟩
  · exact le_of_eq (h i)
  · have D : Diam p a b := by
      cases K with
      | none H hG hn => exact H.diam
      | dive β r C I old => exact (C.sit_of I hp).diam
      | stage S hP => exact S.ring.diam
      | lead L h => exact L.ring.diam
    exact disc_all D i
  · have e := (FiveLoudLosses.fiveLoudLosses_diam H I.diam).1
    have : c = a ∧ d = b := by
      rcases e with e | ⟨e1, e2⟩
      · exact e
      · have := I.diam.left; rw [e1, e2] at this; exact absurd (fiveQuiet_lt H) (not_lt.2 this.le)
    rw [← this.1, ← this.2]; exact disc_all I.diam i

/-- **A round keeps these states**, as long as the ends rest. -/
theorem sevenEndsLandings_afterNext (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (hq : q = step5 χ n m col τ s p) (J : Function.Injective q)
    (e0 : q a = p a) (e1 : q b = p b) (A : SevenEndsLandingsAfter col a b p) : SevenEndsLandingsAfter col a b q := by
  have ph : ∀ {c d : Fin n} {R : View m}, Fix R col c d → Phase R col c d p → SevenEndsLandingsAfter col a b q := fun {c d R} F I =>
    Or.inr (Or.inr ⟨c, d, R, F, by rw [hq, phase_step5 χ F I τ hs]; exact (I.step F τ hs).1⟩)
  rcases A with ⟨h, h'⟩ | ⟨R, M, K⟩ | ⟨c, d, R, F, I⟩
  · by_cases two : TwoColours col
    · have hab := h'.resolve_right (not_not.2 two)
      refine Or.inl ⟨fun i => ?_, h'⟩
      rw [e0, e1]
      by_cases ia : i = a
      · rw [ia, e0]; exact h a
      by_cases ib : i = b
      · rw [ib, e1]; exact h b
      rw [hq]; exact sevenEndsLandings_split tw hp hs H h hab (fiveQuiet_inner.2 ⟨ia, ib⟩)
    · have e : q = p := by rw [hq]; exact (oneColour_step5 (χ := χ) n m col p tw two hp (sevenEndsLandings_ring H h).circle).2 τ s hs
      rw [e]; exact Or.inl ⟨h, h'⟩
  · rcases kp_step M hχ K hp J hs hq with L | L | K'
    · obtain ⟨c, d, R', F, I⟩ := last_phase tw M.two hp L
      exact ph F I
    · exact Or.inr (Or.inr (last_phase tw M.two J L))
    · exact Or.inr (Or.inl ⟨R, M, K'⟩)
  · exact ph F I

/-- **A full circle with nobody between the ends at a rational multiple of `π`** is one of these states. -/
theorem sevenEndsLandings_afterStart (tw : Twice col) (hp : Function.Injective p) (H : Pair (-1) p a b) (hC : ∀ i, OnCirc (p a) (p b) (p i)) (ir : ∀ i ∈ fiveQuietInner a b, ¬ FiveSingleBlindRat (p a) (p b) (p i)) :
    SevenEndsLandingsAfter col a b p := by
  by_cases hab : col a = col b
  swap
  · exact Or.inl ⟨hC, Or.inl hab⟩
  by_cases two : TwoColours col
  swap
  · exact Or.inl ⟨hC, Or.inr two⟩
  have hm : 0 < m := (col a).pos
  have R := sevenEndsLandings_ring H hC
  obtain ⟨V, M⟩ := FiveUnled.exists_num R hp tw two hab
  have facts := fun i (hi : i ∈ body a b) => FiveUnled.irr_facts (n := n) hm (fiveQuiet_lt H) ⟨hC i, H.low i (mem_body.1 hi).1 (mem_body.1 hi).2⟩ (ir i (fiveQuiet_inner.2 (mem_body.1 hi)))
  refine Or.inr (Or.inl ⟨V, ⟨tw, two, M.fix.ends, M.fix.n_eq, M.fix.k_eq, M.rk⟩, .stage ⟨R, fun i ia ib => (facts i (mem_body.2 ⟨ia, ib⟩)).2.1, fun i hi => ?_, fun i hi _ hQ => ?_⟩ fun i hi _ => ?_⟩)
  · exact irr_side (n := n) hm (fiveQuiet_lt H) ⟨hC i, H.low i (mem_body.1 hi).1 (mem_body.1 hi).2⟩ (ir i (fiveQuiet_inner.2 (mem_body.1 hi)))
  · have e : (numV n m).code (pl m p a b i) = 0 := (facts i hi).2.2
    rw [e] at hQ; exact absurd hQ.1 (by norm_num)
  · refine pl_zero ?_
    rw [code_num (M.fix.n_eq.trans (numV_n a.pos hm).symm)]; exact (facts i hi).2.2

end After

/-! ## The runs from the starts of `SixGoalEndsThree` -/

section Runs

variable {m : ℕ} {χ : Choice} {M Y W X d : ℝ} {k : ℕ} {col : Fin 6 → Fin m} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {u T : ℕ} {q : Config 6} {s : Fin 6 → ℝ}

/-- **After the first round the state of the first phase holds**: only the right end was active, and it went far enough that `5` is strictly inside. -/
theorem sevenEndsLandings_first (hχ : Chooser χ) (tw : Twice col) (hs : ∀ i, s i = 1 ∨ s i = -1) (I : SixGoalEndsThreeInv M Y k W X) (hq : q = sevenEndsRuleStep χ 6 m col {1} s (sixGoalEndsThreeA M Y W X)) :
    SevenEndsLandingsSit M Y W X √(X * (W - X)) q := by
  obtain ⟨-, rest, wide, -, Q, J, all⟩ := sevenEndsRule_first hχ tw hs I hq
  have N := I.numA
  have H := sixGoalEndsThree_pair N
  have hp := sixGoalEndsThree_inj N
  have see := sixGoalEndsThree_seesOne N (sevenEndsRule_up I) 5 (by decide)
  have five := sevenEndsRule_five N
  have B := I.big
  have X2 := I.X2
  obtain ⟨dp1, dp2, dp3⟩ := I.depth
  obtain ⟨-, h2, -⟩ := sixGoalEndsThree_depthThree I.M7 I.X1 I.X2 (by linarith [I.next] : 4 < sixGoalEndsThreeW M Y W)
  have e := sixGoalEndsThree_cfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  change Pair (-1) (sixGoalEndsThreeA M Y W X) 0 1 at H
  change Function.Injective (sixGoalEndsThreeA M Y W X) at hp
  change SeesOpaque (sixGoalEndsThreeA M Y W X) 1 5 at see
  change sevenEndsRuleOut (sixGoalEndsThreeA M Y W X) 0 1 = {5} at five
  unfold sixGoalEndsThreeA at *
  generalize sixGoalEndsThreeCfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X)) = p at *
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := e
  have Y3 := I.Y3
  have far : M ^ 2 * Y + Y < q 1 0 := by
    obtain ⟨-, o5⟩ := Finset.mem_filter.1 (show (5 : Fin 6) ∈ sevenEndsRuleOut p 0 1 by rw [five]; simp)
    have nc : ¬ Cap (p 1) (p 0) (p 5) := fun h => o5 ((inDisc_iff (fiveQuiet_lt H)).2 (by unfold Cap at h; rw [H.lev] at h; linarith))
    rcases sevenEndsRule_end (χ := χ) (col := col) (τ := {1}) hp (fiveSettledRun_right H) hs with ⟨-, h⟩ | ⟨-, -, -, h2, R, R0, h3, h4⟩
    · exact absurd (h rfl 5 (by decide) (by decide) see) nc
    · have h5 := h4 5 (by decide) (by decide) see
      rw [y0, y1, a0, a1, sub_zero, sub_zero, abs_of_pos (by linarith)] at h5
      rw [← hq] at h3
      rw [b0] at h2
      have h6 : M ^ 2 * Y * Y ≤ R * Y := by linarith
      have h7 := le_of_mul_le_mul_right h6 (by linarith)
      linarith [I.YW]
  have r0 := rest 0 (by decide)
  have r2 := rest 2 (by decide)
  have r3 := rest 3 (by decide)
  have r4 := rest 4 (by decide)
  have r5 := rest 5 (by decide)
  have X1 := I.X1
  refine ⟨⟨I.M7, Y3, I.YW, B, X1, X2, dp1, dp2, dp3, wide, by linarith [I.W10], far⟩, Q, J, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
  · rw [r0, a0]
  · rw [r0, a1]
  · rw [r2, r3, q0, l0]; exact X1
  · rw [r2, r4, q0, k0]; exact X1
  · rw [r3, r5, l0, y0]; linarith
  · rw [r4, r5, k0, y0]; linarith
  · rw [r2, q0]; norm_num
  · rw [r2]; exact ⟨q0, q1⟩
  · rw [r4]; exact ⟨k0, k1⟩
  · rw [r5]; exact ⟨y0, y1⟩
  · rw [r3]; exact ⟨l0, by rw [l1]; linarith⟩

/-- **From a state of the first phase on, for every choice, schedule and frames, everybody stays in the disc and the ends rest**, as long as no end goes in. -/
theorem sevenEndsLandings_inside (hχ : Chooser χ) (tw : Twice col) (S : SevenEndsLandingsSit M Y W X d (c u)) (F : SevenEndsRuleFollows χ col σ c u T) (D : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) :
    ∀ r, u ≤ r → r ≤ T → (∀ z ∈ fiveQuietInner (0 : Fin 6) 1, InDisc (c r 0) (c r 1) (c r z)) ∧ c r 0 = c u 0 ∧ c r 1 = c u 1 := by
  suffices key : ∀ r, u ≤ r → r ≤ T → (SevenEndsLandingsSit M Y W X d (c r) ∨ (Pair (-1) (c r) 0 1 ∧ Function.Injective (c r) ∧ SevenEndsLandingsAfter col 0 1 (c r))) ∧ c r 0 = c u 0 ∧ c r 1 = c u 1 by
    intro r h1 h2
    obtain ⟨h | ⟨H, J, A⟩, h3⟩ := key r h1 h2
    · exact ⟨h.disc, h3⟩
    · exact ⟨fun z _ => sevenEndsLandings_afterDisc J H A z, h3⟩
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact fun _ => ⟨Or.inl S, rfl, rfl⟩
  | succ r hr ih =>
    intro hT
    obtain ⟨G, g0, g1⟩ := ih (by omega)
    obtain ⟨s, hs, e⟩ := F r hr (by omega)
    have Dr := D r hr (by omega)
    have go : Pair (-1) (c r) 0 1 → Function.Injective (c r) → SevenEndsLandingsAfter col 0 1 (c r) →
        (SevenEndsLandingsSit M Y W X d (c (r + 1)) ∨ (Pair (-1) (c (r + 1)) 0 1 ∧ Function.Injective (c (r + 1)) ∧ SevenEndsLandingsAfter col 0 1 (c (r + 1)))) ∧ c (r + 1) 0 = c u 0 ∧ c (r + 1) 1 = c u 1 := fun H J A => by
      obtain ⟨Q, J', e0, e1, e'⟩ := sevenEndsLandings_same hχ tw J hs H e Dr fun z _ => sevenEndsLandings_afterDisc J H A z
      exact ⟨Or.inr ⟨Q, J', sevenEndsLandings_afterNext hχ tw J hs H e' J' e0 e1 A⟩, e0.trans g0, e1.trans g1⟩
    rcases G with G | ⟨H, J, A⟩
    · by_cases C : Circle (c r)
      · have hC := (sevenEndsLandings_circle G.pair C).2
        exact go G.pair G.inj (sevenEndsLandings_afterStart tw G.inj G.pair hC fun i hi => G.irr (fiveQuiet_inner.1 hi).1 (fiveQuiet_inner.1 hi).2 (hC i))
      · obtain ⟨-, -, e0, e1, -⟩ := sevenEndsLandings_same hχ tw G.inj hs G.pair e Dr G.disc
        exact ⟨Or.inl (G.next hχ tw hs C e), e0.trans g0, e1.trans g1⟩
    · exact go H J A

/-- **Nobody lands outside**: the starts of `SixGoalEndsThree`, only the right end active in round `0`, ANY schedule after it, every choice and all frames, in every window in which no end goes in. -/
theorem sevenEndsLandings_noExit (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (s0 : σ 0 = {1}) (F : SevenEndsRuleFollows χ col σ c 0 T)
    (D : ∀ r, r < T → ¬ Departure (c r) (c (r + 1))) : SixGoalEndsExitNoExit c 0 1 0 T := by
  intro r _ hr z hz mz
  obtain ⟨s, hs, e⟩ := F 0 le_rfl (by omega)
  rw [c0, s0] at e
  have S := sevenEndsLandings_first hχ tw hs I e
  exact (sevenEndsLandings_inside (u := 0 + 1) hχ tw S (fun r h1 h2 => F r (Nat.zero_le _) h2) (fun r _ h2 => D r h2) (r + 1) (by omega) hr).1 z hz

/-- **The absolute bound**: in such a window an end moves in at most one round, and this is round `0`. -/
theorem sevenEndsLandings_busy (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (s0 : σ 0 = {1}) (F : SevenEndsRuleFollows χ col σ c 0 T)
    (D : ∀ r, r < T → ¬ Departure (c r) (c (r + 1))) : (sevenEndsRuleBusy c 0 T).card ≤ 1 ∧ sevenEndsRuleBusy c 0 T ⊆ {0} := by
  have h := sevenEndsRule_starts hχ tw I c0 F D
  rw [sevenEndsRule_noLand (sevenEndsLandings_noExit hχ tw I c0 s0 F D)] at h
  refine ⟨h, fun r hr => ?_⟩
  obtain ⟨hr, mv⟩ := Finset.mem_filter.1 hr
  have rT := (Finset.mem_Ico.1 hr).2
  by_contra r0
  rw [Finset.mem_singleton] at r0
  obtain ⟨s, hs, e⟩ := F 0 le_rfl (by omega)
  rw [c0, s0] at e
  have S := sevenEndsLandings_first hχ tw hs I e
  have In := sevenEndsLandings_inside (u := 0 + 1) hχ tw S (fun r h1 h2 => F r (Nat.zero_le _) h2) (fun r _ h2 => D r h2)
  have H := (sevenEndsRule_count (a := 0) (b := 1) hχ tw (by rw [c0]; exact sixGoalEndsThree_inj I.numA) (by rw [c0]; exact sixGoalEndsThree_pair I.numA) (Nat.zero_le r) (fun t h1 h2 => F t h1 (by omega)) fun t _ h2 => D t (by omega)).1
  have g1 := In r (by omega) rT.le
  have g2 := In (r + 1) (by omega) rT
  rcases (sixGoalEndsMove_who H).1 mv with h | h
  · exact h (g2.2.1.trans g1.2.1.symm)
  · exact h (g2.2.2.trans g1.2.2.symm)

/-- **The schedule of `SixGoalEndsThree`, item (2) of the brief**: for every choice nobody lands outside while no end goes in, and an end moves in at most one round. -/
theorem sevenEndsLandings_sched (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col sixGoalEndsThreeSched c 0 T)
    (D : ∀ r, r < T → ¬ Departure (c r) (c (r + 1))) : SixGoalEndsExitNoExit c 0 1 0 T ∧ (sevenEndsRuleBusy c 0 T).card ≤ 1 :=
  ⟨sevenEndsLandings_noExit hχ tw I c0 (sixGoalEndsThree_even 0) F D, (sevenEndsLandings_busy hχ tw I c0 (sixGoalEndsThree_even 0) F D).1⟩

/-- **Before the first full circle nothing about the ends has to be assumed**: nobody lands outside, no end goes in, and round `0` is the only one in which an end moves. -/
theorem sevenEndsLandings_early (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (s0 : σ 0 = {1}) (T0 : 0 < T) (F : SevenEndsRuleFollows χ col σ c 0 T)
    (nC : ∀ r, 0 < r → r < T → ¬ Circle (c r)) : SixGoalEndsExitNoExit c 0 1 0 T ∧ sevenEndsRuleBusy c 0 T = {0} ∧ ∀ r, r < T → ¬ Departure (c r) (c (r + 1)) := by
  have S : ∀ r, 1 ≤ r → r ≤ T → SevenEndsLandingsSit M Y W X √(X * (W - X)) (c r) := fun r h1 => by
    induction r, h1 using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨s, hs, e⟩ := F 0 le_rfl T0
      rw [c0, s0] at e
      exact sevenEndsLandings_first hχ tw hs I e
    | succ r h1 ih =>
      intro h2
      obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
      exact (ih (by omega)).next hχ tw hs (nC r (by omega) (by omega)) e
  have L : SixGoalEndsExitNoExit c 0 1 0 T := fun r _ hr z hz _ => (S (r + 1) (by omega) hr).disc z hz
  exact ⟨L, sevenEndsRule_once hχ tw I c0 s0 T0 F L nC⟩

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.SevenEndsLandings
