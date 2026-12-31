module

public import MobilityMatters.Survey.Separation.Opaque.SevenEndsOthers

/-!
# From the starts of `SixGoalEndsThree`, with the changed rule for the ends: a full circle within six epochs, and no end goes in before it

Row of [Pyati2026Separation] Theorem 1 (p. 23), separation/v-opaque; continues `SevenEndsOthers` (hub task #7903), whose statements hold only while no end goes in.  Here this hypothesis is proved up to the first full circle, and that a full circle is
reached.  It is about OUR changed program `sevenEndsRuleStep`, neither `step5` nor the algorithm as printed.  No rule is edited.  No survey row is booked.

`Chooser χ`: the numbers chosen are in `(0, 1)` and have the wanted property if some such numbers have it.  `Twice col`: every colour is on two robots.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others strictly lower.
"The circle" is the one over the segment of the ends.  `Circle p`: all robots are on it.  `Departure p q`: an end goes inside.  `SevenEndsRuleFollows χ col σ c 0 T`: `c` follows the changed program in the rounds before `T`, with frames of sign `1` or `-1`.
`EpochsBetween σ 6 0 T`: the rounds before `T` contain six epochs, one after the other.  `SixGoalEndsThreeInv M Y k W X`: the numbers of the starts `sixGoalEndsThreeA M Y W X`: the ends at `(0,0)`, `(W,0)`, then `2` at `(1,-M)`, `3` and `4` in the column
`X ≤ 2`, `4` on the circle, `5` at `(Y,-MY)`, outside.  The ROOM of a place `x` for the ends `(a,0)`, `(b,0)` is `(x₀ - a)(b - x₀) - x₁²` (`fiveAfterBothIn (-1) p 0 1`): `0` on the circle, positive strictly inside.

## The proof

* **No end goes in before an end has moved** (`SevenEndsWindowFst.stays`).  An end that goes in sees only robots of the circle.  As `5` is outside, a robot of the circle hides `5` from it (`fiveDepartureCount_hidden`).  But `2`, `3`, `4` are too far left to
  hide `5` from the right end, and no place of the first circle there is on the line through `(0,0)` and `5` (`sevenEndsOthers_slope`).
* **The first epoch.**  The right end always sees `5` (`SevenEndsWindowFst.sees`), which is outside; so it goes out when it is active, if no end has moved before.
* **After that** no end moves before the first full circle.  What is left to do (`sevenEndsWindowLeft`): the robots strictly inside, and one more while `3` is inside in the column of `4`; at most `5`.  Every move lowers this number: a robot goes from inside
  to the circle, or `3` leaves the column of `4`.  No round raises it.
* **Somebody inside moves whenever it is active** (`SevenEndsWindowSnd.goes`), if the circle is not full.  A robot inside that sees both ends and rests has a legal view (`sevenEndsWindow_view`): so it sees nobody of the circle but the ends, because these are at no
  rational place, and it and the robots it sees have the rooms `(1 - (j/k)²) R²`, `1 ≤ j < k ≤ 6`, `R` the radius.
  - If only `5` is inside it sees everybody, also those of the circle.
  - Else the highest of `2`, `3`, `4` inside sees both ends.  If the left end has not moved, it is too near to the column of this end for a legal view (`sixGoalEndsExit_legal`).
  - If the left end has moved, `2`, `3`, `4` are so close to one another that equal circles `j / k` are forced (`sevenEndsWindow_near`).  If one of them, `w`, is on the circle, then `l` hides it from `z`, and `z` hides an end `e` from `l`; equal room gives
    `w = z + l - e` (`sevenEndsWindow_mirror`), a wrong column.  If none is, `2` and `4` are on the FIRST circle, and they have equal room or are in line with an end.  Equal room puts the middle of the new circle under that of the first one, and the radius of
    `2` is below `1 / 6` (`sevenEndsWindow_arcs`); the line is excluded by `sevenEndsWindow_line`.
  This needs that `2` is not at `(1,-M)` once the left end has moved: there it hides `5` from the left end, which goes out only because of `5` (`SevenEndsWindowSnd.left`).

## Status

All names start with `sevenEndsWindow` or `SevenEndsWindow`.  PROVED means: a complete Lean proof with the axioms `propext`, `Classical.choice`, `Quot.sound` only.

"The runs" below: `Chooser χ`, `Twice col`, `SixGoalEndsThreeInv M Y k W X`, `c 0 = sixGoalEndsThreeA M Y W X`, `SevenEndsRuleFollows χ col σ c 0 T`.  Nothing on `Departure` is assumed anywhere.  "Signs": every frame has sign `1` or `-1`.
"Fst" is `SevenEndsOthersFst M Y W X d p` (no end has moved), "Snd" is `SevenEndsWindowSnd M Y W X d p` (an end has moved).  "Three": the robot is `2`, `3` or `4`.

| Statement | Name | Status, hypotheses |
|---|---|---|
| **item (1), ANY schedule: no end goes in before the first full circle, nor in the round that starts from it** | `sevenEndsWindow_noDeparture` | PROVED; the runs, `r < T`, no full circle before time `r` |
| **item (3): a full circle within six epochs; no `Departure` before it, and the state at its first time** | `sevenEndsWindow_reach` | PROVED; the runs, `EpochsBetween σ 6 0 T` |
| **every fair schedule: a full circle comes, no end goes in before it, and an end moves in exactly one round before it** | `sevenEndsWindow_fair` | PROVED; the runs for every `T`, `IsSSync σ` |
| up to the first full circle an end moves in exactly one round | `sevenEndsWindow_once` | PROVED; the runs with `T = r`, `Circle (c r)`, no full circle before `r` |
| the state at every time up to the first full circle | `sevenEndsWindow_states` | PROVED; `Chooser χ`, `Twice col`, Fst at time `0`, `SevenEndsRuleFollows`, `r ≤ T`, no full circle before `r` |
| an epoch lowers what is left | `sevenEndsWindow_epoch` | PROVED; `Chooser χ`, `Twice col`, `SevenEndsRuleFollows`, no full circle up to `T`, Snd at `t`, an epoch from `t` to `u ≤ T` |
| no end goes in, one round | `SevenEndsWindowFst.stays` | PROVED; Fst, `Chooser χ`, signs, a round of the changed program |
| the same state or Snd after it, and Snd if the right end is active | `SevenEndsWindowFst.next` | PROVED; as `.stays`, and `Twice col` |
| the right end sees `5`; only `5` is outside; no full circle | `SevenEndsWindowFst.sees`, `.only`, `.noCircle` | PROVED; Fst; `.only`: the robot is no end |
| the state after an end has moved; `2`, `3` or `4`; what is left | `SevenEndsWindowSnd`; `SevenEndsWindowThree`; `sevenEndsWindowIn`, `sevenEndsWindowLeft` | DEFINED |
| **somebody inside moves whenever it is active** | `SevenEndsWindowSnd.goes` | PROVED; Snd, `Chooser χ`, not `Circle p`; then for every set of active robots with it and all signs |
| one round: Snd stays, no `Departure`, it is a round of `step5`, what is left does not grow, and drops if somebody moves | `SevenEndsWindowSnd.next` | PROVED; Snd, `Chooser χ`, `Twice col`, signs, not `Circle p`, a round of the changed program |
| no end goes in in a round from the full circle | `SevenEndsWindowSnd.still` | PROVED; Snd, signs, `Circle p`, a round of the changed program |
| at most `5` is left; with `0` left it is a full circle | `SevenEndsWindowSnd.most`; `.circle` | PROVED; Snd; `.circle`: `sevenEndsWindowLeft p = 0` |
| **any number `n` of robots: what a robot inside sees that is active, sees both ends and rests** | `sevenEndsWindow_view` | PROVED; `Chooser χ`, distinct places, a `Pair (-1)`, signs, the robot is active, no end, in the disc, not on the circle, sees both ends, rests; nobody between the ends is at a rational place of the circle |
| the same for our states: the view is legal | `SevenEndsWindowSnd.Legal`; `.legal` | DEFINED; PROVED: Snd, `Chooser χ`, signs, the robot is active, no end, has positive room, sees both ends, rests |
| the room of a robot with a legal view; robots in sight have equal room | `SevenEndsWindowSnd.Legal.small`; `.equal` | PROVED; `Legal p z`; `.equal`: also Snd, positive room of `z`, both robots Three and different, in sight |
| no robot of Three is on the circle | `SevenEndsWindowSnd.noneOn` | PROVED; Snd, robots of Three inside that see both ends have `Legal` views, `p 0 0 ≤ -(3 * W)`, one of Three is inside |
| a hidden robot has equal room, or is in line with an end | `SevenEndsWindowSnd.chain` | PROVED; Snd, the same on `Legal` views, two different robots of Three inside, the first sees both ends and not the second |
| the highest of Three inside sees both ends | `SevenEndsWindowSnd.top` | PROVED; Snd, one of Three is inside |
| who hides an end; who hides one of Three from another; the view back | `SevenEndsWindowSnd.hideEnd`; `.hide`; `.seesBack` | PROVED; Snd; `.hideEnd`: a robot of Three inside does not see this end; `.hide`: two different ones, not in sight; `.seesBack`: all three different, one between the others |
| places of Three inside; strictly between is strictly inside | `SevenEndsWindowSnd.high`; `.between` | PROVED; Snd; `.high`: the robot is of Three, with positive room; `.between`: two different robots, a third one between them |
| the room: formula, of the ends, on the circle, not negative | `SevenEndsWindowSnd.room`, `.roomEnds`, `.on`, `.pos` | PROVED; Snd |
| a robot between two others hides them; an end that goes out sees somebody outside | `sevenEndsWindow_hides`; `sevenEndsWindow_out` | PROVED, any number of robots; `_hides`: the robot is another one; `_out`: distinct places, a `Pair`, signs, a round of the changed program, this end goes out |
| Three: no ends and not `5`; are between the ends; which robots; no fourth one | `SevenEndsWindowThree.ne`, `.mem`; `sevenEndsWindow_three`, `sevenEndsWindow_third` | PROVED; a robot of Three; `_three`: it is not `0`, `1`, `5`; `_third`: three different ones and one that is not the last two |
| membership in `sevenEndsWindowIn` | `sevenEndsWindow_in` | PROVED; none |
| numbers: units of the radius; two circles `i / k`; close robots; two places of the first circle; a line; a chord; a place between | `sevenEndsWindow_unit`; `_ring`; `_far`, `_near`; `_arcs`; `_line`; `_mirror`; `_mid` | PROVED; the bounds and equations written in each statement |

No computation was run for this file.

## What is not covered

* **Item (2): the window after an end has gone in**: how many Departures a run has, and what follows the first full circle.  Proved is only that no end goes in up to and in the round from the first full circle.  That an end goes in at all, when, and what
  follows is OPEN.
* **`Goal3`**: that it is reached, or a bound on its epochs, is OPEN for the changed program.  That the full circle lasts, and for how long, is not stated.
* That six epochs are best possible: not claimed.
* Schedules that are not fair have only the statements with `T` (`_noDeparture`, `_states`); a full circle need not come for them.
* Other starts than those of `SixGoalEndsThree`, and other numbers of robots.
* The correctness of the changed program and Theorem 1 for it.  The other open points of `SevenEndsRule` (versions of `Widenings5` and `FiveCircleFlagGoal` for the changed program, the failure of the rule "wait", whether `4` in `sevenEndsRule_six` is best possible) are not touched.
  For `step5` itself `Widenings5 k` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`), and for one `χ` with `Chooser χ` every `FiveCircleFlagGoal χ 6 K` fails (`sixGoalEndsThree_goal`); other single choices are not refuted.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23), the stages of its proof (pp. 17-23), Lemma 3 (pp. 18-19): the robots reach the semicircle; p. 3 for the frames; arXiv 2510.22434.  Both programs and the runs are ours.
Library: `SevenEndsOthers` (the two kinds of states, `_step`, `SevenEndsOthersSnd.next`, `.does`, `.kinds`, `_busy`), `SevenEndsLandings` (`_same`, `_circle`), `SevenEndsRule` (`_round`, `_end`, `_rest`), `SixGoalEndsExit` (`sixGoalEndsExit_legal`, the pattern of
`sevenEndsWindow_view`), `FiveWaiting` (`loose5_iff`), `FourStates` (`rat_of_idx`), `FiveDepartureCount` (`_hidden`, `_circle`), `FiveQuiet` (`fiveQuiet_hider`), `FivePairRounds` (`fivePairRounds_heirs`), `FiveDepartureBound` (`fiveDepartureBound_ratHeir`).
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SevenEndsWindow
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

open MobilityMatters.Survey.Separation.Opaque.SevenEndsOthers
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound (fiveDepartureBound_ratHeir)
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Loo Base bend_onC)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff)
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun (fiveEndlessRun_circ_flip fiveEndlessRun_circ_swap)

noncomputable section

open Classical

/-! ## A robot inside that rests has a legal view -/

section View

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b z : Fin n}

/-- The place `Y` at distance `√r` from the middle, in units of the radius. -/
theorem sevenEndsWindow_unit {A B Y : P} {r : ℝ} (h : A 0 < B 0) (e : (Program.unit A B Y).1 ^ 2 + (Program.unit A B Y).2 ^ 2 = r) :
    (Y 0 - A 0) * (B 0 - Y 0) - (Y 1 - A 1) ^ 2 = (1 - r) * ((B 0 - A 0) / 2) ^ 2 := by
  have hR : radius A B = (B 0 - A 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have h0 : B 0 - A 0 ≠ 0 := (sub_pos.2 h).ne'
  have e' : (Y 0 - (A 0 + B 0) / 2) ^ 2 + (Y 1 - A 1) ^ 2 = r * ((B 0 - A 0) / 2) ^ 2 := by
    rw [← e]
    unfold Program.unit midX
    simp only
    rw [hR]
    field_simp
  linear_combination -e'

/-- **What a robot strictly inside sees if it is active, sees both ends and rests**, for every number `n` of robots, if nobody is at a rational place of the circle: its view is legal, so it sees NOBODY of the circle but the ends, and it and all robots
that it sees are on the concentric circles of `j / k` of the radius, `1 ≤ j < k ≤ n`, with one `k`. -/
theorem sevenEndsWindow_view (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : z ∈ τ) (hz : z ∈ fiveQuietInner a b)
    (sa : SeesOpaque p z a) (sb : SeesOpaque p z b) (hD : InDisc (p a) (p b) (p z)) (hC : ¬ OnCirc (p a) (p b) (p z))
    (irr : ∀ u ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p u) → ¬ FiveSingleBlindRat (p a) (p b) (p u)) (hr : step5 χ n m col τ s p z = p z) :
    ∃ k : ℕ, k ≤ n ∧ (∃ j : ℕ, 1 ≤ j ∧ j < k ∧ fiveAfterBothIn (-1) p a b (p z) = (1 - ((j : ℝ) / k) ^ 2) * ((p b 0 - p a 0) / 2) ^ 2) ∧
      ∀ u ∈ fiveQuietInner a b, u ≠ z → SeesOpaque p z u → ¬ OnCirc (p a) (p b) (p u) ∧ ∃ i : ℕ, 1 ≤ i ∧ i < k ∧ fiveAfterBothIn (-1) p a b (p u) = (1 - ((i : ℝ) / k) ^ 2) * ((p b 0 - p a 0) / 2) ^ 2 := by
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hz
  have hm : 0 < m := (col z).pos
  have e1 : step5 χ n m col τ s p z = Program.flip (s z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)) := by
    rw [← dest5 (hs z)]; exact ite_eq_left hσ
  have hx : rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) = fl (s z) p z := by
    rw [← Program.flip_flip (hs z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)), ← e1, hr]
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs z)
  have hq := fl_inj (hs z) hp
  have inn : ∀ k ∈ fiveQuietInner a b, k ≠ a' ∧ k ≠ b' := fun k hk => by
    obtain ⟨ka, kb⟩ := fiveQuiet_inner.1 hk
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
    · exact ⟨kb, ka⟩
    · exact ⟨ka, kb⟩
  obtain ⟨ja, jb⟩ := inn z hz
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip (hs z) p z i
  have sa' : SeesOpaque p z a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb' : SeesOpaque p z b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have k0 : ∀ i, fl (s z) p i = Program.flip (s z) (p i) := fun i => rfl
  have lev := H.lev.symm
  have cv : ∀ y', OnCirc (fl (s z) p a') (fl (s z) p b') (Program.flip (s z) y') ↔ OnCirc (p a) (p b) y' := fun y' => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs z)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap lev.symm
  have dv : ∀ y', InDisc (fl (s z) p a') (fl (s z) p b') (Program.flip (s z) y') ↔ InDisc (p a) (p b) y' := fun y' => by
    rw [k0, k0, fiveQuiet_disc_flip (hs z)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_disc_swap lev.symm
  have rv : ∀ y', FiveSingleBlindRat (fl (s z) p a') (fl (s z) p b') (Program.flip (s z) y') ↔ FiveSingleBlindRat (p a) (p b) y' := fun y' => by
    rw [k0, k0, fiveQuiet_rat_flip (hs z)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_rat_swap lev.symm
  have pw : ∀ (y : P) (r : ℝ), (Program.unit (fl (s z) p a') (fl (s z) p b') (Program.flip (s z) y)).1 ^ 2 + (Program.unit (fl (s z) p a') (fl (s z) p b') (Program.flip (s z) y)).2 ^ 2 = r →
      fiveAfterBothIn (-1) p a b y = (1 - r) * ((p b 0 - p a 0) / 2) ^ 2 := fun y r h => by
    have h := sevenEndsWindow_unit B.lt h
    simp only [k0, flip_zero', flip_one'] at h
    unfold fiveAfterBothIn
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at h <;> rcases hs z with h3 | h3 <;> rw [h3] at h <;> (try rw [← lev] at h) <;> linear_combination h
  have nC : ¬ OnCirc (fl (s z) p a') (fl (s z) p b') (fl (s z) p z) := fun h => hC ((cv _).1 h)
  obtain ⟨-, -, L⟩ := (loose5_iff (col := col) B hq low hχ ⟨ja, jb, low z ja jb, nC⟩ ((sv a').2 sa') ((sv b').2 sb') ((dv _).2 hD)).1 hx
  obtain ⟨D, hDef⟩ : ∃ D, D = viewAt (fl (s z) p a') (fl (s z) p b') (fl (s z) p z) (globalView col (fl (s z) p) z) := ⟨_, rfl⟩
  have kn : (chart D).k ≤ n := by
    rw [chart_k, hDef]
    refine Finset.card_image_le.trans (Finset.card_image_le.trans (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)))
    simp
  unfold LegalAt at L
  rw [← hDef] at L
  have eme : (chart D).me = Program.unit (fl (s z) p a') (fl (s z) p b') (fl (s z) p z) := by
    rw [hDef]; exact ite_eq_right fun h => nC ((unit_onC B.lt).1 h.1)
  have nO : ¬ OnC (chart D).me := fun h => nC ((unit_onC B.lt).1 (by rw [← eme]; exact h))
  have noArc : ∀ o, o ∉ (chart D).arcs := fun o ho => by
    have h := L.2.2.2
    rw [ite_eq_left (Or.inr ⟨o, ho⟩)] at h
    exact nO h.2.1
  refine ⟨(chart D).k, kn, ?_, fun u hu uz su => ?_⟩
  · have me := L.2.1
    unfold Revised.View.MeOK at me
    rcases me with h | ⟨h, -⟩ | ⟨-, j, j1, jk, h⟩
    · exact absurd h.1 nO
    · exact absurd h nO
    · rw [eme] at h
      exact ⟨j, j1, jk, pw _ _ h⟩
  obtain ⟨ua, ub⟩ := inn u hu
  have lu := low u ua ub
  have seen : (cp D (fl (s z) p a') (fl (s z) p b') (fl (s z) p u), col u) ∈ (chart D).seen := by
    refine Finset.mem_image.2 ⟨(Program.unit (fl (s z) p a') (fl (s z) p b') (fl (s z) p u), col u), ?_, rfl⟩
    rw [hDef]
    exact Finset.mem_image.2 ⟨(fl (s z) p u, col u), Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, uz, (sv u).2 su⟩, rfl⟩, rfl⟩
  have oth : (cp D (fl (s z) p a') (fl (s z) p b') (fl (s z) p u), col u) ∈ (chart D).others := by
    obtain ⟨c1, c2⟩ := cp_ends (D := D) B.level B.lt
    exact Finset.mem_filter.2 ⟨seen, fun h => ua (cp_index hm hq B.lt (h.trans c1.symm)), fun h => ub (cp_index hm hq B.lt (h.trans c2.symm))⟩
  have rest : (cp D (fl (s z) p a') (fl (s z) p b') (fl (s z) p u), col u) ∈ (chart D).rest := Finset.mem_filter.2 ⟨oth, fun h => noArc _ (Finset.mem_filter.2 ⟨oth, h⟩)⟩
  have nn : (chart D).n = D.n := chart_n hm
  by_cases hO : OnCirc (p a) (p b) (p u)
  · exfalso
    have oc := (cp_low (D := D) hm B.lt ((cv _).2 hO) lu).1
    have i0 : 0 < (chart D).idx (cp D (fl (s z) p a') (fl (s z) p b') (fl (s z) p u)) := L.1.1.2.1 _ (Finset.mem_filter.2 ⟨rest, oc⟩)
    have oc' := oc
    rw [← cp_num nn] at i0 oc'
    exact irr u hu hO ((rv (p u)).1 (FourStates.rat_of_idx hm i0 oc'))
  · refine ⟨hO, ?_⟩
    have nu : ¬ OnC (Program.unit (fl (s z) p a') (fl (s z) p b') (fl (s z) p u)) := fun h => hO ((cv _).1 ((unit_onC B.lt).1 h))
    have ec : cp D (fl (s z) p a') (fl (s z) p b') (fl (s z) p u) = Program.unit (fl (s z) p a') (fl (s z) p b') (fl (s z) p u) := ite_eq_right fun h => nu h.1
    obtain ⟨h1, h2⟩ := L.1.2.2.2 _ (Finset.mem_filter.2 ⟨rest, by simp only [ec]; exact nu⟩)
    simp only [ec] at h2
    refine ⟨_, ?_, h1, pw _ _ h2⟩
    unfold Revised.View.rank
    split_ifs with h
    · unfold Revised.View.rank at h1
      rw [ite_eq_left h] at h1
      exact absurd h1 (lt_irrefl _)
    · omega

end View

/-! ## Numbers -/

section Numbers

variable {a b x y x' y' A A' W E : ℝ}

/-- Of two different circles `i / k`, `j / k` of the radius with `k ≤ 6`, the inner one has more room: by `1 / 36` of the square of the radius. -/
theorem sevenEndsWindow_ring {i j k : ℕ} (ij : i < j) (k0 : 0 < k) (k6 : k ≤ 6) : ((i : ℝ) / k) ^ 2 + 1 / 36 ≤ ((j : ℝ) / k) ^ 2 := by
  have k1 : (0 : ℝ) < k := by exact_mod_cast k0
  have k2 : (k : ℝ) ≤ 6 := by exact_mod_cast k6
  have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast ij
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : (1 : ℝ) / 36 ≤ 1 / k ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h2 : ((i : ℝ) ^ 2 + 1) / k ^ 2 ≤ (j : ℝ) ^ 2 / k ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  rw [div_pow, div_pow]
  rw [add_div] at h2
  linarith

/-- One half of `sevenEndsWindow_near`. -/
theorem sevenEndsWindow_far {i j k : ℕ} (a0 : a ≤ 0) (b0 : 0 ≤ b) (W0 : 490 ≤ W) (L : 4 * W ≤ b - a) (x1 : -(2 / 9) < x) (x2 : x < 13 / 2) (x1' : -(2 / 9) < x') (x2' : x' < 13 / 2)
    (hA : A ≤ 13 / 2 * W) (hA' : 0 ≤ A') (ij : i < j) (k0 : 0 < k) (k6 : k ≤ 6) (e : (x - a) * (b - x) - A = (1 - ((j : ℝ) / k) ^ 2) * ((b - a) / 2) ^ 2)
    (e' : (x' - a) * (b - x') - A' = (1 - ((i : ℝ) / k) ^ 2) * ((b - a) / 2) ^ 2) : False := by
  have h := mul_le_mul_of_nonneg_right (sevenEndsWindow_ring ij k0 k6) (sq_nonneg ((b - a) / 2))
  have h1 : (x' - x) * (a + b) ≤ 7 * (b - a) := by
    have k1 : |x' - x| ≤ 7 := abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : |a + b| ≤ b - a := abs_le.2 ⟨by linarith, by linarith⟩
    calc _ ≤ |(x' - x) * (a + b)| := le_abs_self _
      _ = |x' - x| * |a + b| := abs_mul _ _
      _ ≤ _ := mul_le_mul k1 k2 (abs_nonneg _) (by norm_num)
  have h2 : x ^ 2 ≤ 43 := by nlinarith
  have h3 : 1960 * (b - a) ≤ (b - a) ^ 2 := by nlinarith
  nlinarith [sq_nonneg x']

/-- **Robots so close to one another are on one of the concentric circles**, if they are on such circles at all. -/
theorem sevenEndsWindow_near {i j k : ℕ} (a0 : a ≤ 0) (b0 : 0 ≤ b) (W0 : 490 ≤ W) (L : 4 * W ≤ b - a) (x1 : -(2 / 9) < x) (x2 : x < 13 / 2) (x1' : -(2 / 9) < x') (x2' : x' < 13 / 2)
    (hA : 0 ≤ A ∧ A ≤ 13 / 2 * W) (hA' : 0 ≤ A' ∧ A' ≤ 13 / 2 * W) (k0 : 0 < k) (k6 : k ≤ 6) (e : (x - a) * (b - x) - A = (1 - ((j : ℝ) / k) ^ 2) * ((b - a) / 2) ^ 2)
    (e' : (x' - a) * (b - x') - A' = (1 - ((i : ℝ) / k) ^ 2) * ((b - a) / 2) ^ 2) : (x' - a) * (b - x') - A' = (x - a) * (b - x) - A := by
  rcases lt_trichotomy i j with h | h | h
  · exact (sevenEndsWindow_far a0 b0 W0 L x1 x2 x1' x2' hA.2 hA'.1 h k0 k6 e e').elim
  · rw [e, e', h]
  · exact (sevenEndsWindow_far a0 b0 W0 L x1' x2' x1 x2 hA'.2 hA.1 h k0 k6 e' e).elim

/-- Two places of the first circle with equal room in the disc over `a ≤ -3 W` and `b`: then the discs have one middle, and the places are too close to it. -/
theorem sevenEndsWindow_arcs (W0 : 490 ≤ W) (ha : a ≤ -(3 * W)) (ne : x ≠ x') (e : (x - a) * (b - x) - x * (W - x) = (x' - a) * (b - x') - x' * (W - x'))
    (r : (x - a) * (b - x) - x * (W - x) ≤ 35 / 36 * ((b - a) / 2) ^ 2) : False := by
  have h : (x - x') * (a + b - W) = 0 := by linear_combination e
  have hb : b = W - a := by have := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 ne); linarith
  rw [hb] at r
  nlinarith [mul_self_nonneg (a + 3 * W), mul_nonneg (by linarith : 0 ≤ -(3 * W) - a) (by linarith : (0 : ℝ) ≤ W)]

/-- Two places of the first circle near the left end are not in line with a place of level `0` that is far to the left or at least at the right end. -/
theorem sevenEndsWindow_line (W0 : 490 ≤ W) (hE : E ≤ -(3 * W) ∨ W ≤ E) (ne : x ≠ x') (x0 : 0 < x) (x1 : x < 10 / 3) (x0' : 0 < x') (x1' : x' < 10 / 3) (hy : y ^ 2 = x * (W - x)) (hy' : y' ^ 2 = x' * (W - x'))
    (h : (x - E) * y' = (x' - E) * y) : False := by
  have sq : ((x - E) * y') ^ 2 = ((x' - E) * y) ^ 2 := by rw [h]
  have k : (x' - x) * (E ^ 2 * (W - x - x') + 2 * E * (x * x') - W * (x * x')) = 0 := by
    linear_combination sq - (x - E) ^ 2 * hy' + (x' - E) ^ 2 * hy
  have k := (mul_eq_zero.1 k).resolve_left (sub_ne_zero.2 ne.symm)
  have q0 : 0 < x * x' := mul_pos x0 x0'
  have q1 : x * x' < 12 := by nlinarith
  have E2 : W ^ 2 ≤ E ^ 2 := by rcases hE with h | h <;> nlinarith
  have k1 : 480 * E ^ 2 ≤ E ^ 2 * (W - x - x') := by nlinarith [sq_nonneg E]
  have k2 : W * (x * x') ≤ 12 * W := by nlinarith
  have k3 : -(E ^ 2 + 144) ≤ 2 * E * (x * x') := by nlinarith [sq_nonneg (E + x * x')]
  nlinarith

/-- **The mirror place on a chord**: `l` is between `z` and `w`, `z` is between `l` and `e`; `e` and `w` are on the circle, and `z` and `l` have equal room.  Then `w` is as far from `z` as `e` is from `l`. -/
theorem sevenEndsWindow_mirror {e0 e1 w0 w1 z0 z1 l0 l1 t r : ℝ} (he : (e0 - a) * (b - e0) - e1 ^ 2 = 0) (hw : (w0 - a) * (b - w0) - w1 ^ 2 = 0) (pos : 0 < (l0 - a) * (b - l0) - l1 ^ 2)
    (eq : (z0 - a) * (b - z0) - z1 ^ 2 = (l0 - a) * (b - l0) - l1 ^ 2) (t0 : 0 < t) (t1 : t < 1) (r0 : 0 < r) (g0 : l0 = z0 + t * (w0 - z0)) (g1 : l1 = z1 + t * (w1 - z1))
    (h0 : z0 = l0 + r * (e0 - l0)) (h1 : z1 = l1 + r * (e1 - l1)) : w0 = z0 + l0 - e0 := by
  obtain ⟨F, hF⟩ : ∃ F, F = (l0 - a) * (b - l0) - l1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (e0 - l0) ^ 2 + (e1 - l1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = (w0 - z0) ^ 2 + (w1 - z1) ^ 2 := ⟨_, rfl⟩
  rw [← hF] at pos eq
  have e1' : r * (F - (1 - r) * N) = 0 := by
    have : (z0 - a) * (b - z0) - z1 ^ 2 = (1 - r) * F + r * ((e0 - a) * (b - e0) - e1 ^ 2) + r * (1 - r) * N := by rw [h0, h1, hF, hN]; ring
    rw [he, eq] at this; linear_combination this
  have e2' : t * (F - (1 - t) * N') = 0 := by
    have : (l0 - a) * (b - l0) - l1 ^ 2 = (1 - t) * ((z0 - a) * (b - z0) - z1 ^ 2) + t * ((w0 - a) * (b - w0) - w1 ^ 2) + t * (1 - t) * N' := by rw [g0, g1, hN']; ring
    rw [hw, eq, ← hF] at this; linear_combination this
  have e3 := (mul_eq_zero.1 e1').resolve_left r0.ne'
  have e4 := (mul_eq_zero.1 e2').resolve_left t0.ne'
  have d0 : r * (e0 - l0) = -(t * (w0 - z0)) := by linear_combination -h0 - g0
  have d1 : r * (e1 - l1) = -(t * (w1 - z1)) := by linear_combination -h1 - g1
  have e5 : r ^ 2 * N = t ^ 2 * N' := by
    rw [hN, hN']
    linear_combination (r * (e0 - l0) - t * (w0 - z0)) * d0 + (r * (e1 - l1) - t * (w1 - z1)) * d1
  have p' : 0 < N' := by
    by_contra h
    have : (1 - t) * N' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h)
    linarith
  have e6 : N' * ((t - r) * (t + r * (1 - t))) = 0 := by linear_combination -(r ^ 2 * (e3 - e4)) - (1 - r) * e5
  have e7 := (mul_eq_zero.1 ((mul_eq_zero.1 e6).resolve_left p'.ne')).resolve_right (by have := mul_pos r0 (sub_pos.2 t1); linarith)
  have tr : t = r := by linarith
  rw [tr] at d0
  have := mul_left_cancel₀ r0.ne' (d0.trans (by ring : -(r * (w0 - z0)) = r * -(w0 - z0)))
  linarith

/-- A place strictly between two different places of the disc has room. -/
theorem sevenEndsWindow_mid {z0 z1 u0 u1 l0 l1 t : ℝ} (hz : 0 ≤ (z0 - a) * (b - z0) - z1 ^ 2) (hu : 0 ≤ (u0 - a) * (b - u0) - u1 ^ 2) (ne : z0 ≠ u0 ∨ z1 ≠ u1) (t0 : 0 < t) (t1 : t < 1)
    (g0 : l0 = z0 + t * (u0 - z0)) (g1 : l1 = z1 + t * (u1 - z1)) : 0 < (l0 - a) * (b - l0) - l1 ^ 2 := by
  have e : (l0 - a) * (b - l0) - l1 ^ 2 = (1 - t) * ((z0 - a) * (b - z0) - z1 ^ 2) + t * ((u0 - a) * (b - u0) - u1 ^ 2) + t * (1 - t) * ((u0 - z0) ^ 2 + (u1 - z1) ^ 2) := by rw [g0, g1]; ring
  have N : 0 < (u0 - z0) ^ 2 + (u1 - z1) ^ 2 := by
    rcases ne with h | h
    · have := pow_pos (abs_pos.2 (sub_ne_zero.2 h.symm)) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (u1 - z1)]
    · have := pow_pos (abs_pos.2 (sub_ne_zero.2 h.symm)) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (u0 - z0)]
  have := mul_nonneg (sub_nonneg.2 t1.le) hz
  have := mul_nonneg t0.le hu
  have := mul_pos (mul_pos t0 (sub_pos.2 t1)) N
  rw [e]; linarith

end Numbers

/-! ## After an end has moved: somebody inside moves when active -/

section Somebody

variable {m : ℕ} {M Y W X d : ℝ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ} {j u z l o : Fin 6}

/-- **The state after an end has moved, with the place of `2`**: if the left end has moved, then `2` had left its first place (there it hides `5` from the left end). -/
structure SevenEndsWindowSnd (M Y W X d : ℝ) (p : Config 6) : Prop extends SevenEndsOthersSnd M Y W X d p where
  left : p 0 0 = 0 ∨ ¬ (p 2 0 = 1 ∧ p 2 1 = -M)

/-- `2`, `3` or `4`. -/
def SevenEndsWindowThree (j : Fin 6) : Prop := j = 2 ∨ j = 3 ∨ j = 4

theorem SevenEndsWindowThree.ne (h : SevenEndsWindowThree j) : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 5 := by rcases h with rfl | rfl | rfl <;> decide

theorem SevenEndsWindowThree.mem (h : SevenEndsWindowThree j) : j ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 ⟨h.ne.1, h.ne.2.1⟩

theorem sevenEndsWindow_three (h0 : j ≠ 0) (h1 : j ≠ 1) (h5 : j ≠ 5) : SevenEndsWindowThree j := by
  unfold SevenEndsWindowThree; revert j; decide

/-- Among `2`, `3`, `4` there is no fourth. -/
theorem sevenEndsWindow_third (hz : SevenEndsWindowThree z) (hl : SevenEndsWindowThree l) (ho : SevenEndsWindowThree o) (hj : SevenEndsWindowThree j) (zl : z ≠ l) (zo : z ≠ o) (lo : l ≠ o) (jl : j ≠ l) (jo : j ≠ o) : j = z := by
  rcases hz with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;> rcases ho with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> first | rfl | contradiction

namespace SevenEndsWindowSnd

variable (S : SevenEndsWindowSnd M Y W X d p)
include S

theorem room (j : Fin 6) : fiveAfterBothIn (-1) p 0 1 (p j) = (p j 0 - p 0 0) * (p 1 0 - p j 0) - p j 1 ^ 2 := by
  unfold fiveAfterBothIn; rw [S.a1]; ring

theorem roomEnds : fiveAfterBothIn (-1) p 0 1 (p 0) = 0 ∧ fiveAfterBothIn (-1) p 0 1 (p 1) = 0 := fiveAfterBoth_ends S.pair

theorem on (j : Fin 6) : OnCirc (p 0) (p 1) (p j) ↔ fiveAfterBothIn (-1) p 0 1 (p j) = 0 := by
  rw [S.onc, S.room]; constructor <;> intro h <;> linarith

theorem pos (j : Fin 6) : 0 ≤ fiveAfterBothIn (-1) p 0 1 (p j) := by
  by_cases h0 : j = 0
  · rw [h0, S.roomEnds.1]
  by_cases h1 : j = 1
  · rw [h1, S.roomEnds.2]
  have := S.ind.1 (S.disc j (fiveQuiet_inner.2 ⟨h0, h1⟩))
  rw [S.room]; linarith

/-- A robot strictly between two robots is strictly inside. -/
theorem between (zu : z ≠ u) (B : StageInside.Between p z l u) : 0 < fiveAfterBothIn (-1) p 0 1 (p l) := by
  obtain ⟨t, t0, t1, g0, g1⟩ := B
  have hz := S.pos z
  have hu := S.pos u
  rw [S.room] at hz hu ⊢
  refine sevenEndsWindow_mid hz hu ?_ t0 t1 g0 g1
  by_contra h
  push Not at h
  exact zu (S.inj (P_ext h.1 h.2))

/-- `2`, `3`, `4` strictly inside: not as deep as the first place of `5`, and not deep for their column. -/
theorem high (hj : SevenEndsWindowThree j) (F : 0 < fiveAfterBothIn (-1) p 0 1 (p j)) : -(M * Y) < p j 1 ∧ p j 1 ^ 2 ≤ 13 / 2 * W ∧ (j ≠ 3 → p j 0 ≠ 1 ∨ p j 1 ≠ -M → SevenEndsOthersArc W (p j)) := by
  obtain ⟨h0, h1, h5⟩ := hj.ne
  have N := S.num
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have M7 := N.M7
  have W10 := N.W10
  obtain ⟨c1, c2, -⟩ := S.small h0 h1 h5
  have nC : ¬ OnCirc (p 0) (p 1) (p j) := fun h => F.ne' ((S.on j).1 h)
  rcases S.kinds h0 h1 h5 with h | ⟨-, -, h, k⟩
  · exact absurd h.1.1 nC
  refine ⟨h, ?_, fun h3 h4 => ?_⟩
  · rcases k with ⟨k, -⟩ | ⟨-, k⟩
    · unfold SevenEndsOthersArc at k; nlinarith [sq_nonneg (p j 0)]
    · have := S.low h0 h1
      have : p j 1 ^ 2 ≤ (M + 13 / 5) ^ 2 := by nlinarith
      nlinarith
  · rcases k with ⟨k, -⟩ | ⟨⟨rfl, k⟩ | k, -⟩
    · exact k
    · rcases h4 with h | h
      · exact absurd k.1 h
      · exact absurd k.2 h
    · exact absurd k h3

/-- **Who hides an end** from `2`, `3`, `4` strictly inside: another one of them, strictly inside and higher. -/
theorem hideEnd {e : Fin 6} (he : e = 0 ∨ e = 1) (hz : SevenEndsWindowThree z) (F : 0 < fiveAfterBothIn (-1) p 0 1 (p z)) (h : ¬ SeesOpaque p z e) :
    ∃ l, SevenEndsWindowThree l ∧ l ≠ z ∧ 0 < fiveAfterBothIn (-1) p 0 1 (p l) ∧ p z 1 < p l 1 ∧ StageInside.Between p z l e := by
  obtain ⟨l, hl, lz, le, B, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (fiveQuiet_low S.pair hz.mem)) h
  have ze : z ≠ e := by rcases he with rfl | rfl; exacts [hz.ne.1, hz.ne.2.1]
  have e1 : p e 1 = 0 := by rcases he with rfl | rfl; exacts [S.a1, S.b1]
  have F' := S.between ze B
  obtain ⟨t, t0, t1, g0, g1⟩ := B
  have up : p z 1 < p l 1 := by rw [g1, e1]; nlinarith [S.low hz.ne.1 hz.ne.2.1]
  refine ⟨l, sevenEndsWindow_three (fiveQuiet_inner.1 hl).1 (fiveQuiet_inner.1 hl).2 ?_, lz, F', up, t, t0, t1, g0, g1⟩
  rintro rfl
  linarith [S.deep5.1, (S.high hz F).1]

/-- **Who hides one of `2`, `3`, `4` from another one**: the third one, strictly inside. -/
theorem hide (hz : SevenEndsWindowThree z) (hu : SevenEndsWindowThree u) (zu : z ≠ u) (h : ¬ SeesOpaque p z u) :
    ∃ l, SevenEndsWindowThree l ∧ l ≠ z ∧ l ≠ u ∧ 0 < fiveAfterBothIn (-1) p 0 1 (p l) ∧ StageInside.Between p z l u ∧ SeesOpaque p z l := by
  obtain ⟨l, hl, lz, lu, B, sl⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (fiveQuiet_low S.pair hz.mem)) h
  refine ⟨l, sevenEndsWindow_three (fiveQuiet_inner.1 hl).1 (fiveQuiet_inner.1 hl).2 ?_, lz, lu, S.between zu B, B, sl⟩
  rintro rfl
  obtain ⟨t, t0, t1, g0, -⟩ := B
  have lt : ∀ {j}, SevenEndsWindowThree j → p j 0 < p 5 0 := fun {j} h => by
    rcases h with rfl | rfl | rfl
    exacts [S.o23.trans S.o35, S.o35, S.o45]
  have h1 := lt hz
  have h2 := lt hu
  nlinarith

/-- **The highest of `2`, `3`, `4` strictly inside sees both ends.** -/
theorem top (h : ∃ j, SevenEndsWindowThree j ∧ 0 < fiveAfterBothIn (-1) p 0 1 (p j)) :
    ∃ z, SevenEndsWindowThree z ∧ 0 < fiveAfterBothIn (-1) p 0 1 (p z) ∧ SeesOpaque p z 0 ∧ SeesOpaque p z 1 := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨z, hz, hmax⟩ := (Finset.univ.filter fun j => SevenEndsWindowThree j ∧ 0 < fiveAfterBothIn (-1) p 0 1 (p j)).exists_max_image (fun j => p j 1) ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨-, hz, F⟩ := Finset.mem_filter.1 hz
  refine ⟨z, hz, F, ?_, ?_⟩ <;> by_contra h
  · obtain ⟨l, hl, -, F', up, -⟩ := S.hideEnd (Or.inl rfl) hz F h
    exact absurd up (not_lt.2 (hmax l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, F'⟩)))
  · obtain ⟨l, hl, -, F', up, -⟩ := S.hideEnd (Or.inr rfl) hz F h
    exact absurd up (not_lt.2 (hmax l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, F'⟩)))

omit S in
/-- What a legal view of `z` says here: `z` and the robots in sight that are no ends are strictly inside, on concentric circles `i / k`. -/
def Legal (p : Config 6) (z : Fin 6) : Prop :=
  ∃ k : ℕ, k ≤ 6 ∧ (∃ j : ℕ, 1 ≤ j ∧ j < k ∧ fiveAfterBothIn (-1) p 0 1 (p z) = (1 - ((j : ℝ) / k) ^ 2) * ((p 1 0 - p 0 0) / 2) ^ 2) ∧
    ∀ u ∈ fiveQuietInner (0 : Fin 6) 1, u ≠ z → SeesOpaque p z u → 0 < fiveAfterBothIn (-1) p 0 1 (p u) ∧
      ∃ i : ℕ, 1 ≤ i ∧ i < k ∧ fiveAfterBothIn (-1) p 0 1 (p u) = (1 - ((i : ℝ) / k) ^ 2) * ((p 1 0 - p 0 0) / 2) ^ 2

/-- A robot strictly inside that is active, sees both ends and rests has a legal view. -/
theorem legal (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : z ∈ τ) (hz : z ∈ fiveQuietInner (0 : Fin 6) 1) (F : 0 < fiveAfterBothIn (-1) p 0 1 (p z)) (sa : SeesOpaque p z 0) (sb : SeesOpaque p z 1)
    (hr : step5 χ 6 m col τ s p z = p z) : Legal p z := by
  obtain ⟨k, k6, hj, h⟩ := sevenEndsWindow_view hχ S.inj S.pair hs hσ hz sa sb (S.disc z hz) (fun h => F.ne' ((S.on z).1 h)) (fun u hu hC => (S.irr (fiveQuiet_inner.1 hu).1 (fiveQuiet_inner.1 hu).2 hC).2) hr
  refine ⟨k, k6, hj, fun u hu uz su => ?_⟩
  obtain ⟨nC, h⟩ := h u hu uz su
  exact ⟨lt_of_le_of_ne (S.pos u) fun h => nC ((S.on u).2 h.symm), h⟩

/-- **Among `2`, `3`, `4` a robot with a legal view and those in sight have equal room.** -/
theorem equal (L : Legal p z) (F : 0 < fiveAfterBothIn (-1) p 0 1 (p z)) (hz : SevenEndsWindowThree z) (hu : SevenEndsWindowThree u) (uz : u ≠ z) (su : SeesOpaque p z u) :
    fiveAfterBothIn (-1) p 0 1 (p u) = fiveAfterBothIn (-1) p 0 1 (p z) := by
  obtain ⟨k, k6, ⟨j, j1, jk, e⟩, h⟩ := L
  obtain ⟨F', i, i1, ik, e'⟩ := h u hu.mem uz su
  have h1 := (S.high hz F).2.1
  have h2 := (S.high hu F').2.1
  obtain ⟨x1, x2, -⟩ := S.small hz.ne.1 hz.ne.2.1 hz.ne.2.2
  obtain ⟨y1, y2, -⟩ := S.small hu.ne.1 hu.ne.2.1 hu.ne.2.2
  obtain ⟨B, B2, B3, B4⟩ := S.num.big
  obtain ⟨w1, w2, -⟩ := S.wide
  rw [S.room] at e e' ⊢
  rw [S.room]
  refine sevenEndsWindow_near w1 (by linarith) B ?_ x1 x2 y1 y2 ⟨sq_nonneg _, h1⟩ ⟨sq_nonneg _, h2⟩ (by omega) k6 e e'
  rcases S.ends with h | h
  · linarith [h.1, h.2, S.num.WY]
  · linarith [h.1]

omit S in
/-- The room of a robot with a legal view is at most `35 / 36` of the square of the radius. -/
theorem Legal.small (L : Legal p z) : fiveAfterBothIn (-1) p 0 1 (p z) ≤ 35 / 36 * ((p 1 0 - p 0 0) / 2) ^ 2 := by
  obtain ⟨k, k6, ⟨j, j1, jk, e⟩, -⟩ := L
  have h := sevenEndsWindow_ring (i := 0) j1 (by omega) k6
  rw [Nat.cast_zero, zero_div, zero_pow two_ne_zero, zero_add] at h
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Two of `2`, `3`, `4` with a third one between them: seen from the far one, the third one is not hidden by the first one. -/
theorem seesBack (hz : SevenEndsWindowThree z) (hl : SevenEndsWindowThree l) (ho : SevenEndsWindowThree o) (zl : z ≠ l) (zo : z ≠ o) (lo : l ≠ o) (B : StageInside.Between p z l o) : SeesOpaque p o l ∧ SeesOpaque p l o := by
  have h : SeesOpaque p o l := by
    by_contra h
    obtain ⟨j, hj, jo, jl, -, ⟨r, r0, r1, h0, h1⟩, -⟩ := S.hide ho hl lo.symm h
    obtain rfl := sevenEndsWindow_third hz hl ho hj zl zo lo jl jo
    obtain ⟨t, t0, t1, g0, g1⟩ := B
    have k : 0 < 1 - r * (1 - t) := by nlinarith
    have k0 : (1 - r * (1 - t)) * (p j 0 - p o 0) = 0 := by rw [g0] at h0; linear_combination h0
    have k1 : (1 - r * (1 - t)) * (p j 1 - p o 1) = 0 := by rw [g1] at h1; linear_combination h1
    exact zo (S.inj (P_ext (sub_eq_zero.1 ((mul_eq_zero.1 k0).resolve_left k.ne')) (sub_eq_zero.1 ((mul_eq_zero.1 k1).resolve_left k.ne'))))
  exact ⟨h, StageInside.sees_symm h⟩

/-- **None of `2`, `3`, `4` is on the circle** if one of them is strictly inside, the left end has moved, and all robots inside that see both ends have legal views. -/
theorem noneOn (A : ∀ z, SevenEndsWindowThree z → 0 < fiveAfterBothIn (-1) p 0 1 (p z) → SeesOpaque p z 0 → SeesOpaque p z 1 → Legal p z) (ha : p 0 0 ≤ -(3 * W)) (h : ∃ j, SevenEndsWindowThree j ∧ 0 < fiveAfterBothIn (-1) p 0 1 (p j))
    (hj : SevenEndsWindowThree j) : 0 < fiveAfterBothIn (-1) p 0 1 (p j) := by
  obtain ⟨B, B2, B3, B4⟩ := S.num.big
  by_contra F0
  have F0 : fiveAfterBothIn (-1) p 0 1 (p j) = 0 := le_antisymm (not_lt.1 F0) (S.pos j)
  obtain ⟨z, hz, F, sa, sb⟩ := S.top h
  have L := A z hz F sa sb
  have zj : z ≠ j := fun h => F.ne' (by rw [h]; exact F0)
  have see : ∀ {x}, Legal p x → x ≠ j → SeesOpaque p x j → False := fun {x} L xj h => by
    obtain ⟨k, -, -, h'⟩ := L
    exact (h' j hj.mem xj.symm h).1.ne' F0
  by_cases sj : SeesOpaque p z j
  · exact see L zj sj
  obtain ⟨l, hl, lz, lj, F', Bt, sl⟩ := S.hide hz hj zj sj
  have eq := S.equal L F hz hl lz sl
  have sl' := (S.seesBack hz hl hj lz.symm zj lj Bt).2
  have blocked : ∃ e : Fin 6, (e = 0 ∨ e = 1) ∧ ¬ SeesOpaque p l e := by
    by_contra h
    push Not at h
    exact see (A l hl F' (h 0 (Or.inl rfl)) (h 1 (Or.inr rfl))) lj sl'
  obtain ⟨e, he, hb⟩ := blocked
  obtain ⟨x, hx, xl, Fx, -, r, r0, -, h0, h1⟩ := S.hideEnd he hl F' hb
  obtain rfl := sevenEndsWindow_third hz hl hj hx lz.symm zj lj xl fun h => Fx.ne' (by rw [h]; exact F0)
  obtain ⟨t, t0, t1, g0, g1⟩ := Bt
  have Fe : fiveAfterBothIn (-1) p 0 1 (p e) = 0 := by rcases he with rfl | rfl; exacts [S.roomEnds.1, S.roomEnds.2]
  rw [S.room] at Fe F0 F'
  rw [S.room, S.room] at eq
  have w := sevenEndsWindow_mirror Fe F0 F' eq.symm t0 t1 r0 g0 g1 h0 h1
  obtain ⟨x1, x2, -⟩ := S.small hz.ne.1 hz.ne.2.1 hz.ne.2.2
  obtain ⟨y1, y2, -⟩ := S.small hl.ne.1 hl.ne.2.1 hl.ne.2.2
  obtain ⟨z1, z2, -⟩ := S.small hj.ne.1 hj.ne.2.1 hj.ne.2.2
  rcases he with rfl | rfl
  · linarith
  · linarith [S.wide.2.1]

/-- If `l` is between `z` and `o`, all three of `2`, `3`, `4` and strictly inside, and `z` has a legal view, then `o` has the same room as `z`, or the three are in line with an end. -/
theorem chain (A : ∀ z, SevenEndsWindowThree z → 0 < fiveAfterBothIn (-1) p 0 1 (p z) → SeesOpaque p z 0 → SeesOpaque p z 1 → Legal p z) (hz : SevenEndsWindowThree z) (ho : SevenEndsWindowThree o) (zo : z ≠ o)
    (F : 0 < fiveAfterBothIn (-1) p 0 1 (p z)) (Fo : 0 < fiveAfterBothIn (-1) p 0 1 (p o)) (sa : SeesOpaque p z 0) (sb : SeesOpaque p z 1) (h : ¬ SeesOpaque p z o) :
    ∃ l, SevenEndsWindowThree l ∧ l ≠ z ∧ l ≠ o ∧ fiveAfterBothIn (-1) p 0 1 (p l) = fiveAfterBothIn (-1) p 0 1 (p z) ∧ (fiveAfterBothIn (-1) p 0 1 (p o) = fiveAfterBothIn (-1) p 0 1 (p z) ∨
      ∃ e : Fin 6, (e = 0 ∨ e = 1) ∧ (p z 0 - p e 0) * p o 1 = (p o 0 - p e 0) * p z 1 ∧ (p l 0 - p e 0) * p o 1 = (p o 0 - p e 0) * p l 1) := by
  obtain ⟨l, hl, lz, lo, F', Bt, sl⟩ := S.hide hz ho zo h
  have eq := S.equal (A z hz F sa sb) F hz hl lz sl
  refine ⟨l, hl, lz, lo, eq, ?_⟩
  have so := (S.seesBack hz hl ho lz.symm zo lo Bt).1
  by_cases both : ∀ e : Fin 6, (e = 0 ∨ e = 1) → SeesOpaque p o e
  · exact Or.inl ((S.equal (A o ho Fo (both 0 (Or.inl rfl)) (both 1 (Or.inr rfl))) Fo ho hl lo so).symm.trans eq)
  push Not at both
  obtain ⟨e, he, hb⟩ := both
  obtain ⟨x, hx, xo, -, -, r, r0, r1, h0, h1⟩ := S.hideEnd he ho Fo hb
  obtain ⟨t, t0, t1, g0, g1⟩ := Bt
  have e1 : p e 1 = 0 := by rcases he with rfl | rfl; exacts [S.a1, S.b1]
  rw [e1] at h1
  refine Or.inr ⟨e, he, ?_⟩
  by_cases xl : x = l
  · rw [xl] at h0 h1
    have k : (1 - t) ≠ 0 := (sub_pos.2 t1).ne'
    have cl : (p l 0 - p e 0) * p o 1 = (p o 0 - p e 0) * p l 1 := by rw [h0, h1]; ring
    refine ⟨mul_left_cancel₀ k ?_, cl⟩
    rw [g0, g1] at cl
    linear_combination cl
  · obtain rfl := sevenEndsWindow_third hz hl ho hx lz.symm zo lo xl xo
    have cz : (p x 0 - p e 0) * p o 1 = (p o 0 - p e 0) * p x 1 := by rw [h0, h1]; ring
    refine ⟨cz, ?_⟩
    rw [g0, g1]
    linear_combination (1 - t) * cz

/-- **Somebody strictly inside moves whenever it is active**, for every choice and all frames, in every state after an end has moved that is not a full circle. -/
theorem goes (hχ : Chooser χ) (col : Fin 6 → Fin m) (nC : ¬ Circle p) :
    ∃ j ∈ fiveQuietInner (0 : Fin 6) 1, ∀ (τ : Set (Fin 6)) (s : Fin 6 → ℝ), (∀ i, s i = 1 ∨ s i = -1) → j ∈ τ → step5 χ 6 m col τ s p j ≠ p j := by
  by_contra hN
  push Not at hN
  obtain ⟨B, B2, B3, B4⟩ := S.num.big
  have A : ∀ z ∈ fiveQuietInner (0 : Fin 6) 1, 0 < fiveAfterBothIn (-1) p 0 1 (p z) → SeesOpaque p z 0 → SeesOpaque p z 1 → Legal p z := fun z hz F sa sb => by
    obtain ⟨τ, s, hs, hσ, hr⟩ := hN z hz
    exact S.legal hχ hs hσ hz F sa sb hr
  have some : ∃ j, SevenEndsWindowThree j ∧ 0 < fiveAfterBothIn (-1) p 0 1 (p j) := by
    by_contra no
    push Not at no
    have z0 : ∀ j, SevenEndsWindowThree j → fiveAfterBothIn (-1) p 0 1 (p j) = 0 := fun j hj => le_antisymm (no j hj) (S.pos j)
    have F5 : 0 < fiveAfterBothIn (-1) p 0 1 (p 5) := lt_of_le_of_ne (S.pos 5) fun h => nC (fiveDepartureCount_circle S.pair fun j h0 h1 => by
      by_cases h5 : j = 5
      · rw [h5]; exact h.symm
      · exact z0 j (sevenEndsWindow_three h0 h1 h5))
    have see : ∀ u, u ≠ 5 → SeesOpaque p 5 u := fun u u5 => by
      by_contra h
      obtain ⟨l, hl, l5, lu, Bt, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (fiveQuiet_low S.pair (j := 5) (by decide))) h
      exact (S.between u5.symm Bt).ne' (z0 l (sevenEndsWindow_three (fiveQuiet_inner.1 hl).1 (fiveQuiet_inner.1 hl).2 l5))
    obtain ⟨k, -, -, h⟩ := A 5 (by decide) F5 (see 0 (by decide)) (see 1 (by decide))
    exact (h 2 (by decide) (by decide) (see 2 (by decide))).1.ne' (z0 2 (Or.inl rfl))
  obtain ⟨z, hz, F, sa, sb⟩ := S.top some
  have ha : p 0 0 ≤ -(3 * W) := by
    rcases S.ends with ⟨a0, hb⟩ | h
    swap
    · exact h.1
    exfalso
    obtain ⟨τ, s, hs, hσ, hr⟩ := hN z hz.mem
    have h := (sixGoalEndsExit_legal hχ S.inj S.pair hs hσ hz.mem sa sb (S.disc z hz.mem) (fun h => F.ne' ((S.on z).1 h)) hr).1
    obtain ⟨-, x2, -⟩ := S.small hz.ne.1 hz.ne.2.1 hz.ne.2.2
    rw [a0] at h
    push_cast at h
    have := S.num.WY
    linarith
  have A' := fun z (hz : SevenEndsWindowThree z) => A z hz.mem
  have all := fun j (hj : SevenEndsWindowThree j) => S.noneOn A' ha some hj
  have F2 := all 2 (Or.inl rfl)
  have F4 := all 4 (Or.inr (Or.inr rfl))
  have a2 : SevenEndsOthersArc W (p 2) := (S.high (Or.inl rfl) F2).2.2 (by decide) (by
    have := S.left.resolve_left (by linarith)
    by_contra h; push Not at h; exact this h)
  have a4 : SevenEndsOthersArc W (p 4) := (S.four.resolve_right fun h => F4.ne' ((S.on 4).1 h.1.1)).1
  have c4 := (S.four.resolve_right fun h => F4.ne' ((S.on 4).1 h.1.1)).2
  have c2 := S.two.resolve_right fun h => F2.ne' ((S.on 2).1 h.1)
  have ne : p 2 0 ≠ p 4 0 := S.o24.ne
  have same : fiveAfterBothIn (-1) p 0 1 (p 2) = fiveAfterBothIn (-1) p 0 1 (p z) → fiveAfterBothIn (-1) p 0 1 (p 4) = fiveAfterBothIn (-1) p 0 1 (p z) → False := fun h h' => by
    have r := (A' z hz F sa sb).small
    rw [← h] at r
    have e := h.trans h'.symm
    rw [S.room, S.room, show p 2 1 ^ 2 = _ from a2, show p 4 1 ^ 2 = _ from a4] at e
    rw [S.room, show p 2 1 ^ 2 = _ from a2] at r
    exact sevenEndsWindow_arcs B ha ne e r
  have line : ∀ e : Fin 6, (e = 0 ∨ e = 1) → (p 2 0 - p e 0) * p 4 1 = (p 4 0 - p e 0) * p 2 1 → False := fun e he h => by
    refine sevenEndsWindow_line B ?_ ne (by linarith [c2.1]) (by linarith [c2.2.1]) (by linarith [c4.1]) (by linarith [c4.2]) a2 a4 h
    rcases he with rfl | rfl
    exacts [Or.inl ha, Or.inr S.wide.2.1]
  have T3 : ∀ l, SevenEndsWindowThree l → l ≠ 2 → l ≠ 4 → l = 3 := fun l h h1 h2 => by rcases h with h | h | h; exacts [absurd h h1, h, absurd h h2]
  have L := A' z hz F sa sb
  rcases hz with rfl | rfl | rfl
  · by_cases h : SeesOpaque p 2 4
    · exact same rfl (S.equal L F (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) h)
    obtain ⟨l, -, -, -, -, h | ⟨e, he, h, -⟩⟩ := S.chain A' (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) F F4 sa sb h
    · exact same rfl h
    · exact line e he h
  · by_cases h : SeesOpaque p 3 2
    · by_cases h' : SeesOpaque p 3 4
      · exact same (S.equal L F (Or.inr (Or.inl rfl)) (Or.inl rfl) (by decide) h) (S.equal L F (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) h')
      obtain ⟨l, hl, l3, l4, eq, k⟩ := S.chain A' (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) F F4 sa sb h'
      obtain rfl : l = 2 := by rcases hl with h | h | h; exacts [h, absurd h l3, absurd h l4]
      rcases k with k | ⟨e, he, -, k⟩
      · exact same eq k
      · exact line e he k
    · obtain ⟨l, hl, l3, l2, eq, k⟩ := S.chain A' (Or.inr (Or.inl rfl)) (Or.inl rfl) (by decide) F F2 sa sb h
      obtain rfl : l = 4 := by rcases hl with h | h | h; exacts [absurd h l2, absurd h l3, h]
      rcases k with k | ⟨e, he, -, k⟩
      · exact same k eq
      · exact line e he k.symm
  · by_cases h : SeesOpaque p 4 2
    · exact same (S.equal L F (Or.inr (Or.inr rfl)) (Or.inl rfl) (by decide) h) rfl
    obtain ⟨l, -, -, -, -, h | ⟨e, he, h, -⟩⟩ := S.chain A' (Or.inr (Or.inr rfl)) (Or.inl rfl) (by decide) F F2 sa sb h
    · exact same h rfl
    · exact line e he h.symm

end SevenEndsWindowSnd

end Somebody

/-! ## The count: how much is left to do -/

section Count

variable {m : ℕ} {M Y W X d : ℝ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ} {j : Fin 6}

/-- The robots strictly inside the circle over `0` and `1`. -/
def sevenEndsWindowIn (p : Config 6) : Finset (Fin 6) := Finset.univ.filter fun j => 0 < fiveAfterBothIn (-1) p 0 1 (p j)

/-- **What is left to do**: the robots strictly inside, and one more while `3` is inside in the column of `4`. -/
def sevenEndsWindowLeft (p : Config 6) : ℕ := (sevenEndsWindowIn p).card + if p 3 0 = p 4 0 ∧ 3 ∈ sevenEndsWindowIn p then 1 else 0

theorem sevenEndsWindow_in : j ∈ sevenEndsWindowIn p ↔ 0 < fiveAfterBothIn (-1) p 0 1 (p j) := by simp [sevenEndsWindowIn]

namespace SevenEndsWindowSnd

variable (S : SevenEndsWindowSnd M Y W X d p)
include S

/-- At most five moves are left. -/
theorem most : sevenEndsWindowLeft p ≤ 5 := by
  have h : sevenEndsWindowIn p ⊆ fiveQuietInner (0 : Fin 6) 1 := fun j hj => by
    rw [sevenEndsWindow_in] at hj
    refine fiveQuiet_inner.2 ⟨?_, ?_⟩ <;> rintro rfl
    · exact hj.ne' S.roomEnds.1
    · exact hj.ne' S.roomEnds.2
  have h1 := Finset.card_le_card h
  have h2 : (fiveQuietInner (0 : Fin 6) 1).card = 4 := by unfold fiveQuietInner; decide
  unfold sevenEndsWindowLeft
  split_ifs <;> omega

/-- If nothing is left the configuration is a full circle. -/
theorem circle (h : sevenEndsWindowLeft p = 0) : Circle p := by
  have h : sevenEndsWindowIn p = ∅ := Finset.card_eq_zero.1 (by unfold sevenEndsWindowLeft at h; omega)
  refine fiveDepartureCount_circle S.pair fun j _ _ => le_antisymm (not_lt.1 fun k => ?_) (S.pos j)
  have := sevenEndsWindow_in.2 k
  rw [h] at this
  exact absurd this (Finset.notMem_empty j)

/-- **One round before the first full circle**: no end moves, the state stays, what is left does not grow, and it drops if somebody moves. -/
theorem next (hχ : Chooser χ) (tw : Twice col) (hs : ∀ i, s i = 1 ∨ s i = -1) (nC : ¬ Circle p) (hq : q = sevenEndsRuleStep χ 6 m col τ s p) :
    SevenEndsWindowSnd M Y W X d q ∧ ¬ Departure p q ∧ q = step5 χ 6 m col τ s p ∧ sevenEndsWindowLeft q ≤ sevenEndsWindowLeft p ∧ (q ≠ p → sevenEndsWindowLeft q < sevenEndsWindowLeft p) := by
  have D := (sevenEndsRule_rest hχ tw S.inj hs S.pair hq S.disc nC).1
  obtain ⟨-, -, e0, e1, e⟩ := sevenEndsLandings_same hχ tw S.inj hs S.pair hq D S.disc
  have S' := S.toSevenEndsOthersSnd.next hχ tw hs nC hq
  have dd := fun j hj => S.toSevenEndsOthersSnd.does (j := j) hχ hs nC hj (congrFun e j) e0 e1
  have M7 := S.num.M7
  have N : SevenEndsWindowSnd M Y W X d q := ⟨S', by
    rw [e0]
    refine S.left.imp id fun h h' => ?_
    rcases (dd 2 (by decide)).2 with k | k | k
    · rw [k] at h'; exact h h'
    · have h1 := S'.onc.1 k.2.2.2.1
      have h2 := (S'.more (j := 2) (by decide) (by decide) (by decide)).2
      rw [h'.2] at h1
      nlinarith
    · exact absurd k.1 (by decide)⟩
  have room : ∀ j, q j = p j → fiveAfterBothIn (-1) q 0 1 (q j) = fiveAfterBothIn (-1) p 0 1 (p j) := fun j h => by unfold fiveAfterBothIn; rw [e0, e1, h]
  have inP : ∀ j, ¬ OnCirc (p 0) (p 1) (p j) → j ∈ sevenEndsWindowIn p := fun j h => sevenEndsWindow_in.2 (lt_of_le_of_ne (S.pos j) fun k => h ((S.on j).2 k.symm))
  have land : ∀ j, SevenEndsLandingsOn q j → j ∉ sevenEndsWindowIn q := fun j h k => (sevenEndsWindow_in.1 k).ne' ((N.on j).1 h.1)
  have sub : sevenEndsWindowIn q ⊆ sevenEndsWindowIn p := fun j hj => by
    by_cases h : q j = p j
    · rw [sevenEndsWindow_in, room j h] at hj; exact sevenEndsWindow_in.2 hj
    have ji : j ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 ⟨fun k => h (by rw [k]; exact e0), fun k => h (by rw [k]; exact e1)⟩
    rcases (dd j ji).2 with k | k | k
    exacts [absurd k h, inP j k.1, inP j k.2.2.1]
  have flag : (q 3 0 = q 4 0 ∧ 3 ∈ sevenEndsWindowIn q) → p 3 0 = p 4 0 ∧ 3 ∈ sevenEndsWindowIn p := fun ⟨h, h'⟩ => by
    refine ⟨?_, sub h'⟩
    by_contra k
    rcases lt_or_gt_of_ne k with k | k
    · exact (sevenEndsOthers_ord (dd 3 (by decide)).1 (dd 4 (by decide)).1 k).ne h
    · exact (sevenEndsOthers_ord (dd 4 (by decide)).1 (dd 3 (by decide)).1 k).ne' h
  have card := Finset.card_le_card sub
  have drop : ∀ j ∈ fiveQuietInner (0 : Fin 6) 1, ¬ OnCirc (p 0) (p 1) (p j) → SevenEndsLandingsOn q j → sevenEndsWindowLeft q < sevenEndsWindowLeft p := fun j _ h h' => by
    have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨j, inP j h, land j h'⟩)
    unfold sevenEndsWindowLeft
    split_ifs with a b <;> first | omega | exact absurd (flag a) b
  refine ⟨N, D, e, ?_, fun ne => ?_⟩
  · unfold sevenEndsWindowLeft
    split_ifs with a b <;> first | omega | exact absurd (flag a) b
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  have ji : j ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 ⟨fun k => hj (by rw [k]; exact e0), fun k => hj (by rw [k]; exact e1)⟩
  rcases (dd j ji).2 with k | k | ⟨rfl, k1, k2, k3, -⟩
  · exact absurd k hj
  · exact drop j ji k.1 k.2.2.2
  by_cases h4 : q 4 = p 4
  · have a : p 3 0 = p 4 0 ∧ 3 ∈ sevenEndsWindowIn p := ⟨k1.symm, inP 3 k2⟩
    have b : ¬ (q 3 0 = q 4 0 ∧ 3 ∈ sevenEndsWindowIn q) := fun h => k3 (by rw [h.1, h4, k1])
    unfold sevenEndsWindowLeft
    rw [ite_eq_left a, ite_eq_right b]
    omega
  · rcases (dd 4 (by decide)).2 with k | k | k
    exacts [absurd k h4, drop 4 (by decide) k.1 k.2.2.2, absurd k.1 (by decide)]

/-- **In the round from the first full circle no end goes in either**: it would need a robot on its heir place, which is a rational place. -/
theorem still (hs : ∀ i, s i = 1 ∨ s i = -1) (hC : Circle p) (hq : q = sevenEndsRuleStep χ 6 m col τ s p) : ¬ Departure p q := fun hd => by
  have H1 := fiveSettledRun_right S.pair
  have on := (sevenEndsLandings_circle S.pair hC).2
  have hm : 0 < m := (col 0).pos
  have lt := fiveQuiet_lt S.pair
  have R : radius (p 0) (p 1) = (p 1 0 - p 0 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have no : ∀ h, h ≠ 0 → h ≠ 1 → p h 1 = p 0 1 - (p 1 0 - p 0 0) / 2 * Real.sin (brk m) → False := fun h h0 h1 e =>
    (S.irr h0 h1 (on h)).2 (fiveDepartureBound_ratHeir hm lt (by rw [e, R]))
  rcases fiveDepartures_who S.pair hd with h | h
  · have E := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) S.inj S.pair hs
    rw [← hq] at E
    have h' : -1 * step5 χ 6 m col τ s p 0 0 < -1 * p 0 0 := by
      rcases E with ⟨k, -⟩ | ⟨-, -, -, h2, R, R0, h3, -⟩
      · rw [← k]; exact h
      · linarith
    obtain ⟨j, j0, j1, -, ⟨-, e⟩, -⟩ := fivePairRounds_heirs S.inj S.pair hs h'
    exact no j j0 j1 (by rw [e]; unfold fiveFarWidth; ring)
  · have E := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) S.inj H1 hs
    rw [← hq] at E
    have h' : 1 * step5 χ 6 m col τ s p 1 0 < 1 * p 1 0 := by
      rcases E with ⟨k, -⟩ | ⟨-, -, -, h2, R, R0, h3, -⟩
      · rw [← k]; linarith
      · linarith
    obtain ⟨j, j0, j1, -, ⟨-, e⟩, -⟩ := fivePairRounds_heirs S.inj H1 hs h'
    exact no j j1 j0 (by rw [e, S.b1, S.a1]; unfold fiveFarWidth; ring)

end SevenEndsWindowSnd

end Count

/-! ## Before an end has moved -/

section Before

variable {m : ℕ} {M Y W X d : ℝ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ} {j : Fin 6}

/-- A robot strictly between two robots hides them from one another. -/
theorem sevenEndsWindow_hides {n : ℕ} {p : Config n} {i l k : Fin n} (li : l ≠ i) (lk : l ≠ k) (B : StageInside.Between p i l k) : ¬ SeesOpaque p i k := fun h => by
  obtain ⟨t, t0, t1, g0, g1⟩ := B
  refine h l li lk ⟨1 - t, t, by linarith, t0, by ring, P_ext ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [g0]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [g1]; ring

/-- An end of a `Pair` that goes outwards sees a robot outside the disc. -/
theorem sevenEndsWindow_out {n : ℕ} {p q : Config n} {col : Fin n → Fin m} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f : Fin n} (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = sevenEndsRuleStep χ n m col τ s p) (h : o * p e 0 < o * q e 0) : ∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque p e j ∧ ¬ Cap (p e) (p f) (p j) := by
  have E := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) hp H hs
  rw [← hq] at E
  rcases E with ⟨k, -⟩ | ⟨-, k, -⟩
  · rw [k] at h; exact fiveHidden_outSeen hp H hs h
  · exact k

namespace SevenEndsWindowFst

variable (S : SevenEndsOthersFst M Y W X d p)
include S

/-- Only `5` is outside. -/
theorem only (h0 : j ≠ 0) (h1 : j ≠ 1) : p j 1 ^ 2 ≤ p j 0 * (W - p j 0) ∨ j = 5 := by
  by_cases h5 : j = 5
  · exact Or.inr h5
  · exact Or.inl ((S.ind _).1 (S.inside h0 h1 h5))

/-- It is not a full circle: `5` is outside. -/
theorem noCircle : ¬ Circle p := fun h => S.out (le_of_eq ((sevenEndsLandings_circle S.pair h).2 5))

/-- **No end goes in before an end has moved**, for every choice, all frames and every set of active robots. -/
theorem stays (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = sevenEndsRuleStep χ 6 m col τ s p) : ¬ Departure p q := fun hd => by
  obtain ⟨a0, a1, b0, b1⟩ := S.ab
  have N := S.num
  have H1 := fiveSettledRun_right S.pair
  have nC := noCircle S
  have five : ∀ {o : ℝ} {e f w z : Fin 6}, (e = 0 ∧ f = 1 ∧ o = -1) ∨ (e = 1 ∧ f = 0 ∧ o = 1) → FiveDepartureCountHides o p e f w z → False := fun {o e f w z} h K => by
    have z0 : z ≠ 0 := by rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩; exacts [K.ze, K.zf]
    have z1 : z ≠ 1 := by rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩; exacts [K.zf, K.ze]
    have w0 : w ≠ 0 := by rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩; exacts [K.we, K.wf]
    have w1 : w ≠ 1 := by rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩; exacts [K.wf, K.we]
    have room : ∀ j, fiveAfterBothIn o p e f (p j) = p j 0 * (W - p j 0) - p j 1 ^ 2 := fun j => by
      unfold fiveAfterBothIn
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [a0, a1, b0]; ring
      · rw [a0, b1, b0]; ring
    have out := K.out
    have on := K.on
    rw [room] at out on
    obtain rfl : z = 5 := (only S z0 z1).resolve_left (by linarith)
    have wz := K.ne
    obtain ⟨c1, c2⟩ := S.small N w0 w1 wz
    obtain ⟨t, t0, t1, g0, g1⟩ := K.ray
    rw [S.e5.1] at g0
    rw [S.e5.2] at g1
    have Y10 := N.Y10
    have YW := N.YW
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [a0] at g0
      rw [a1] at g1
      refine sevenEndsOthers_slope N (v := W) (c := p w 0) (y := p w 1) (by linarith) (by linarith) le_rfl (by linarith) ?_
      linear_combination -g1 + M * g0
    · rw [b0] at g0
      nlinarith
  rcases fiveDepartures_who S.pair hd with h | h
  · have E := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) S.inj S.pair hs
    rw [← hq] at E
    have h' : -1 * step5 χ 6 m col τ s p 0 0 < -1 * p 0 0 := by
      rcases E with ⟨k, -⟩ | ⟨-, -, -, h2, R, R0, h3, -⟩
      · rw [← k]; exact h
      · linarith
    obtain ⟨w, z, K⟩ := fiveDepartureCount_hidden hχ S.inj S.pair hs h' nC
    exact five (Or.inl ⟨rfl, rfl, rfl⟩) K
  · have E := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) S.inj H1 hs
    rw [← hq] at E
    have h' : 1 * step5 χ 6 m col τ s p 1 0 < 1 * p 1 0 := by
      rcases E with ⟨k, -⟩ | ⟨-, -, -, h2, R, R0, h3, -⟩
      · rw [← k]; linarith
      · linarith
    obtain ⟨w, z, K⟩ := fiveDepartureCount_hidden hχ S.inj H1 hs h' nC
    exact five (Or.inr ⟨rfl, rfl, rfl⟩) K

/-- **The right end sees `5`.** -/
theorem sees : SeesOpaque p 1 5 := by
  by_contra h
  obtain ⟨l, hl, -, l5, ⟨t, t0, t1, g0, -⟩, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inr (fiveQuiet_low S.pair (j := 5) (by decide))) h
  obtain ⟨l0, l1⟩ := fiveQuiet_inner.1 hl
  have := (S.small S.num l0 l1 l5).2
  rw [S.ab.2.2.1, S.e5.1] at g0
  have := S.num.Y10
  have := S.num.YW
  nlinarith

/-- **One round before an end has moved**: the state stays, or the next kind of states begins; and it does if the right end is active. -/
theorem next (hχ : Chooser χ) (tw : Twice col) (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = sevenEndsRuleStep χ 6 m col τ s p) :
    (SevenEndsOthersFst M Y W X d q ∨ SevenEndsWindowSnd M Y W X d q) ∧ (1 ∈ τ → SevenEndsWindowSnd M Y W X d q) := by
  have D := stays S hχ hs hq
  obtain ⟨a0, a1, b0, b1⟩ := S.ab
  have N := S.num
  obtain ⟨B, B2, B3, B4⟩ := N.big
  have H1 := fiveSettledRun_right S.pair
  obtain ⟨Q, J, lv, da, db, inner, -⟩ := sevenEndsRule_round hχ tw S.inj hs S.pair hq D
  have main : SevenEndsOthersFst M Y W X d q ∨ SevenEndsWindowSnd M Y W X d q := by
    refine (sevenEndsOthers_step hχ tw hs S hq D).1.imp id fun G => ⟨G, ?_⟩
    by_contra h
    push Not at h
    obtain ⟨h0, h2, h3⟩ := h
    have p2 : p 2 = q 2 := by
      rcases (S.does (j := 2) hχ hs (by decide) (inner 2 (by decide))).2 with k | k | k
      · exact k.symm
      · have := k.2.2.1
        unfold SevenEndsOthersArc at this
        rw [h2, h3] at this
        nlinarith [N.W10]
      · exact absurd k.1 (by decide)
    obtain ⟨j, j0, j1, sj, out⟩ := sevenEndsWindow_out S.inj S.pair hs hq (by
      rw [a0] at da ⊢
      have := lt_of_le_of_ne da h0
      linarith)
    obtain rfl : j = 5 := (only S j0 j1).resolve_left fun h => out (by unfold Cap; rw [a0, a1, b0]; linarith)
    refine sevenEndsWindow_hides (l := 2) (by decide) (by decide) ⟨1 / Y, by have := N.Y10; positivity, ?_, ?_, ?_⟩ sj
    · rw [div_lt_one (by linarith [N.Y10])]; linarith [N.Y10]
    · rw [p2, h2, a0, S.e5.1]; have := N.Y10; field_simp; ring
    · rw [p2, h3, a1, S.e5.2]; have := N.Y10; field_simp; ring
  refine ⟨main, fun h1 => main.resolve_left fun G => ?_⟩
  have e1 : q 1 0 = p 1 0 := by rw [G.ab.2.2.1, b0]
  have E := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) S.inj H1 hs
  rw [← hq] at E
  rcases E with ⟨-, k⟩ | ⟨-, -, -, h2, R, R0, h3, h4⟩
  · have k := k h1 5 (by decide) (by decide) (sees S)
    refine S.out ((S.ind _).2 ?_)
    unfold Cap at k
    rw [b0, b1, a0] at k
    linarith
  · have k := h4 5 (by decide) (by decide) (sees S)
    rw [e1] at h3
    have R1 : R ≤ 0 := by linarith
    have := mul_nonpos_of_nonpos_of_nonneg R1 (abs_nonneg (p 5 0 - p 0 0))
    rw [S.e5.2, a1] at k
    nlinarith

end SevenEndsWindowFst

end Before

/-! ## Runs -/

section Run

variable {m : ℕ} {M Y W X d : ℝ} {k : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {T t u : ℕ}

/-- **The state of a run up to its first full circle**, for every schedule: nothing is assumed on Departures. -/
theorem sevenEndsWindow_states (hχ : Chooser χ) (tw : Twice col) (S : SevenEndsOthersFst M Y W X d (c 0)) (F : SevenEndsRuleFollows χ col σ c 0 T) :
    ∀ r, r ≤ T → (∀ r', r' < r → ¬ Circle (c r')) → SevenEndsOthersFst M Y W X d (c r) ∨ SevenEndsWindowSnd M Y W X d (c r) := by
  intro r
  induction r with
  | zero => exact fun _ _ => Or.inl S
  | succ r ih =>
    intro hT nC
    obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
    rcases ih (by omega) fun r' h => nC r' (by omega) with G | G
    · exact (SevenEndsWindowFst.next G hχ tw hs e).1
    · exact Or.inr (G.next hχ tw hs (nC r (by omega)) e).1

/-- **Item (1): no end goes in before the first full circle, nor in the round that starts from it**, for ANY schedule, every choice and all frames, from the starts of `SixGoalEndsThree`: round `r` has no `Departure` if there was no full circle before time `r`. -/
theorem sevenEndsWindow_noDeparture (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 T) :
    ∀ r, r < T → (∀ r', r' < r → ¬ Circle (c r')) → ¬ Departure (c r) (c (r + 1)) := fun r hr nC => by
  obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) hr
  rcases sevenEndsWindow_states hχ tw (by rw [c0]; exact sevenEndsOthers_start I) F r hr.le nC with G | G
  · exact SevenEndsWindowFst.stays G hχ hs e
  · by_cases C : Circle (c r)
    · exact G.still hs C e
    · exact (G.next hχ tw hs C e).2.1

/-- **An epoch after an end has moved lowers what is left**, if there is no full circle before its end. -/
theorem sevenEndsWindow_epoch (hχ : Chooser χ) (tw : Twice col) (F : SevenEndsRuleFollows χ col σ c 0 T) (nC : ∀ r, r ≤ T → ¬ Circle (c r)) (S : SevenEndsWindowSnd M Y W X d (c t)) (E : RoundEpoch σ t u) (uT : u ≤ T) :
    SevenEndsWindowSnd M Y W X d (c u) ∧ sevenEndsWindowLeft (c u) < sevenEndsWindowLeft (c t) := by
  have go : ∀ r, t ≤ r → r ≤ u → SevenEndsWindowSnd M Y W X d (c r) ∧ (c r = c t ∨ sevenEndsWindowLeft (c r) < sevenEndsWindowLeft (c t)) := by
    intro r tr
    induction r, tr using Nat.le_induction with
    | base => exact fun _ => ⟨S, Or.inl rfl⟩
    | succ r tr ih =>
      intro hr
      obtain ⟨G, h⟩ := ih (by omega)
      obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
      obtain ⟨G', -, -, le, lt⟩ := G.next hχ tw hs (nC r (by omega)) e
      refine ⟨G', ?_⟩
      rcases h with h | h
      · by_cases k : c (r + 1) = c r
        · exact Or.inl (k.trans h)
        · right; have := lt k; rwa [h] at this
      · exact Or.inr (lt_of_le_of_lt le h)
  obtain ⟨j, hj, mv⟩ := S.goes hχ col (nC t (E.1.trans uT))
  obtain ⟨r, tr, ru, hσ⟩ := E.2 j
  have low : sevenEndsWindowLeft (c (r + 1)) < sevenEndsWindowLeft (c t) := by
    obtain ⟨G, h⟩ := go r tr ru.le
    obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
    obtain ⟨-, -, e5, le, lt⟩ := G.next hχ tw hs (nC r (by omega)) e
    rcases h with h | h
    · rw [← h]
      refine lt fun k => ?_
      refine mv (σ r) s hs hσ ?_
      rw [← h, ← e5, k]
    · exact lt_of_le_of_lt le h
  have keep : ∀ r', r + 1 ≤ r' → r' ≤ u → sevenEndsWindowLeft (c r') < sevenEndsWindowLeft (c t) := by
    intro r' h
    induction r', h using Nat.le_induction with
    | base => exact fun _ => low
    | succ r' h ih =>
      intro hr
      obtain ⟨s, hs, e⟩ := F r' (Nat.zero_le _) (by omega)
      exact lt_of_le_of_lt ((go r' (by omega) (by omega)).1.next hχ tw hs (nC r' (by omega)) e).2.2.2.1 (ih (by omega))
  exact ⟨(go u E.1 le_rfl).1, keep u (by omega) le_rfl⟩

/-- **Item (3): a full circle within six epochs**, for every schedule with six epochs before `T`, every choice and all frames, from the starts of `SixGoalEndsThree`.  At its first time `r` at least one end has gone out, all others are at no rational place of the
circle over them (`SevenEndsWindowSnd` with `Circle`), and no end has gone in before. -/
theorem sevenEndsWindow_reach (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 T) (E : EpochsBetween σ 6 0 T) :
    ∃ r, r ≤ T ∧ Circle (c r) ∧ (∀ r', r' < r → ¬ Circle (c r')) ∧ SevenEndsWindowSnd M Y W X √(X * (W - X)) (c r) ∧ ∀ r', r' < r → ¬ Departure (c r') (c (r' + 1)) := by
  have S0 : SevenEndsOthersFst M Y W X √(X * (W - X)) (c 0) := by rw [c0]; exact sevenEndsOthers_start I
  have ex : ∃ r, r ≤ T ∧ Circle (c r) := by
    by_contra no
    push Not at no
    obtain ⟨u, E1, E⟩ := E
    have le : ∀ {a s t : ℕ}, EpochsBetween σ a s t → s ≤ t := fun {a} => by
      induction a with
      | zero => exact fun h => h
      | succ a ih => exact fun ⟨v, h, h'⟩ => h.1.trans (ih h')
    have first : SevenEndsWindowSnd M Y W X √(X * (W - X)) (c u) := by
      have uT := le E
      obtain ⟨r, -, ru, h1⟩ := E1.2 1
      have h : SevenEndsWindowSnd M Y W X √(X * (W - X)) (c (r + 1)) := by
        obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
        rcases sevenEndsWindow_states hχ tw S0 F r (by omega) fun r' h => no r' (by omega) with G | G
        · exact (SevenEndsWindowFst.next G hχ tw hs e).2 h1
        · exact (G.next hχ tw hs (no r (by omega)) e).1
      have keep : ∀ r', r + 1 ≤ r' → r' ≤ u → SevenEndsWindowSnd M Y W X √(X * (W - X)) (c r') := by
        intro r' h'
        induction r', h' using Nat.le_induction with
        | base => exact fun _ => h
        | succ r' h' ih =>
          intro hr
          obtain ⟨s, hs, e⟩ := F r' (Nat.zero_le _) (by omega)
          exact ((ih (by omega)).next hχ tw hs (no r' (by omega)) e).1
      exact keep u (by omega) le_rfl
    have down : ∀ (a t : ℕ), EpochsBetween σ a t T → SevenEndsWindowSnd M Y W X √(X * (W - X)) (c t) → a ≤ sevenEndsWindowLeft (c t) ∧ (a = sevenEndsWindowLeft (c t) → ∃ r, r ≤ T ∧ Circle (c r)) := by
      intro a
      induction a with
      | zero => exact fun t h S => ⟨Nat.zero_le _, fun h' => ⟨t, h, S.circle h'.symm⟩⟩
      | succ a ih =>
        rintro t ⟨v, h, h'⟩ S
        obtain ⟨S', lt⟩ := sevenEndsWindow_epoch hχ tw F no S h (le h')
        obtain ⟨h1, h2⟩ := ih v h' S'
        exact ⟨by omega, fun h => h2 (by omega)⟩
    obtain ⟨h1, h2⟩ := down 5 u E first
    obtain ⟨r, rT, h⟩ := h2 (le_antisymm h1 first.most)
    exact no r rT h
  have hC := Nat.find_spec ex
  have hm : ∀ r', r' < Nat.find ex → ¬ Circle (c r') := fun r' h h' => Nat.find_min ex h ⟨by omega, h'⟩
  refine ⟨Nat.find ex, hC.1, hC.2, hm, ?_, fun r' h => sevenEndsWindow_noDeparture hχ tw I c0 F r' (by omega) fun r'' h' => hm r'' (by omega)⟩
  exact (sevenEndsWindow_states hχ tw S0 F _ hC.1 hm).resolve_left fun G => SevenEndsWindowFst.noCircle G hC.2

/-- **Up to the first full circle an end moves in exactly one round**, in the runs of `sevenEndsWindow_reach`: `r` is the first time of a full circle. -/
theorem sevenEndsWindow_once {r : ℕ} (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 r) (hC : Circle (c r))
    (first : ∀ r', r' < r → ¬ Circle (c r')) : (sevenEndsRuleBusy c 0 r).card = 1 := by
  have S0 : SevenEndsOthersFst M Y W X √(X * (W - X)) (c 0) := by rw [c0]; exact sevenEndsOthers_start I
  have D := fun r' (h : r' < r) => sevenEndsWindow_noDeparture hχ tw I c0 F r' h fun r'' h' => first r'' (by omega)
  refine le_antisymm (sevenEndsOthers_busy hχ tw I c0 F D) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
  have h := Finset.card_eq_zero.1 h
  have stay : ∀ r', r' ≤ r → c r' 0 = c 0 0 ∧ c r' 1 = c 0 1 := by
    intro r'
    induction r' with
    | zero => exact fun _ => ⟨rfl, rfl⟩
    | succ r' ih =>
      intro hr
      obtain ⟨h0, h1⟩ := ih (by omega)
      have P : Pair (-1) (c r') 0 1 := by
        rcases sevenEndsWindow_states hχ tw S0 F r' (by omega) fun r'' h' => first r'' (by omega) with G | G
        exacts [G.pair, G.pair]
      have no : ¬ SixGoalEndsMoveRound (c r') (c (r' + 1)) := fun k => by
        have : r' ∈ sevenEndsRuleBusy c 0 r := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩, k⟩
        rw [h] at this
        exact absurd this (Finset.notMem_empty _)
      rw [sixGoalEndsMove_who P, not_or, not_not, not_not] at no
      exact ⟨no.1.trans h0, no.2.trans h1⟩
  rcases sevenEndsWindow_states hχ tw S0 F r le_rfl first with G | G
  · exact SevenEndsWindowFst.noCircle G hC
  · obtain ⟨a0, -, b0, -⟩ := S0.ab
    obtain ⟨h0, h1⟩ := stay r le_rfl
    obtain ⟨B, B2, B3, B4⟩ := G.num.big
    have e := G.ends
    rw [h0, h1, a0, b0] at e
    rcases e with e | e
    · linarith [e.2, G.num.WY]
    · linarith [e.1]

/-- **Every fair run of the changed program from these starts comes to a full circle**, and no end goes in before the first one. -/
theorem sevenEndsWindow_fair (hχ : Chooser χ) (tw : Twice col) (hσ : IsSSync σ) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : ∀ T, SevenEndsRuleFollows χ col σ c 0 T) :
    ∃ r, Circle (c r) ∧ (∀ r', r' < r → ¬ Circle (c r')) ∧ (∀ r', r' < r → ¬ Departure (c r') (c (r' + 1))) ∧ (sevenEndsRuleBusy c 0 r).card = 1 := by
  obtain ⟨T, E⟩ := exists_epochsBetween hσ.2 6 0
  obtain ⟨r, -, hC, first, -, D⟩ := sevenEndsWindow_reach hχ tw I c0 (F T) E
  exact ⟨r, hC, first, D, sevenEndsWindow_once hχ tw I c0 (F r) hC first⟩

end Run

end

end MobilityMatters.Survey.Separation.Opaque.SevenEndsWindow
