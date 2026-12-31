module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesHeir

/-!
# Six robots: `Goal3` is not lost from the end phase, and what follows a way in from `SixGoalEndsPairLossesShutCall`

Hub task #8163 (continues #8148, `Opaque/SixGoalEndsPairLossesHeir.lean`, and #8133, `Opaque/SixGoalEndsPairLossesCall.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19; the end phase to Lemma 6, p. 22).  No survey row is booked.

**PARTIAL.  Item (5) is settled in full.  Of item (2) the joining lemma is proved, for item (1) an exact alternative; whether a whole `Loss` comes in a run stays OPEN, and so do items (3) and (4).**  Proved for every choice:

* **Item (5): `Goal3` can NOT be lost from the end phase `Last3`** (`_last`, any number of robots).  With two colours, once `Last3` holds it holds in every later round, so `Goal3` does too, and no end goes in any more.
  So `Goal3` is lost only in a round that starts in a full semicircle, with two colours, and with `Last3` in no round up to then (`_lostOnly`).  That it is lost there is `sixGoalEndsPairLossesCall_leaves`.
* **Item (2), the joining lemma** (`_first`): a first loss in round `r` (tame, at most one heir place taken, `SixGoalEndsPairLossesShutCall`, the end `e` goes in), then `SixGoalEndsPairLossesHeirWay` in a round `s > r`, and no full semicircle between, give `SixGoalEndsPairLossesCallLoss` from `r` on.
  Then `r + 2 ≤ s`: the start of a second loss is never the state right after the first one, as in that state there is no `Pair`.
* **Item (1), what follows `SixGoalEndsPairLossesHeirWay`** (`_after`): exactly one of two things.  `Goal3` comes before any other way in; or another way in comes first, at least three rounds after this one, and then `SixGoalEndsPairLossesCallLoss` holds, with the loss of `HeirWay` as its FIRST loss.
  Which of the two comes is not decided.  If `HeirWay` comes again and again, `Goal3` holds in no round (`_again`).

No residual is made smaller here: `SixGoalEndsPairLossesCallLoss` is unchanged.

`Departure`, "way in", "loss": an end goes in.  "Tame": `SixGoalEndsPairLossesCasesTame`.  "Heir place": the place of the circle over the ends at the angle `brk m` on either side.  `Pair o p e f`: `e` (on the side of `o`) and `f` are the ends, level, all others lower.  `Goal3`: the full semicircle (`Circle`), or two colours and the end phase (`Last3`).

## Status

All names start with `sixGoalEndsPairLossesFollow`; the table leaves this out.  "Run" stands for the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots).
"Loss in `r`" stands for four hypotheses: `SixGoalEndsPairLossesCasesTame (c r) a b`, `SixGoalEndsPairLossesShutOne m (c r) a b`, `SixGoalEndsPairLossesShutCall m col (c r) o e f x`, and `o * c (r + 1) e 0 < o * c r e 0`.  PROVED: axioms `propext`, `Classical.choice`, `Quot.sound` only.

| statement | name | status and hypotheses |
|---|---|---|
| **from `Last3` on: `Last3`, `Goal3` and no way in, in every round** | `_last` | PROVED, `n` robots.  `Run (step5 χ) col σ c` (any `χ`); `TwoColours col`; `Last3` in round `t` |
| one round from `Last3`: `Last3` again, and no end goes in | `_lastRound` | PROVED, `n` robots.  Every colour on two robots; `TwoColours col`; distinct places; `Last3`; signs `1` or `-1` |
| **a round that loses `Goal3` starts in a full semicircle, there are two colours, and `Last3` held in no round up to it** | `_lostOnly` | PROVED, `n` robots.  `Run (step5 χ) col σ c` (any `χ`); `Goal3` in round `r` and not in round `r + 1` |
| right after a loss of one end there is no `Pair` | `_gap` | PROVED, six robots.  Run; tame and `SixGoalEndsPairLossesShutOne` in round `r`; `Departure` in it |
| **a loss and any later way in: `SixGoalEndsPairLossesCallLoss` from `r` on, and the later way in is at least three rounds later** | `_two` | PROVED, six robots.  Run; Loss in `r`; `r < t`; `Departure` in round `t`; no `Circle` from `r + 1` to before `t` |
| **a first loss and `SixGoalEndsPairLossesHeirWay` after it: `SixGoalEndsPairLossesCallLoss`, and `r + 2 ≤ s`** | `_first` | PROVED, six robots.  Run; Loss in `r`; `r < s`; `HeirWay` in round `s`; no `Circle` from `r + 1` to `s` |
| **after `HeirWay`: `Goal3` before any other way in, or `SixGoalEndsPairLossesCallLoss`; exactly one** | `_after` | PROVED, six robots.  Run; `HeirWay` in round `s` |
| `HeirWay` again and again: `Goal3` in no round | `_again` | PROVED, six robots.  Run; for every `S` a round `s ≥ S` with `HeirWay` |

## The argument

* **`_last`.**  `Last3` gives the invariant `ThreeInside.Phase` (`last_phase`).  In it `step5` does what `revStep3` does (`phase_step5`), a round keeps it (`Phase.step`), and it gives `Last3` back (`Phase.last`).  Only robots between the ends move in it (`Phase.step_eq`), so no end goes in.
* **`_two`.**  Take the next way in after `r`.  `sixGoalEndsPairLossesShut_chain` gives the new `Pair` and its rounds, `sixGoalEndsPairLossesCall_before` the round in `SixGoalEndsPairLossesCallLong`.  The ends and the outermost robot are unique, so they are those of the first loss.  By `_gap` the new `Pair` comes at least two rounds after `r`.
* **`_after`.**  Take the first round from `s + 2` on with `Goal3` or a way in.  There is one: without a further way in `Goal3` comes (`sixGoalEndsFarLandings_finite`).

## What is not covered

* **Item (1): which of the two alternatives of `_after` comes**, in the runs of `sixGoalEndsPairLossesHeir_call` and `_wrong` or in any other.  No run with two losses one after the other is given, and none is excluded.
* **Item (2): the start of `sixGoalEndsPairLossesHeir_call` from an earlier round, and a run with a first loss before it.**  `_first` has the first loss as a hypothesis; it is not shown that its hypotheses hold together in a run.
* **Item (3), gap (b) of #8133**: whether a hidden robot outside the disc may dive.  Not treated.
* **Item (4)**: whether every admitted fair run reaches `Goal3`, or some run has infinitely many losses.  `_again` has a hypothesis that is not shown to hold in a run.
* A smaller residual than `SixGoalEndsPairLossesCallLoss`.
* Any bound on the number of rounds, epochs or losses before `Goal3`; whether the three rounds of `_two` and `_after` are best possible.
* `HeirWay` asks that the heir comes in the round just before the way in.  A second loss of `SixGoalEndsPairLossesCallLoss` may come later than that; the converse of `_first` is not claimed.
* Any other number of robots in `_gap`, `_two`, `_first`, `_after`, `_again`.
* The algorithm as printed, and Theorem 1 of the paper.

Everything marked PROVED is a proof in Lean; no computation is used, and no search or simulation was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesFollow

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
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
open MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsNever
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsReturn
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLow
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLate
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingThree
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingFew
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothOne
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairStays
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairReturns
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base)
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLosses
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCases
open MobilityMatters.Survey.Separation.Opaque.FiveGoal (FiveGoalHull)
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam unitOf flip_fst flip_snd)
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_refl)
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (NoH diam_ends ends_unique noH_of_gw Opened PTwo0 One two_round one_round none_round)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (Fall Hang Rises Lands Arc5 exists_fall first_round fresh5)
open MobilityMatters.Survey.Separation.Opaque.FiveLemma5 (Kp Lead kp_step led_round num_of lemma5R_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (keepsDistinct_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (waiting_step5)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (Fix Phase last_phase)
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (pl)
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree
open MobilityMatters.Survey.Separation.Opaque.SevenEndsRule
open MobilityMatters.Survey.Separation.Opaque.SevenEndsLandings
open MobilityMatters.Survey.Separation.Opaque.SevenEndsWindow
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesShut
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsFarLandings (sixGoalEndsFarLandings_run sixGoalEndsFarLandings_finite)
open MobilityMatters.Survey.Separation.Opaque.SevenEndsReturn
open MobilityMatters.Survey.Separation.Opaque.SevenEndsFourBest (sevenEndsFourBest_twice)

open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCall
open MobilityMatters.Survey.Separation.Opaque.SixGoalComeBack (sixGoalComeBack_sameEnds)


open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesHeir

noncomputable section

open Classical

/-! ## Item (5): from the end phase `Goal3` is not lost -/

section Last

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r t : ℕ}

/-- **One round from the end phase**: it is the end phase again, and no end goes in. -/
theorem sixGoalEndsPairLossesFollow_lastRound {p : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} (tw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (h : Last3 col p) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Last3 col (step5 χ n m col τ s p) ∧ ¬ Departure p (step5 χ n m col τ s p) := by
  obtain ⟨a, b, R, F, I⟩ := last_phase tw h2 hp h
  rw [phase_step5 χ F I τ hs]
  refine ⟨ThreeInside.Phase.last F (I.step F τ hs).1, ?_⟩
  rintro ⟨o, e, ho, O, lt⟩
  rw [I.step_eq F τ hs] at lt
  by_cases T : e ∈ τ ∧ ThreeInside.Top R col a b p e
  · obtain ⟨ea, eb⟩ := StageGrid.mem_body.1 T.2.1
    have g1 := StageInside.left_lt I.diam ea
    have g2 := StageInside.lt_right I.diam eb
    have k1 := O.le a
    have k2 := O.le b
    rcases ho with rfl | rfl <;> linarith
  · simp only [ite_eq_right T] at lt
    exact lt_irrefl _ lt

/-- **Item (5): once the end phase is reached it stays, so `Goal3` stays, and no end goes in any more.** -/
theorem sixGoalEndsPairLossesFollow_last (hr : Run (step5 χ) col σ c) (h2 : TwoColours col) (h : Last3 col (c t)) : ∀ r, t ≤ r → Last3 col (c r) ∧ Goal3 n m col (c r) ∧ ¬ Departure (c r) (c (r + 1)) := by
  have key : ∀ r, t ≤ r → Last3 col (c r) := fun r hrt => by
    induction r, hrt using Nat.le_induction with
    | base => exact h
    | succ r _ ih =>
      obtain ⟨s, hs, e⟩ := hr.step r
      rw [e]; exact (sixGoalEndsPairLossesFollow_lastRound hr.twice h2 (hr.inj r) ih hs).1
  intro r hrt
  obtain ⟨s, hs, e⟩ := hr.step r
  exact ⟨key r hrt, Or.inr ⟨h2, key r hrt⟩, by rw [e]; exact (sixGoalEndsPairLossesFollow_lastRound hr.twice h2 (hr.inj r) (key r hrt) hs).2⟩

/-- **Where `Goal3` can be lost**: only in a round that starts in a full semicircle, with two colours, and if the end phase was in no round up to it. -/
theorem sixGoalEndsPairLossesFollow_lostOnly (hr : Run (step5 χ) col σ c) (h : Goal3 n m col (c r)) (h' : ¬ Goal3 n m col (c (r + 1))) : Circle (c r) ∧ TwoColours col ∧ ∀ t, t ≤ r → ¬ Last3 col (c t) := by
  have two : TwoColours col := by
    by_contra h2
    have D := oneColour_step5 χ n m col (c r) hr.twice h2 (hr.inj r) (h.resolve_right fun g => h2 g.1)
    obtain ⟨s, hs, e⟩ := hr.step r
    rw [e, D.2 _ s hs] at h'
    exact h' h
  have no : ∀ t, t ≤ r → ¬ Last3 col (c t) := fun t tr L => h' (sixGoalEndsPairLossesFollow_last hr two L (r + 1) (by omega)).2.1
  exact ⟨h.resolve_right fun g => no r le_rfl g.2, two, no⟩

end Last

/-! ## Two losses, one after the other -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {o : ℝ} {a b e f x h : Fin 6} {r s t : ℕ}

/-- **Right after a loss of one end there is no `Pair`**: the end that did not go in is alone on top. -/
theorem sixGoalEndsPairLossesFollow_gap (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (T : SixGoalEndsPairLossesCasesTame (c r) a b) (one : SixGoalEndsPairLossesShutOne m (c r) a b) (hd : Departure (c r) (c (r + 1))) (o' : ℝ) (y z : Fin 6) :
    ¬ Pair o' (c (r + 1)) y z := fun P => by
  obtain ⟨K, -, -, D⟩ := T
  obtain ⟨o, e, f, P0, -, h1, h2⟩ := sixGoalEndsPairLossesShut_oneEnd hχ hr D.pair one hd
  obtain ⟨u, w, -, -, -, -, low, -⟩ := sixGoalEndsPairLosses_oneIn hχ hr P0 h1 h2
  have lev := P.lev
  by_cases zf : z = f
  · subst zf
    have := low y P.ne.symm
    linarith
  · have h3 := low z zf
    by_cases yf : y = f
    · rw [yf] at lev; linarith
    · have := P.low f (Ne.symm yf) (Ne.symm zf)
      linarith

/-- **A loss from `SixGoalEndsPairLossesShutCall` and any later way in, without the full semicircle between them, are a `SixGoalEndsPairLossesCallLoss`**; the later way in is at least three rounds later. -/
theorem sixGoalEndsPairLossesFollow_two (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (T : SixGoalEndsPairLossesCasesTame (c r) a b) (one : SixGoalEndsPairLossesShutOne m (c r) a b) (C : SixGoalEndsPairLossesShutCall m col (c r) o e f x) (he : o * c (r + 1) e 0 < o * c r e 0)
    (rt : r < t) (ht : Departure (c t) (c (t + 1))) (nC : ∀ k, r + 1 ≤ k → k < t → ¬ Circle (c k)) : SixGoalEndsPairLossesCallLoss m col c r ∧ r + 3 ≤ t := by
  have P0 := C.1
  have X := C.2.2.1
  have hd : Departure (c r) (c (r + 1)) := ⟨o, e, P0.ho, P0.he, he⟩
  have hex : ∃ k, r < k ∧ Departure (c k) (c (k + 1)) := ⟨t, rt, ht⟩
  obtain ⟨t', g1, g2, hle, hmin⟩ : ∃ t', r < t' ∧ Departure (c t') (c (t' + 1)) ∧ t' ≤ t ∧ ∀ k, r + 1 ≤ k → k < t' → ¬ Departure (c k) (c (k + 1)) :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, Nat.find_min' hex ⟨rt, ht⟩, fun k k1 k2 g => Nat.find_min hex k2 ⟨k1, g⟩⟩
  obtain ⟨v, s, a', b', o', e', f', x', v1, s1, s2, P1, -, h1, h2, X', Pv, -, St, hh, -, -, -⟩ := sixGoalEndsPairLossesShut_chain hχ hr T one hd g1 hmin g2 fun k k1 k2 => nC k k1 (by omega)
  have same : o' = o := by
    by_contra no
    have k : o = -o' := by rcases P0.ho with rfl | rfl <;> rcases P1.ho with rfl | rfl <;> first | exact absurd rfl no | norm_num
    subst k
    obtain rfl := outer_unique P0.he P1.hf
    linarith
  subst same
  obtain rfl := outer_unique P0.he P1.he
  obtain rfl := outer_unique P0.hf P1.hf
  obtain ⟨S₁, hS₁, es⟩ := hr.step r
  have he' := he
  rw [es] at he'
  have x1 := (fiveAfterBoth_outer (m := m) (col := col) hχ (hr.inj r) P0 hS₁ he' X).2
  have x2 := (fiveAfterBoth_outer (m := m) (col := col) hχ (hr.inj r) P0 hS₁ he' X').2
  have xx : x' = x := by
    by_contra no
    exact lt_asymm (x1 x' no) (x2 x (Ne.symm no))
  subst xx
  have v2 : r + 2 ≤ v := by
    by_contra k
    obtain rfl : v = r + 1 := by omega
    exact sixGoalEndsPairLossesFollow_gap hχ hr T one hd _ _ _ Pv
  obtain ⟨s', k1, k2, ea, eb, L⟩ := sixGoalEndsPairLossesCall_before hχ hr (fun k k1 k2 => (St k k1 k2).1) hh (by omega) (fun k k1 k2 => hmin k (by omega) k2) g2 fun k k1 k2 => nC k (by omega) (by omega)
  have nb : ¬ SixGoalEndsPairLossesBothIn (c r) (c (r + 1)) := by
    obtain ⟨K, -, -, D⟩ := id T
    exact sixGoalEndsPairLossesShut_notBoth hχ hr D.pair one
  have nb' : ¬ SixGoalEndsPairLossesBothIn (c t') (c (t' + 1)) := by
    obtain ⟨S, O⟩ := St t' (by omega) le_rfl
    obtain ⟨K, -, -, D⟩ := id S
    exact sixGoalEndsPairLossesShut_notBoth hχ hr D.pair O
  exact ⟨⟨r, v, s', t', a', b', _, _, _, _, le_rfl, by omega, k1, k2, hd, hmin, g2, C, h1, h2, Pv, St, hh, ea, eb, L, nb, nb'⟩, by omega⟩

/-- **Item (2), the joining lemma: a first loss, then `SixGoalEndsPairLossesHeirWay`**, without the full semicircle between them, are a `SixGoalEndsPairLossesCallLoss`; and the state of round `s` is not the one right after the first loss. -/
theorem sixGoalEndsPairLossesFollow_first {a' b' e' f' x' : Fin 6} {o' : ℝ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (T : SixGoalEndsPairLossesCasesTame (c r) a b) (one : SixGoalEndsPairLossesShutOne m (c r) a b) (C : SixGoalEndsPairLossesShutCall m col (c r) o e f x)
    (he : o * c (r + 1) e 0 < o * c r e 0) (rs : r < s) (W : SixGoalEndsPairLossesHeirWay m col c s a' b' o' e' f' x' h) (nC : ∀ k, r + 1 ≤ k → k ≤ s → ¬ Circle (c k)) : SixGoalEndsPairLossesCallLoss m col c r ∧ r + 2 ≤ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hd, -, -⟩ := W
  obtain ⟨L, k⟩ := sixGoalEndsPairLossesFollow_two hχ hr T one C he (t := s + 1) (by omega) hd fun k k1 k2 => nC k k1 (by omega)
  exact ⟨L, by omega⟩

/-- **Item (1), what follows `SixGoalEndsPairLossesHeirWay`: exactly one of two things.**  `Goal3` comes before any other way in; or another way in comes first, at least three rounds after the one of `HeirWay`, and the two are a `SixGoalEndsPairLossesCallLoss`. -/
theorem sixGoalEndsPairLossesFollow_after (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalEndsPairLossesHeirWay m col c s a b o e f x h) :
    Xor (∃ t, s + 2 ≤ t ∧ Goal3 6 m col (c t) ∧ ∀ k, s + 2 ≤ k → k < t → ¬ Departure (c k) (c (k + 1)))
      (∃ t, s + 4 ≤ t ∧ Departure (c t) (c (t + 1)) ∧ (∀ k, s + 2 ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) ∧ (∀ k, s + 2 ≤ k → k ≤ t → ¬ Goal3 6 m col (c k)) ∧ SixGoalEndsPairLossesCallLoss m col c (s + 1)) := by
  obtain ⟨-, ⟨T, one⟩, -, -, -, -, -, -, C, -, he, -⟩ := W
  have hex : ∃ t, s + 2 ≤ t ∧ (Goal3 6 m col (c t) ∨ Departure (c t) (c (t + 1))) := by
    by_contra no
    push Not at no
    obtain ⟨t, h1, h2⟩ := sixGoalEndsFarLandings_finite (T := s + 2) hχ hr (fun k hk => (no k hk).2) (s + 2)
    exact (no t h1).1 h2
  obtain ⟨t, t1, t2, hmin⟩ : ∃ t, s + 2 ≤ t ∧ (Goal3 6 m col (c t) ∨ Departure (c t) (c (t + 1))) ∧ ∀ k, s + 2 ≤ k → k < t → ¬ Goal3 6 m col (c k) ∧ ¬ Departure (c k) (c (k + 1)) :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k k1 k2 => not_or.1 fun g => Nat.find_min hex k2 ⟨k1, g⟩⟩
  by_cases G : Goal3 6 m col (c t)
  · refine Or.inl ⟨⟨t, t1, G, fun k k1 k2 => (hmin k k1 k2).2⟩, ?_⟩
    rintro ⟨u, u1, u2, -, u4, -⟩
    rcases lt_or_ge u t with ut | ut
    · exact (hmin u (by omega) ut).2 u2
    · exact u4 t t1 ut G
  · have hd := t2.resolve_left G
    obtain ⟨L, k⟩ := sixGoalEndsPairLossesFollow_two hχ hr T one C he (t := t) (by omega) hd fun k k1 k2 g => (hmin k (by omega) k2).1 (Or.inl g)
    refine Or.inr ⟨⟨t, by omega, hd, fun k k1 k2 => (hmin k k1 k2).2, fun k k1 k2 => ?_, L⟩, ?_⟩
    · rcases k2.lt_or_eq with g | rfl
      · exact (hmin k k1 g).1
      · exact G
    · rintro ⟨u, u1, u2, u3⟩
      rcases lt_trichotomy u t with ut | rfl | ut
      · exact (hmin u u1 ut).1 u2
      · exact G u2
      · exact u3 t t1 ut hd

/-- If `SixGoalEndsPairLossesHeirWay` comes again and again, `Goal3` holds in no round. -/
theorem sixGoalEndsPairLossesFollow_again (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (I : ∀ S, ∃ s, S ≤ s ∧ ∃ a b o e f x h, SixGoalEndsPairLossesHeirWay m col c s a b o e f x h) (t : ℕ) : ¬ Goal3 6 m col (c t) :=
  sixGoalEndsPairLossesCall_never hχ hr (fun S => by
    obtain ⟨s, h1, a, b, o, e, f, x, h, -, -, -, -, -, -, -, -, -, hd, -, -⟩ := I S
    exact ⟨s + 1, by omega, hd⟩) t

end Six

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesFollow
