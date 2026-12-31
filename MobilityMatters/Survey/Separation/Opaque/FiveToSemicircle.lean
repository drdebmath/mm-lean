module

public import MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
public import MobilityMatters.Survey.Separation.Opaque.FiveInsideLosses
public import MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
public import MobilityMatters.Survey.Separation.Opaque.FiveWaiting

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: four robots, from the first pair of level ends to the first full semicircle

Hub task #7331 (continues #7316, `Opaque/FiveFirstPair.lean`, #7280, `Opaque/FiveFourWhole.lean`, and #7315, `Opaque/FiveInsideLosses.lean`), on **our revised
program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434,
pp. 17-23; the way to the semicircle is Lemma 3, pp. 18-19).  **Four robots come from every start within 108 epochs to a full semicircle or to the final
state.**  This is a partial result: what comes after the full semicircle is not treated here, and **it is not proved that four robots separate**.  No survey row
is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.
`Pair o p e f`: `e`, `f` are the two ends, level, all others strictly lower.  `Departure`: an end goes inside in this round.  `Circle`: all robots are on one
semicircle.  `Done`: the final state, separated, and nobody ever moves again.  The *disc* is the one over the two ends.

| source | Lean name | status |
|---|---|---|
| **(1) losses `≤` wild rounds `+ 15` from a `Pair` until the first full semicircle** | `fiveInsideLosses_until` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` in round `t`, no `Circle` from `t` to `T - 1`; `hB` of #7315 is no longer a hypothesis |
| the goal: `Circle` or `Done` | `FiveToSemicircleGoal` | DEFINED |
| a round, a stretch of rounds, with a `Pair`, no `Departure`, no `Circle`, and not `Done` for the stretch | `FiveToSemicircleRound`, `FiveToSemicircleStretch`, `fiveToSemicircle_stretch` | DEFINED, and PROVED from `Chooser χ`, `Run`, `Pair` in round `t`, no `Departure`, no goal |
| **case list, the ends**: an end rests if it sees nobody outside the disc; an active end that sees somebody outside goes out by three times its way to every lower robot in sight | `fiveToSemicircle_rest`, `fiveToSemicircle_active`, `fiveToSemicircle_out` | PROVED, hypothesis: such a round |
| **case list, the lower robots**: only a robot in the disc moves, and where it lands | `fiveToSemicircle_moveIn`, `fiveToSemicircle_landing` | PROVED, hypothesis: such a round |
| a robot in the disc that hides an outside robot from an end moves when it is active | `fiveToSemicircle_hider` | PROVED, hypotheses: `Chooser χ`, distinct robots, `Pair`, signs `1` or `-1` |
| case: a robot is outside the disc; not for three epochs | `fiveToSemicircle_comesIn` | PROVED, hypothesis: such a stretch |
| case: different columns, both lower robots in the disc; not for three epochs; the columns stay different and nobody leaves the disc | `fiveToSemicircle_apart`, `fiveToSemicircle_differ`, `fiveToSemicircle_keepIn` | PROVED, hypothesis: such a stretch, such a round |
| case: both lower robots in one column; not for nine epochs | `fiveToSemicircle_nine` | PROVED, hypothesis: such a stretch |
| **the goal within 15 epochs from a `Pair`, if no end goes inside** | `fiveToSemicircle_fifteen` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` in round `t`, no `Departure` |
| **the goal within 69 epochs from a `Pair`** | `fiveToSemicircle_comes` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` in round `t` |
| the goal within 108 epochs from every start | `fiveToSemicircle_start` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4` |
| **(2) at most 69 quiet epochs (no end moves) from a `Pair` to the goal** | `fiveToSemicircle_quiet` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` in the first round, disjoint epochs, the goal is not reached before the last one ends |
| **(3) at most 69 epochs in which an end goes further out, from a `Pair` to the goal** | `fiveToSemicircle_wides` | PROVED, the same hypotheses |
| (2), (3) with `Goal3` (`Circle`, or two colours and `Last3`) in place of the goal here | no name | NOT STATED: that a final state with somebody inside is `Last3` is not proved |
| a bound on the rounds | no name | NOT STATED: in SSYNC an epoch has no bounded length |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as an all-choices statement for every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements, for every `n` and from every state with level ends | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

The numbers are not sharp: the search needs at most 4 epochs from a `Pair`.  (2) and (3) hold because *all* epochs together are bounded, so they are no separate
bounds.

## The argument

Let `e`, `f` be the ends, `j`, `k` the lower robots; no end goes inside, and the goal is not reached.  Then some robot moves whenever it is active
(`FiveWaiting.waiting_step5`), so in every epoch something changes.
* **Outside for three epochs.**  Let `k` be outside.  It rests.  If `e` sees it, `e` goes out in the next epoch, and then `k` is not deeper than its way to the column of
  `e`; this stays.  If `j` hides it from `e`: after one epoch `j` is in the disc, or `e` moved and the line is broken; in the second epoch `j` moves off the line, and no
  later move of `j` comes back to it.  In the third epoch `e` goes out.  The same holds for `f`, and a robot that is not deeper than its way to both columns is in the disc.
* **Different columns.**  Every move is shorter than a third of the way to the other column.  With both in the disc the ends rest, and every move lowers a rank:
  a rational place of the semicircle `2`, inside `1`, another place of the semicircle `0`.  The sum is at most `3`, and `0` is a full semicircle.
* **One column.**  If one robot moves alone, the columns are different.  After at most three epochs both are in the disc, and within one epoch both move.  The lower
  one ends on the semicircle at no rational place, where it rests while the other one is in the disc: one epoch more.  If the upper one sinks below it and out of the
  disc, both are in the disc again after three epochs, but now an end went out, and it is three times as far away as the robots are deep; so after the next common move, one
  epoch later, the upper one is in the disc.  Together `3 + 1 + 3 + 1 + 1 = 9`.
* **Together** `9 + 3 + 3 = 15`.  An end goes inside at most once (`fiveFourWhole_once`); then the next `Pair` comes within 39 epochs (`fiveFirstPair_comes`): `15 + 39 + 15 = 69`.

For five robots or more several steps fail: a lower robot can be hidden from both ends, and the landing is known for one other robot in sight only.

## The search before the proof

Scratch program, about 12 CPU-minutes, in the notes of #7331 (not in the repository); exact arithmetic in `ℚ(2 cos (π / 8))`; the free places of the moves are samples; legal
views and `Hold4` are not simulated, and runs in which an end goes inside are stopped (105).  38584 starts, 4033 idle, the others planted (a robot hidden from an end 4174, one column
24581, mixed 5796): all others reach the semicircle in at most 4 epochs, at most 2 of them without a move of an end, at most 2 with an end that goes out.  Control with ends that
go out eight times less far: up to 8 epochs.  A second control, in which a robot on the semicircle that hides another one rests, gives the same numbers as the rule, so the search says
nothing about that part of the rule.  This is evidence, no proof.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveToSemicircle

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (hider5_moves loose5_iff waiting_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveMixedRounds
open MobilityMatters.Survey.Separation.Opaque.FiveInsideLosses
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind

noncomputable section

open Classical

/-! ## (1) The losses until the first full semicircle -/

/-- **(1) With four robots, from level ends above all others until the first full semicircle, there are at most 15 losses more than wild rounds**, for every
choice and every fair schedule.  `FiveInsideLosses.fiveInsideLosses_all` without its hypothesis on rounds in which both ends go inside. -/
theorem fiveInsideLosses_until {m : ℕ} {col : Fin 4 → Fin m} {o : ℝ} {e f : Fin 4} {χ : Choice} {σ : RoundSchedule (Fin 4)} {c : ℕ → Config 4} {t T : ℕ}
    (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f) (hC : ∀ k, t ≤ k → k < T → ¬ Circle (c k)) :
    fiveMixedRoundsCount (FiveMixedRoundsLoss c) t T ≤ fiveMixedRoundsCount (FiveMixedRoundsWild c) t T + 15 := by
  have h1 := fiveInsideLosses_all (T := T) hχ hr H fun r a b _ _ _ K h => not_lt.1 fun h' => hC r a b (fiveFourWhole_both hr rfl K h h')
  have h2 := fiveFourWhole_once hχ hr rfl H hC
  omega

/-! ## One move in the frame of the robot, with a second robot in its column -/

section Frame

variable {m : ℕ} {a b z w : P} {S : Finset P} {V : Finset (P × Fin m)} {χ : Choice}

theorem fiveToSemicircle_near (hw : w ∈ S) (h0 : w 0 = z 0) (h1 : w 1 < z 1) : near z S ≤ z 1 - w 1 := by
  have h := Distinct.lowOf_le hw fun q => dist q z
  have e : dist w z = z 1 - w 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h0, sub_self, abs_zero, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (abs_nonneg _), abs_of_neg (by linarith)]
    ring
  rw [e] at h; exact h

/-- A view with a robot that is not on the semicircle, in the column of the observer, is not legal. -/
theorem fiveToSemicircle_illegal (hab : a 0 < b 0) (hw : w ∈ V.image Prod.fst) (hzw : z ≠ w) (h0 : w 0 = z 0) (hwC : ¬ OnCirc a b w) :
    ¬ LegalAt a b z V := fun hL => by
  obtain ⟨⟨w', x⟩, hv, rfl⟩ := Finset.mem_image.1 hw
  have mw : Program.unit a b w' ∈ insert (viewAt a b z V).me ((viewAt a b z V).seen.image Prod.fst) :=
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(_, x), Finset.mem_image.2 ⟨(w', x), hv, rfl⟩, rfl⟩)
  have mz : Program.unit a b z ∈ insert (viewAt a b z V).me ((viewAt a b z V).seen.image Prod.fst) := Finset.mem_insert_self _ _
  refine (hL.2.2.1 _ mw (fun h => hwC ((unit_onC hab).1 h)) _ mz fun h => hzw (ThreeDistinct.unit_inj hab h)).1 ?_
  show (z 0 - midX a b) / radius a b = (w' 0 - midX a b) / radius a b
  rw [show w' 0 = z 0 from h0]

/-- **On the semicircle, with a robot in the same column that is not on it**: a move ends on the semicircle. -/
theorem fiveToSemicircle_circ (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst) (hb : b ∈ V.image Prod.fst)
    (hz : z ∉ V.image Prod.fst) (hw : w ∈ V.image Prod.fst) (h0 : w 0 = z 0) (hwl : w 1 < a 1) (hlt : z 1 < a 1) (hC : OnCirc a b z)
    (hwC : ¬ OnCirc a b w) (hne : midRule5By χ a b z V (V.image Prod.fst) ≠ z) : OnCirc a b (midRule5By χ a b z V (V.image Prod.fst)) := by
  have aw : a ≠ w := fun h => by rw [h] at hwl; exact lt_irrefl _ hwl
  have bw : b ≠ w := fun h => by rw [← h, hl] at hwl; exact lt_irrefl _ hwl
  have sl := (fiveSingleBlind_slide hχ hl hab ha hb hz hC hlt).1
  have d1 : ¬ ((∀ q, ¬ Loose a b (V.image Prod.fst) q) ∨ (Clean a b (V.image Prod.fst) ∧ LegalAt a b z V)) := by
    rintro (h | h)
    · exact h w ⟨hw, aw.symm, bw.symm, hwl, hwC⟩
    · exact fiveToSemicircle_illegal hab hw (fun h' => hz (by rw [h']; exact hw)) h0 hwC h.2
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1, ite_eq_left hC] at hne ⊢
  unfold circleRule5By at hne ⊢
  rw [ite_eq_right d1] at hne ⊢
  split_ifs at hne ⊢
  · exact sl
  · exact absurd rfl hne
  · exact sl
  · exact absurd rfl hne

/-- **In the disc, not on the semicircle, with a robot below in the same column**: a move is a short move down, not away from the middle column. -/
theorem fiveToSemicircle_sink (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst) (hb : b ∈ V.image Prod.fst)
    (hz : z ∉ V.image Prod.fst) (hw : w ∈ V.image Prod.fst) (h0 : w 0 = z 0) (hwz : w 1 < z 1) (hlt : z 1 < a 1) (hC : ¬ OnCirc a b z)
    (hne : midRule5By χ a b z V (V.image Prod.fst) ≠ z) :
    (midRule5By χ a b z V (V.image Prod.fst) 0 - z 0) * (z 0 - midX a b) ≤ 0 ∧ midRule5By χ a b z V (V.image Prod.fst) 1 < z 1 ∧
      z 1 - midRule5By χ a b z V (V.image Prod.fst) 1 < (z 1 - w 1) / 3 := by
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
    by_cases h : a 0 = z 0
    · exact ⟨b, hb, fun h' => by linarith⟩
    · exact ⟨a, ha, h⟩
  have sl : (sinkBy χ a b z (V.image Prod.fst) 0 - z 0) * (z 0 - midX a b) ≤ 0 ∧ sinkBy χ a b z (V.image Prod.fst) 1 < z 1 ∧
      z 1 - sinkBy χ a b z (V.image Prod.fst) 1 < (z 1 - w 1) / 3 := by
    have k1 := horiz_pos hc
    have k2 := fiveToSemicircle_near hw h0 hwz
    have k3 : 0 < min (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst)) := lt_min (near_pos ⟨w, hw⟩ hz) k1
    have k4 := min_le_left (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst))
    obtain ⟨v, hv, e⟩ := aim5_param (S := V.image Prod.fst) (z := z) hχ
      fun v => !₂[z 0 + v.1 * (inward a b z * (horiz z (V.image Prod.fst) / 3)),
        z 1 - v.2 * (min (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst)) / 3)]
    have e' : sinkBy χ a b z (V.image Prod.fst) = !₂[z 0 + v.1 * (inward a b z * (horiz z (V.image Prod.fst) / 3)),
        z 1 - v.2 * (min (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst)) / 3)] := e
    have d0 : sinkBy χ a b z (V.image Prod.fst) 0 - z 0 = v.1 * (inward a b z * (horiz z (V.image Prod.fst) / 3)) := by rw [e']; simp
    have d1 : z 1 - sinkBy χ a b z (V.image Prod.fst) 1 = v.2 * (min (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst)) / 3) := by
      rw [e']; simp
    have p1 := mul_pos hv.1.1 k1
    have p2 := mul_pos hv.2.1 k3
    have p3 := mul_lt_mul_of_pos_right hv.2.2 k3
    refine ⟨?_, by linarith, by linarith⟩
    rw [d0]
    unfold inward
    split_ifs with g
    · have := mul_pos p1 (sub_pos.2 g); linarith
    · have := mul_nonneg p1.le (sub_nonneg.2 (not_lt.1 g)); linarith
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1, ite_eq_right hC] at hne ⊢
  have d3 : (∃ q ∈ V.image Prod.fst, q 0 = z 0 ∧ q 1 < z 1) ∨ Flanked (V.image Prod.fst) z := Or.inl ⟨w, hw, h0, hwz⟩
  unfold looseRule5By at hne ⊢
  rw [ite_eq_left d3] at hne ⊢
  split_ifs at hne ⊢ <;> first | exact sl | exact absurd rfl hne

end Frame

/-! ## The state: two level ends and two lower robots -/

section State

variable {m : ℕ} {p q : Config 4} {col : Fin 4 → Fin m} {o : ℝ} {e f j k : Fin 4} {χ : Choice} {τ : Set (Fin 4)} {s : Fin 4 → ℝ}

/-- `j` and `k` are the two robots besides `e` and `f`. -/
structure FiveToSemicircleLow (e f j k : Fin 4) : Prop where
  je : j ≠ e
  jf : j ≠ f
  ke : k ≠ e
  kf : k ≠ f
  kj : k ≠ j

theorem fiveToSemicircle_lowSwap (L : FiveToSemicircleLow e f j k) : FiveToSemicircleLow e f k j := ⟨L.ke, L.kf, L.je, L.jf, L.kj.symm⟩

theorem fiveToSemicircle_lowFlip (L : FiveToSemicircleLow e f j k) : FiveToSemicircleLow f e j k := ⟨L.jf, L.je, L.kf, L.ke, L.kj⟩

theorem fiveToSemicircle_all (h : f ≠ e) (L : FiveToSemicircleLow e f j k) (i : Fin 4) : i = e ∨ i = f ∨ i = j ∨ i = k := by
  obtain ⟨k', h1, h2, h3, all⟩ := fiveFourWhole_four rfl h L.je L.jf
  have hk : k = k' := by
    rcases all k with h | h | h | h
    · exact absurd h L.ke
    · exact absurd h L.kf
    · exact absurd h L.kj
    · exact h
  rw [hk]; exact all i

theorem fiveToSemicircle_disc {a b z : P} : InDisc a b z ↔ Cap a b z := by
  unfold InDisc Cap midX radius
  rw [div_pow, sq_abs]
  constructor <;> intro h <;> linarith

theorem fiveToSemicircle_rim {a b z : P} : OnCirc a b z ↔ (z 1 - a 1) ^ 2 = (z 0 - a 0) * (b 0 - z 0) := by
  unfold OnCirc midX radius
  rw [div_pow, sq_abs]
  constructor <;> intro h <;> linarith

theorem fiveToSemicircle_discSwap (H : Pair o p e f) (y : P) : InDisc (p f) (p e) y ↔ InDisc (p e) (p f) y := by
  rw [fiveToSemicircle_disc, fiveToSemicircle_disc]
  unfold Cap
  rw [H.lev]
  constructor <;> intro h <;> linarith

/-- In the disc, in the coordinate of the side `o`. -/
theorem fiveToSemicircle_cap (H : Pair o p e f) (y : P) :
    InDisc (p e) (p f) y ↔ (y 1 - p e 1) ^ 2 ≤ (o * p e 0 - o * y 0) * (o * y 0 - o * p f 0) :=
  fiveToSemicircle_disc.trans (cap_sign H.ho _ _ _)

/-- If both lower robots are on the semicircle over the ends, it is full. -/
theorem fiveToSemicircle_full (H : Pair o p e f) (L : FiveToSemicircleLow e f j k) (hj : OnCirc (p e) (p f) (p j)) (hk : OnCirc (p e) (p f) (p k)) :
    Circle p := by
  have key : ∀ i, OnCirc (p e) (p f) (p i) → (p i 1 - p e 1) ^ 2 = (o * p e 0 - o * p i 0) * (o * p i 0 - o * p f 0) := fun i h => by
    have := fiveToSemicircle_rim.1 h
    rcases H.ho with h1 | h1 <;> rw [h1] <;> linarith
  refine fiveFourWhole_circle H fun i i1 i2 => ?_
  rcases fiveToSemicircle_all H.ne L i with h | h | h | h
  · exact absurd h i1
  · exact absurd h i2
  · rw [h]; exact key j hj
  · rw [h]; exact key k hk

/-! ### Who sees whom -/

theorem fiveToSemicircle_deep {a j k : Fin 4} (h : StageInside.Between p a j k) (hk : p k 1 < p a 1) : p k 1 < p j 1 := by
  obtain ⟨t, t0, t1, -, e1⟩ := h
  have := mul_pos (sub_pos.2 t1) (sub_pos.2 hk)
  linarith

theorem fiveToSemicircle_hides {a j k : Fin 4} (h : StageInside.Between p a j k) (h1 : j ≠ a) (h2 : j ≠ k) : ¬ SeesOpaque p a k := fun hs => by
  obtain ⟨t, t0, t1, e0, e1⟩ := h
  refine hs j h1 h2 ⟨1 - t, t, by linarith, t0, by ring, ?_⟩
  refine P_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [e0]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [e1]; ring

/-- The two lower robots see each other. -/
theorem fiveToSemicircle_seeLow (H : Pair o p e f) (L : FiveToSemicircleLow e f j k) : SeesOpaque p j k := by
  refine Distinct.sees_of fun l l1 l2 b b0 b1 _ e1 => ?_
  have h1 := mul_pos b0 (sub_pos.2 (H.low k L.ke L.kf))
  have h2 := mul_pos (sub_pos.2 b1) (sub_pos.2 (H.low j L.je L.jf))
  rcases fiveToSemicircle_all H.ne L l with h | h | h | h
  · rw [h] at e1; linarith
  · rw [h, H.lev] at e1; linarith
  · exact l1 h
  · exact l2 h

/-- An end sees a lower robot, if the other lower robot is not between them. -/
theorem fiveToSemicircle_seeEnd (H : Pair o p e f) (L : FiveToSemicircleLow e f j k) (h : ¬ StageInside.Between p e k j) : SeesOpaque p e j := by
  refine Distinct.sees_of fun l l1 l2 b b0 b1 e0 e1 => ?_
  have h1 := mul_pos b0 (sub_pos.2 (H.low j L.je L.jf))
  rcases fiveToSemicircle_all H.ne L l with h' | h' | h' | h'
  · exact l1 h'
  · rw [h', H.lev] at e1; linarith
  · exact l2 h'
  · rw [h'] at e0 e1; exact h ⟨b, b0, b1, e0.symm, e1.symm⟩

/-- The same for robots in one column. -/
theorem fiveToSemicircle_column (H : Pair o p e f) (L : FiveToSemicircleLow e f j k) (h : p j 0 = p k 0) : ¬ StageInside.Between p e k j := by
  rintro ⟨t, t0, t1, e0, -⟩
  have h1 := (H.strict L.je L.jf).2
  have h2 : (1 - t) * (o * p e 0 - o * p j 0) = 0 := by rw [h] at e0 ⊢; linear_combination (-o) * e0
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith

/-! ### The frame of a robot -/

theorem fiveToSemicircle_base (H : Pair o p e f) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ a b, ((a = f ∧ b = e) ∨ (a = e ∧ b = f)) ∧ Base (fl s p) a b ∧ ∀ i, i ≠ a → i ≠ b → fl s p i 1 < fl s p a 1 := by
  have key : ∀ {q : Config 4} {e f : Fin 4}, Pair 1 q e f → Base q f e ∧ ∀ i, i ≠ f → i ≠ e → q i 1 < q f 1 := fun {q e f} K => by
    have l := K.lt
    refine ⟨⟨K.lev, fun r hr => ?_, fun r hr => ?_, fun r h1 h2 => ?_, K.ne⟩, fun i h1 h2 => by rw [K.lev]; exact K.low i h2 h1⟩
    · by_cases h : r = e
      · rw [h]; linarith
      · linarith [(K.strict h hr).1]
    · by_cases h : r = f
      · rw [h]; linarith
      · linarith [(K.strict hr h).2]
    · rw [K.lev]; exact (K.low r h2 h1).ne
  have G := H.flip hs
  rcases G.ho with h | h
  · rw [h] at G
    obtain ⟨B, l⟩ := key G
    exact ⟨f, e, Or.inl ⟨rfl, rfl⟩, B, l⟩
  · rw [h] at G
    have G' := Pair.swap G
    rw [neg_neg] at G'
    obtain ⟨B, l⟩ := key G'
    exact ⟨e, f, Or.inr ⟨rfl, rfl⟩, B, l⟩

variable {A B : Fin 4}

theorem fiveToSemicircle_convCirc (H : Pair o p e f) {s : ℝ} (hs : s = 1 ∨ s = -1) (hAB : (A = f ∧ B = e) ∨ (A = e ∧ B = f)) (y : P) :
    OnCirc (fl s p A) (fl s p B) (Program.flip s y) ↔ OnCirc (p e) (p f) y := by
  rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact (fiveEndlessRun_circ_flip hs (p f) (p e) y).trans (fiveEndlessRun_circ_swap H.lev)
  · exact fiveEndlessRun_circ_flip hs (p e) (p f) y

theorem fiveToSemicircle_convDisc (H : Pair o p e f) {s : ℝ} (hs : s = 1 ∨ s = -1) (hAB : (A = f ∧ B = e) ∨ (A = e ∧ B = f)) (y : P) :
    InDisc (fl s p A) (fl s p B) (Program.flip s y) ↔ InDisc (p e) (p f) y := by
  have h0 : ∀ i, fl s p i 0 = s * p i 0 := fun i => flip_zero' _ _
  have h1 : ∀ i, fl s p i 1 = p i 1 := fun i => flip_one' _ _
  have hl := H.lev
  rw [fiveToSemicircle_disc, fiveToSemicircle_disc]
  unfold Cap
  rw [h0, h0, h1, flip_zero', flip_one']
  rcases hAB with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> rcases hs with h | h <;> rw [h] <;> (try rw [hl]) <;>
    constructor <;> intro h' <;> linarith

/-- The choice of a robot in its frame. -/
theorem fiveToSemicircle_step (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : j ∈ τ) :
    step5 χ 4 m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
  rw [← dest5 (hs j)]; exact ite_eq_left hσ

/-- **What a lower robot that moves sees and which rule it follows**, in its frame. -/
theorem fiveToSemicircle_rule (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (L : FiveToSemicircleLow e f j k)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : step5 χ 4 m col τ s p j ≠ p j) :
    SeesOpaque p j e ∧ InDisc (p e) (p f) (p j) ∧ ∃ A B, ((A = f ∧ B = e) ∨ (A = e ∧ B = f)) ∧
      fl (s j) p A 1 = fl (s j) p B 1 ∧ fl (s j) p A 0 < fl (s j) p B 0 ∧
      fl (s j) p A ∈ (globalView col (fl (s j) p) j).image Prod.fst ∧ fl (s j) p B ∈ (globalView col (fl (s j) p) j).image Prod.fst ∧
      fl (s j) p j ∉ (globalView col (fl (s j) p) j).image Prod.fst ∧ fl (s j) p k ∈ (globalView col (fl (s j) p) j).image Prod.fst ∧
      (∀ y ∈ (globalView col (fl (s j) p) j).image Prod.fst, y = fl (s j) p A ∨ y = fl (s j) p B ∨ y = fl (s j) p k) ∧
      fl (s j) p k 1 < fl (s j) p A 1 ∧ fl (s j) p j 1 < fl (s j) p A 1 ∧
      midRule5By χ (fl (s j) p A) (fl (s j) p B) (fl (s j) p j) (globalView col (fl (s j) p) j) ((globalView col (fl (s j) p) j).image Prod.fst) =
        Program.flip (s j) (step5 χ 4 m col τ s p j) ∧
      midRule5By χ (fl (s j) p A) (fl (s j) p B) (fl (s j) p j) (globalView col (fl (s j) p) j) ((globalView col (fl (s j) p) j).image Prod.fst) ≠
        fl (s j) p j := by
  have so : SeesOpaque p j e ∨ SeesOpaque p j f := (fiveFourWhole_seen rfl H L.je L.jf).imp StageInside.sees_symm StageInside.sees_symm
  have hσ : j ∈ τ := by by_contra h; exact hj (ite_eq_right h)
  obtain ⟨se, sf, hcap, -⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp H hs L.je L.jf so).resolve_left hj
  have e1 := fiveToSemicircle_step (m := m) (col := col) (χ := χ) (p := p) hs hσ
  obtain ⟨a, b, hab, B, low⟩ := fiveToSemicircle_base H (hs j)
  have hq := fl_inj (hs j) hp
  have ja : j ≠ a := by rcases hab with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [L.jf, L.je]
  have jb : j ≠ b := by rcases hab with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [L.je, L.jf]
  have ka : k ≠ a := by rcases hab with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [L.kf, L.ke]
  have kb : k ≠ b := by rcases hab with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [L.ke, L.kf]
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have sa : SeesOpaque (fl (s j) p) j a := (sv a).2 (by rcases hab with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [sf, se])
  have sb : SeesOpaque (fl (s j) p) j b := (sv b).2 (by rcases hab with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [se, sf])
  have hr := (mid5_sees (col := col) (χ := χ) B ja jb sa sb).1
  have hx : Program.flip (s j) (step5 χ 4 m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by
    rw [e1]; exact Program.flip_flip (hs j) _
  refine ⟨se, fiveToSemicircle_disc.2 hcap, a, b, hab, B.level, B.lt, mem_vis.2 ⟨a, ja.symm, sa, rfl⟩, mem_vis.2 ⟨b, jb.symm, sb, rfl⟩,
    own_not hq, mem_vis.2 ⟨k, L.kj, (sv k).2 (fiveToSemicircle_seeLow H L), rfl⟩, fun y hy => ?_, low k ka kb, low j ja jb, ?_, ?_⟩
  · obtain ⟨i, i1, -, rfl⟩ := mem_vis.1 hy
    rcases fiveToSemicircle_all H.ne L i with h | h | h | h
    · rcases hab with ⟨-, h'⟩ | ⟨h', -⟩
      · right; left; rw [h, h']
      · left; rw [h, h']
    · rcases hab with ⟨h', -⟩ | ⟨-, h'⟩
      · left; rw [h, h']
      · right; left; rw [h, h']
    · exact absurd h i1
    · right; right; rw [h]
  · rw [hx]; exact hr.symm
  · intro h
    rw [← hr] at h
    refine hj ?_
    rw [e1, h]; exact Program.flip_flip (hs j) _

/-- **Where a lower robot lands.** -/
theorem fiveToSemicircle_move (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (L : FiveToSemicircleLow e f j k) (hC : ¬ Circle p)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : step5 χ 4 m col τ s p j ≠ p j) :
    FiveSingleBlindMove (p e) (p f) (p j) (p k) (step5 χ 4 m col τ s p j) := by
  obtain ⟨-, -, A, B, hAB, hl, hab, ha, hb, hz, hw, hS, hwl, hlt, hx, hne⟩ := fiveToSemicircle_rule hχ hp H L hs hj
  have M := fiveSingleBlind_frame (Fin.pos (col j)) hχ hl hab ha hb hz hw hS hwl hlt (fun h1 h2 =>
    hC (fiveToSemicircle_full H L ((fiveToSemicircle_convCirc H (hs j) hAB (p j)).1 h1) ((fiveToSemicircle_convCirc H (hs j) hAB (p k)).1 h2))) hne
  rw [hx] at M
  rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at M
  · exact fiveSingleBlind_swap H.lev (fiveSingleBlind_flip (hs j) M)
  · exact fiveSingleBlind_flip (hs j) M

/-- From the semicircle, with the other lower robot in the same column and not on it, a robot moves along the semicircle only. -/
theorem fiveToSemicircle_along (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (L : FiveToSemicircleLow e f j k)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h0 : p j 0 = p k 0) (h1 : OnCirc (p e) (p f) (p j)) (h2 : ¬ OnCirc (p e) (p f) (p k))
    (hj : step5 χ 4 m col τ s p j ≠ p j) : OnCirc (p e) (p f) (step5 χ 4 m col τ s p j) := by
  obtain ⟨-, -, A, B, hAB, hl, hab, ha, hb, hz, hw, -, hwl, hlt, hx, hne⟩ := fiveToSemicircle_rule hχ hp H L hs hj
  have g0 : ∀ i, fl (s j) p i 0 = s j * p i 0 := fun i => flip_zero' _ _
  have M := fiveToSemicircle_circ hχ hl hab ha hb hz hw (by rw [g0, g0, h0]) hwl hlt ((fiveToSemicircle_convCirc H (hs j) hAB (p j)).2 h1)
    (fun h => h2 ((fiveToSemicircle_convCirc H (hs j) hAB (p k)).1 h)) hne
  rw [hx] at M
  exact (fiveToSemicircle_convCirc H (hs j) hAB _).1 M

/-- The upper one of two robots in one column makes a short move down, not away from the middle column. -/
theorem fiveToSemicircle_sinks (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (L : FiveToSemicircleLow e f j k)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h0 : p j 0 = p k 0) (h1 : ¬ OnCirc (p e) (p f) (p j)) (h2 : p k 1 < p j 1)
    (hj : step5 χ 4 m col τ s p j ≠ p j) :
    (step5 χ 4 m col τ s p j 0 - p j 0) * (p j 0 - (p e 0 + p f 0) / 2) ≤ 0 ∧ step5 χ 4 m col τ s p j 1 < p j 1 ∧
      p j 1 - step5 χ 4 m col τ s p j 1 < (p j 1 - p k 1) / 3 := by
  obtain ⟨-, -, A, B, hAB, hl, hab, ha, hb, hz, hw, -, hwl, hlt, hx, hne⟩ := fiveToSemicircle_rule hχ hp H L hs hj
  have g0 : ∀ i, fl (s j) p i 0 = s j * p i 0 := fun i => flip_zero' _ _
  have g1 : ∀ i, fl (s j) p i 1 = p i 1 := fun i => flip_one' _ _
  have M := fiveToSemicircle_sink hχ hl hab ha hb hz hw (by rw [g0, g0, h0]) (by rw [g1, g1]; exact h2) hlt
    (fun h => h1 ((fiveToSemicircle_convCirc H (hs j) hAB (p j)).1 h)) hne
  rw [hx] at M
  unfold midX at M
  rw [flip_zero', flip_one', g0, g0, g0, g1, g1] at M
  obtain ⟨M1, M2, M3⟩ := M
  refine ⟨?_, M2, M3⟩
  rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] at M1 <;> rcases hs j with h | h <;> rw [h] at M1 <;> linarith

/-- **A move is shorter than a third of the way to every other column.** -/
theorem fiveToSemicircle_short (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (L : FiveToSemicircleLow e f j k) (hC : ¬ Circle p)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : step5 χ 4 m col τ s p j ≠ p j) :
    ∀ r, p r 0 ≠ p j 0 → |step5 χ 4 m col τ s p j 0 - p j 0| < |p r 0 - p j 0| / 3 := by
  have je := L.je
  have jf := L.jf
  obtain ⟨s1, s2⟩ := H.strict je jf
  have hmid := (fiveFourWhole_mid (m := m) (col := col) (τ := τ) hχ hp rfl H hC hs je jf).resolve_left hj
  obtain ⟨se, -⟩ := fiveToSemicircle_rule hχ hp H L hs hj
  have h : Kind5 m p col j (step5 χ 4 m col τ s p j) := kind_step hχ hp hs j
  generalize step5 χ 4 m col τ s p j = x at h hj hmid ⊢
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h1, -, -, -, -, -⟩ | ⟨a, b, hl, hab, -, si, -, -, -, hr, -, -⟩
  · exact absurd h hj
  · exfalso
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2
    · rcases h f jf.symm with h | ⟨h, -⟩ <;> linarith
    · rcases h e je.symm with h | ⟨h, -⟩ <;> linarith
  · exfalso
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2
    · rcases h e je.symm with h | ⟨h, -⟩ <;> linarith
    · rcases h f jf.symm with h | ⟨h, -⟩ <;> linarith
  · exact h1
  · exfalso
    by_cases ht : p a 1 = p e 1
    · exact hmid.1 a b hl hab (by rw [ht]; exact H.low j je jf) hr
    · have hO := si e je.symm se
      unfold OnCirc midX at hO
      rw [radius_of hab] at hO
      have h1 := (H.strict (j := a) (fun h => ht (by rw [h])) (fun h => ht (by rw [h, H.lev]))).2
      have h2 := (H.strict (j := b) (fun h => ht (by rw [hl, h])) (fun h => ht (by rw [hl, h, H.lev]))).2
      have h3 : 0 < (o * p e 0 - o * p a 0) * (o * p e 0 - o * p b 0) := mul_pos (by linarith) (by linarith)
      have h4 : (o * p e 0 - o * p a 0) * (o * p e 0 - o * p b 0) = (p e 0 - p a 0) * (p e 0 - p b 0) := by
        rcases H.ho with h | h <;> rw [h] <;> ring
      nlinarith [sq_nonneg (p e 1 - p a 1)]

/-- **A robot in the disc that hides an outside robot from an end moves** when it is active. -/
theorem fiveToSemicircle_hider (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (L : FiveToSemicircleLow e f j k)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : j ∈ τ) (hj : InDisc (p e) (p f) (p j)) (hk : ¬ InDisc (p e) (p f) (p k))
    (hb : StageInside.Between p e j k) : step5 χ 4 m col τ s p j ≠ p j := by
  intro hst
  have hd := fiveToSemicircle_deep hb (H.low k L.ke L.kf)
  have hle := H.low j L.je L.jf
  have se : SeesOpaque p j e := StageInside.sees_symm (fiveToSemicircle_seeEnd H L fun h => lt_asymm hd (fiveToSemicircle_deep h hle))
  have sf : SeesOpaque p j f := StageInside.sees_symm (fiveToSemicircle_seeEnd (Pair.swap H) (fiveToSemicircle_lowFlip L) fun h =>
    lt_asymm hd (fiveToSemicircle_deep h (by rw [H.lev]; exact hle)))
  have e1 := fiveToSemicircle_step (m := m) (col := col) (χ := χ) (p := p) hs hσ
  obtain ⟨a, b, hab, B, low⟩ := fiveToSemicircle_base H (hs j)
  have hq := fl_inj (hs j) hp
  have ja : j ≠ a := by rcases hab with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [L.jf, L.je]
  have jb : j ≠ b := by rcases hab with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [L.je, L.jf]
  have ka : k ≠ a := by rcases hab with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [L.kf, L.ke]
  have kb : k ≠ b := by rcases hab with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [L.ke, L.kf]
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have sa : SeesOpaque (fl (s j) p) j a := (sv a).2 (by rcases hab with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [sf, se])
  have sb : SeesOpaque (fl (s j) p) j b := (sv b).2 (by rcases hab with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [se, sf])
  have sk : SeesOpaque (fl (s j) p) j k := (sv k).2 (fiveToSemicircle_seeLow H L)
  have hst' : rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) = fl (s j) p j := by
    rw [e1] at hst
    have := congrArg (Program.flip (s j)) hst
    rw [Program.flip_flip (hs j)] at this
    exact this
  have hu : Loo (fl (s j) p) a b k := ⟨ka, kb, low k ka kb, fun h => hk (le_of_eq ((fiveToSemicircle_convCirc H (hs j) hab (p k)).1 h))⟩
  by_cases hC : OnCirc (p e) (p f) (p j)
  · have g0 : ∀ i, fl (s j) p i 0 = s j * p i 0 := fun i => flip_zero' _ _
    have g1 : ∀ i, fl (s j) p i 1 = p i 1 := fun i => flip_one' _ _
    have hbt : StageInside.Between (fl (s j) p) k j e := by
      obtain ⟨t, t0, t1, e0, e1⟩ := hb
      refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
      · rw [g0, g0, g0, e0]; ring
      · rw [g1, g1, g1, e1]; ring
    have he : e = a ∨ e = b := by rcases hab with ⟨-, h⟩ | ⟨h, -⟩; exacts [Or.inr h.symm, Or.inl h.symm]
    exact hider5_moves B hq low hχ ja jb sa sb sk ((fiveToSemicircle_convCirc H (hs j) hab (p j)).2 hC) hu he hbt hst'
  · have hv : Loo (fl (s j) p) a b j := ⟨ja, jb, low j ja jb, fun h => hC ((fiveToSemicircle_convCirc H (hs j) hab (p j)).1 h)⟩
    have hcl := ((loose5_iff B hq low hχ hv sa sb ((fiveToSemicircle_convDisc H (hs j) hab (p j)).2 hj)).1 hst').1
    exact hk ((fiveToSemicircle_convDisc H (hs j) hab (p k)).1 (hcl.2 (fl (s j) p k)
      ⟨mem_vis.2 ⟨k, L.kj, sk, rfl⟩, hq.ne ka, hq.ne kb, hu.2.2.1, hu.2.2.2⟩))

/-! ### The ends -/

/-- `FiveMirror.out_rule` with the robot in sight. -/
theorem fiveToSemicircle_wide {q : Config 4} (hm : 0 < m) (H : Pair o q e f)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hout : o * q e 0 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0) :
    ∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque q e j ∧ ¬ Cap (q e) (q f) (q j) := by
  have hfS : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
  have hS : ((globalView col q e).image Prod.fst).Nonempty := ⟨_, hfS⟩
  have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
      ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
    have hle : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := fun y hy => by
      obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
      by_cases h : j = f
      · rw [h, H.lev]
      · exact (H.low j hj h).le
    refine ⟨fun y hy h => ?_, hle⟩
    have h2 := hle y hy
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    rcases H.he j hj with h' | ⟨-, h'⟩
    · rw [h] at h'; exact lt_irrefl _ h'
    · linarith
  have hend : ∀ y ∈ (globalView col q e).image Prod.fst, -o * q f 0 ≤ -o * y 0 → y = q f := fun y hy h => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    by_contra hne
    have hjf : j ≠ f := fun h => hne (by rw [h])
    rcases H.hf j hjf with h' | ⟨-, h'⟩
    · linarith
    · have := H.low j hj hjf; rw [H.lev] at h'; linarith
  have hlt := H.lt
  have pack : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 < q e 1 → ¬ Cap (q e) (q f) y →
      ∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque q e j ∧ ¬ Cap (q e) (q f) (q j) := fun y hy h1 h2 => by
    obtain ⟨j, hj, sj, rfl⟩ := mem_vis.1 hy
    exact ⟨j, hj, fun h => by rw [h, H.lev] at h1; exact lt_irrefl _ h1, sj, h2⟩
  unfold endRule5 at hout
  rw [ite_eq_left hc] at hout
  rcases hT with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
  · obtain ⟨r1, r2⟩ := right_mem hS
    have hr : rightEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q e 0 < q f 0 := by linarith
    rw [ite_eq_left h, hr] at hout
    by_cases hW : Wide5 (q e) (q f) ((globalView col q e).image Prod.fst)
    · obtain ⟨-, y, hy, hy1, hy2⟩ := hW
      exact pack y hy hy1 fun h' => hy2 (fiveToSemicircle_disc.2 h')
    · rw [ite_eq_right hW] at hout
      unfold endDest3 at hout
      split_ifs at hout with hL
      · exact absurd hout (not_lt.2 (end_go hm (Or.inl ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd hout (lt_irrefl _)
  · obtain ⟨r1, r2⟩ := left_mem hS
    have hr : leftEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q f 0 < q e 0 := by linarith
    rw [ite_eq_right h, hr] at hout
    by_cases hW : Wide5 (q f) (q e) ((globalView col q e).image Prod.fst)
    · obtain ⟨-, y, hy, hy1, hy2⟩ := hW
      rw [H.lev] at hy1
      refine pack y hy hy1 fun h' => hy2 (fiveToSemicircle_disc.2 ?_)
      unfold Cap at h' ⊢
      rw [H.lev]; linarith
    · rw [ite_eq_right hW] at hout
      unfold endDest3 at hout
      split_ifs at hout with hL
      · exact absurd hout (not_lt.2 (end_go hm (Or.inr ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd hout (lt_irrefl _)

end State

/-! ## One round in which no end goes inside -/

section Round

variable {m : ℕ} {p q : Config 4} {col : Fin 4 → Fin m} {o : ℝ} {e f j k : Fin 4} {χ : Choice} {τ : Set (Fin 4)}

/-- **A round from level ends above the two others, before a full semicircle, in which no end goes inside.** -/
structure FiveToSemicircleRound (χ : Choice) (col : Fin 4 → Fin m) (o : ℝ) (e f : Fin 4) (τ : Set (Fin 4)) (p q : Config 4) : Prop where
  ch : Chooser χ
  ex : ∃ s : Fin 4 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ q = step5 χ 4 m col τ s p
  inj : Function.Injective p
  pair : Pair o p e f
  lev : q e 1 = p e 1
  levf : q f 1 = p f 1
  oute : o * p e 0 ≤ o * q e 0
  outf : o * q f 0 ≤ o * p f 0
  nc : ¬ Circle p

theorem fiveToSemicircle_swap (R : FiveToSemicircleRound χ col o e f τ p q) : FiveToSemicircleRound χ col (-o) f e τ p q :=
  ⟨R.ch, R.ex, R.inj, Pair.swap R.pair, R.levf, R.lev, by linarith [R.outf], by linarith [R.oute], R.nc⟩

/-- A lower robot that moves is in the disc. -/
theorem fiveToSemicircle_moveIn (R : FiveToSemicircleRound χ col o e f τ p q) (L : FiveToSemicircleLow e f j k) (h : q j ≠ p j) :
    InDisc (p e) (p f) (p j) := by
  obtain ⟨s, hs, es⟩ := R.ex
  rw [es] at h
  exact (fiveToSemicircle_rule R.ch R.inj R.pair L hs h).2.1

theorem fiveToSemicircle_landing (R : FiveToSemicircleRound χ col o e f τ p q) (L : FiveToSemicircleLow e f j k) (h : q j ≠ p j) :
    FiveSingleBlindMove (p e) (p f) (p j) (p k) (q j) := by
  obtain ⟨s, hs, es⟩ := R.ex
  rw [es] at h ⊢
  exact fiveToSemicircle_move R.ch R.inj R.pair L R.nc hs h

/-- An end that moves goes out by three times its way to each lower robot in sight, in both coordinates together. -/
theorem fiveToSemicircle_out (R : FiveToSemicircleRound χ col o e f τ p q) (h : q e ≠ p e) {l : Fin 4} (l1 : l ≠ e) (l2 : l ≠ f)
    (l3 : SeesOpaque p e l) : 3 * (o * p e 0 - o * p l 0) + 3 * (p e 1 - p l 1) ≤ o * q e 0 - o * p e 0 := by
  obtain ⟨s, hs, es⟩ := R.ex
  have he := R.oute
  rw [es] at h he ⊢
  have H := R.pair
  rcases fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := τ) R.inj (fiveInside_broad H) H.ho H.he H.ne hs with h' | ⟨-, h'⟩ | ⟨-, h'⟩
  · exact absurd h' h
  · exact absurd h' (not_lt.2 he)
  · have h1 := h' l f l1 H.ne l2 l3 H.sees
    have h2 : o * p e 0 - o * p l 0 ≤ |p e 0 - p l 0| := by
      rcases H.ho with h | h <;> rw [h]
      · linarith [le_abs_self (p e 0 - p l 0)]
      · linarith [neg_le_abs (p e 0 - p l 0)]
    linarith [le_abs_self (p e 1 - p l 1)]

/-- An active end that sees a robot outside the disc moves. -/
theorem fiveToSemicircle_active (R : FiveToSemicircleRound χ col o e f τ p q) (hσ : e ∈ τ) {l : Fin 4} (l1 : l ≠ e) (l2 : l ≠ f)
    (l3 : SeesOpaque p e l) (l4 : ¬ InDisc (p e) (p f) (p l)) : q e ≠ p e := by
  obtain ⟨s, hs, es⟩ := R.ex
  rw [es]
  exact fun h => l4 (fiveToSemicircle_disc.2 ((pair_round R.inj R.pair hs hσ).1 h l l1 l2 l3))

/-- **An end that sees nobody outside the disc rests.** -/
theorem fiveToSemicircle_rest (R : FiveToSemicircleRound χ col o e f τ p q)
    (h : ∀ l, l ≠ e → l ≠ f → SeesOpaque p e l → InDisc (p e) (p f) (p l)) : q e = p e := by
  by_contra hne
  have H := R.pair
  obtain ⟨j, j1, j2⟩ := fiveFourWhole_third (e := e) (f := f) rfl
  obtain ⟨l, l1, l2, l3⟩ := fiveFourWhole_other (o := o) R.inj (fun i hi => by
    by_cases ie : i = e
    · rw [ie]; exact H.lt
    · exact (H.strict ie hi).1) H.ne.symm j1 j2
  have hgo : o * p e 0 < o * q e 0 := by
    linarith [fiveToSemicircle_out R hne l1 l2 l3, H.low l l1 l2, (H.strict l1 l2).2]
  obtain ⟨s, hs, es⟩ := R.ex
  rw [es] at hne hgo
  have hσ : e ∈ τ := by by_contra h'; exact hne (ite_eq_right h')
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) R.inj (fiveInside_broad H) H.ho H.he hs hσ
  have g0 : ∀ i, fl (s e) p i 0 = s e * p i 0 := fun i => flip_zero' _ _
  have g1 : ∀ i, fl (s e) p i 1 = p i 1 := fun i => flip_one' _ _
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  rw [e1, flip_zero', ← mul_assoc] at hgo
  obtain ⟨i, i1, i2, i3, i4⟩ := fiveToSemicircle_wide (col := col) (col e).pos (H.flip (hs e)) hv (by rw [g0, e2]; exact hgo)
  refine i4 ?_
  have hD := fiveToSemicircle_disc.1 (h i i1 i2 ((sees_flip (hs e) p e i).1 i3))
  unfold Cap at hD ⊢
  rw [g0, g0, g0, g1, g1]
  rcases hs e with h' | h' <;> rw [h'] <;> linarith

/-- If both lower robots are in the disc, both ends rest. -/
theorem fiveToSemicircle_still (R : FiveToSemicircleRound χ col o e f τ p q) (L : FiveToSemicircleLow e f j k) (hj : InDisc (p e) (p f) (p j))
    (hk : InDisc (p e) (p f) (p k)) : q e = p e ∧ q f = p f := by
  have H := R.pair
  constructor
  · refine fiveToSemicircle_rest R fun l l1 l2 _ => ?_
    rcases fiveToSemicircle_all H.ne L l with h | h | h | h
    exacts [absurd h l1, absurd h l2, by rw [h]; exact hj, by rw [h]; exact hk]
  · refine fiveToSemicircle_rest (fiveToSemicircle_swap R) fun l l1 l2 _ => (fiveToSemicircle_discSwap H _).2 ?_
    rcases fiveToSemicircle_all H.ne L l with h | h | h | h
    exacts [absurd h l2, absurd h l1, by rw [h]; exact hj, by rw [h]; exact hk]

/-- The disc over the ends only grows. -/
theorem fiveToSemicircle_widen (R : FiveToSemicircleRound χ col o e f τ p q) {x : P} (hx : x 1 < p e 1) (h : InDisc (p e) (p f) x) :
    InDisc (q e) (q f) x := by
  have H := R.pair
  have hlt := H.lt
  have h1 := (fiveToSemicircle_cap H x).1 h
  refine fiveToSemicircle_disc.2 ((cap_sign H.ho _ _ _).2 ?_)
  rw [R.lev]
  have hd : 0 < (x 1 - p e 1) ^ 2 := by have : x 1 - p e 1 ≠ 0 := sub_ne_zero.2 hx.ne; positivity
  have a : 0 < o * p e 0 - o * x 0 := by
    by_contra h'
    have := mul_nonneg (show 0 ≤ o * x 0 - o * p e 0 by linarith) (show 0 ≤ o * x 0 - o * p f 0 by linarith)
    linarith
  have b : 0 < o * x 0 - o * p f 0 := by
    by_contra h'
    have := mul_nonneg (show 0 ≤ o * p f 0 - o * x 0 by linarith) a.le
    linarith
  exact h1.trans (mul_le_mul (by linarith [R.oute]) (by linarith [R.outf]) b.le (by linarith [R.oute]))

/-- **Different columns stay different.** -/
theorem fiveToSemicircle_differ (R : FiveToSemicircleRound χ col o e f τ p q) (L : FiveToSemicircleLow e f j k) (h : p j 0 ≠ p k 0) :
    q j 0 ≠ q k 0 := by
  obtain ⟨s, hs, es⟩ := R.ex
  have a : |q j 0 - p j 0| ≤ |p k 0 - p j 0| / 3 := by
    by_cases hj : q j = p j
    · rw [hj, sub_self, abs_zero]; positivity
    · rw [es] at hj ⊢; exact (fiveToSemicircle_short R.ch R.inj R.pair L R.nc hs hj k h.symm).le
  have b : |q k 0 - p k 0| ≤ |p j 0 - p k 0| / 3 := by
    by_cases hk : q k = p k
    · rw [hk, sub_self, abs_zero]; positivity
    · rw [es] at hk ⊢; exact (fiveToSemicircle_short R.ch R.inj R.pair (fiveToSemicircle_lowSwap L) R.nc hs hk j h).le
  intro h'
  have h1 := abs_pos.2 (sub_ne_zero.2 h.symm)
  have h2 := abs_sub_le (p k 0) (q k 0) (p j 0)
  rw [abs_sub_comm (p k 0) (q k 0), ← h'] at h2
  rw [abs_sub_comm (p j 0) (p k 0), ← h'] at b
  linarith

/-- **With different columns nobody leaves the disc.** -/
theorem fiveToSemicircle_keepIn (R : FiveToSemicircleRound χ col o e f τ p q) (L : FiveToSemicircleLow e f j k) (h : p j 0 ≠ p k 0)
    (hj : InDisc (p e) (p f) (p j)) : InDisc (q e) (q f) (q j) := by
  by_cases h1 : q j = p j
  · rw [h1]; exact fiveToSemicircle_widen R (R.pair.low j L.je L.jf) hj
  · have M := fiveToSemicircle_landing R L h1
    rcases M.kind with ⟨-, -, h2, -⟩ | ⟨-, h2, -⟩
    · exact absurd h2.symm h
    · exact fiveToSemicircle_widen R M.low h2

/-- In one column, if the columns are the same after the round, both lower robots move or none. -/
theorem fiveToSemicircle_both (R : FiveToSemicircleRound χ col o e f τ p q) (L : FiveToSemicircleLow e f j k) (h' : q j 0 = q k 0) :
    (q j = p j ∧ q k = p k) ∨ (q j ≠ p j ∧ q k ≠ p k) := by
  by_cases h1 : q j = p j <;> by_cases h2 : q k = p k
  · exact Or.inl ⟨h1, h2⟩
  · exact absurd (by rw [← h', h1]) (fiveToSemicircle_landing R (fiveToSemicircle_lowSwap L) h2).col
  · exact absurd (by rw [h', h2]) (fiveToSemicircle_landing R L h1).col
  · exact Or.inr ⟨h1, h2⟩

/-- **Both move and stay in one column**: the lower one ends on the semicircle, at no rational place. -/
theorem fiveToSemicircle_lands (R : FiveToSemicircleRound χ col o e f τ p q) (L : FiveToSemicircleLow e f j k) (h0 : p j 0 = p k 0)
    (hd : p j 1 < p k 1) (hj : q j ≠ p j) : OnCirc (p e) (p f) (q j) ∧ ¬ FiveSingleBlindRat (p e) (p f) (q j) := by
  have M := fiveToSemicircle_landing R L hj
  have h : OnCirc (p e) (p f) (q j) := by
    by_cases hC : OnCirc (p e) (p f) (p j)
    · obtain ⟨s, hs, es⟩ := R.ex
      rw [es] at hj ⊢
      exact fiveToSemicircle_along R.ch R.inj R.pair L hs h0 hC (fun h => R.nc (fiveToSemicircle_full R.pair L hC h)) hj
    · rcases M.kind with ⟨-, -, -, h⟩ | ⟨-, -, ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
      exacts [absurd h (not_lt.2 hd.le), h, absurd h hC, absurd h hC]
  exact ⟨h, M.rat h⟩

/-- Numbers for the next theorem: a step `Δ` towards the middle. -/
theorem fiveToSemicircle_num {u v d d' Δ : ℝ} (hu : 0 < u) (hv : 0 < v) (h0 : 0 ≤ d') (h1 : d' ≤ d) (h : d ^ 2 ≤ u * v) (w : 3 * d ≤ v ∨ 3 * d ≤ u)
    (a : |Δ| < v / 3) (b : |Δ| < u / 3) (c : Δ * (u - v) ≤ 0) : d' ^ 2 ≤ (v - Δ) * (u + Δ) := by
  have h2 : d' ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ h0 h1 2
  have e : (v - Δ) * (u + Δ) = u * v + Δ * (v - u) - Δ * Δ := by ring
  by_cases g : |Δ| ≤ |v - u|
  · have h3 : |Δ| * |Δ| ≤ |Δ| * |v - u| := mul_le_mul_of_nonneg_left g (abs_nonneg _)
    rw [abs_mul_abs_self, ← abs_mul, abs_of_nonneg (by linarith)] at h3
    rw [e]; linarith
  · have g1 := (abs_lt.1 (not_le.1 g))
    have a1 := abs_lt.1 a
    have b1 := abs_lt.1 b
    have a2 := le_abs_self Δ
    have a3 := neg_abs_le Δ
    have h3 : 2 / 3 * v ≤ u := by linarith [g1.1, g1.2]
    have h4 : 2 / 3 * u ≤ v := by linarith [g1.1, g1.2]
    have h5 : (2 / 3 * v) * (2 / 3 * u) ≤ (v - Δ) * (u + Δ) := mul_le_mul (by linarith [a1.2]) (by linarith [b1.1]) (by linarith) (by linarith [a1.2])
    have h6 := mul_le_mul_of_nonneg_left h3 hv.le
    have h7 := mul_le_mul_of_nonneg_left h4 hu.le
    have h8 : 0 ≤ d := h0.trans h1
    rcases w with w | w
    · have := mul_le_mul w w (by linarith) hv.le
      nlinarith [mul_pos hv hv]
    · have := mul_le_mul w w (by linarith) hu.le
      nlinarith [mul_pos hu hu]

/-- An end is at least three times as far from the column of the lower robots as each of them is deep. -/
def FiveToSemicircleSpread (o : ℝ) (p : Config 4) (e f j k : Fin 4) : Prop :=
  (3 * (p e 1 - p j 1) ≤ o * p e 0 - o * p j 0 ∧ 3 * (p e 1 - p k 1) ≤ o * p e 0 - o * p k 0) ∨
    (3 * (p e 1 - p j 1) ≤ o * p j 0 - o * p f 0 ∧ 3 * (p e 1 - p k 1) ≤ o * p k 0 - o * p f 0)

/-- **Then the upper one, `k`, ends in the disc.** -/
theorem fiveToSemicircle_upper (R : FiveToSemicircleRound χ col o e f τ p q) (L : FiveToSemicircleLow e f j k) (h0 : p j 0 = p k 0)
    (hd : p j 1 < p k 1) (hj : InDisc (p e) (p f) (p j)) (hW : FiveToSemicircleSpread o p e f j k) (hk : q k ≠ p k) :
    InDisc (p e) (p f) (q k) := by
  have H := R.pair
  have L' := fiveToSemicircle_lowSwap L
  have lk := H.low k L.ke L.kf
  have cj := (fiveToSemicircle_cap H (p j)).1 hj
  have hC : ¬ OnCirc (p e) (p f) (p k) := fun h => by
    have h1 := fiveToSemicircle_rim.1 h
    have h2 := (fiveToSemicircle_disc.1 hj)
    unfold Cap at h2
    rw [h0] at h2
    nlinarith
  obtain ⟨s1, s2⟩ := H.strict L.ke L.kf
  obtain ⟨s, hs, es⟩ := R.ex
  rw [es] at hk ⊢
  obtain ⟨k1, k2, k3⟩ := fiveToSemicircle_sinks R.ch R.inj H L' hs h0.symm hC hd hk
  have sh := fiveToSemicircle_short R.ch R.inj H L' R.nc hs hk
  have a := sh e (fun h => by rw [h] at s2; exact lt_irrefl _ s2)
  have b := sh f (fun h => by rw [h] at s1; exact lt_irrefl _ s1)
  generalize step5 χ 4 m col τ s p k = x at k1 k2 k3 a b ⊢
  have ab : ∀ y z : ℝ, |y - z| = |o * y - o * z| := fun y z => by
    rw [← mul_sub, abs_mul]; rcases H.ho with h | h <;> rw [h] <;> norm_num
  rw [ab, ab (p e 0), abs_of_pos (show 0 < o * p e 0 - o * p k 0 by linarith)] at a
  rw [ab, ab (p f 0), abs_of_neg (show o * p f 0 - o * p k 0 < 0 by linarith)] at b
  refine (fiveToSemicircle_cap H x).2 ?_
  rw [h0] at cj
  have key := fiveToSemicircle_num (u := o * p k 0 - o * p f 0) (v := o * p e 0 - o * p k 0) (d := p e 1 - p j 1) (d' := p e 1 - x 1)
    (Δ := o * x 0 - o * p k 0) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      rcases hW with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h0] at h
      exacts [Or.inl h, Or.inr h]) a (by linarith) (by rcases H.ho with h | h <;> rw [h] <;> linarith)
  linarith

end Round

/-! ## A stretch of rounds in which no end goes inside -/

section Stretch

variable {m : ℕ} {col : Fin 4 → Fin m} {o : ℝ} {e f j k : Fin 4} {χ : Choice} {σ : RoundSchedule (Fin 4)} {c : ℕ → Config 4} {t T s u r : ℕ}

/-- **From round `t` to round `T` the ends `e`, `f` are level and above the others, no end goes inside, and neither the full semicircle nor the final state
is reached**; the last is used in the form that some robot moves whenever it is active. -/
structure FiveToSemicircleStretch (χ : Choice) (col : Fin 4 → Fin m) (o : ℝ) (e f : Fin 4) (σ : RoundSchedule (Fin 4)) (c : ℕ → Config 4) (t T : ℕ) :
    Prop where
  rd : ∀ r, t ≤ r → r < T → FiveToSemicircleRound χ col o e f (σ r) (c r) (c (r + 1))
  pr : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f
  wt : ∀ r, t ≤ r → r ≤ T → ∃ i, ∀ r', i ∈ σ r' → c r' = c r → c (r' + 1) i ≠ c r i
  nc : ∀ r, t ≤ r → r ≤ T → ¬ Circle (c r)

/-- Robot `i` is in the disc over the ends in round `r`. -/
def FiveToSemicircleIn (c : ℕ → Config 4) (e f : Fin 4) (r : ℕ) (i : Fin 4) : Prop := InDisc (c r e) (c r f) (c r i)

theorem fiveToSemicircle_part (S : FiveToSemicircleStretch χ col o e f σ c t T) (h1 : t ≤ s) (h2 : u ≤ T) :
    FiveToSemicircleStretch χ col o e f σ c s u :=
  ⟨fun r a b => S.rd r (h1.trans a) (b.trans_le h2), fun r a b => S.pr r (h1.trans a) (b.trans h2), fun r a b => S.wt r (h1.trans a) (b.trans h2),
    fun r a b => S.nc r (h1.trans a) (b.trans h2)⟩

theorem fiveToSemicircle_mirror (S : FiveToSemicircleStretch χ col o e f σ c t T) : FiveToSemicircleStretch χ col (-o) f e σ c t T :=
  ⟨fun r a b => fiveToSemicircle_swap (S.rd r a b), fun r a b => Pair.swap (S.pr r a b), S.wt, S.nc⟩

theorem fiveToSemicircle_first {a : ℕ} (h : EpochsBetween σ (a + 1) s u) : ∃ v, RoundEpoch σ s v ∧ EpochsBetween σ a v u := h

/-- What holds at a round and is kept by every round holds later. -/
theorem fiveToSemicircle_keep {K : ℕ → Prop} (hK : ∀ r, s ≤ r → r < u → K r → K (r + 1)) (h : K s) : ∀ r, s ≤ r → r ≤ u → K r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact fun _ => h
  | succ r hr ih => exact fun h' => hK r hr (by omega) (ih (by omega))

/-- **In every epoch something changes.** -/
theorem fiveToSemicircle_change (S : FiveToSemicircleStretch χ col o e f σ c t T) (hs : t ≤ s) (hE : RoundEpoch σ s u) (hu : u ≤ T) :
    ∃ r, s ≤ r ∧ r < u ∧ c r = c s ∧ c (r + 1) ≠ c r := by
  by_contra hno
  have key := fiveToSemicircle_keep (s := s) (u := u) (K := fun r => c r = c s) (fun r a b h => by
    by_contra h2
    exact hno ⟨r, a, b, h, fun h3 => h2 (h3.trans h)⟩) rfl
  obtain ⟨i, hi⟩ := S.wt s hs (hE.1.trans hu)
  obtain ⟨r, a, b, h⟩ := hE.2 i
  exact hi r h (key r a b.le) (by rw [key (r + 1) (by omega) (by omega)])

/-! ### A robot is outside the disc for less than three epochs -/

/-- **One side**: a robot that is outside for three epochs is not deeper than its way to the column of the end `e`. -/
theorem fiveToSemicircle_far (S : FiveToSemicircleStretch χ col o e f σ c t T) (L : FiveToSemicircleLow e f j k) (hT : EpochsBetween σ 3 t T)
    (hout : ∀ r, t ≤ r → r ≤ T → ¬ FiveToSemicircleIn c e f r k) : c T e 1 - c T k 1 ≤ o * c T e 0 - o * c T k 0 := by
  have L' := fiveToSemicircle_lowSwap L
  have rest : ∀ r, t ≤ r → r < T → c (r + 1) k = c r k := fun r a b =>
    by_contra fun h => hout r a b.le (fiveToSemicircle_moveIn (S.rd r a b) L' h)
  by_contra hF
  have nF : ∀ r, t ≤ r → r ≤ T → ¬ c r e 1 - c r k 1 ≤ o * c r e 0 - o * c r k 0 := fun r a b h => by
    refine hF (fiveToSemicircle_keep (s := r) (u := T) (K := fun r => c r e 1 - c r k 1 ≤ o * c r e 0 - o * c r k 0) (fun i i1 i2 h => ?_) h T b le_rfl)
    show c (i + 1) e 1 - c (i + 1) k 1 ≤ o * c (i + 1) e 0 - o * c (i + 1) k 0
    rw [rest i (a.trans i1) i2, (S.rd i (a.trans i1) i2).lev]
    linarith [(S.rd i (a.trans i1) i2).oute]
  -- an end that sees `k` rests
  have esc : ∀ r, t ≤ r → r < T → ¬ StageInside.Between (c r) e j k → c (r + 1) e = c r e := fun r a b hb => by
    by_contra h
    have R := S.rd r a b
    have h1 := fiveToSemicircle_out R h L.ke L.kf (fiveToSemicircle_seeEnd R.pair L' hb)
    refine nF (r + 1) (by omega) (by omega) ?_
    rw [rest r a b, R.lev]
    linarith [R.pair.low k L.ke L.kf, (R.pair.strict L.ke L.kf).2]
  -- once `k` is not hidden it stays so
  have off : ∀ r, t ≤ r → r < T → c (r + 1) e = c r e → c (r + 1) j ≠ c r j → ¬ StageInside.Between (c (r + 1)) e j k := fun r a b he hj hb => by
    refine (fiveToSemicircle_landing (S.rd r a b) L hj).offa ?_
    obtain ⟨x, -, -, e0, e1⟩ := hb
    rw [he, rest r a b] at e0 e1
    unfold turn; rw [e0, e1]; ring
  have keep : ∀ r, t ≤ r → r < T → ¬ StageInside.Between (c r) e j k → ¬ StageInside.Between (c (r + 1)) e j k := fun r a b h h' => by
    have he := esc r a b h
    by_cases hj : c (r + 1) j = c r j
    · obtain ⟨x, x0, x1, e0, e1⟩ := h'
      rw [he, hj, rest r a b] at e0 e1
      exact h ⟨x, x0, x1, e0, e1⟩
    · exact off r a b he hj h'
  obtain ⟨u1, E1, h1⟩ := fiveToSemicircle_first (a := 2) hT
  obtain ⟨u2, E2, h2⟩ := fiveToSemicircle_first (a := 1) h1
  obtain ⟨u3, E3, h3⟩ := fiveToSemicircle_first (a := 0) h2
  have l1 := E1.1
  have l2 := E2.1
  have l3 := E3.1
  have l4 : u3 ≤ T := h3
  -- so `k` is hidden during the first two epochs
  have hid : ∀ r, t ≤ r → r ≤ u2 → StageInside.Between (c r) e j k := fun r a b => by
    by_contra h
    obtain ⟨i, i1, i2, i3⟩ := E3.2 e
    have hi := fiveToSemicircle_keep (s := r) (u := T) (K := fun r => ¬ StageInside.Between (c r) e j k)
      (fun i i1 i2 => keep i (a.trans i1) i2) h i (by omega) (by omega)
    have R := S.rd i (by omega) (by omega)
    exact fiveToSemicircle_active R i3 L.ke L.kf (fiveToSemicircle_seeEnd R.pair L' hi) (hout i (by omega) (by omega)) (esc i (by omega) (by omega) hi)
  -- and `j` rests
  have jrest : ∀ r, t ≤ r → r < u2 → c (r + 1) j = c r j := fun r a b => by
    by_contra h
    have R := S.rd r a (by omega)
    have hj := fiveToSemicircle_moveIn R L h
    have he : c (r + 1) e = c r e := fiveToSemicircle_rest R fun l l1 l2 l3 => by
      rcases fiveToSemicircle_all R.pair.ne L l with h' | h' | h' | h'
      · exact absurd h' l1
      · exact absurd h' l2
      · rw [h']; exact hj
      · rw [h'] at l3; exact absurd l3 (fiveToSemicircle_hides (hid r a b.le) L.je L.kj.symm)
    exact off r a (by omega) he h (hid (r + 1) (by omega) (by omega))
  -- after the first epoch `j` is in the disc
  obtain ⟨r1, a1, a2, a3⟩ := E1.2 e
  have R1 := S.rd r1 a1 (by omega)
  have b1 := hid r1 a1 (by omega)
  have lk := R1.pair.low k L.ke L.kf
  have hj1 : FiveToSemicircleIn c e f r1 j := by
    by_contra h
    have sj : SeesOpaque (c r1) e j := fiveToSemicircle_seeEnd R1.pair L fun h' =>
      lt_asymm (fiveToSemicircle_deep b1 lk) (fiveToSemicircle_deep h' (R1.pair.low j L.je L.jf))
    refine fiveToSemicircle_active R1 a3 L.je L.jf sj h ?_
    obtain ⟨x, x0, x1, e0, e1⟩ := b1
    obtain ⟨y, y0, y1, g0, g1⟩ := hid (r1 + 1) (by omega) (by omega)
    rw [jrest r1 a1 (by omega), rest r1 a1 (by omega)] at g0 g1
    rw [R1.lev] at g1
    have hxy : x = y := by
      have : (x - y) * (c r1 k 1 - c r1 e 1) = 0 := by linear_combination g1 - e1
      rcases mul_eq_zero.1 this with h | h <;> linarith
    rw [← hxy] at g0
    have : (1 - x) * (c (r1 + 1) e 0 - c r1 e 0) = 0 := by linear_combination e0 - g0
    refine P_ext ?_ R1.lev
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have hjin := fiveToSemicircle_keep (s := r1) (u := u2) (K := fun r => FiveToSemicircleIn c e f r j) (fun i i1 i2 h => by
    have R := S.rd i (by omega) (by omega)
    show InDisc (c (i + 1) e) (c (i + 1) f) (c (i + 1) j)
    rw [jrest i (by omega) i2]
    exact fiveToSemicircle_widen R (R.pair.low j L.je L.jf) h) hj1
  -- in the second epoch it moves
  obtain ⟨r2, d1, d2, d3⟩ := E2.2 j
  have R2 := S.rd r2 (by omega) (by omega)
  obtain ⟨s, hs, es⟩ := R2.ex
  have := fiveToSemicircle_hider (m := m) (col := col) R2.ch R2.inj R2.pair L hs d3 (hjin r2 (by omega) (by omega)) (hout r2 (by omega) (by omega))
    (hid r2 (by omega) (by omega))
  rw [← es] at this
  exact this (jrest r2 (by omega) d2)

/-- **Nobody is outside the disc for three epochs.** -/
theorem fiveToSemicircle_comesIn (S : FiveToSemicircleStretch χ col o e f σ c t T) (L : FiveToSemicircleLow e f j k) (hT : EpochsBetween σ 3 t T) :
    ∃ r, t ≤ r ∧ r ≤ T ∧ FiveToSemicircleIn c e f r k := by
  by_contra hno
  have hout : ∀ r, t ≤ r → r ≤ T → ¬ FiveToSemicircleIn c e f r k := fun r a b h => hno ⟨r, a, b, h⟩
  have h1 := fiveToSemicircle_far S L hT hout
  have h2 := fiveToSemicircle_far (fiveToSemicircle_mirror S) (fiveToSemicircle_lowFlip L) hT fun r a b h =>
    hout r a b ((fiveToSemicircle_discSwap (S.pr r a b) _).1 h)
  have H := S.pr T hT.le le_rfl
  have h3 := H.low k L.ke L.kf
  rw [H.lev] at h2
  refine hout T hT.le le_rfl ((fiveToSemicircle_cap H _).2 ?_)
  have := mul_le_mul h1 (show c T e 1 - c T k 1 ≤ o * c T k 0 - o * c T f 0 by linarith) (by linarith) (by linarith)
  linarith

/-- If no round takes a robot out of the disc, both are in after three epochs. -/
theorem fiveToSemicircle_bothIn (S : FiveToSemicircleStretch χ col o e f σ c t T) (L : FiveToSemicircleLow e f j k) (hT : EpochsBetween σ 3 t T)
    (hj : ∀ r, t ≤ r → r < T → FiveToSemicircleIn c e f r j → FiveToSemicircleIn c e f (r + 1) j)
    (hk : ∀ r, t ≤ r → r < T → FiveToSemicircleIn c e f r k → FiveToSemicircleIn c e f (r + 1) k) :
    FiveToSemicircleIn c e f T j ∧ FiveToSemicircleIn c e f T k := by
  obtain ⟨r, a, b, h⟩ := fiveToSemicircle_comesIn S L hT
  obtain ⟨r', a', b', h'⟩ := fiveToSemicircle_comesIn S (fiveToSemicircle_lowSwap L) hT
  exact ⟨fiveToSemicircle_keep (K := fun r => FiveToSemicircleIn c e f r j) (fun i i1 i2 => hj i (a'.trans i1) i2) h' T b' le_rfl,
    fiveToSemicircle_keep (K := fun r => FiveToSemicircleIn c e f r k) (fun i i1 i2 => hk i (a.trans i1) i2) h T b le_rfl⟩

/-! ### Different columns, both in the disc: three epochs -/

/-- What a robot in the disc can still do: `2` on a rational place of the semicircle, `1` inside, `0` elsewhere on the semicircle. -/
def fiveToSemicircleRank (a b z : P) : ℕ := if OnCirc a b z then if FiveSingleBlindRat a b z then 2 else 0 else 1

theorem fiveToSemicircle_drop {a b z w x : P} (M : FiveSingleBlindMove a b z w x) (h : z 0 ≠ w 0) (hw : InDisc a b w) :
    fiveToSemicircleRank a b x < fiveToSemicircleRank a b z := by
  unfold fiveToSemicircleRank
  rcases M.kind with ⟨-, -, h1, -⟩ | ⟨-, -, ⟨h1, -, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
  · exact absurd h1.symm h
  · rw [ite_eq_left h2, ite_eq_right (M.rat h2), ite_eq_right h1]; omega
  · rw [ite_eq_left h2, ite_eq_right (M.rat h2), ite_eq_left h1, ite_eq_left (h3.resolve_right fun h => h.1 hw)]; omega
  · rw [ite_eq_left h1, ite_eq_left h2]
    by_cases h3 : OnCirc a b x
    · rw [ite_eq_left h3, ite_eq_right (M.rat h3)]; omega
    · rw [ite_eq_right h3]; omega

/-- **From different columns with both lower robots in the disc the goal is reached within three epochs.** -/
theorem fiveToSemicircle_apart (S : FiveToSemicircleStretch χ col o e f σ c t T) (L : FiveToSemicircleLow e f j k) (h0 : c t j 0 ≠ c t k 0)
    (hj : FiveToSemicircleIn c e f t j) (hk : FiveToSemicircleIn c e f t k) : ¬ EpochsBetween σ 3 t T := fun hT => by
  have L' := fiveToSemicircle_lowSwap L
  have st := fiveToSemicircle_keep (s := t) (u := T)
    (K := fun r => c r j 0 ≠ c r k 0 ∧ FiveToSemicircleIn c e f r j ∧ FiveToSemicircleIn c e f r k) (fun r a b ⟨h1, h2, h3⟩ =>
      ⟨fiveToSemicircle_differ (S.rd r a b) L h1, fiveToSemicircle_keepIn (S.rd r a b) L h1 h2,
        fiveToSemicircle_keepIn (S.rd r a b) L' h1.symm h3⟩) ⟨h0, hj, hk⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, ∀ r, F r = fiveToSemicircleRank (c r e) (c r f) (c r j) + fiveToSemicircleRank (c r e) (c r f) (c r k) :=
    ⟨_, fun _ => rfl⟩
  have one : ∀ r, t ≤ r → r < T → F (r + 1) ≤ F r ∧ (c (r + 1) ≠ c r → F (r + 1) < F r) := fun r a b => by
    obtain ⟨h1, h2, h3⟩ := st r a b.le
    have R := S.rd r a b
    obtain ⟨he, hf⟩ := fiveToSemicircle_still R L h2 h3
    have dj : c (r + 1) j ≠ c r j → fiveToSemicircleRank (c r e) (c r f) (c (r + 1) j) < fiveToSemicircleRank (c r e) (c r f) (c r j) := fun h =>
      fiveToSemicircle_drop (fiveToSemicircle_landing R L h) h1 h3
    have dk : c (r + 1) k ≠ c r k → fiveToSemicircleRank (c r e) (c r f) (c (r + 1) k) < fiveToSemicircleRank (c r e) (c r f) (c r k) := fun h =>
      fiveToSemicircle_drop (fiveToSemicircle_landing R L' h) h1.symm h2
    rw [hF, hF, he, hf]
    by_cases mj : c (r + 1) j = c r j <;> by_cases mk : c (r + 1) k = c r k
    · refine ⟨by rw [mj, mk], fun h => absurd (funext fun i => ?_) h⟩
      rcases fiveToSemicircle_all R.pair.ne L i with h | h | h | h <;> rw [h] <;> assumption
    · have := dk mk; rw [mj]; exact ⟨by omega, fun _ => by omega⟩
    · have := dj mj; rw [mk]; exact ⟨by omega, fun _ => by omega⟩
    · have := dk mk; have := dj mj; exact ⟨by omega, fun _ => by omega⟩
  have mono : ∀ s u, t ≤ s → s ≤ u → u ≤ T → F u ≤ F s := fun s u a b d =>
    fiveToSemicircle_keep (s := s) (u := u) (K := fun r => F r ≤ F s) (fun r i1 i2 h => ((one r (by omega) (by omega)).1).trans h) le_rfl u b le_rfl
  have ep : ∀ s u, t ≤ s → RoundEpoch σ s u → u ≤ T → F u < F s := fun s u a hE b => by
    obtain ⟨r, r1, r2, r3, r4⟩ := fiveToSemicircle_change S a hE b
    have h1 := (one r (by omega) (by omega)).2 r4
    have h2 := mono (r + 1) u (by omega) (by omega) b
    have h3 : F r = F s := by rw [hF, hF, r3]
    omega
  obtain ⟨u1, E1, h1⟩ := fiveToSemicircle_first (a := 2) hT
  obtain ⟨u2, E2, h2⟩ := fiveToSemicircle_first (a := 1) h1
  obtain ⟨u3, E3, h3⟩ := fiveToSemicircle_first (a := 0) h2
  have l1 := E1.1
  have l2 := E2.1
  have l3 := E3.1
  have l4 : u3 ≤ T := h3
  have f1 := ep t u1 le_rfl E1 (by omega)
  have f2 := ep u1 u2 (by omega) E2 (by omega)
  have f3 := ep u2 u3 (by omega) E3 (by omega)
  have top : F t ≤ 3 := by
    rw [hF]
    have hn : ¬ (OnCirc (c t e) (c t f) (c t j) ∧ OnCirc (c t e) (c t f) (c t k)) := fun h =>
      S.nc t le_rfl (by omega) (fiveToSemicircle_full (S.pr t le_rfl (by omega)) L h.1 h.2)
    unfold fiveToSemicircleRank
    by_cases g1 : OnCirc (c t e) (c t f) (c t j)
    · have g2 : ¬ OnCirc (c t e) (c t f) (c t k) := fun h => hn ⟨g1, h⟩
      rw [ite_eq_right g2]; split_ifs <;> omega
    · rw [ite_eq_right g1]; split_ifs <;> omega
  have z' : fiveToSemicircleRank (c u3 e) (c u3 f) (c u3 j) + fiveToSemicircleRank (c u3 e) (c u3 f) (c u3 k) = 0 := by rw [← hF]; omega
  have zero : ∀ {a b x : P}, fiveToSemicircleRank a b x = 0 → OnCirc a b x := fun {a b x} h => by
    by_contra h'
    unfold fiveToSemicircleRank at h
    rw [ite_eq_right h'] at h; omega
  exact S.nc u3 (by omega) l4 (fiveToSemicircle_full (S.pr u3 (by omega) l4) L (zero (by omega)) (zero (by omega)))

/-! ### One column: nine epochs -/

/-- One lower robot on the semicircle at no rational place, the other one in the disc and in its column: not for an epoch. -/
theorem fiveToSemicircle_caseA (S : FiveToSemicircleStretch χ col o e f σ c t T) (L : FiveToSemicircleLow e f j k)
    (E : ∀ r, t ≤ r → r ≤ T → c r j 0 = c r k 0) (hC : OnCirc (c t e) (c t f) (c t j)) (hR : ¬ FiveSingleBlindRat (c t e) (c t f) (c t j))
    (hk : FiveToSemicircleIn c e f t k) : ¬ EpochsBetween σ 1 t T := fun hT => by
  obtain ⟨u, hE, h1⟩ := fiveToSemicircle_first (a := 0) hT
  have hu : u ≤ T := h1
  obtain ⟨r, a, b, hc, hne⟩ := fiveToSemicircle_change S le_rfl hE hu
  have R := S.rd r a (by omega)
  unfold FiveToSemicircleIn at hk
  rw [← hc] at hC hR hk
  obtain ⟨he, hf⟩ := fiveToSemicircle_still R L (le_of_eq hC) hk
  have hj : c (r + 1) j = c r j := by
    by_contra h
    rcases (fiveToSemicircle_landing R L h).kind with ⟨h1, -⟩ | ⟨-, -, ⟨h1, -⟩ | ⟨-, -, h1⟩ | ⟨-, h1⟩⟩
    · exact h1 hC
    · exact h1 hC
    · exact h1.elim hR fun h => h.1 hk
    · exact hR h1
  have hk' := (fiveToSemicircle_both R L (E (r + 1) (by omega) (by omega))).resolve_right fun h => h.1 hj
  refine hne (funext fun i => ?_)
  rcases fiveToSemicircle_all R.pair.ne L i with h | h | h | h <;> rw [h]
  exacts [he, hf, hj, hk'.2]

/-- Both lower robots in the disc and in one column: both move within an epoch, and the ends rest until then. -/
theorem fiveToSemicircle_caseB (S : FiveToSemicircleStretch χ col o e f σ c t T) (L : FiveToSemicircleLow e f j k)
    (E : ∀ r, t ≤ r → r ≤ T → c r j 0 = c r k 0) (hj : FiveToSemicircleIn c e f t j) (hk : FiveToSemicircleIn c e f t k)
    (hT : EpochsBetween σ 1 t T) : ∃ r, t ≤ r ∧ r < T ∧ c r = c t ∧ c (r + 1) e = c r e ∧ c (r + 1) f = c r f ∧ c (r + 1) j ≠ c r j ∧ c (r + 1) k ≠ c r k := by
  obtain ⟨u, hE, h1⟩ := fiveToSemicircle_first (a := 0) hT
  have hu : u ≤ T := h1
  obtain ⟨r, a, b, hc, hne⟩ := fiveToSemicircle_change S le_rfl hE hu
  have R := S.rd r a (by omega)
  unfold FiveToSemicircleIn at hj hk
  rw [← hc] at hj hk
  obtain ⟨he, hf⟩ := fiveToSemicircle_still R L hj hk
  rcases fiveToSemicircle_both R L (E (r + 1) (by omega) (by omega)) with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · refine absurd (funext fun i => ?_) hne
    rcases fiveToSemicircle_all R.pair.ne L i with h | h | h | h <;> rw [h] <;> assumption
  · exact ⟨r, a, by omega, hc, he, hf, h2, h3⟩

/-- In one column both lower robots are in the disc after three epochs; if they were not at the start, an end is far out then. -/
theorem fiveToSemicircle_caseC (S : FiveToSemicircleStretch χ col o e f σ c t T) (L : FiveToSemicircleLow e f j k)
    (E : ∀ r, t ≤ r → r ≤ T → c r j 0 = c r k 0) (hT : EpochsBetween σ 3 t T) :
    ∃ r, t ≤ r ∧ r ≤ T ∧ FiveToSemicircleIn c e f r j ∧ FiveToSemicircleIn c e f r k ∧ (r = t ∨ FiveToSemicircleSpread o (c r) e f j k) := by
  have L' := fiveToSemicircle_lowSwap L
  have rest : ∀ r, t ≤ r → r < T → ¬ (FiveToSemicircleIn c e f r j ∧ FiveToSemicircleIn c e f r k) → c (r + 1) j = c r j ∧ c (r + 1) k = c r k :=
    fun r a b h => (fiveToSemicircle_both (S.rd r a b) L (E (r + 1) (by omega) (by omega))).resolve_right fun h' =>
      h ⟨fiveToSemicircle_moveIn (S.rd r a b) L h'.1, fiveToSemicircle_moveIn (S.rd r a b) L' h'.2⟩
  have hex : ∃ r, t ≤ r ∧ r ≤ T ∧ FiveToSemicircleIn c e f r j ∧ FiveToSemicircleIn c e f r k := by
    by_contra hno
    have hn : ∀ r, t ≤ r → r ≤ T → ¬ (FiveToSemicircleIn c e f r j ∧ FiveToSemicircleIn c e f r k) := fun r a b h => hno ⟨r, a, b, h⟩
    refine hn T hT.le le_rfl (fiveToSemicircle_bothIn S L hT (fun r a b h => ?_) fun r a b h => ?_)
    · show InDisc (c (r + 1) e) (c (r + 1) f) (c (r + 1) j)
      rw [(rest r a b (hn r a b.le)).1]
      exact fiveToSemicircle_widen (S.rd r a b) ((S.rd r a b).pair.low j L.je L.jf) h
    · show InDisc (c (r + 1) e) (c (r + 1) f) (c (r + 1) k)
      rw [(rest r a b (hn r a b.le)).2]
      exact fiveToSemicircle_widen (S.rd r a b) ((S.rd r a b).pair.low k L.ke L.kf) h
  obtain ⟨a, b, h1, h2⟩ := Nat.find_spec hex
  have hmin : ∀ r, r < Nat.find hex → ¬ (t ≤ r ∧ r ≤ T ∧ FiveToSemicircleIn c e f r j ∧ FiveToSemicircleIn c e f r k) := fun r => Nat.find_min hex
  generalize Nat.find hex = r at a b h1 h2 hmin
  refine ⟨r, a, b, h1, h2, ?_⟩
  by_cases hr : r = t
  · exact Or.inl hr
  right
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have i1 : t ≤ i := by omega
  have hi : ¬ (FiveToSemicircleIn c e f i j ∧ FiveToSemicircleIn c e f i k) := fun h => hmin i (by omega) ⟨i1, by omega, h⟩
  have R := S.rd i i1 (by omega)
  have H := R.pair
  obtain ⟨rj, rk⟩ := rest i i1 (by omega) hi
  have hc := E i i1 (by omega)
  have hlev := H.lev
  have dj := H.strict L.je L.jf
  have dk := H.strict L.ke L.kf
  have key : ∀ {o' : ℝ} {e' f' : Fin 4}, FiveToSemicircleRound χ col o' e' f' (σ i) (c i) (c (i + 1)) → FiveToSemicircleLow e' f' j k → c (i + 1) e' ≠ c i e' →
      3 * (c i e' 1 - c i j 1) ≤ o' * c (i + 1) e' 0 - o' * c i j 0 ∧ 3 * (c i e' 1 - c i k 1) ≤ o' * c (i + 1) e' 0 - o' * c i k 0 :=
    fun {o' e' f'} R K h => by
      have a1 := fiveToSemicircle_out R h K.je K.jf (fiveToSemicircle_seeEnd R.pair K (fiveToSemicircle_column R.pair K hc))
      have a2 := fiveToSemicircle_out R h K.ke K.kf (fiveToSemicircle_seeEnd R.pair (fiveToSemicircle_lowSwap K)
        (fiveToSemicircle_column R.pair (fiveToSemicircle_lowSwap K) hc.symm))
      constructor <;> linarith [(R.pair.strict K.je K.jf).2, (R.pair.strict K.ke K.kf).2]
  unfold FiveToSemicircleSpread
  rw [rj, rk, R.lev]
  by_cases he : c (i + 1) e = c i e
  · by_cases hf : c (i + 1) f = c i f
    · exfalso
      unfold FiveToSemicircleIn at h1 h2 hi
      rw [he, hf, rj] at h1
      rw [he, hf, rk] at h2
      exact hi ⟨h1, h2⟩
    · right
      obtain ⟨h3, h4⟩ := key (fiveToSemicircle_swap R) (fiveToSemicircle_lowFlip L) hf
      rw [hlev] at h3 h4
      constructor <;> linarith
  · exact Or.inl (key R L he)

/-- **After a round in which both moved and stayed in one column**: at most five epochs more in one column. -/
theorem fiveToSemicircle_after (S : FiveToSemicircleStretch χ col o e f σ c t T) (L : FiveToSemicircleLow e f j k)
    (E : ∀ r, t ≤ r → r ≤ T → c r j 0 = c r k 0) (hC : OnCirc (c t e) (c t f) (c t j)) (hR : ¬ FiveSingleBlindRat (c t e) (c t f) (c t j)) :
    ¬ EpochsBetween σ 5 t T := fun hT => by
  by_cases hk : FiveToSemicircleIn c e f t k
  · exact fiveToSemicircle_caseA S L E hC hR hk (hT.mono (by omega))
  obtain ⟨u, h1, h2⟩ := epochsBetween_split (a := 3) (b := 2) hT
  have l1 := h1.le
  have l2 := h2.le
  obtain ⟨r, a, b, ij, ik, hW⟩ := fiveToSemicircle_caseC (fiveToSemicircle_part S le_rfl l2) L (fun r a b => E r a (by omega)) h1
  have hW := hW.resolve_left fun h => hk (by rw [← h]; exact ik)
  obtain ⟨v, h3, h4⟩ := epochsBetween_split (a := 1) (b := 1) (epochsBetween_start b h2)
  have l3 := h3.le
  have l4 := h4.le
  obtain ⟨i, i1, i2, ic, he, hf, mj, mk⟩ := fiveToSemicircle_caseB (fiveToSemicircle_part S a l4) L (fun r a' b' => E r (by omega) (by omega)) ij ik h3
  have R := S.rd i (by omega) (by omega)
  have hE := E i (by omega) (by omega)
  unfold FiveToSemicircleIn at ij ik
  rw [← ic] at ij ik hW
  have h5 := epochsBetween_start (show i + 1 ≤ v by omega) h4
  have S' := fiveToSemicircle_part S (show t ≤ i + 1 by omega) le_rfl
  have E' : ∀ r, i + 1 ≤ r → r ≤ T → c r j 0 = c r k 0 := fun r a b => E r (by omega) b
  have hne : c i j 1 ≠ c i k 1 := fun h => L.kj (R.inj (P_ext hE.symm h.symm))
  rcases lt_or_gt_of_ne hne with hd | hd
  · obtain ⟨g1, g2⟩ := fiveToSemicircle_lands R L hE hd mj
    have g3 := fiveToSemicircle_upper R L hE hd ij hW mk
    refine fiveToSemicircle_caseA S' L E' ?_ ?_ ?_ h5
    · rw [he, hf]; exact g1
    · rw [he, hf]; exact g2
    · unfold FiveToSemicircleIn; rw [he, hf]; exact g3
  · have L' := fiveToSemicircle_lowSwap L
    obtain ⟨g1, g2⟩ := fiveToSemicircle_lands R L' hE.symm hd mk
    have g3 := fiveToSemicircle_upper R L' hE.symm hd ik (hW.imp And.symm And.symm) mj
    refine fiveToSemicircle_caseA S' L' (fun r a b => (E' r a b).symm) ?_ ?_ ?_ h5
    · rw [he, hf]; exact g1
    · rw [he, hf]; exact g2
    · unfold FiveToSemicircleIn; rw [he, hf]; exact g3

/-- **The two lower robots are not in one column for nine epochs.** -/
theorem fiveToSemicircle_nine (S : FiveToSemicircleStretch χ col o e f σ c t T) (L : FiveToSemicircleLow e f j k) (hT : EpochsBetween σ 9 t T) :
    ∃ r, t ≤ r ∧ r ≤ T ∧ c r j 0 ≠ c r k 0 := by
  by_contra hno
  have E : ∀ r, t ≤ r → r ≤ T → c r j 0 = c r k 0 := fun r a b => by_contra fun h => hno ⟨r, a, b, h⟩
  obtain ⟨u, h1, h2⟩ := epochsBetween_split (a := 3) (b := 6) hT
  have l1 := h1.le
  have l2 := h2.le
  obtain ⟨r, a, b, ij, ik, -⟩ := fiveToSemicircle_caseC (fiveToSemicircle_part S le_rfl l2) L (fun r a b => E r a (by omega)) h1
  obtain ⟨v, h3, h4⟩ := epochsBetween_split (a := 1) (b := 5) (epochsBetween_start b h2)
  have l3 := h3.le
  have l4 := h4.le
  obtain ⟨i, i1, i2, ic, he, hf, mj, mk⟩ := fiveToSemicircle_caseB (fiveToSemicircle_part S a l4) L (fun r a' b' => E r (by omega) (by omega)) ij ik h3
  have R := S.rd i (by omega) (by omega)
  have hE := E i (by omega) (by omega)
  have h5 := epochsBetween_start (show i + 1 ≤ v by omega) h4
  have S' := fiveToSemicircle_part S (show t ≤ i + 1 by omega) le_rfl
  have E' : ∀ r, i + 1 ≤ r → r ≤ T → c r j 0 = c r k 0 := fun r a b => E r (by omega) b
  have hne : c i j 1 ≠ c i k 1 := fun h => L.kj (R.inj (P_ext hE.symm h.symm))
  rcases lt_or_gt_of_ne hne with hd | hd
  · obtain ⟨g1, g2⟩ := fiveToSemicircle_lands R L hE hd mj
    refine fiveToSemicircle_after S' L E' ?_ ?_ h5
    · rw [he, hf]; exact g1
    · rw [he, hf]; exact g2
  · have L' := fiveToSemicircle_lowSwap L
    obtain ⟨g1, g2⟩ := fiveToSemicircle_lands R L' hE.symm hd mk
    refine fiveToSemicircle_after S' L' (fun r a b => (E' r a b).symm) ?_ ?_ h5
    · rw [he, hf]; exact g1
    · rw [he, hf]; exact g2

/-- **There is no stretch of fifteen epochs.** -/
theorem fiveToSemicircle_noStretch (S : FiveToSemicircleStretch χ col o e f σ c t T) : ¬ EpochsBetween σ 15 t T := fun hT => by
  have H := S.pr t le_rfl hT.le
  obtain ⟨j, je, jf⟩ := fiveFourWhole_third (e := e) (f := f) rfl
  obtain ⟨k, ke, kf, kj, -⟩ := fiveFourWhole_four rfl H.ne je jf
  have L : FiveToSemicircleLow e f j k := ⟨je, jf, ke, kf, kj⟩
  obtain ⟨u, h1, h2⟩ := epochsBetween_split (a := 9) (b := 6) hT
  have l1 := h1.le
  have l2 := h2.le
  obtain ⟨r, a, b, h⟩ := fiveToSemicircle_nine (fiveToSemicircle_part S le_rfl l2) L h1
  have hd := fiveToSemicircle_keep (s := r) (u := T) (K := fun r => c r j 0 ≠ c r k 0)
    (fun i i1 i2 h => fiveToSemicircle_differ (S.rd i (by omega) i2) L h) h
  obtain ⟨v, h3, h4⟩ := epochsBetween_split (a := 3) (b := 3) (epochsBetween_start b h2)
  have l3 := h3.le
  have l4 := h4.le
  obtain ⟨ij, ik⟩ := fiveToSemicircle_bothIn (fiveToSemicircle_part S a l4) L h3
    (fun i i1 i2 h => fiveToSemicircle_keepIn (S.rd i (by omega) (by omega)) L (hd i i1 (by omega)) h)
    (fun i i1 i2 h => fiveToSemicircle_keepIn (S.rd i (by omega) (by omega)) (fiveToSemicircle_lowSwap L) (hd i i1 (by omega)).symm h)
  exact fiveToSemicircle_apart (fiveToSemicircle_part S (by omega) le_rfl) L (hd v l3 l4) ij ik h4

end Stretch

/-! ## (2), (3) From the first pair to the first full semicircle -/

section Runs

variable {m : ℕ} {col : Fin 4 → Fin m} {o : ℝ} {e f : Fin 4} {χ : Choice} {σ : RoundSchedule (Fin 4)} {c : ℕ → Config 4} {t T : ℕ}

/-- **The goal of this file**: all four robots are on one semicircle, or the final state is reached (separated, and nobody ever moves again). -/
def FiveToSemicircleGoal (χ : Choice) (col : Fin 4 → Fin m) (p : Config 4) : Prop := Circle p ∨ Done (step5 χ) 4 m col p

theorem fiveToSemicircle_stretch (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f)
    (hD : ∀ r, t ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) (hG : ∀ r, t ≤ r → r ≤ T → ¬ FiveToSemicircleGoal χ col (c r)) :
    FiveToSemicircleStretch χ col o e f σ c t T := by
  have go : ∀ r, t ≤ r → r < T → Pair o (c r) e f → (o * c r e 0 ≤ o * c (r + 1) e 0 ∧ o * c (r + 1) f 0 ≤ o * c r f 0) := fun r a b K =>
    ⟨not_lt.1 fun h => hD r a b ⟨o, e, K.ho, K.he, h⟩, by
      by_contra h
      exact hD r a b ⟨-o, f, fiveInside_neg K.ho, K.hf, by linarith [not_le.1 h]⟩⟩
  have pr := fiveToSemicircle_keep (s := t) (u := T) (K := fun r => Pair o (c r) e f) (fun r a b K =>
    (fiveInside_pair hχ hr K (go r a b K).1 (go r a b K).2).1) H
  refine ⟨fun r a b => ?_, pr, fun r a b => ?_, fun r a b h => hG r a b (Or.inl h)⟩
  · have K := pr r a b.le
    obtain ⟨h1, h2⟩ := go r a b K
    obtain ⟨K', h3⟩ := fiveInside_pair hχ hr K h1 h2
    exact ⟨hχ, hr.step r, hr.inj r, K, h3, by rw [K'.lev, h3, K.lev], h1, h2, fun h => hG r a b.le (Or.inl h)⟩
  · obtain ⟨i, hi⟩ := waiting_step5 hχ 4 m col (c r) hr.twice (hr.inj r) fun h => hG r a b (Or.inr h)
    refine ⟨i, fun r' h1 h2 => ?_⟩
    obtain ⟨s, hs, es⟩ := hr.step r'
    rw [es, h2]
    exact hi (σ r') s hs h1

/-- **From level ends above all others, if no end goes inside: a full semicircle or the final state within 15 epochs**, with four robots, for every choice and
every fair schedule. -/
theorem fiveToSemicircle_fifteen (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f)
    (hD : ∀ r, t ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) (hT : EpochsBetween σ 15 t T) :
    ∃ r, t ≤ r ∧ r ≤ T ∧ FiveToSemicircleGoal χ col (c r) := by
  by_contra hno
  exact fiveToSemicircle_noStretch (fiveToSemicircle_stretch hχ hr H hD fun r a b h => hno ⟨r, a, b, h⟩) hT

/-- **From level ends above all others: a full semicircle or the final state within 69 epochs**, with four robots, for every choice and every fair schedule. -/
theorem fiveToSemicircle_comes (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f) (hT : EpochsBetween σ 69 t T) :
    ∃ r, t ≤ r ∧ r ≤ T ∧ FiveToSemicircleGoal χ col (c r) := by
  by_contra hno
  have hG : ∀ r, t ≤ r → r ≤ T → ¬ FiveToSemicircleGoal χ col (c r) := fun r a b h => hno ⟨r, a, b, h⟩
  obtain ⟨u, h1, h2⟩ := epochsBetween_split (a := 15) (b := 54) hT
  have l1 := h1.le
  have l2 := h2.le
  have hdep : ∃ r, t ≤ r ∧ r < u ∧ Departure (c r) (c (r + 1)) := by
    by_contra h
    obtain ⟨r, a, b, h'⟩ := fiveToSemicircle_fifteen hχ hr H (fun r a b h' => h ⟨r, a, b, h'⟩) h1
    exact hG r a (by omega) h'
  obtain ⟨r, a, b, hd⟩ := hdep
  have one := Finset.card_le_one.1 (fiveFourWhole_once (T := T) hχ hr rfl H fun k a b h => hG k a b.le (Or.inl h))
  obtain ⟨v, h3, h4⟩ := epochsBetween_split (a := 39) (b := 15) (epochsBetween_start (show r + 1 ≤ u by omega) h2)
  have l4 := h4.le
  obtain ⟨w, w1, ⟨o', e', f', K⟩, -, w3⟩ := fiveFirstPair_comes hχ hr rfl (r + 1)
  obtain ⟨i, i1, i2, h⟩ := fiveToSemicircle_fifteen (T := T) hχ hr K (fun i i1 i2 h => by
    have := one r (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨a, by omega⟩, hd⟩) i (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, i2⟩, h⟩)
    omega) (epochsBetween_start (w3 v h3) h4)
  exact hG i (by omega) i2 h

/-- **From every start: a full semicircle or the final state within 108 epochs**, with four robots, for every choice and every fair schedule. -/
theorem fiveToSemicircle_start (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hT : EpochsBetween σ 108 t T) :
    ∃ r, t ≤ r ∧ r ≤ T ∧ FiveToSemicircleGoal χ col (c r) := by
  obtain ⟨v, h3, h4⟩ := epochsBetween_split (a := 39) (b := 69) hT
  obtain ⟨w, w1, ⟨o', e', f', K⟩, -, w3⟩ := fiveFirstPair_comes hχ hr rfl t
  obtain ⟨i, i1, i2, h⟩ := fiveToSemicircle_comes (T := T) hχ hr K (epochsBetween_start (w3 v h3) h4)
  exact ⟨i, by omega, i2, h⟩

theorem fiveToSemicircle_epochs {N : ℕ} {a b : ℕ → ℕ} (hE : Epochs σ N a b) : ∀ M i, i + M ≤ N → EpochsBetween σ M (a i) (a (i + M))
  | 0, _, _ => le_rfl
  | M + 1, i, h => by
    have e : i + (M + 1) = i + 1 + M := by omega
    rw [e]
    exact ⟨b i, (hE i (by omega)).1, epochsBetween_start (hE i (by omega)).2 (fiveToSemicircle_epochs hE M (i + 1) (by omega))⟩

/-- **All disjoint epochs from a pair on, before the goal, are at most 69.** -/
theorem fiveToSemicircle_total (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) {N : ℕ} {a b : ℕ → ℕ} (hE : Epochs σ N a b) (H : Pair o (c (a 0)) e f)
    (hG : ∀ r, a 0 ≤ r → r < a N → ¬ FiveToSemicircleGoal χ col (c r)) : N ≤ 69 := by
  by_contra hN
  have h1 := fiveToSemicircle_epochs hE 69 0 (by omega)
  obtain ⟨r, r1, r2, h⟩ := fiveToSemicircle_comes hχ hr H h1
  have h2 := hE 69 (by omega)
  obtain ⟨i, i1, i2, -⟩ := h2.1.2 e
  have h3 := hE.mono (show 69 + 1 ≤ N by omega) le_rfl
  have h4 := h2.2
  have r2' : r ≤ a 69 := r2
  exact hG r r1 (by omega) h

/-- **(2) From a pair on, before the goal, at most 69 epochs are quiet**, that is, no end moves in them: the inequality of `Quiet5` with `k = 18` for four robots
from a `Pair`, with `FiveToSemicircleGoal` in place of `Goal3`. -/
theorem fiveToSemicircle_quiet (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) {N : ℕ} {a b : ℕ → ℕ} (hE : Epochs σ N a b) (H : Pair o (c (a 0)) e f)
    (hG : ∀ r, a 0 ≤ r → r < a N → ¬ FiveToSemicircleGoal χ col (c r)) : ((Finset.range N).filter fun i => ¬ Moving c (a i) (b i)).card ≤ 69 :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact fiveToSemicircle_total hχ hr hE H hG)

/-- **(3) From a pair on, before the goal, an end goes further out in at most 69 epochs**: the inequality of `Wides5` with `k = 18` for four robots
from a `Pair`, with `FiveToSemicircleGoal` in place of `Goal3`. -/
theorem fiveToSemicircle_wides (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) {N : ℕ} {a b : ℕ → ℕ} (hE : Epochs σ N a b) (H : Pair o (c (a 0)) e f)
    (hG : ∀ r, a 0 ≤ r → r < a N → ¬ FiveToSemicircleGoal χ col (c r)) :
    ((Finset.range N).filter fun i => ∃ r, a i ≤ r ∧ r < b i ∧ WideRound (c r) (c (r + 1))).card ≤ 69 :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact fiveToSemicircle_total hχ hr hE H hG)

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.FiveToSemicircle
