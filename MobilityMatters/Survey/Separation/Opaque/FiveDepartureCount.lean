module

public import MobilityMatters.Survey.Separation.Opaque.FiveHidden
public import MobilityMatters.Survey.Separation.Opaque.FiveDepartures

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): five robots, the rounds with a Departure

Hub task #7400 (continues #7392, `Opaque/FiveHidden.lean`, and #7393, `Opaque/FiveDepartures.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as
printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**PARTIAL.  Item (1) is proved.  Item (2), a constant bound on the number of Departures, is OPEN: neither a bound nor a run against one is given, only what a Departure needs.  Item (3) is proved
only with the number of Departures in the bound.**  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Pair o p e f`: `e` (side `o`)
and `f` are the two ends, level, all others strictly lower.  `Departure p q`: an end goes inwards in this round.  `W` is the distance of the ends, "the circle" is the one over them, and
`brk m` is the angle of the heir place, `m` the number of colours of the palette.

| source | Lean name | status |
|---|---|---|
| an end stays the end of its side as long as no end goes inside | `fiveDepartureCount_outer` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, not all in one column, the side is `1` or `-1`, no `Departure` in these rounds |
| **(1) both ends go inside in round `r`: the next pair is `u`, `u'`, the outermost of the others before the round on each side; it is there within `2 n + 2` epochs (12 for five robots), with no `Departure` before** | `fiveDepartureCount_both` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Pair` at `r`, both ends go inwards |
| (1) only `e` goes inside: the next pair is `u`, `f`, within `2 n + 2` epochs, with no `Departure` before | `fiveDepartureCount_one` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Pair` at `r`, `e` goes inwards, `f` does not |
| (1) after every round with a `Departure` there is a pair again within `2 n + 2` epochs | `fiveDepartureCount_next` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Pair` and `Departure` at `r` |
| **(3) with `D` rounds with a `Departure` in the window: at most `11809 + 11822 D` epochs to `Goal3`** | `fiveDepartureCount_epochs`, `fiveDepartureCount_goal` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, a `Pair` at the start, no `Goal3` in the window; `D` is not bounded here |
| (2) an end that goes inside before the full semicircle leaves a robot outside the circle, hidden from it by a robot of the circle | `fiveDepartureCount_hidden` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct places, `Pair`, signs `1` or `-1`, the end goes inwards, no full semicircle |
| (2) with nobody outside the circle no `Departure` before the full semicircle | `fiveDepartureCount_disc` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Pair`, nobody outside, no full semicircle |
| (2) a robot outside that is hidden from an end behind the heir place of this end is more than `2 / 3` as deep as it is far from the column of each end | `fiveDepartureCount_heir` | PROVED for every `n`, hypotheses: `2 ≤ m`, `Pair`, the robot that hides it is on this heir place |
| (2) both ends go inside before the full semicircle: two robots on the heir places, the fifth on the middle column at depth `W / 2 * sin (brk m) / (1 - cos (brk m))` | `fiveDepartureCount_apex` | PROVED, five robots, hypotheses: `Chooser χ`, distinct places, `Pair`, signs `1` or `-1`, both ends go inwards, no full semicircle |
| (2) from the state after a widening no `Departure` before the full semicircle | `fiveDepartureCount_state` | PROVED, hypotheses: `Chooser χ`, `Run`, at most three robots between the ends, `FiveSettledRunState`, no full semicircle in the window |
| (2) all robots less deep than a landing, an end moves in this round and none goes inside: no `Departure` before the full semicircle | `fiveDepartureCount_soft` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `FiveSettledRunSoft`, no full semicircle in the window |
| (2) a constant bound on the number of Departures before `Goal3`, or runs with more than any given number | no name | OPEN |
| (3) an explicit number of epochs without `D` | no name | OPEN, follows from (2) by `fiveDepartureCount_goal` |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

(1) The next pair and the time come from `FiveAfterBoth.fiveAfterBoth_never` and `FiveNextPair.fiveNextPair_comes`, the ends just after the round from `fiveAfterBoth_who` and `fiveAfterBoth_one`.
Until the next pair no end goes inside, so the two ends stay the ends.  (3) Between two Departures `FiveHidden.fiveHidden_epochs` gives at most 11809 epochs; the epoch of the `Departure` and 12 more
bring the next pair.  (2) An end goes inside only if it sees nobody off the circle.  If both go inside, each of them has a robot on its heir place.  The fifth robot is hidden from both ends, so it is
where the two lines from the ends through their heir places meet.

## The search before the proof

A scratch program in Python (about 4 CPU-minutes, 1500 bits, not exact), about 82000 runs of five robots and two colours from planted starts: a robot on the heir place, others behind it or behind
another robot of the circle, or both heir places taken and the fifth robot where the two lines meet.  Every run reached the full semicircle, within 3 epochs, and none had two rounds with a
`Departure`.  In all these runs every robot with a move was active in the first round.  Random choices do not meet places that need a chosen `χ`.  This is no proof, and no theorem uses it.

## What is left, as a flat list

1. Item (2).  After a round in which both ends went inside, the fifth robot can be on the lines through the new heir places again, so "at most one round" is not clear for every choice.
2. Item (3) with a number only, from (2).
3. `FiveQuietLeaves` and `FiveQuietWides`, and with them Theorem 1 for our program with five robots.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount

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
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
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

noncomputable section

open Classical

/-! ## Who the next ends are, and when the next pair comes -/

section Next

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f u : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r s T : ℕ}

/-- **An end stays the end of its side as long as no end goes inside.** -/
theorem fiveDepartureCount_outer (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c s)) (ho : o = 1 ∨ o = -1) (hu : Outer o (c s) u)
    (nd : ∀ k, s ≤ k → k < T → ¬ Departure (c k) (c (k + 1))) : ∀ k, s ≤ k → k ≤ T → Outer o (c k) u := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => hu
  | succ k hk ih => exact fun h => (run_rounds hχ hr k).outer (run_broad hχ hr hb k hk) (nd k hk (by omega)) ho (ih (by omega))

/-- **(1) Both ends go inside in round `r`: the next pair of ends**, for every number of robots and every choice.  It is `u`, `u'`, the outermost of the others before the round on the side
of `e` and of `f`; it is there within `2 n + 2` epochs, and no end goes inside before. -/
theorem fiveDepartureCount_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) :
    ∃ u u' v, FiveAfterBothNext o (c r) e f u ∧ FiveAfterBothNext (-o) (c r) f e u' ∧ r + 1 ≤ v ∧ Pair o (c v) u u' ∧
      (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧ ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → v ≤ T := by
  obtain ⟨u, u', U, U', -, h1, h2⟩ := fiveAfterBoth_who hχ hr H he hf
  obtain ⟨v, o', g, h, hv, P, nd, hT⟩ := fiveAfterBoth_never hχ hr H he hf
  have hb := run_broad hχ hr (fiveInside_broad H) (r + 1) (Nat.le_succ r)
  have ho' : -o = 1 ∨ -o = -1 := H.ho.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h]
  have O := fiveDepartureCount_outer hχ hr hb H.ho ((h1 u).2 rfl) nd v hv le_rfl
  have O' := fiveDepartureCount_outer hχ hr hb ho' ((h2 u').2 rfl) nd v hv le_rfl
  refine ⟨u, u', v, U, U', hv, ?_, nd, hT⟩
  have h3 : o' = o ∨ o' = -o := by rcases H.ho with h | h <;> rcases P.ho with h' | h' <;> rw [h, h'] <;> norm_num
  rcases h3 with rfl | rfl
  · rw [outer_unique O P.he, outer_unique O' P.hf]; exact P
  · have Q := Pair.swap P
    rw [neg_neg] at Q
    rw [outer_unique O Q.he, outer_unique O' Q.hf]; exact Q

/-- **(1) Only `e` goes inside in round `r`: the next pair of ends** is `u`, the outermost of the others before the round on the side of `e`, and `f`; it is there within `2 n + 2` epochs, and
no end goes inside before. -/
theorem fiveDepartureCount_one (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c (r + 1) f 0 ≤ o * c r f 0) :
    ∃ u v, FiveAfterBothNext o (c r) e f u ∧ r + 1 ≤ v ∧ Pair o (c v) u f ∧
      (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧ ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → v ≤ T := by
  obtain ⟨A, B, δ, -, B0, δ0, hS⟩ := fiveAfterBoth_some H
  obtain ⟨u, U, hu⟩ := fiveAfterBoth_one hχ hr H he
  obtain ⟨v, e', K, hT⟩ := fiveNextPair_comes hχ hr H he hf B0 δ0 hS
  have hl := K.late
  have hb := run_broad hχ hr (fiveInside_broad H)
  have nd : ∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1)) := fun k h1 h2 => by
    rcases fiveNextPair_next hχ hr H he hf B0 δ0 hS (v - 1) (by omega) with ⟨h3, -⟩ | ⟨w, g, h3, h4⟩
    · obtain ⟨-, h5, h6⟩ := h3 k (by omega) (by omega)
      exact fiveNextPair_quiet hχ hr (hb k (by omega)) H.ho h5 h6
    · have h5 := (K.alone w (by have := h4.late; omega) (by omega)).2 g h4.pair.ne.symm
      rw [h4.pair.lev] at h5
      exact absurd h5 (lt_irrefl _)
  have O := fiveDepartureCount_outer hχ hr (hb (r + 1) (Nat.le_succ r)) H.ho ((hu u).2 rfl) nd v (by omega) le_rfl
  refine ⟨u, v, U, by omega, ?_, nd, hT⟩
  rw [outer_unique O K.pair.he]; exact K.pair

/-- A pair with the left end first. -/
theorem fiveDepartureCount_left {p : Config n} (H : Pair o p e f) : ∃ a b, Pair (-1) p a b := by
  rcases H.ho with rfl | rfl
  · exact ⟨f, e, Pair.swap H⟩
  · exact ⟨e, f, H⟩

/-- **(1) After every round with a `Departure` from a pair there is a pair again within `2 n + 2` epochs, and no end goes inside before.** -/
theorem fiveDepartureCount_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hd : Departure (c r) (c (r + 1))) :
    ∃ v a b, r + 1 ≤ v ∧ Pair (-1) (c v) a b ∧ (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧
      ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → v ≤ T := by
  rcases fiveDepartures_round hχ hr H hd with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · obtain ⟨u, v, -, h3, P, h4, h5⟩ := fiveDepartureCount_one hχ hr H h1 h2
    obtain ⟨a, b, Q⟩ := fiveDepartureCount_left P
    exact ⟨v, a, b, h3, Q, h4, h5⟩
  · obtain ⟨u, v, -, h3, P, h4, h5⟩ := fiveDepartureCount_one hχ hr (Pair.swap H) (by linarith) (by linarith)
    obtain ⟨a, b, Q⟩ := fiveDepartureCount_left P
    exact ⟨v, a, b, h3, Q, h4, h5⟩
  · obtain ⟨u, u', v, -, -, h3, P, h4, h5⟩ := fiveDepartureCount_both hχ hr H h1 h2
    obtain ⟨a, b, Q⟩ := fiveDepartureCount_left P
    exact ⟨v, a, b, h3, Q, h4, h5⟩

end Next

/-! ## Epochs to `Goal3` by the number of rounds with a `Departure` -/

section Epochs

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}

theorem fiveDepartureCount_between {t : ℕ → ℕ} : ∀ {M N : ℕ}, (∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) → ∀ {i x : ℕ}, x ≤ t i → i + M ≤ N → EpochsBetween σ M x (t (i + M))
  | 0, _, _, i, x, hx, _ => hx
  | M + 1, N, hE, i, x, hx, hN => by
    obtain ⟨h1, h2⟩ := hE i (by omega)
    refine ⟨t (i + 1), ⟨hx.trans h1, fun j => ?_⟩, ?_⟩
    · obtain ⟨r, a, b, d⟩ := h2 j
      exact ⟨r, hx.trans a, b, d⟩
    · have := fiveDepartureCount_between (M := M) hE (i := i + 1) le_rfl (by omega)
      rwa [show i + 1 + M = i + (M + 1) by omega] at this

/-- **Five robots, from a pair: at most `11809 + 11822 D` epochs to `Goal3`**, if at most `D` rounds before it have a `Departure`; for every choice and every fair schedule. -/
theorem fiveDepartureCount_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) : ∀ (D N x : ℕ) (t : ℕ → ℕ) (a b : Fin n),
    (∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) → x ≤ t 0 → Pair (-1) (c x) a b → (∀ r, x ≤ r → r < t N → ¬ Goal3 n m col (c r)) →
      (departures c x (t N)).card ≤ D → N ≤ 11809 + 11822 * D := by
  intro D
  induction D with
  | zero =>
    intro N x t a b hE hx H nG hD
    have nd : ∀ r, x ≤ r → r < t N → ¬ Departure (c r) (c (r + 1)) := fun r h1 h2 h => by
      have : r ∈ departures c x (t N) := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, h⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hD)] at this
      simp at this
    have l0 := fiveHidden_mono hE (Nat.zero_le N) le_rfl
    have := fiveHidden_epochs hχ hr hn hE (fiveOutside_run hχ hr (fiveQuiet_card hn H.ne.symm) H nd hx l0).1 (fun r h1 h2 => nG r (hx.trans h1) h2)
      fun r h1 h2 => nd r (hx.trans h1) h2
    omega
  | succ D ih =>
    intro N x t a b hE hx H nG hD
    by_cases hex : ∃ r, x ≤ r ∧ r < t N ∧ Departure (c r) (c (r + 1))
    swap
    · have := ih N x t a b hE hx H nG (by
        have : departures c x (t N) = ∅ := Finset.filter_eq_empty_iff.2 fun r hr h => hex ⟨r, (Finset.mem_Ico.1 hr).1, (Finset.mem_Ico.1 hr).2, h⟩
        rw [this]; simp)
      omega
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    have h4 : ∀ k, x ≤ k → k < Nat.find hex → ¬ Departure (c k) (c (k + 1)) := fun k a b h => Nat.find_min hex b ⟨a, b.trans h2, h⟩
    generalize Nat.find hex = r at h1 h2 h3 h4
    have few := fiveQuiet_card hn H.ne.symm
    obtain ⟨v, a', b', k1, k2, -, k4⟩ := fiveDepartureCount_next hχ hr (fiveOutside_run hχ hr few H h4 h1 le_rfl).1 h3
    rw [show 2 * n + 2 = 12 by omega] at k4
    -- the rest of the run, from the epoch `i` after the next pair
    have rest : ∀ i, i ≤ N → v ≤ t i → N ≤ i + (11809 + 11822 * D) := fun i hi hv => by
      have := ih (N - i) v (fun j => t (i + j)) a' b' (fun j hj => hE (i + j) (by omega)) hv k2
        (fun k a b => nG k (by omega) (by rwa [show i + (N - i) = N by omega] at b)) (by
          rw [show i + (N - i) = N by omega]
          have sub : departures c v (t N) ⊆ (departures c x (t N)).erase r := fun k hk => by
            obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hk
            obtain ⟨a3, a4⟩ := Finset.mem_Ico.1 a1
            exact Finset.mem_erase.2 ⟨by omega, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, a4⟩, a2⟩⟩
          have mem : r ∈ departures c x (t N) := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, h3⟩
          have := Finset.card_le_card sub
          rw [Finset.card_erase_of_mem mem] at this
          omega)
      omega
    -- the first `i` with `r < t i`
    have hex' : ∃ i, r < t i := ⟨N, h2⟩
    have g1 := Nat.find_spec hex'
    have g2 : ∀ j, j < Nat.find hex' → t j ≤ r := fun j hj => not_lt.1 (Nat.find_min hex' hj)
    have g3 : Nat.find hex' ≤ N := Nat.find_min' hex' h2
    generalize Nat.find hex' = i at g1 g2 g3
    have g4 : i ≤ 11810 := by
      rcases Nat.eq_zero_or_pos i with h | h
      · omega
      have l1 := g2 (i - 1) (by omega)
      have l0 := fiveHidden_mono hE (Nat.zero_le (i - 1)) (by omega)
      have := fiveHidden_epochs (N := i - 1) hχ hr hn (fun j hj => hE j (by omega))
        (fiveOutside_run hχ hr few H h4 hx (l0.trans l1)).1 (fun k a b => nG k (hx.trans a) (by omega)) fun k a b => h4 k (hx.trans a) (by omega)
      omega
    by_cases hN : i + 12 ≤ N
    · have := rest (i + 12) hN (k4 _ (fiveDepartureCount_between hE g1 hN))
      omega
    · omega

/-- **Item (3) from item (2)**: the same from the start of the epochs. -/
theorem fiveDepartureCount_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) {N : ℕ} {t : ℕ → ℕ} {o : ℝ} {e f : Fin n}
    (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair o (c (t 0)) e f) (nG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) :
    N ≤ 11809 + 11822 * (departures c (t 0) (t N)).card := by
  obtain ⟨a, b, Q⟩ := fiveDepartureCount_left H
  exact fiveDepartureCount_epochs hχ hr hn _ N (t 0) t a b hE le_rfl Q nG le_rfl

end Epochs

/-! ## What a `Departure` before the full semicircle needs -/

section Needs

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f h w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- `w` is on the circle over the ends and strictly between the end `e` and `z`, a robot outside this circle. -/
structure FiveDepartureCountHides (o : ℝ) (p : Config n) (e f w z : Fin n) : Prop where
  we : w ≠ e
  wf : w ≠ f
  ze : z ≠ e
  zf : z ≠ f
  on : fiveAfterBothIn o p e f (p w) = 0
  out : fiveAfterBothIn o p e f (p z) < 0
  ray : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ o * p e 0 - o * p w 0 = t * (o * p e 0 - o * p z 0) ∧ p e 1 - p w 1 = t * (p e 1 - p z 1)

theorem FiveDepartureCountHides.ne (h : FiveDepartureCountHides o p e f w z) : w ≠ z := fun k => by
  have h1 := h.on
  have h2 := h.out
  rw [k] at h1; linarith

/-- If all robots are on the circle over a pair, the configuration is the full semicircle. -/
theorem fiveDepartureCount_circle (H : Pair o p e f) (hall : ∀ j, j ≠ e → j ≠ f → fiveAfterBothIn o p e f (p j) = 0) : Circle p := by
  have o2 : o ^ 2 = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
  have key : ∀ a b, Pair (-1) p a b → (∀ j, j ≠ a → j ≠ b → (p a 0 - p j 0) * (p j 0 - p b 0) = (p j 1 - p a 1) ^ 2) → Circle p := fun a b K hK =>
    fiveFourWhole_circle K fun i ia ib => by linarith [hK i ia ib]
  rcases H.ho with rfl | rfl
  · refine key f e (Pair.swap H) fun j a b => ?_
    have := hall j b a
    unfold fiveAfterBothIn at this
    rw [H.lev]; linarith
  · refine key e f H fun j a b => ?_
    have := hall j a b
    unfold fiveAfterBothIn at this
    linarith

/-- **An end that goes inside before the full semicircle leaves somebody outside**: some robot is strictly outside the circle over the two ends, and it is hidden from the end by a robot
of the circle.  For every number of robots and every choice. -/
theorem fiveDepartureCount_hidden (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (he : o * step5 χ n m col τ s p e 0 < o * p e 0) (nC : ¬ Circle p) : ∃ w z, FiveDepartureCountHides o p e f w z := by
  have S := fiveAfterBoth_sight hχ hp H hs he
  by_contra hno
  refine nC (fiveDepartureCount_circle H fun j je jf => ?_)
  rcases fiveAfterBoth_shield hp H S je jf with h | ⟨h1, w, w1, w2, w3, w4⟩
  · exact h
  · exact absurd ⟨w, j, w1, w2, je, jf, w3, h1, w4⟩ hno

/-- **With nobody outside the disc over the two ends no end goes inside before the full semicircle.** -/
theorem fiveDepartureCount_disc {c : ℕ → Config n} {σ : RoundSchedule (Fin n)} {r : ℕ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (hD : ∀ j, j ≠ e → j ≠ f → 0 ≤ fiveAfterBothIn o (c r) e f (c r j)) (nC : ¬ Circle (c r)) : ¬ Departure (c r) (c (r + 1)) := by
  intro hd
  obtain ⟨s, hs, es⟩ := hr.step r
  rcases fiveDepartures_who H hd with h | h
  · rw [es] at h
    obtain ⟨w, z, K⟩ := fiveDepartureCount_hidden hχ (hr.inj r) H hs h nC
    exact absurd K.out (not_lt.2 (hD z K.ze K.zf))
  · rw [es] at h
    obtain ⟨w, z, K⟩ := fiveDepartureCount_hidden hχ (hr.inj r) (Pair.swap H) hs (by linarith) nC
    have := K.out
    rw [fiveAfterBoth_swap H] at this
    exact absurd this (not_lt.2 (hD z K.zf K.ze))

/-- **The slope from an end to its heir place**, for two colours or more in the palette: more than `1` and at most `3 / 2`. -/
theorem fiveDepartureCount_slope (hm : 2 ≤ m) : 1 - Real.cos (brk m) < Real.sin (brk m) ∧ 2 * Real.sin (brk m) ≤ 3 * (1 - Real.cos (brk m)) := by
  have hpi := Real.pi_pos
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨c0, s0, c1⟩ := fiveNextPair_cos (m := m) (by omega)
  have hsq := Real.sin_sq_add_cos_sq (brk m)
  have b1 : 3 * Real.pi / 8 ≤ brk m := by
    have : Real.pi / (4 * m) ≤ Real.pi / 8 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
    unfold brk; linarith
  have b2 := (brk_bounds (m := m) (by omega)).2
  have hc : Real.cos (brk m) ≤ Real.cos (3 * Real.pi / 8) := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) b1
  have h8 : Real.cos (3 * Real.pi / 8) ≤ 5 / 13 := by
    have d := Real.cos_sq (3 * Real.pi / 8)
    have e1 : Real.cos (2 * (3 * Real.pi / 8)) = -(√2 / 2) := by
      rw [show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [e1] at d
    have q : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    exact abs_le_of_sq_le_sq' (by rw [d]; norm_num; linarith) (by norm_num) |>.2
  have hc' := hc.trans h8
  constructor
  · nlinarith
  · refine abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2

/-- **A robot outside the circle that is at most `2 / 3` as deep as it is far from the column of one end is not hidden behind the heir place**, from either end: `h` on the heir place of `e`
does not hide it from `e`. -/
theorem fiveDepartureCount_heir (hm : 2 ≤ m) (H : Pair o p e f) (hh : FivePairRoundsHeir m o p e f h) (K : FiveDepartureCountHides o p e f h z) :
    2 * (o * p e 0 - o * p z 0) < 3 * (p e 1 - p z 1) ∧ 2 * (o * p z 0 - o * p f 0) < 3 * (p e 1 - p z 1) := by
  obtain ⟨g1, g2⟩ := fiveDepartureCount_slope hm
  obtain ⟨t, t0, t1, e0, e1⟩ := K.ray
  have hout := K.out
  have hW := fiveFarWidth_pos H
  obtain ⟨h1, h2⟩ := hh
  have hz := H.strict K.ze K.zf
  have hl := H.low z K.ze K.zf
  unfold fiveAfterBothIn at hout
  obtain ⟨W, eW⟩ : ∃ W, W = fiveFarWidth o p e f := ⟨_, rfl⟩
  have eW' : W = o * p e 0 - o * p f 0 := eW
  rw [← eW] at h1 h2 hW
  obtain ⟨X, eX⟩ : ∃ X, X = o * p e 0 - o * p z 0 := ⟨_, rfl⟩
  obtain ⟨d, ed⟩ : ∃ d, d = p e 1 - p z 1 := ⟨_, rfl⟩
  have X0 : 0 < X := by linarith
  have d0 : 0 < d := by linarith
  have eY : o * p z 0 - o * p f 0 = W - X := by linarith
  rw [← eX] at hout e0 ⊢
  rw [← ed] at e1 ⊢
  rw [eY]
  rw [eY, show (p z 1 - p e 1) ^ 2 = d ^ 2 by rw [ed]; ring] at hout
  have k1 : t * X = W / 2 * (1 - Real.cos (brk m)) := by rw [← e0]; linarith
  have k2 : t * d = W / 2 * Real.sin (brk m) := by rw [← e1]; linarith
  -- the slope of the line from `e` through `h`
  have s1 : X < d := by
    have : t * X < t * d := by rw [k1, k2]; exact mul_lt_mul_of_pos_left g1 (by linarith)
    exact lt_of_mul_lt_mul_left this t0.le
  have s2 : 2 * d ≤ 3 * X := by
    have : t * (2 * d) ≤ t * (3 * X) := by
      have := mul_le_mul_of_nonneg_left g2 (show 0 ≤ W / 2 by linarith)
      linarith
    exact le_of_mul_le_mul_left this t0
  refine ⟨by linarith, ?_⟩
  by_contra hno
  have h3 : 3 * d ≤ 2 * (W - X) := not_lt.1 hno
  nlinarith [mul_le_mul_of_nonneg_left h3 X0.le, mul_le_mul_of_nonneg_right s2 d0.le]

end Needs

/-! ## Both ends go inside before the full semicircle: five robots -/

section Both

variable {m : ℕ} {p : Config 5} {col : Fin 5 → Fin m} {o : ℝ} {e f : Fin 5} {χ : Choice} {τ : Set (Fin 5)} {s : Fin 5 → ℝ}

theorem fiveDepartureCount_fifth : ∀ e f h h' z w : Fin 5, e ≠ f → h ≠ e → h ≠ f → h' ≠ e → h' ≠ f → z ≠ e → z ≠ f → h ≠ h' → z ≠ h → z ≠ h' →
    w ≠ e → w ≠ f → w ≠ z → w = h ∨ w = h' := by decide

/-- **Five robots, both ends go inside in one round before the full semicircle: the places are fixed.**  Two robots are on the two heir places.  The fifth robot `z` is on the middle column, where the
lines from the ends through their heir places meet: at the depth `W / 2 * sin (brk m) / (1 - cos (brk m))`, with `W` the distance of the ends. -/
theorem fiveDepartureCount_apex (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (he : o * step5 χ 5 m col τ s p e 0 < o * p e 0) (hf : o * p f 0 < o * step5 χ 5 m col τ s p f 0) (nC : ¬ Circle p) :
    ∃ h h' z, FivePairRoundsHeir m o p e f h ∧ FivePairRoundsHeir m (-o) p f e h' ∧ FiveDepartureCountHides o p e f h z ∧
      FiveDepartureCountHides (-o) p f e h' z ∧ 2 * (o * p z 0) = o * p e 0 + o * p f 0 ∧
      (1 - Real.cos (brk m)) * (p e 1 - p z 1) = fiveFarWidth o p e f / 2 * Real.sin (brk m) := by
  have H' := Pair.swap H
  have hm := Fin.pos (col e)
  have hf' : -o * step5 χ 5 m col τ s p f 0 < -o * p f 0 := by linarith
  obtain ⟨h, h1, h2, -, h4, -⟩ := fivePairRounds_heirs hp H hs he
  obtain ⟨h', i1, i2, -, i4, -⟩ := fivePairRounds_heirs hp H' hs hf'
  obtain ⟨w, z, K⟩ := fiveDepartureCount_hidden hχ hp H hs he nC
  obtain ⟨c0, s0, c1⟩ := fiveNextPair_cos hm
  have hW := fiveFarWidth_pos H
  have oh := fiveAfterBoth_heir H hm h4
  have oh' := fiveAfterBoth_heir H' hm i4
  rw [fiveAfterBoth_swap H] at oh'
  have hne : h ≠ h' := fun k => by
    have a := oh.2; have b := oh'.2
    rw [← k] at b; linarith
  have zh : z ≠ h := fun k => by have := K.out; rw [k, oh.1] at this; exact lt_irrefl _ this
  have zh' : z ≠ h' := fun k => by have := K.out; rw [k, oh'.1] at this; exact lt_irrefl _ this
  -- the robot that hides `z` from the other end
  have K' : ∃ w', FiveDepartureCountHides (-o) p f e w' z := by
    have out : fiveAfterBothIn (-o) p f e (p z) < 0 := by rw [fiveAfterBoth_swap H]; exact K.out
    rcases fiveAfterBoth_shield hp H' (fiveAfterBoth_sight hχ hp H' hs hf') K.zf K.ze with k | ⟨-, w', a1, a2, a3, a4⟩
    · rw [k] at out; exact absurd out (lt_irrefl _)
    · exact ⟨w', a1, a2, K.zf, K.ze, a3, out, a4⟩
  obtain ⟨w', K'⟩ := K'
  have w1 := fiveDepartureCount_fifth e f h h' z w H.ne.symm h1 h2 i2 i1 K.ze K.zf hne zh zh' K.we K.wf K.ne
  have w2 := fiveDepartureCount_fifth e f h h' z w' H.ne.symm h1 h2 i2 i1 K.ze K.zf hne zh zh' K'.wf K'.we K'.ne
  obtain ⟨t, t0, t1, e0, e1⟩ := K.ray
  obtain ⟨t', t0', t1', e0', e1'⟩ := K'.ray
  have hz := H.strict K.ze K.zf
  -- both robots that hide `z` are on the way to it, so `h` hides it from `e` and `h'` from `f`
  have c2 : o * p z 0 < o * p w 0 := by nlinarith
  have c3 : o * p w' 0 < o * p z 0 := by nlinarith
  have hw : w = h ∧ w' = h' := by
    have a := oh.2; have b := oh'.2
    rcases w1 with w1 | w1 <;> rcases w2 with w2 | w2
    · rw [w1] at c2; rw [w2] at c3; linarith
    · exact ⟨w1, w2⟩
    · rw [w1] at c2; rw [w2] at c3; linarith
    · rw [w1] at c2; rw [w2] at c3; linarith
  obtain ⟨rfl, rfl⟩ := hw
  obtain ⟨g1, g2⟩ := h4
  obtain ⟨g3, g4⟩ := i4
  have eW : fiveFarWidth (-o) p f e = fiveFarWidth o p e f := by unfold fiveFarWidth; ring
  rw [eW] at g3 g4
  have eW' : fiveFarWidth o p e f = o * p e 0 - o * p f 0 := rfl
  have hl := H.low z K.ze K.zf
  have lev := H.lev
  have k1 : t * (o * p e 0 - o * p z 0) = fiveFarWidth o p e f / 2 * (1 - Real.cos (brk m)) := by rw [← e0]; linarith
  have k2 : t * (p e 1 - p z 1) = fiveFarWidth o p e f / 2 * Real.sin (brk m) := by rw [← e1]; linarith
  have k3 : t' * (o * p z 0 - o * p f 0) = fiveFarWidth o p e f / 2 * (1 - Real.cos (brk m)) := by linarith
  have k4 : t' * (p e 1 - p z 1) = fiveFarWidth o p e f / 2 * Real.sin (brk m) := by rw [← lev]; linarith
  have tt : t = t' := mul_right_cancel₀ (show p e 1 - p z 1 ≠ 0 by linarith) (k2.trans k4.symm)
  rw [← tt] at k3
  have mid : o * p e 0 - o * p z 0 = o * p z 0 - o * p f 0 := mul_left_cancel₀ t0.ne' (k1.trans k3.symm)
  refine ⟨w, w', z, ⟨g1, g2⟩, ⟨by rw [eW]; exact g3, by rw [eW]; exact g4⟩, K, K', by linarith, ?_⟩
  have half : o * p e 0 - o * p z 0 = fiveFarWidth o p e f / 2 := by linarith
  rw [half] at k1
  have tc : t = 1 - Real.cos (brk m) := mul_right_cancel₀ (show fiveFarWidth o p e f / 2 ≠ 0 by linarith) (by linarith)
  rw [← tc]; exact k2

end Both

/-! ## Five robots, everybody less deep than a landing -/

section Soft

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b : Fin n} {g : Fin 3 → Fin n} {o : ℝ} {u r T : ℕ}

/-- **From the state after a widening no end goes inside before the full semicircle.** -/
theorem fiveDepartureCount_state (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (S : FiveSettledRunState (c u) a b g)
    (nC : ∀ r, u ≤ r → r < T → ¬ Circle (c r)) (h : u ≤ r) (h' : r < T) : ¬ Departure (c r) (c (r + 1)) := by
  have S' := fiveSettledRun_stay hχ hr few S nC h h'.le
  obtain ⟨-, ea, eb⟩ := fiveSettledRun_next hχ hr few S' (nC r h h')
  exact fiveInside_stay S'.pair.ho S'.pair.he S'.pair.hf (by rw [ea]) (by rw [eb])

/-- **Five robots, all less deep than a landing (`FiveSettledRunSoft`): a round in which an end moves and none goes inside ends all Departures** until the full
semicircle. -/
theorem fiveDepartureCount_soft (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (S : FiveSettledRunSoft (c u) a b)
    (nC : ∀ r, u ≤ r → r < T → ¬ Circle (c r)) (nd : ¬ Departure (c u) (c (u + 1))) (hm : c (u + 1) a ≠ c u a ∨ c (u + 1) b ≠ c u b) :
    ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1)) := by
  obtain ⟨g, g1, g2, g3⟩ := fiveSettledRun_number hn S.pair.ne.symm
  have few := fiveQuiet_card hn S.pair.ne.symm
  intro r h1 h2
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · rw [← h]; exact nd
  rcases fiveSettledRun_wide hχ hr few g1 g2 g3 S nd with ⟨⟨ea, eb⟩, -⟩ | S'
  · exact absurd hm (by rw [ea, eb]; simp)
  · exact fiveDepartureCount_state hχ hr few S' (fun k a b => nC k (by omega) b) h h2

end Soft

end

end MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
