module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingWide

/-!
# Six robots, one `Pair` that stays: every late way out leads to `Goal3`, whatever lands in its round; what is left are landings that are not near

Hub task #8096 (continues #8077, `Opaque/SixGoalEndsMovingWide.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).
No survey row is booked.

**PARTIAL: item (2) of the task in full, item (1) OPEN with a smaller residual, item (3) not reached.**
* **Item (2), settled.**  `sixGoalEndsMovingWide_out` and `_left` hold without the hypothesis that the round of the way out has no low landing (`_out`, `_left`).
* **Item (1), open**: whether low landings come only finitely often over one `Pair`.  Proved: it is enough that FAR landings (the robot that moves is not near after the round) come only finitely often (`_goal`).  Far landings are low landings (`_smaller`);
  the low landings taken out, a robot from outside that sinks above a robot of its own column and is near after it, do no harm any more.  Every far landing starts in `SixGoalEndsLowLandingsLeft`, a condition on ONE state (`_before`).
  And in a run that keeps the `Pair` and never reaches `Goal3` some robot is not near before EVERY way out (`_fixed`).
* **Item (3)** needs item (1).  What is proved for every start is `_run`.

## Words

"The disc" is the closed disc over the ends, `W` the distance of the ends in the same round.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower; depths are measured from their level; `Pair o p e f` is the same from the side `o` (`e` right for `1`, left for `-1`).
"Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  `Departure`: an end goes in.  "Blind": sees neither end.
"Near" (`SixGoalEndsEpochsNear`): the square of the depth is at most `3 W` times the distance to the column of each end; "near with the factor 4" (`SixGoalEndsLateNear 4`): the same with `4 W`.  A way out is LATE if all four robots between the ends are near before it.  "Low landing": `SixGoalEndsReturnLow`.
"Steep" for an end: the square of the depth is more than `2 W` times the distance to its column.  `Goal3`: the full semicircle (`Circle`), or two colours and the end phase.

## Status

All names start with `sixGoalEndsLowLandings` or `SixGoalEndsLowLandings`; the table leaves this out.  "Run" stands for the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots); "round of the program" for `Chooser χ`, distinct places, frames with signs `1`, `-1`, one round of `step5 χ`.
"Four": at most four robots between the ends (with six robots always so).  PROVED: axioms `propext`, `Classical.choice`, `Quot.sound` only.  Everything here is a proof; there is no computation, no search and no simulation.

| statement | name | status and hypotheses |
|---|---|---|
| **`Goal3` after every late way out, of one end or both, and the `Pair` stays until then** | `_out` | PROVED for six robots.  Run; `Pair (-1)` before and after round `s`; all four near before it; an end moves |
| **the same from the residual of #8058, and the distance of the ends grew at least by the factor 6** | `_left` | PROVED for six robots.  Run; `Pair (-1)` before and after round `s`; all four near before it; exactly one end moves; the state after it in `SixGoalEndsMovingExactLeft` |
| **far landings only finitely often give `Goal3`** | `_goal` | PROVED for six robots.  Run; the same `Pair` from `T` on; no far landing from `T` on |
| **from a state with all four near: a far landing, from `Left`, before the next way out, or `Goal3` after it** | `_since` | PROVED for six robots.  Run; `u ≤ s`; the `Pair` from round `u` to `s + 1`; all four near in round `u`; an end moves in round `s` |
| **a run that keeps the `Pair` without `Goal3`: some robot is not near before every way out, and far landings from `Left` come again and again** | `_fixed` | PROVED for six robots.  Run; the same `Pair` from `T` on; never `Goal3` from `T` on |
| **a run without `Goal3`, any start**: an end goes in again and again; or one `Pair` stays for ever, with both statements of `_fixed` | `_run` | PROVED for six robots.  Run; never `Goal3` from `T` on |
| a robot between the ends moves and is not near after the round | `Far` | DEFINED, a condition on a round |
| **a far landing is a low landing** | `_smaller` | PROVED for every `n`.  `Far` |
| **a blind robot below two level robots `k`, `l`; `k` is steep for the left end, or `l` for the right end, or, with the blind robot outside the disc, a lower robot of its column is steep for an end** | `Left` | DEFINED, a condition on one configuration |
| **before every far landing the state is in `Left`** | `_before` | PROVED.  Run; four; `Pair (-1)` before and after the round; `Far` |
| without far landings near stays near and who moves is near; all are near from some round on | `_near`, `_settle` | PROVED for every `n`.  Run; `_near`: `Pair (-1)` before and after the round, no `Far` in it, the robot moves or is near; `_settle`: the same `Pair` from `T` on, ways out again and again, no `Far` from `T` on |
| **a blind robot that moves lands in the disc over the level pair above it, or sinks as in `Sink`** | `_blind` | PROVED, a round of the program.  Four; `Pair (-1)`; the robot is between the ends, blind, and moves |
| what is known of such a sink: the robot was in the disc over the pair, moves by less than a third of the way to each column, not away from the middle of the pair, and stays above the lower robot of its column | `Sink` | DEFINED |
| **it lands near with the factor 4** | `Sink.near` | PROVED for every `n`.  `Sink`; `Pair (-1)`; all between the ends near before it |
| **after the round of a late way out all are near with the factor 4 for the OLD ends** | `_landed` | PROVED.  Run; four; `Pair (-1)` before round `s`; all near before it |
| two robots of one column, the upper one outside the disc, below a level pair on both sides | `Stack` | DEFINED, a condition on one configuration |
| **a low landing in the round of a late way out needs a stack** | `_stack` | PROVED.  Run; four; `Pair (-1)` before and after the round; all near before it; an end moves; a low landing |
| an end that sees at most two robots has no such two robots between the ends | `_notFew` | PROVED for every `n`, for places.  Distinct places; `Pair o`; the four robots named, with their places |
| **from a stack an end that moves alone goes out at least by the factor 52/9** | `_far` | PROVED for every `n`.  `Run`; `Pair (-1)` before and after the round; the ends do not go in and stay on their level; exactly one end moves; `Stack` |
| from a stack two ends that both move go out by `4 W` each, nobody is deeper than `3 / 2 W` | `_bothFar` | PROVED.  Run; four; `Pair (-1)` before the round; all near before it; the ends do not go in and stay on their level; both move; `Stack` |
| `Goal3` after a late way out from a stack, of both ends, of one end | `_both`, `_one` | PROVED for six robots.  Run; `Pair (-1)` before and after the round; all four near before it; `Stack`; both ends move, exactly one moves |
| the start states of `SixGoalEndsShared.lean` and `SixGoalEndsMovingThree.lean` after such a round | `_shared`, `_two` | PROVED for every `n`.  `Pair o` before and after the round; `e` rests; growth 52/9; all near with the factor 4 for the old ends; the outermost column next to `f` with one robot, with two |
| the mirror image; a lower near place is not in the column of the end | `_mirror`, `_strict` | PROVED, for places.  `_mirror`: level ends, near with `κ`; `_strict`: near with `κ`, lower than the end |
| inequalities on real numbers | `_sinkReal`, `_overReal` | PROVED.  As stated there |
| low landings, or far landings, come only finitely often over one `Pair` | no name | OPEN |

## The proof

* **Where the old hypothesis was used.**  In all the files behind `sixGoalEndsMovingWide_out` it excludes one case: a robot `z` from outside the disc sinks above a robot `v` of its own column.  Then `z`, `v` and the level pair `k`, `l` above them are all four robots.
* **Such a sink is near with the factor 4** (`_sinkReal`).  Let `X` be the distance of `z` to an end before it.  `z` stays above `v`, so the square of its depth is at most `3 W X`; this is enough if it keeps three quarters of `X`.  Otherwise it is in the half of the pair away from this end, and the nearer one of `k`, `l` is at most a quarter of `X` away from the end;
  then the depth is at most that of the pair plus `4 / 3` of the distance `u` to this robot, and `7 X ≤ 4 W` gives the bound.
* **The growth.**  If the end that moves sees at most two robots, all are on two rays from it.  `z` and `v` are lower than the pair and between its columns, so neither is on the ray of the further one; so both are on the ray of the nearer one and in one column: one place.  So it sees more, and the ends come at least 52/9 times as far apart.
  With the factors 4 and 52/9 the start states of `SixGoalEndsShared`, `SixGoalEndsMovingThree`, `SixGoalEndsBothMove` and `SixGoalEndsBothShared` hold; three or four robots in one column need no hypothesis on low landings.
* **Far landings.**  A landing in the disc over `k`, `l` adds at most 1 to the factor: if `k` has the factor 2 for the left end and `l` for the right end, it is near.  A sink from the disc is near.  A sink from outside stays above `v` and keeps two thirds of its distance to each end: factor 2 for `v` gives factor 3.

The texts of `_both`, `_one`, `_left` and `_settle` follow those of `sixGoalEndsPairStays_both`, `sixGoalEndsPairStays_single`, `sixGoalEndsMovingExact_smaller` and `sixGoalEndsReturn_settle` with small changes.

## What is not covered

* **Item (1): whether low landings, or far landings, come only finitely often over one `Pair` that stays**, so whether such a run reaches `Goal3`.  Neither a proof nor a run without `Goal3` is given.  `_fixed` says only what such a run must do.
* `Left` is necessary before a far landing, not sufficient; it is not shown that it comes in a run, once or again and again, nor that it does not.  That far landings are strictly fewer than low landings in some run: only the containment is proved, no example is given.
* **Item (3): that a run without `Goal3` has an end that goes in again and again.**  `_run` keeps the second case, one `Pair` for ever.
* **Ends that go in again and again**: nothing new here; no bound on their number, no run with infinitely many.
* Ways out before which not all four are near: nothing is said about a single one of them.
* The state `SixGoalEndsMovingExactLeft` as a condition on one state that was NOT reached by a late way out.
* A bound on the number of rounds or epochs until `Goal3`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Starts without a `Pair`, except in `_run`.  After `Goal3` nothing is said about the `Pair`.
* Other numbers of robots, except where the table says so.
* The algorithm as printed, and Theorem 1 of the paper.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLowLandings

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
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingMany
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairStays
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingExact
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingWide

noncomputable section

open Classical

/-! ## The sink of an outside robot above a robot of its own column -/

section Real

/-- `K`, `M` are the distances of a level pair to an end, `X`, `X'` those of the robot `z` below it before and after a sink, `d`, `h`, `t` the depths of the pair and of `z` before and after it, `g` the depth of a robot below `z` in its column. -/
theorem sixGoalEndsLowLandings_sinkReal {W K M X X' d h g t : ℝ} (K0 : 0 ≤ K) (KX : K < X) (XM : X < M) (MW : M ≤ W) (t0 : 0 ≤ t) (hd : d ^ 2 ≤ 3 * W * K) (hD : (h - d) ^ 2 ≤ (X - K) * (M - X)) (th : 3 * (t - h) ≤ X - K) (tg : t ≤ g)
    (hg : g ^ 2 ≤ 3 * W * X) (s1 : 3 * (X - X') ≤ X - K) (s2 : 3 * (X - X') ≤ M - X) (s3 : 2 * X < K + M → X ≤ X') : t ^ 2 ≤ 4 * W * X' := by
  have W0 : 0 < W := by linarith
  have tg2 : t ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ t0 tg 2
  by_cases c : 3 * X ≤ 4 * X'
  · nlinarith [mul_le_mul_of_nonneg_left c W0.le]
  push Not at c
  have far : K + M ≤ 2 * X := by
    by_contra n
    have := s3 (not_le.1 n)
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = X - K := ⟨_, rfl⟩
  have u0 : 0 < u := by linarith
  have Ku : 3 * K ≤ u := by linarith
  have Wu : 7 * (K + u) ≤ 4 * W := by linarith
  have hX' : K + 2 * u / 3 ≤ X' := by linarith
  have hu2 : h - d ≤ u := by
    refine (abs_le_of_sq_le_sq' (hD.trans ?_) u0.le).2
    rw [← hu, sq]
    exact mul_le_mul_of_nonneg_left (by linarith) u0.le
  have t1 : t ≤ d + 4 * u / 3 := by linarith
  have t2 : t ^ 2 ≤ (d + 4 * u / 3) ^ 2 := pow_le_pow_left₀ t0 t1 2
  have t3 : (d + 4 * u / 3) ^ 2 ≤ 11 / 6 * d ^ 2 + 11 / 5 * (4 * u / 3) ^ 2 := by nlinarith [sq_nonneg (5 * d - 6 * (4 * u / 3))]
  have t4 : 11 / 2 * (W * K) + 176 / 45 * u ^ 2 ≤ 4 * (W * K) + 8 / 3 * (W * u) := by
    by_cases uW : 2 * u ≤ W
    · nlinarith [mul_le_mul_of_nonneg_left Ku W0.le, mul_le_mul_of_nonneg_left uW u0.le]
    · push Not at uW
      have K1 : 14 * K ≤ W := by linarith
      nlinarith [mul_le_mul_of_nonneg_left K1 W0.le, mul_le_mul_of_nonneg_left (show 7 * u ≤ 4 * W by linarith) u0.le, mul_lt_mul_of_pos_left uW W0]
  have t5 : 4 * W * (K + 2 * u / 3) ≤ 4 * W * X' := mul_le_mul_of_nonneg_left hX' (by linarith)
  nlinarith

/-- A landing in the disc over a level pair whose nearer robot, at the distance `A`, has the factor 2, has the factor 3. -/
theorem sixGoalEndsLowLandings_overReal {W A u v d s : ℝ} (A0 : 0 ≤ A) (u0 : 0 ≤ u) (sum : A + u + v ≤ W) (h1 : d ^ 2 ≤ 2 * W * A) (h2 : s ^ 2 ≤ u * v) : (d + s) ^ 2 ≤ 3 * W * (A + u) := by
  have e : (d + s) ^ 2 ≤ 3 / 2 * d ^ 2 + 3 * s ^ 2 := by nlinarith [sq_nonneg (d - 2 * s)]
  have : u * v ≤ u * W := mul_le_mul_of_nonneg_left (by linarith) u0
  nlinarith

end Real

section Sink

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f i j k l v w y z : Fin n} {r : ℕ} {x A B : P}

/-- **What is known of a robot `z` that sees neither end and sinks above a robot `v` of its own column**, landing at `x`: `k`, `l` are the level pair above it, `z` is in the disc over them, and it stays above `v`. -/
structure SixGoalEndsLowLandingsSink (p : Config n) (a b z k l v : Fin n) (x : P) : Prop where
  hk : k ∈ fiveQuietInner a b
  hl : l ∈ fiveQuietInner a b
  hv : v ∈ fiveQuietInner a b
  ck : p k 0 < p z 0
  cl : p z 0 < p l 0
  lev : p k 1 = p l 1
  up : p z 1 < p k 1
  v0 : p v 0 = p z 0
  v1 : p v 1 < p z 1
  disc : InDisc (p k) (p l) (p z)
  sink : SixGoalEndsEpochsSink p z k l x
  above : p v 1 ≤ x 1
  low : x 1 < p k 1

/-- **A blind robot between the ends that moves lands in the disc over the level pair above it, or sinks as in `SixGoalEndsLowLandingsSink`.** -/
theorem sixGoalEndsLowLandings_blind (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (na : ¬ SeesOpaque p z a) (nb : ¬ SeesOpaque p z b)
    (hm : step5 χ n m col τ s p z ≠ p z) :
    (∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, p k 0 < p z 0 ∧ p z 0 < p l 0 ∧ p k 1 = p l 1 ∧ p z 1 < p k 1 ∧ InDisc (p k) (p l) (step5 χ n m col τ s p z)) ∨ ∃ k l v, SixGoalEndsLowLandingsSink p a b z k l v (step5 χ n m col τ s p z) := by
  obtain ⟨k, hk, l, hl, ck, cl, lev, up, lo, D | ⟨⟨v, hv, v0, v1⟩, S⟩⟩ := sixGoalEndsNever_blind hχ hp hs H four hz na nb hm
  · exact Or.inl ⟨k, hk, l, hl, ck, cl, lev, up, D⟩
  right
  have ne0 : ∀ {i j : Fin n}, p i 0 < p j 0 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have vz : v ≠ z := fun e => by rw [e] at v1; exact lt_irrefl _ v1
  have vk : v ≠ k := (ne0 (by rw [v0]; exact ck)).symm
  have vl : v ≠ l := ne0 (by rw [v0]; exact cl)
  have kl : k ≠ l := ne0 (ck.trans cl)
  have only : ∀ w ∈ fiveQuietInner a b, w = z ∨ w = k ∨ w = l ∨ w = v := fun w hw => by
    by_contra h
    push Not at h
    exact sixGoalCircle_five four hz hk hl hv hw (ne0 ck).symm (ne0 cl) vz.symm h.1.symm kl vk.symm h.2.1.symm vl.symm h.2.2.1.symm h.2.2.2.symm
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have sv : SeesOpaque p z v := by
    by_contra h
    obtain ⟨w, w1, w2, ⟨t, t0, t1, e0, -⟩, -⟩ := StageInside.nearest hp h
    rw [v0, sub_self, mul_zero, add_zero] at e0
    have wa : w ≠ a := fun h => by rw [h] at e0; linarith
    have wb : w ≠ b := fun h => by rw [h] at e0; linarith
    rcases only w (fiveQuiet_inner.2 ⟨wa, wb⟩) with h | h | h | h
    · exact w1 h
    · rw [h] at e0; linarith
    · rw [h] at e0; linarith
    · exact w2 h
  have disc : InDisc (p k) (p l) (p z) := by
    obtain ⟨l', k', h, h', T⟩ := sixGoalInside_to (m := m) (col := col) (τ := τ) hχ hp (fiveSettledRun_right H) hs zb za nb na hm
    have ki : k' ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun h => na (h ▸ T.sr), fun h => nb (h ▸ T.sr)⟩
    have li : l' ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun h => na (h ▸ T.sk), fun h => nb (h ▸ T.sk)⟩
    have ck' := T.cr
    have cl' := T.ck
    rw [one_mul, one_mul] at ck' cl'
    have ek : k' = k := by
      rcases only k' ki with h | h | h | h
      · exact absurd h T.nr
      · exact h
      · rw [h] at ck'; linarith
      · rw [h, v0] at ck'; exact absurd ck' (lt_irrefl _)
    have el : l' = l := by
      rcases only l' li with h | h | h | h
      · exact absurd h T.nk
      · rw [h] at cl'; linarith
      · exact h
      · rw [h, v0] at cl'; exact absurd cl' (lt_irrefl _)
    have := (T.kind.resolve_left fun h => by rw [el, ← lev] at h; linarith).2.1
    rw [ek, el] at this
    exact (fiveQuiet_disc_swap lev).2 this
  have nr := S.near v vz sv v0
  rw [abs_of_neg (by linarith)] at nr
  exact ⟨k, l, v, hk, hl, hv, ck, cl, lev, up, v0, v1, disc, S, by linarith, lo⟩

/-- **The sink lands near with the factor 4 if the pair and the robot below in the column were near.** -/
theorem SixGoalEndsLowLandingsSink.near (S : SixGoalEndsLowLandingsSink p a b z k l v x) (H : Pair (-1) p a b) (N : ∀ y ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (p a) (p b) (p y)) : SixGoalEndsLateNear 4 (-1) (p a) (p b) x := by
  obtain ⟨hk, hl, hv, ck, cl, lev, up, v0, v1, disc, sink, above, low⟩ := S
  have kt := fiveQuiet_low H hk
  obtain ⟨k0, -⟩ := fiveQuiet_strict H hk
  obtain ⟨-, l0⟩ := fiveQuiet_strict H hl
  rw [inDisc_iff (ck.trans cl)] at disc
  have wk := sink.wide k ck.ne
  have wl := sink.wide l cl.ne'
  have dk := sink.deep k ck.ne
  have dl := sink.deep l cl.ne'
  rw [abs_of_neg (sub_neg.2 ck)] at wk dk
  rw [abs_of_pos (sub_pos.2 cl)] at wl dl
  have m1 := le_abs_self (x 0 - p z 0)
  have m2 := neg_le_abs (x 0 - p z 0)
  have Nk := (N k hk).toA
  have Nl := (N l hl).toB
  have Nv := N v hv
  have va := Nv.toA
  have vb := Nv.toB
  rw [v0] at va vb
  have A := sixGoalEndsLowLandings_sinkReal (W := p b 0 - p a 0) (K := p k 0 - p a 0) (M := p l 0 - p a 0) (X := p z 0 - p a 0) (X' := x 0 - p a 0) (d := p a 1 - p k 1) (h := p a 1 - p z 1) (g := p a 1 - p v 1) (t := p a 1 - x 1)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (fun h => by linarith [sink.left (by linarith)])
  have B := sixGoalEndsLowLandings_sinkReal (W := p b 0 - p a 0) (K := p b 0 - p l 0) (M := p b 0 - p k 0) (X := p b 0 - p z 0) (X' := p b 0 - x 0) (d := p a 1 - p k 1) (h := p a 1 - p z 1) (g := p a 1 - p v 1) (t := p a 1 - x 1)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [lev]; linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (fun h => by linarith [sink.right (by linarith)])
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Sink

/-! ## What the round of a late way out can look like -/

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f i j k l v w y z : Fin n} {r s : ℕ}

/-- **An end that sees at most two robots does not have, between the ends, two robots of one column below a level pair on both sides of it.** -/
theorem sixGoalEndsLowLandings_notFew (hp : Function.Injective p) (H : Pair o p e f) (hk : k ≠ e ∧ k ≠ f) (hl : l ≠ e ∧ l ≠ f) (hz : z ≠ e ∧ z ≠ f) (hv : v ≠ e ∧ v ≠ f) (zk : o * p z 0 < o * p k 0) (lz : o * p l 0 < o * p z 0) (lev : p k 1 = p l 1) (up : p z 1 < p k 1)
    (v0 : p v 0 = p z 0) (v1 : p v 1 < p z 1) : ¬ SixGoalEndsMovingThreeFew p f e := fun F => by
  have Hl := H.lev
  have kl : k ≠ l := fun h => by rw [h] at zk; exact lt_irrefl _ (zk.trans lz)
  have kt := H.low k hk.1 hk.2
  obtain ⟨l1, -⟩ := H.strict hl.1 hl.2
  obtain ⟨k0, -⟩ := H.strict hk.1 hk.2
  have key : ∀ w, w ≠ e ∧ w ≠ f → p w 0 = p z 0 → p w 1 < p k 1 → SixGoalEndsMovingFewRay o p f w l := fun w hw w0 w1 => by
    rcases sixGoalEndsMovingFew_rays hp H F hw hk hl with R | R | R
    · exfalso
      unfold SixGoalEndsMovingFewRay at R
      rw [w0] at R
      nlinarith [mul_pos (show 0 < p k 1 - p w 1 by linarith) (show 0 < o * p k 0 - o * p f 0 by linarith), mul_pos (show 0 < p f 1 - p k 1 by linarith) (show 0 < o * p k 0 - o * p z 0 by linarith)]
    · exact R
    · exact absurd (R.level hp H hk lev) kl
  have Rz := key z hz rfl up
  have Rv := key v hv v0 (v1.trans up)
  unfold SixGoalEndsMovingFewRay at Rz Rv
  rw [v0] at Rv
  have : (p z 1 - p v 1) * (o * p l 0 - o * p f 0) = 0 := by linear_combination Rz - Rv
  exact mul_ne_zero (by linarith) (by linarith) this

/-- **After the round of a late way out all are near for the ends before it, with the factor 4**, also with a low landing in it. -/
theorem sixGoalEndsLowLandings_landed (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c s) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (hv : v ∈ fiveQuietInner a b) :
    SixGoalEndsLateNear 4 (-1) (c s a) (c s b) (c (s + 1) v) := by
  have W0 := fiveQuiet_lt H
  have weak : ∀ {x : P}, SixGoalEndsEpochsNear (c s a) (c s b) x → SixGoalEndsLateNear 4 (-1) (c s a) (c s b) x := fun {x} h => by
    obtain ⟨g1, g2, g3, g4⟩ := sixGoalEndsLate_nearL h
    have w0 : 0 ≤ -1 * c s a 0 - -1 * c s b 0 := by linarith
    exact ⟨g1.trans (by nlinarith [mul_nonneg w0 g3]), g2.trans (by nlinarith [mul_nonneg w0 (sub_nonneg.2 g4)]), g3, g4⟩
  by_cases hm : c (s + 1) v = c s v
  · rw [hm]; exact weak (N v hv)
  obtain ⟨g, hs, es⟩ := hr.step s
  by_cases so : SeesOpaque (c s) v a ∨ SeesOpaque (c s) v b
  · rw [es] at hm ⊢
    exact weak (sixGoalEndsEpochs_landing hχ (hr.inj s) hs H hv so hm)
  obtain ⟨na, nb⟩ := not_or.1 so
  rw [es] at hm ⊢
  rcases sixGoalEndsLowLandings_blind hχ (hr.inj s) hs H four hv na nb hm with ⟨k, hk, l, hl, ck, cl, lev, -, D⟩ | ⟨k, l, w, S⟩
  · exact sixGoalEndsLate_overNear (Or.inr rfl) (sixGoalEndsLate_nearL (N k hk)) (sixGoalEndsLate_nearL (N l hl)) lev (by linarith) D
  · exact S.near H N

/-- **Two robots of one column, one of them outside the disc, below a level pair on both sides of it**, all between the ends: a condition on ONE configuration. -/
def SixGoalEndsLowLandingsStack (p : Config n) (a b : Fin n) : Prop := ∃ z ∈ fiveQuietInner a b, ∃ v ∈ fiveQuietInner a b, ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b,
  ¬ InDisc (p a) (p b) (p z) ∧ p v 0 = p z 0 ∧ p v 1 < p z 1 ∧ p k 0 < p z 0 ∧ p z 0 < p l 0 ∧ p k 1 = p l 1 ∧ p z 1 < p k 1

/-- **If the round of a late way out has a low landing, the configuration before it is a stack.** -/
theorem sixGoalEndsLowLandings_stack (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (M : SixGoalEndsMoveRound (c s) (c (s + 1))) (L : SixGoalEndsReturnLow (c s) (c (s + 1)) a b) : SixGoalEndsLowLandingsStack (c s) a b := by
  obtain ⟨z, hz, hm, h⟩ := L
  obtain ⟨-, h1, h2, l1, W⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hz)
  have hab := fiveQuiet_lt H
  have hab' := fiveQuiet_lt K
  rcases h with ⟨oz, v, hv, v0, v1⟩ | far
  · obtain ⟨t, ht, es⟩ := hr.step s
    obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
    rw [es] at hm
    have so : ¬ (SeesOpaque (c s) z a ∨ SeesOpaque (c s) z b) := fun so => oz ((inDisc_iff hab).2 ((pair_mid hχ (hr.inj s) H ht za zb so).resolve_left hm).2.2.1)
    obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, hk, l, hl, k0, l0, lev, lo, -⟩ := sixGoalEndsNever_blind hχ (hr.inj s) ht H four hz na nb hm
    exact ⟨z, hz, v, hv, k, hk, l, hl, oz, v0, v1, k0, l0, lev, lo⟩
  rcases sixGoalEndsReturn_land hχ hr four H hz hm with g | ⟨-, -, k, hk, l, hl, k0, l0, lev, lo, x | ⟨oz, v, hv, v0, v1⟩⟩
  · exact absurd (sixGoalEndsEpochs_nearOut g h1 h2 l1) far
  · exact absurd (sixGoalEndsEpochs_nearOf hab' (sixGoalEndsNever_inside (N k hk) (N l hl) (k0.trans l0) lev x hab h1 h2 l1 (W M))) far
  · exact ⟨z, hz, v, hv, k, hk, l, hl, oz, v0, v1, k0, l0, lev, lo⟩

/-- **From a stack an end that moves alone goes out at least by the factor 52/9.** -/
theorem sixGoalEndsLowLandings_far (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (g : c (s + 1) a 0 ≤ c s a 0 ∧ c s b 0 ≤ c (s + 1) b 0 ∧ c (s + 1) a 1 = c s a 1) (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (S : SixGoalEndsLowLandingsStack (c s) a b) :
    52 * (c s b 0 - c s a 0) ≤ 9 * (c (s + 1) b 0 - c (s + 1) a 0) := by
  obtain ⟨z, hz, v, hv, k, hk, l, hl, -, v0, v1, k0, l0, lev, lo⟩ := S
  obtain ⟨a0, b0, a1⟩ := g
  have b1 : c (s + 1) b 1 = c s b 1 := by rw [K.lev, a1, H.lev]
  have H' := fiveSettledRun_right H
  have hz := fiveQuiet_inner.1 hz
  have hv := fiveQuiet_inner.1 hv
  have hk := fiveQuiet_inner.1 hk
  have hl := fiveQuiet_inner.1 hl
  rcases M with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · have := sixGoalEndsMovingThree_grow hr H' ea (by linarith [lt_of_le_of_ne b0 fun g => eb (P_ext g.symm b1)]) (sixGoalEndsLowLandings_notFew (hr.inj s) H hk hl hz hv (by linarith) (by linarith) lev lo v0 v1)
    linarith
  · have := sixGoalEndsMovingThree_grow hr H eb (by linarith [lt_of_le_of_ne a0 fun g => ea (P_ext g a1)]) (sixGoalEndsLowLandings_notFew (hr.inj s) H' hl.symm hk.symm hz.symm hv.symm (by linarith) (by linarith) lev.symm (by rw [← lev]; exact lo) v0 v1)
    linarith

/-- The mirror image of `SixGoalEndsLateNear`. -/
theorem sixGoalEndsLowLandings_mirror {κ : ℝ} {A B y : P} (lev : A 1 = B 1) (h : SixGoalEndsLateNear κ (-1) A B y) : SixGoalEndsLateNear κ 1 B A y := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  refine ⟨?_, ?_, by linarith, by linarith⟩ <;> rw [← lev]
  · exact g2.trans (le_of_eq (by ring))
  · exact g1.trans (le_of_eq (by ring))

/-- A place that is near with the factor `κ` is not in the column of the end `f` if it is lower. -/
theorem sixGoalEndsLowLandings_strict {κ : ℝ} {A B y : P} (h : SixGoalEndsLateNear κ o A B y) (low : y 1 < A 1) : o * A 0 - o * y 0 < o * A 0 - o * B 0 := by
  obtain ⟨-, g2, -, g4⟩ := h
  refine lt_of_le_of_ne g4 fun e => ?_
  rw [e, sub_self, mul_zero] at g2
  nlinarith [sq_nonneg (y 1 - A 1)]

/-- The state `SixGoalEndsSharedStart` after the round. -/
theorem sixGoalEndsLowLandings_shared (H : Pair o (c s) e f) (K : Pair o (c (s + 1)) e f) (ee : c (s + 1) e = c s e) (far : 52 * (o * c s e 0 - o * c s f 0) ≤ 9 * (o * c (s + 1) e 0 - o * c (s + 1) f 0)) (G : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 4 o (c s e) (c s f) (c (s + 1) v))
    (hj : j ≠ e ∧ j ≠ f) (last : ∀ v, v ≠ e → v ≠ f → v ≠ j → o * c (s + 1) j 0 < o * c (s + 1) v 0) : SixGoalEndsSharedStart 4 (o * c s e 0 - o * c s f 0) o (c (s + 1)) e f j := by
  have W0 : 0 < o * c s e 0 - o * c s f 0 := by linarith [H.lt]
  refine ⟨W0, by norm_num, by linarith, fun v v1 v2 => ⟨by linarith [(K.strict v1 v2).2], ?_⟩, fun v v1 v2 => by rw [ee]; exact (G v v1 v2).1, fun v v1 v2 => by rw [ee]; exact (G v v1 v2).2.1, hj, last⟩
  have low := K.low v v1 v2
  rw [ee] at low ⊢
  exact sixGoalEndsLowLandings_strict (G v v1 v2) low

/-- The state `SixGoalEndsMovingThreeStart` after the round. -/
theorem sixGoalEndsLowLandings_two (H : Pair o (c s) e f) (K : Pair o (c (s + 1)) e f) (ee : c (s + 1) e = c s e) (far : 52 * (o * c s e 0 - o * c s f 0) ≤ 9 * (o * c (s + 1) e 0 - o * c (s + 1) f 0)) (G : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 4 o (c s e) (c s f) (c (s + 1) v))
    (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (ij : i ≠ j) (tie : c (s + 1) i 0 = c (s + 1) j 0) (rest : ∀ v, v ≠ e → v ≠ f → v ≠ i → v ≠ j → o * c (s + 1) i 0 < o * c (s + 1) v 0) :
    SixGoalEndsMovingThreeStart (o * c s e 0 - o * c s f 0) o (c (s + 1)) e f i j := by
  have W0 : 0 < o * c s e 0 - o * c s f 0 := by linarith [H.lt]
  refine ⟨W0, far, fun v v1 v2 => ⟨by linarith [(K.strict v1 v2).2], ?_⟩, fun v v1 v2 => by rw [ee]; exact (G v v1 v2).1, fun v v1 v2 => ?_, hi, hj, ij, tie, rest⟩
  · have low := K.low v v1 v2
    rw [ee] at low ⊢
    exact sixGoalEndsLowLandings_strict (G v v1 v2) low
  · obtain ⟨g1, g2, -, -⟩ := G v v1 v2
    rw [ee]; nlinarith

/-- **Where all are, against the ends before the round, if both ends move from a stack**: each end goes out by four times the old distance at least, and nobody is deeper than `3 / 2` of it. -/
theorem sixGoalEndsLowLandings_bothFar (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c s) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (g : c (s + 1) a 0 ≤ c s a 0 ∧ c s b 0 ≤ c (s + 1) b 0 ∧ c (s + 1) a 1 = c s a 1)
    (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) (S : SixGoalEndsLowLandingsStack (c s) a b) :
    4 * (c s b 0 - c s a 0) ≤ c s a 0 - c (s + 1) a 0 ∧ 4 * (c s b 0 - c s a 0) ≤ c (s + 1) b 0 - c s b 0 ∧ ∀ v, v ≠ a → v ≠ b → c s a 0 ≤ c (s + 1) v 0 ∧ c (s + 1) v 0 ≤ c s b 0 ∧ c (s + 1) a 1 - c (s + 1) v 1 ≤ 3 / 2 * (c s b 0 - c s a 0) := by
  obtain ⟨z, -, v, -, k, hk, l, hl, -, -, -, k0, l0, lev, -⟩ := S
  obtain ⟨h1, h2, lv⟩ := g
  have hk := fiveQuiet_inner.1 hk
  have hl := fiveQuiet_inner.1 hl
  have kl : k ≠ l := fun h => by rw [h] at k0; exact lt_irrefl _ (k0.trans l0)
  have H' := fiveSettledRun_right H
  have W0 := fiveQuiet_lt H
  have oa := ((FiveBills.fiveBills_end hχ hr H (by linarith)).resolve_left ma).2.1
  have ob := ((FiveBills.fiveBills_end hχ hr H' (by linarith)).resolve_left mb).2.1
  unfold FiveFar.fiveFarWidth at oa ob
  obtain ⟨t, hs, es⟩ := hr.step s
  refine ⟨?_, ?_, fun v v1 v2 => ?_⟩
  · obtain ⟨v, w, hv, hw, vw, sv, sw⟩ := sixGoalEndsLate_two (hr.inj s) H hk hl kl lev
    have := sixGoalEndsLate_five (χ := χ) (col := col) (τ := σ s) (hr.inj s) H hs hv hw vw sv sw (by rw [← es]; linarith)
    rw [← es] at this; linarith
  · obtain ⟨v, w, hv, hw, vw, sv, sw⟩ := sixGoalEndsLate_two (hr.inj s) H' hk.symm hl.symm kl lev
    have := sixGoalEndsLate_five (χ := χ) (col := col) (τ := σ s) (hr.inj s) H' hs hv hw vw sv sw (by rw [← es]; linarith)
    rw [← es] at this; linarith
  · obtain ⟨g1, g2, g3, g4⟩ := sixGoalEndsLowLandings_landed hχ hr four H N (fiveQuiet_inner.2 ⟨v1, v2⟩)
    refine ⟨by linarith, by linarith, ?_⟩
    obtain ⟨W, hW⟩ : ∃ W, W = c s b 0 - c s a 0 := ⟨_, rfl⟩
    rw [show -1 * c s a 0 - -1 * c s b 0 = W by linarith] at g1 g2
    rw [lv, ← hW]
    refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
    nlinarith

end Round

/-! ## Six robots: every late way out leads to `Goal3` -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **A late way out of BOTH ends from a stack: `Goal3` comes, and the `Pair` stays until then.** -/
theorem sixGoalEndsLowLandings_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (S : SixGoalEndsLowLandingsStack (c s) a b)
    (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) : SixGoalEndsPairStaysGoal col c a b (s + 1) := by
  by_cases I : SixGoalEndsBothSharedOne (c (s + 1)) a b
  · exact sixGoalEndsPairStays_one hχ hr H K N ma mb I
  have four := sixGoalEndsNever_card H.ne.symm
  have W0 := sub_pos.2 (fiveQuiet_lt H)
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨-, h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hg)
  obtain ⟨oa, ob, G⟩ := sixGoalEndsLowLandings_bothFar hχ hr four.le H N ⟨h1, h2, l1⟩ ma mb S
  by_cases single : SixGoalEndsLateSingle (c (s + 1)) a b
  · obtain ⟨⟨i, hi, i1⟩, j, hj, j1⟩ := single
    have ij : i ≠ j := fun e => by
      obtain ⟨v, hv, vi⟩ := Finset.exists_mem_ne (show 1 < (fiveQuietInner a b).card by omega) i
      have := i1 v hv vi
      have := j1 v hv (e ▸ vi)
      rw [← e] at this; linarith
    have S := sixGoalEndsBothMove_start (κ := 4) K W0 rfl (by norm_num) (by linarith) (by nlinarith) oa ob G (fiveQuiet_inner.1 hi) (fiveQuiet_inner.1 hj) ij (fun v v1 v2 v3 => i1 v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3) fun v v1 v2 v3 => j1 v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3
    have A : ∀ r, s + 1 ≤ r → (∀ t, s + 1 ≤ t → t < r → ¬ Goal3 6 m col (c t)) → SixGoalEndsBothMoveState (c s b 0 - c s a 0) (3 / 2 * (c s b 0 - c s a 0)) ((2 * 4 + 1) / 3 * (c s b 0 - c s a 0)) (c (s + 1)) (c r) a b i j := fun r h => by
      induction r, h using Nat.le_induction with
      | base => exact fun _ => S
      | succ r h ih => exact fun nG => sixGoalEndsPairStays_moveStep hχ hr four (ih fun t h1 h2 => nG t h1 (by omega)) (nG r h (by omega))
    exact sixGoalEndsPairStays_done hχ hr (fiveQuiet_inner.1 hg) fun r h nG => ⟨(A r h nG).1.H, (A r h nG).1.D⟩
  have two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, c (s + 1) v 0 ≠ c (s + 1) w 0 := by
    unfold SixGoalEndsBothSharedOne at I; push Not at I; exact I
  have S := sixGoalEndsBothShared_start K W0 rfl oa ob G two
  have A : ∀ r, s + 1 ≤ r → (∀ t, s + 1 ≤ t → t < r → ¬ Goal3 6 m col (c t)) → SixGoalEndsBothSharedState (c s b 0 - c s a 0) (3 * (c s b 0 - c s a 0)) (c (s + 1)) (c r) a b := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => S
    | succ r h ih => exact fun nG => sixGoalEndsPairStays_sharedStep hχ hr four (ih fun t h1 h2 => nG t h1 (by omega)) (nG r h (by omega))
  exact sixGoalEndsPairStays_done hχ hr (fiveQuiet_inner.1 hg) fun r h nG => ⟨(A r h nG).1.H, (A r h nG).1.D⟩

/-- **A late way out of ONE end from a stack: `Goal3` comes, and the `Pair` stays until then.** -/
theorem sixGoalEndsLowLandings_one (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (S : SixGoalEndsLowLandingsStack (c s) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) : SixGoalEndsPairStaysGoal col c a b (s + 1) := by
  have four := sixGoalEndsNever_card H.ne.symm
  have four' : (fiveQuietInner b a).card = 4 := by rw [sixGoalInsideMoves_innerSwap]; exact four
  have H' := fiveSettledRun_right H
  have K' := fiveSettledRun_right K
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨-, h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hg)
  have far := sixGoalEndsLowLandings_far hr H K ⟨h1, h2, l1⟩ M S
  have G : ∀ v, v ≠ a → v ≠ b → SixGoalEndsLateNear 4 (-1) (c s a) (c s b) (c (s + 1) v) := fun v v1 v2 => sixGoalEndsLowLandings_landed hχ hr four.le H N (fiveQuiet_inner.2 ⟨v1, v2⟩)
  have G' : ∀ v, v ≠ b → v ≠ a → SixGoalEndsLateNear 4 1 (c s b) (c s a) (c (s + 1) v) := fun v v1 v2 => sixGoalEndsLowLandings_mirror H.lev.symm (G v v2 v1)
  by_cases I : SixGoalEndsSharedFree (c s) (c (s + 1)) a b
  · have key : ∀ {o κ W : ℝ} {e f j : Fin 6}, (fiveQuietInner e f).card = 4 → Pair o (c (s + 1)) e f → SixGoalEndsSharedStart κ W o (c (s + 1)) e f j → ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) ∧ ∀ t, s + 1 ≤ t → t ≤ r → Pair o (c t) e f := fun {o κ W e f j} four K S => by
      refine sixGoalEndsPairStays_done hχ hr S.ji fun r h nG => ?_
      have R := (sixGoalEndsPairStays_hist (At := fun p => SixGoalEndsLateAt W o (c (s + 1)) p e f j) hχ hr four S.ji (S.at K) (fun p R => ⟨R.H, R.D, R.irr⟩)
        (fun r h R P Q ee z hz => sixGoalEndsShared_noExit hχ hr four S h R P Q ee hz) (fun _ _ _ _ R C => S.next K R C) r h nG).1 r h le_rfl
      exact ⟨R.H, R.D⟩
    rcases M with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · obtain ⟨j, hj, j1⟩ := I.1 eb
      exact key four K (sixGoalEndsLowLandings_shared H K ea (by linarith) G (fiveQuiet_inner.1 hj) fun v v1 v2 v3 => by linarith [j1 v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3])
    · obtain ⟨j, hj, j1⟩ := I.2 ea
      exact sixGoalEndsPairStays_swap (key four' K' (sixGoalEndsLowLandings_shared H' K' eb (by linarith) G' (fiveQuiet_inner.1 hj).symm fun v v1 v2 v3 => by linarith [j1 v (fiveQuiet_inner.2 ⟨v2, v1⟩) v3]))
  by_cases two : SixGoalEndsMovingThreeTwo (c s) (c (s + 1)) a b
  · have key : ∀ {o W : ℝ} {e f i j : Fin 6}, (fiveQuietInner e f).card = 4 → Pair o (c (s + 1)) e f → SixGoalEndsMovingThreeStart W o (c (s + 1)) e f i j → ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) ∧ ∀ t, s + 1 ≤ t → t ≤ r → Pair o (c t) e f := fun {o W e f i j} four K S => by
      refine sixGoalEndsPairStays_done hχ hr S.ai fun r h nG => ?_
      have R := (sixGoalEndsPairStays_hist (At := fun p => SixGoalEndsMovingThreeAt W o (c (s + 1)) p e f i j) hχ hr four S.ai (S.at K) (fun p R => ⟨R.H, R.D, R.irr⟩)
        (fun r h R P Q ee z hz => sixGoalEndsMovingThree_noExit hχ hr four S h R P Q ee hz) (fun _ _ _ _ R C => R.next S C) r h nG).1 r h le_rfl
      exact ⟨R.H, R.D⟩
    rcases M with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · obtain ⟨i, hi, j, hj, ij, t, l⟩ := two.1 eb
      exact key four K (sixGoalEndsLowLandings_two H K ea (by linarith) G (fiveQuiet_inner.1 hi) (fiveQuiet_inner.1 hj) ij t fun v v1 v2 v3 v4 => by linarith [l v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3 v4])
    · obtain ⟨i, hi, j, hj, ij, t, l⟩ := two.2 ea
      exact sixGoalEndsPairStays_swap (key four' K' (sixGoalEndsLowLandings_two H' K' eb (by linarith) G' (fiveQuiet_inner.1 hi).symm (fiveQuiet_inner.1 hj).symm ij t fun v v1 v2 v3 v4 => by linarith [l v (fiveQuiet_inner.2 ⟨v2, v1⟩) v3 v4]))
  by_cases J : SixGoalEndsBothSharedOne (c (s + 1)) a b
  · exact sixGoalEndsMovingExact_four hχ hr H K N M J
  · exact (sixGoalEndsMovingWide_many hχ hr H K N ⟨⟨⟨⟨⟨M, I⟩, fun h => two h.2⟩, fun h => two h.2⟩, two⟩, J⟩).1

/-- **Every late way out leads to `Goal3`, and the `Pair` stays until then**, whatever lands in its round: `sixGoalEndsMovingWide_out` without its hypothesis on low landings. -/
theorem sixGoalEndsLowLandings_out (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (M : SixGoalEndsMoveRound (c s) (c (s + 1))) :
    SixGoalEndsPairStaysGoal col c a b (s + 1) := by
  by_cases L : SixGoalEndsReturnLow (c s) (c (s + 1)) a b
  swap
  · exact sixGoalEndsMovingWide_out hχ hr H K N L M
  have S := sixGoalEndsLowLandings_stack hχ hr (sixGoalEndsNever_card H.ne.symm).le H K N M L
  by_cases ma : c (s + 1) a = c s a <;> by_cases mb : c (s + 1) b = c s b
  · exact (((sixGoalEndsMove_who H).1 M).elim (fun h => h ma) fun h => h mb).elim
  · exact sixGoalEndsLowLandings_one hχ hr H K N S (Or.inl ⟨ma, mb⟩)
  · exact sixGoalEndsLowLandings_one hχ hr H K N S (Or.inr ⟨ma, mb⟩)
  · exact sixGoalEndsLowLandings_both hχ hr H K N S ma mb

/-- **`sixGoalEndsMovingWide_left` without its hypothesis on low landings**: after a late way out of one end into `SixGoalEndsMovingExactLeft`, `Goal3` comes, the `Pair` stays until then, and the distance of the ends grew at least by the factor 6. -/
theorem sixGoalEndsLowLandings_left (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b)
    (h : SixGoalEndsMovingExactLeft (c (s + 1)) a b) : SixGoalEndsPairStaysGoal col c a b (s + 1) ∧ 6 * (c s b 0 - c s a 0) ≤ c (s + 1) b 0 - c (s + 1) a 0 := by
  refine sixGoalEndsMovingWide_many hχ hr H K N ?_
  obtain ⟨-, i, j, k, y, all, d, ny, e1, e2, S⟩ := h
  have hi : i ∈ fiveQuietInner a b := by rw [all]; simp
  have W0 := fiveQuiet_lt H
  obtain ⟨-, -, -, -, far⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hi)
  have far := far ((sixGoalEndsMove_who H).2 (M.elim (fun h => Or.inr h.2) fun h => Or.inl h.1))
  obtain ⟨-, -, g1, g2⟩ := sixGoalEndsLowLandings_landed hχ hr (sixGoalEndsNever_card H.ne.symm).le H N hi
  refine sixGoalEndsMovingExact_many all d e1 e2 ?_
  rcases M with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rcases S with ⟨lt, S⟩ | ⟨lt, S⟩
  · exact Or.inl ⟨ea, eb, lt⟩
  · exfalso
    have := S i hi
    rw [ea] at far this; linarith
  · exfalso
    have := S i hi
    rw [eb] at far this; linarith
  · exact Or.inr ⟨eb, ea, lt⟩

end Six

/-! ## What is left: landings that are not near -/

section Left

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b k l v z : Fin n} {r s u : ℕ}

/-- **A far landing** in the round from `p` to `q`: a robot between the ends moves and is not near for the ends after the round. -/
def SixGoalEndsLowLandingsFar (p q : Config n) (a b : Fin n) : Prop := ∃ z ∈ fiveQuietInner a b, q z ≠ p z ∧ ¬ SixGoalEndsEpochsNear (q a) (q b) (q z)

/-- Far landings are low landings. -/
theorem sixGoalEndsLowLandings_smaller (h : SixGoalEndsLowLandingsFar p q a b) : SixGoalEndsReturnLow p q a b := h.imp fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, Or.inr h3⟩

/-- **The state before a far landing**, a condition on ONE configuration: a robot `z` that sees neither end is below two level robots `k` (left) and `l` (right), and one of these is steep: `k` for the left end; or `l` for the right end; or, if `z` is outside the disc, a lower robot of its column, for one of the ends.
"Steep" for an end: the square of the depth is more than TWICE the distance of the ends times the distance to the column of this end; so the steep robot is outside the disc. -/
def SixGoalEndsLowLandingsLeft (p : Config n) (a b : Fin n) : Prop := ∃ z ∈ fiveQuietInner a b, ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, ¬ SeesOpaque p z a ∧ ¬ SeesOpaque p z b ∧ p k 0 < p z 0 ∧ p z 0 < p l 0 ∧ p k 1 = p l 1 ∧ p z 1 < p k 1 ∧
  (2 * (p b 0 - p a 0) * (p k 0 - p a 0) < (p k 1 - p a 1) ^ 2 ∨ 2 * (p b 0 - p a 0) * (p b 0 - p l 0) < (p l 1 - p a 1) ^ 2 ∨
    (¬ InDisc (p a) (p b) (p z) ∧ ∃ v ∈ fiveQuietInner a b, p v 0 = p z 0 ∧ p v 1 < p z 1 ∧ (2 * (p b 0 - p a 0) * (p v 0 - p a 0) < (p v 1 - p a 1) ^ 2 ∨ 2 * (p b 0 - p a 0) * (p b 0 - p v 0) < (p v 1 - p a 1) ^ 2)))

/-- **Before every far landing the configuration is in `SixGoalEndsLowLandingsLeft`.** -/
theorem sixGoalEndsLowLandings_before (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (F : SixGoalEndsLowLandingsFar (c r) (c (r + 1)) a b) : SixGoalEndsLowLandingsLeft (c r) a b := by
  obtain ⟨z, hz, hm, far⟩ := F
  obtain ⟨-, h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hz)
  have far : ¬ SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) z) := fun N => far (sixGoalEndsEpochs_nearOut N h1 h2 l1)
  obtain ⟨t, ht, es⟩ := hr.step r
  rcases sixGoalEndsReturn_land hχ hr four H hz hm with N | ⟨na, nb, -⟩
  · exact absurd N far
  have hm' := hm
  rw [es] at hm'
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have zl := fiveQuiet_low H hz
  rcases sixGoalEndsLowLandings_blind hχ (hr.inj r) ht H four hz na nb hm' with ⟨k, hk, l, hl, ck, cl, lev, up, D⟩ | ⟨k, l, v, S⟩
  · refine ⟨z, hz, k, hk, l, hl, na, nb, ck, cl, lev, up, ?_⟩
    by_contra no
    push Not at no
    obtain ⟨sk, sl, -⟩ := no
    rw [← es] at D
    obtain ⟨x0, x1⟩ := sixGoalEndsNever_cols (ck.trans cl) D
    rw [inDisc_iff (ck.trans cl)] at D
    obtain ⟨k0, -⟩ := fiveQuiet_strict H hk
    obtain ⟨-, l0⟩ := fiveQuiet_strict H hl
    rw [← lev] at sl
    have e : c (r + 1) z 1 - c r a 1 = (c r k 1 - c r a 1) + (c (r + 1) z 1 - c r k 1) := by ring
    refine far ⟨by linarith, by linarith, ?_, ?_⟩ <;> rw [e]
    · have := sixGoalEndsLowLandings_overReal (W := c r b 0 - c r a 0) (A := c r k 0 - c r a 0) (u := c (r + 1) z 0 - c r k 0) (v := c r l 0 - c (r + 1) z 0) (by linarith) (by linarith) (by linarith) sk D
      exact this.trans (le_of_eq (by ring))
    · have := sixGoalEndsLowLandings_overReal (W := c r b 0 - c r a 0) (A := c r b 0 - c r l 0) (u := c r l 0 - c (r + 1) z 0) (v := c (r + 1) z 0 - c r k 0) (by linarith) (by linarith) (by linarith) sl (D.trans (le_of_eq (mul_comm _ _)))
      exact this.trans (le_of_eq (by ring))
  · obtain ⟨hk, hl, hv, ck, cl, lev, up, v0, v1, -, sink, above, low⟩ := S
    refine ⟨z, hz, k, hk, l, hl, na, nb, ck, cl, lev, up, Or.inr (Or.inr ⟨fun D => ?_, v, hv, v0, v1, ?_⟩)⟩
    · rw [← es] at sink above low
      have kt := fiveQuiet_low H hk
      rw [inDisc_iff (fiveQuiet_lt H)] at D
      have wa := sink.wide a (by linarith)
      have wb := sink.wide b (by linarith)
      have da := sink.deep a (by linarith)
      have db := sink.deep b (by linarith)
      rw [abs_of_neg (by linarith : c r a 0 - c r z 0 < 0)] at wa da
      rw [abs_of_pos (by linarith : 0 < c r b 0 - c r z 0)] at wb db
      have w1 := le_abs_self (c (r + 1) z 0 - c r z 0)
      have w2 := neg_le_abs (c (r + 1) z 0 - c r z 0)
      refine far ⟨by linarith, by linarith, ?_, ?_⟩
      · have := sixGoalEndsNever_sinkReal (X := c r z 0 - c r a 0) (X' := c (r + 1) z 0 - c r a 0) (W := c r b 0 - c r a 0) (d := c r a 1 - c r z 1) (t := c r a 1 - c (r + 1) z 1) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
        rwa [show (c r a 1 - c (r + 1) z 1) ^ 2 = (c (r + 1) z 1 - c r a 1) ^ 2 by ring] at this
      · have := sixGoalEndsNever_sinkReal (X := c r b 0 - c r z 0) (X' := c r b 0 - c (r + 1) z 0) (W := c r b 0 - c r a 0) (d := c r a 1 - c r z 1) (t := c r a 1 - c (r + 1) z 1) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
        rwa [show (c r a 1 - c (r + 1) z 1) ^ 2 = (c (r + 1) z 1 - c r a 1) ^ 2 by ring] at this
    by_contra no
    push Not at no
    obtain ⟨sa, sb⟩ := no
    rw [← es] at sink above low
    have kt := fiveQuiet_low H hk
    have wa := sink.wide a (by linarith)
    have wb := sink.wide b (by linarith)
    rw [abs_of_neg (by linarith : c r a 0 - c r z 0 < 0)] at wa
    rw [abs_of_pos (by linarith : 0 < c r b 0 - c r z 0)] at wb
    have w1 := le_abs_self (c (r + 1) z 0 - c r z 0)
    have w2 := neg_le_abs (c (r + 1) z 0 - c r z 0)
    have sq : (c (r + 1) z 1 - c r a 1) ^ 2 ≤ (c r v 1 - c r a 1) ^ 2 := by nlinarith
    rw [v0] at sa sb
    have W0 := sub_pos.2 (fiveQuiet_lt H)
    refine far ⟨by linarith, by linarith, sq.trans (sa.trans ?_), sq.trans (sb.trans ?_)⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show 2 * (c r z 0 - c r a 0) ≤ 3 * (c (r + 1) z 0 - c r a 0) by linarith) W0.le]
    · nlinarith [mul_le_mul_of_nonneg_left (show 2 * (c r b 0 - c r z 0) ≤ 3 * (c r b 0 - c (r + 1) z 0) by linarith) W0.le]

/-- **Without a far landing near stays near, and who moves is near.** -/
theorem sixGoalEndsLowLandings_near (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (F : ¬ SixGoalEndsLowLandingsFar (c r) (c (r + 1)) a b) (hz : z ∈ fiveQuietInner a b)
    (h : c (r + 1) z ≠ c r z ∨ SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) : SixGoalEndsEpochsNear (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) := by
  obtain ⟨-, h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hz)
  by_cases e : c (r + 1) z = c r z
  · rw [e]; exact sixGoalEndsEpochs_nearOut (h.resolve_left fun h => h e) h1 h2 l1
  · by_contra far
    exact F ⟨z, hz, e, far⟩

/-- **Without far landings all are near from some round on**, if the ends stay and go out again and again. -/
theorem sixGoalEndsLowLandings_settle {T : ℕ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (M : ∀ U, T ≤ U → ∃ r, U ≤ r ∧ SixGoalEndsMoveRound (c r) (c (r + 1))) (F : ∀ r, T ≤ r → ¬ SixGoalEndsLowLandingsFar (c r) (c (r + 1)) a b) :
    ∃ S, T ≤ S ∧ ∀ r, S ≤ r → ∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r z) := by
  have one : ∀ z ∈ fiveQuietInner a b, ∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsEpochsNear (c r a) (c r b) (c r z) := fun z hz => by
    by_cases h : ∃ u, T ≤ u ∧ c (u + 1) z ≠ c u z
    · obtain ⟨u, Tu, hu⟩ := h
      refine ⟨u + 1, by omega, fun r h => ?_⟩
      induction r, h using Nat.le_induction with
      | base => exact sixGoalEndsLowLandings_near hχ hr (P u Tu) (P (u + 1) (by omega)) (F u Tu) hz (Or.inl hu)
      | succ r h ih => exact sixGoalEndsLowLandings_near hχ hr (P r (by omega)) (P (r + 1) (by omega)) (F r (by omega)) hz (Or.inr ih)
    · push Not at h
      obtain ⟨S, TS, hS⟩ := sixGoalEndsReturn_absorb hχ hr P hz M fun r Tr => by
        induction r, Tr using Nat.le_induction with
        | base => rfl
        | succ r Tr ih => exact (h r Tr).trans ih
      exact ⟨S, TS, fun r h => sixGoalEndsEpochs_nearOf (fiveQuiet_lt (P r (TS.trans h))) (hS r h)⟩
  choose! S TS hS using one
  exact ⟨max T ((fiveQuietInner a b).sup S), le_max_left _ _, fun r h z hz => hS z hz r ((Finset.le_sup hz).trans ((le_max_right _ _).trans h))⟩

end Left

section Runs

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s u T : ℕ}

/-- **Far landings only finitely often, and `Goal3` comes**, if one `Pair` stays for ever. -/
theorem sixGoalEndsLowLandings_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (F : ∀ r, T ≤ r → ¬ SixGoalEndsLowLandingsFar (c r) (c (r + 1)) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  have busy := sixGoalEndsReturn_busy hχ hr never
  obtain ⟨V, TV, N⟩ := sixGoalEndsLowLandings_settle hχ hr P busy F
  obtain ⟨r, h, M⟩ := busy V TV
  obtain ⟨t, t1, t2, -⟩ := sixGoalEndsLowLandings_out hχ hr (P r (by omega)) (P (r + 1) (by omega)) (N r h) M
  exact never t (by omega) t2

/-- **From a configuration in which all four are near**: before the next way out there is a far landing, from a state in `SixGoalEndsLowLandingsLeft`, or `Goal3` comes after this way out.  Nothing is asked of the other rounds of the run. -/
theorem sixGoalEndsLowLandings_since (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, u ≤ r → r ≤ s + 1 → Pair (-1) (c r) a b) (us : u ≤ s) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c u a) (c u b) (c u v)) (M : SixGoalEndsMoveRound (c s) (c (s + 1))) :
    (∃ r, u ≤ r ∧ r < s ∧ SixGoalEndsLowLandingsFar (c r) (c (r + 1)) a b ∧ SixGoalEndsLowLandingsLeft (c r) a b) ∨ SixGoalEndsPairStaysGoal col c a b (s + 1) := by
  by_cases h : ∃ r, u ≤ r ∧ r < s ∧ SixGoalEndsLowLandingsFar (c r) (c (r + 1)) a b
  · obtain ⟨r, h1, h2, F⟩ := h
    have H := P r h1 (by omega)
    exact Or.inl ⟨r, h1, h2, F, sixGoalEndsLowLandings_before hχ hr (sixGoalEndsNever_card H.ne.symm).le H (P (r + 1) (by omega) (by omega)) F⟩
  right
  push Not at h
  have A : ∀ r, u ≤ r → r ≤ s → ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r v) := fun r hr1 => by
    induction r, hr1 using Nat.le_induction with
    | base => exact fun _ => N
    | succ r h1 ih => exact fun h2 v hv => sixGoalEndsLowLandings_near hχ hr (P r h1 (by omega)) (P (r + 1) (by omega) (by omega)) (h r h1 (by omega)) hv (Or.inr (ih (by omega) v hv))
  exact sixGoalEndsLowLandings_out hχ hr (P s us (by omega)) (P (s + 1) (by omega) le_rfl) (A s us le_rfl) M

/-- **A run that keeps the `Pair` for ever and never reaches `Goal3`**: before EVERY way out some robot between the ends is not near; and far landings, from states in `SixGoalEndsLowLandingsLeft`, come again and again. -/
theorem sixGoalEndsLowLandings_fixed (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∀ r, T ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → ∃ v ∈ fiveQuietInner a b, ¬ SixGoalEndsEpochsNear (c r a) (c r b) (c r v)) ∧
      ∀ S, ∃ r, S ≤ r ∧ SixGoalEndsLowLandingsFar (c r) (c (r + 1)) a b ∧ SixGoalEndsLowLandingsLeft (c r) a b := by
  refine ⟨fun r h M => ?_, fun S => ?_⟩
  · by_contra N
    push Not at N
    obtain ⟨t, t1, t2, -⟩ := sixGoalEndsLowLandings_out hχ hr (P r h) (P (r + 1) (by omega)) N M
    exact never t (by omega) t2
  · by_contra h
    push Not at h
    obtain ⟨t, t1, t2⟩ := sixGoalEndsLowLandings_goal (T := max S T) hχ hr (fun r h => P r ((le_max_right _ _).trans h)) fun r h1 F => by
      have rT := (le_max_right S T).trans h1
      have H := P r rT
      exact h r ((le_max_left _ _).trans h1) F (sixGoalEndsLowLandings_before hχ hr (sixGoalEndsNever_card H.ne.symm).le H (P (r + 1) (by omega)) F)
    exact never t ((le_max_right _ _).trans t1) t2

/-- **What a fair run of six robots does that never reaches `Goal3`**, from every start: an end goes in again and again; or one `Pair` stays for ever, some robot is not near before every way out, and far landings come again and again. -/
theorem sixGoalEndsLowLandings_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) ∨ ∃ a b S, T ≤ S ∧ (∀ r, S ≤ r → Pair (-1) (c r) a b) ∧
      (∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → ∃ v ∈ fiveQuietInner a b, ¬ SixGoalEndsEpochsNear (c r a) (c r b) (c r v)) ∧
        ∀ U, ∃ r, U ≤ r ∧ SixGoalEndsLowLandingsFar (c r) (c (r + 1)) a b ∧ SixGoalEndsLowLandingsLeft (c r) a b := by
  by_cases h : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨S0, hS⟩ := h
  obtain ⟨a, b, S, h1, P⟩ := sixGoalEndsPairStays_forever (T := max S0 T) hχ hr fun r h => hS r ((le_max_left _ _).trans h)
  have TS : T ≤ S := (le_max_right _ _).trans h1
  exact ⟨a, b, S, TS, P, sixGoalEndsLowLandings_fixed hχ hr P fun r h => never r (by omega)⟩

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLowLandings
