module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsNever

/-!
# Six robots with the same two ends: what a run without `Goal3` has to do again and again

Hub task #7884 (continues #7872, `Opaque/SixGoalEndsNever.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out or inside belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.  Items (2), (3) and (4) of the task are OPEN: it is not proved that landings outside the disc, or ways in, happen only finitely often, and no run that never reaches `Goal3` is given.**  Proved for every choice `χ` and every fair schedule, for a run that
keeps the same two ends from round `T` on and never reaches `Goal3` after it:

* Either LOW LANDINGS come again and again, or from some round on every way out leaves all four robots in the disc (`_either`).  A low landing needs a robot that sees neither end, below two level robots, one of the three outside the disc (`_who`).
* If at least three robots are in the disc in every round, the second case holds, and again and again a round leads from four robots in the disc to exactly three (`_three`).  Here landings outside, and changes between three and four, are allowed.

"The disc" is the closed disc over the ends, `W` their distance.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  "Near" (`SixGoalEndsEpochsNear`): the square of the
depth is at most `3 W` times the distance to the column of each end.

## Status

All names start with `sixGoalEndsReturn` or `SixGoalEndsReturn`.  PROVED means: a complete Lean proof with the axioms `propext`, `Classical.choice`, `Quot.sound` only.  "One round" stands for: `Chooser χ`, `Run`, at most four robots between the ends, a `Pair` of `a`, `b` before the round;
"and after it" adds the same `Pair` after the round.  "Same ends" stands for: `Chooser χ`, `Run`, a `Pair` of `a`, `b` in every round from `T` on; this is a HYPOTHESIS ON THE RUN.

| Statement | Name | Status, hypotheses |
|---|---|---|
| **low landings again and again, or from some round on every way out leaves all four in the disc** | `sixGoalEndsReturn_either` | PROVED, six robots; same ends, no `Goal3` from `T` on |
| **at least three in the disc all the time: the second case, and again and again from four in the disc to three** | `sixGoalEndsReturn_three` | PROVED, six robots; same ends, no `Goal3` from `T` on, at least three in the disc in every round from `T` on (HYPOTHESIS ON THE RUN) |
| a low landing: a robot between the ends moves, and was outside with a lower robot in its column, or is not near for the ends after the round | `SixGoalEndsReturnLow` | DEFINED |
| **who makes one: it sees neither end, is below two level robots `k`, `l`, and it, `k` or `l` is outside** | `sixGoalEndsReturn_who` | PROVED, one round and after it; a low landing |
| **the landings of a round, however many are outside**: near, or in the disc over two higher level robots, or a robot from outside with a lower one in its column | `sixGoalEndsReturn_land` | PROVED, one round; the robot is between the ends and moves |
| a way out leaves all in the disc | `sixGoalEndsReturn_wayOut` | PROVED, one round and after it; an end moves, all between the ends near before it, no low landing in it |
| near stays near, who moves is near | `sixGoalEndsReturn_near` | PROVED for every `n`; `Chooser χ`, `Run`, the `Pair` before and after the round, no low landing in it, the robot between the ends moves or is near |
| at most one outside before and after the round: no low landing | `sixGoalEndsReturn_noLow` | PROVED, one round and after it; any two robots between the ends that are outside are one, before and after it |
| the ends only go out, on their level | `sixGoalEndsReturn_wide` | PROVED for every `n`; same ends, a robot between them |
| the ends get as far apart as one likes | `sixGoalEndsReturn_power` | PROVED for every `n`; same ends, a robot between them, ways out again and again |
| **a robot that never moves again is in the disc from some round on** | `sixGoalEndsReturn_absorb` | PROVED for every `n`; same ends, the robot is between them and rests from `T` on, ways out again and again |
| without low landings all are near from some round on, and later ways out leave all in the disc | `sixGoalEndsReturn_settle` | PROVED; same ends, at most four between them, ways out again and again, no low landing from `T` on |
| an end moves again and again | `sixGoalEndsReturn_busy` | PROVED, six robots; `Chooser χ`, `Run`, no `Goal3` from `T` on |
| two robots outside are one if three are in the disc | `sixGoalEndsReturn_one` | PROVED, six robots, one configuration; `a ≠ b`, at least three in the disc |
| (2) landings outside only finitely often; (3) ways in only finitely often; (4) a run that never reaches `Goal3` | no name | OPEN |

## The argument

*What follows the round in which "exactly three" fails*, with the same ends: the outside robot comes in, and all four are in the disc; or one of the three lands outside, and two are outside.  Otherwise an end has gone in.

*What gets smaller.*  The square of the depth divided by `W` times the distance to the closer end column.  A way out divides it by four at least, so a resting robot gets into the disc.  A robot that lands is near, except below a pair of level robots of which one is outside, or when it sinks
from outside.  Near robots are in the disc after a way out, and so is who lands in that very round over two near ones.  So robots that are outside after late ways out need low landings again and again.

*At most one robot outside.*  If `z` lands below `k`, `l` and `k` is outside, `k` rests in this round, since it would need two more level robots above it.  After the round `k` or `z` is in the disc.  If `z` is not, `k` and in the same way `l` are, at their old places, and `z` is near.  So there is no low
landing.  With all four in the disc after a way out, the next way out needs somebody outside, hence a round from four to three.

No computation is used, and no search was made for this task.

## What is not covered

* (2): whether over fixed ends landings outside the disc happen only finitely often, for any number of robots in the disc.  `_three` leaves the change between four and three in the disc open: nothing here excludes that it goes on for ever.
* Whether low landings can come again and again; no bound on their number between two ways out, and no run in which they do.
* (3): whether ways in happen only finitely often; runs whose ends change again and again.  Nothing here is about a round in which an end goes in.
* (4): a run that never reaches `Goal3`; whether every fair run of six robots reaches it is OPEN, also for the choice `chooseTwo`.
* A bound in rounds, in epochs or in the numbers of the start: the rounds "from some round on" are not computed.
* Runs with two or more robots outside again and again, beyond `_either`.
* Teams of more than six robots in `_either` and `_three`.
* `RevisedFive.Lifts5`, `FromLifts5`, `FromWidenings5`; Theorem 1 of the paper itself, the algorithm as printed, and its number of epochs or colours.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23), the stages of its proof (pp. 17-23) and Lemma 3 (pp. 18-19); arXiv 2510.22434.  The program and the proofs here are ours.
Library: `SixGoalEndsNever` (`_blind`, `_near`, `_inside`, `_grow`, `_rests`, `_depart`, `_far`, `_sinkReal`), `SixGoalEndsEpochs` (`_landing`, `_ends`, `_inside`, `_nearOut`, `_needOut`), `SixGoalEndsMove` (`_busy`).
The proof of `_land` follows that of `SixGoalEndsNever.sixGoalEndsNever_land`, and that of `_noLow` follows `_next` there, which need exactly one robot outside.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsReturn
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsNever

noncomputable section

open Classical

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b y z : Fin n} {r T : ℕ}

/-! ## One round -/

/-- **The landings of one round**, however many robots are outside: near; or in the disc over two level robots that are higher; or the robot was outside the disc and there was a lower robot in its column. -/
theorem sixGoalEndsReturn_land (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (hz : z ∈ fiveQuietInner a b) (hm : c (r + 1) z ≠ c r z) :
    SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) z) ∨ (¬ SeesOpaque (c r) z a ∧ ¬ SeesOpaque (c r) z b ∧
      ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, c r k 0 < c r z 0 ∧ c r z 0 < c r l 0 ∧ c r k 1 = c r l 1 ∧ c r z 1 < c r k 1 ∧
        (InDisc (c r k) (c r l) (c (r + 1) z) ∨ (¬ InDisc (c r a) (c r b) (c r z) ∧ ∃ v ∈ fiveQuietInner a b, c r v 0 = c r z 0 ∧ c r v 1 < c r z 1))) := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have hab := fiveQuiet_lt H
  by_cases so : SeesOpaque (c r) z a ∨ SeesOpaque (c r) z b
  · left
    rw [es] at hm ⊢
    exact sixGoalEndsEpochs_landing hχ (hr.inj r) hs H hz so hm
  obtain ⟨na, nb⟩ := not_or.1 so
  rw [es] at hm ⊢
  obtain ⟨k, hk, l, hl, h1, h2, h3, h4, h5, h | ⟨hv, S⟩⟩ := sixGoalEndsNever_blind hχ (hr.inj r) hs H four hz na nb hm
  · exact Or.inr ⟨na, nb, k, hk, l, hl, h1, h2, h3, h4, Or.inl h⟩
  by_cases D : InDisc (c r a) (c r b) (c r z)
  swap
  · exact Or.inr ⟨na, nb, k, hk, l, hl, h1, h2, h3, h4, Or.inr ⟨D, hv⟩⟩
  left
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have zl := fiveQuiet_low H hz
  have kt := fiveQuiet_low H hk
  rw [inDisc_iff hab] at D
  generalize step5 χ n m col (σ r) s (c r) z = x at *
  have wa := S.wide a (by linarith)
  have wb := S.wide b (by linarith)
  have da := S.deep a (by linarith)
  have db := S.deep b (by linarith)
  rw [abs_of_neg (by linarith : c r a 0 - c r z 0 < 0)] at wa da
  rw [abs_of_pos (by linarith : 0 < c r b 0 - c r z 0)] at wb db
  have w1 := le_abs_self (x 0 - c r z 0)
  have w2 := neg_le_abs (x 0 - c r z 0)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have := sixGoalEndsNever_sinkReal (X := c r z 0 - c r a 0) (X' := x 0 - c r a 0) (W := c r b 0 - c r a 0) (d := c r a 1 - c r z 1) (t := c r a 1 - x 1) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
    rwa [show (c r a 1 - x 1) ^ 2 = (x 1 - c r a 1) ^ 2 by ring] at this
  · have := sixGoalEndsNever_sinkReal (X := c r b 0 - c r z 0) (X' := c r b 0 - x 0) (W := c r b 0 - c r a 0) (d := c r a 1 - c r z 1) (t := c r a 1 - x 1) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
    rwa [show (c r a 1 - x 1) ^ 2 = (x 1 - c r a 1) ^ 2 by ring] at this

/-- **A low landing** in the round from `p` to `q`: a robot between the ends moves, and it was outside the disc with a lower robot in its column, or it is not near for the ends after the round. -/
def SixGoalEndsReturnLow (p q : Config n) (a b : Fin n) : Prop := ∃ z ∈ fiveQuietInner a b, q z ≠ p z ∧
  ((¬ InDisc (p a) (p b) (p z) ∧ ∃ v ∈ fiveQuietInner a b, p v 0 = p z 0 ∧ p v 1 < p z 1) ∨ ¬ SixGoalEndsEpochsNear (q a) (q b) (q z))

/-- **Who makes a low landing**: a robot that sees neither end, below two level robots `k`, `l`; and it, `k` or `l` is outside the disc before the round. -/
theorem sixGoalEndsReturn_who (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (L : SixGoalEndsReturnLow (c r) (c (r + 1)) a b) :
    ∃ z ∈ fiveQuietInner a b, c (r + 1) z ≠ c r z ∧ ¬ SeesOpaque (c r) z a ∧ ¬ SeesOpaque (c r) z b ∧ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, c r k 0 < c r z 0 ∧ c r z 0 < c r l 0 ∧ c r k 1 = c r l 1 ∧
      c r z 1 < c r k 1 ∧ (¬ InDisc (c r a) (c r b) (c r z) ∨ ¬ InDisc (c r a) (c r b) (c r k) ∨ ¬ InDisc (c r a) (c r b) (c r l)) := by
  obtain ⟨z, hz, hm, h⟩ := L
  obtain ⟨-, h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hz)
  have hab := fiveQuiet_lt H
  rcases h with ⟨o, -⟩ | far
  · obtain ⟨s, hs, es⟩ := hr.step r
    obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
    have so : ¬ (SeesOpaque (c r) z a ∨ SeesOpaque (c r) z b) := fun so => by
      rw [es] at hm
      exact o ((inDisc_iff hab).2 ((pair_mid hχ (hr.inj r) H hs za zb so).resolve_left hm).2.2.1)
    obtain ⟨na, nb⟩ := not_or.1 so
    have hm' := hm
    rw [es] at hm'
    obtain ⟨k, hk, l, hl, g1, g2, g3, g4, -⟩ := sixGoalEndsNever_blind hχ (hr.inj r) hs H four hz na nb hm'
    exact ⟨z, hz, hm, na, nb, k, hk, l, hl, g1, g2, g3, g4, Or.inl o⟩
  rcases sixGoalEndsReturn_land hχ hr four H hz hm with N | ⟨na, nb, k, hk, l, hl, g1, g2, g3, g4, x | ⟨o, -⟩⟩
  · exact absurd (sixGoalEndsEpochs_nearOut N h1 h2 l1) far
  · refine ⟨z, hz, hm, na, nb, k, hk, l, hl, g1, g2, g3, g4, Or.inr ?_⟩
    by_contra h
    push Not at h
    exact far (sixGoalEndsEpochs_nearOut (sixGoalEndsNever_near hab h.1 h.2 (g1.trans g2) g3 x) h1 h2 l1)
  · exact ⟨z, hz, hm, na, nb, k, hk, l, hl, g1, g2, g3, g4, Or.inl o⟩

/-- **A way out without a low landing takes all robots between the ends into the disc if all were near.** -/
theorem sixGoalEndsReturn_wayOut (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (L : ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b)
    (N : ∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) (M : SixGoalEndsMoveRound (c r) (c (r + 1))) (hz : z ∈ fiveQuietInner a b) : InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) := by
  obtain ⟨-, h1, h2, l1, W⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hz)
  have W := W M
  have hab := fiveQuiet_lt H
  by_cases e : c (r + 1) z = c r z
  · rw [e]; exact sixGoalEndsEpochs_inside hab (N z hz) h1 h2 l1 W
  rcases sixGoalEndsReturn_land hχ hr four H hz e with N' | ⟨-, -, k, hk, l, hl, k0, l0, lev, -, x | h⟩
  · exact sixGoalEndsEpochs_inside hab N' h1 h2 l1 W
  · exact sixGoalEndsNever_inside (N k hk) (N l hl) (k0.trans l0) lev x hab h1 h2 l1 W
  · exact absurd ⟨z, hz, e, Or.inl h⟩ L

/-- Without a low landing near stays near, and who moves is near. -/
theorem sixGoalEndsReturn_near (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (L : ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b) (hz : z ∈ fiveQuietInner a b)
    (h : c (r + 1) z ≠ c r z ∨ SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) : SixGoalEndsEpochsNear (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) := by
  obtain ⟨-, h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hz)
  by_cases e : c (r + 1) z = c r z
  · rw [e]; exact sixGoalEndsEpochs_nearOut (h.resolve_left fun h => h e) h1 h2 l1
  · by_contra far
    exact L ⟨z, hz, e, Or.inr far⟩

/-- **With at most one robot outside before and after the round there is no low landing.** -/
theorem sixGoalEndsReturn_noLow (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b)
    (O : ∀ y ∈ fiveQuietInner a b, ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c r a) (c r b) (c r y) → ¬ InDisc (c r a) (c r b) (c r z) → y = z)
    (O' : ∀ y ∈ fiveQuietInner a b, ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) y) → ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) → y = z) :
    ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := by
  have hab := fiveQuiet_lt H
  have hab' := fiveQuiet_lt K
  -- a lower robot in the column of an outside one is outside
  have noStack : ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c r a) (c r b) (c r z) → ∀ v ∈ fiveQuietInner a b, c r v 0 = c r z 0 → ¬ c r v 1 < c r z 1 := fun z hz oz v hv v0 v1 => by
    have zl := fiveQuiet_low H hz
    refine absurd (O v hv z hz (fun hd => oz ?_) oz) fun e => by rw [e] at v1; exact lt_irrefl _ v1
    rw [inDisc_iff hab, v0] at hd
    rw [inDisc_iff hab]
    nlinarith
  rintro ⟨z, hz, hm, ⟨oz, v, hv, v0, v1⟩ | far⟩
  · exact noStack z hz oz v hv v0 v1
  obtain ⟨-, h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hz)
  have D : ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) := fun d => far (sixGoalEndsEpochs_nearOf hab' d)
  rcases sixGoalEndsReturn_land hχ hr four H hz hm with N | ⟨-, -, k, hk, l, hl, k0, l0, lev, low, x | ⟨oz, v, hv, v0, v1⟩⟩
  · exact far (sixGoalEndsEpochs_nearOut N h1 h2 l1)
  · have kl : k ≠ l := fun e => by rw [e] at k0; linarith
    have inn : ∀ i ∈ fiveQuietInner a b, ∀ j ∈ fiveQuietInner a b, i ≠ j → c r i 1 = c r j 1 → c r z 1 < c r i 1 → InDisc (c (r + 1) a) (c (r + 1) b) (c r i) := fun i hi j hj ij ll lo => by
      by_cases d : InDisc (c r a) (c r b) (c r i)
      · exact sixGoalEndsNever_grow hab d h1 h2 l1
      have rs := sixGoalEndsNever_rests hχ hr four H hi hj hz ij ll lo d
      by_contra o
      rw [← rs] at o
      have := O' i hi z hz o D
      rw [this] at lo; exact lt_irrefl _ lo
    exact far (sixGoalEndsNever_near hab' (inn k hk l hl kl lev low) (inn l hl k hk kl.symm lev.symm (by linarith)) (k0.trans l0) lev x)
  · exact noStack z hz oz v hv v0 v1

/-! ## Runs in which the same two robots stay the ends -/

/-- The ends of a lasting `Pair` only go out, on their level. -/
theorem sixGoalEndsReturn_wide (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (hy : y ∈ fiveQuietInner a b) {u v : ℕ} (Tu : T ≤ u) (uv : u ≤ v) :
    c v a 0 ≤ c u a 0 ∧ c u b 0 ≤ c v b 0 ∧ c v a 1 = c u a 1 := by
  induction v, uv using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, rfl⟩
  | succ v uv ih =>
    obtain ⟨-, h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr (P v (Tu.trans uv)) (sixGoalEndsNever_depart hχ hr (P v (Tu.trans uv)) (P (v + 1) (by omega)) hy)
    exact ⟨h1.trans ih.1, ih.2.1.trans h2, l1.trans ih.2.2⟩

/-- If ways out come again and again, the ends get as far apart as one likes. -/
theorem sixGoalEndsReturn_power (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (hy : y ∈ fiveQuietInner a b)
    (M : ∀ U, T ≤ U → ∃ r, U ≤ r ∧ SixGoalEndsMoveRound (c r) (c (r + 1))) (j : ℕ) : ∃ S, T ≤ S ∧ ∀ r, S ≤ r → 4 ^ j * (c T b 0 - c T a 0) ≤ c r b 0 - c r a 0 := by
  induction j with
  | zero => exact ⟨T, le_rfl, fun r h => by have := sixGoalEndsReturn_wide hχ hr P hy le_rfl h; rw [pow_zero, one_mul]; linarith [this.1, this.2.1]⟩
  | succ j ih =>
    obtain ⟨S, TS, hS⟩ := ih
    obtain ⟨u, Su, m⟩ := M S TS
    refine ⟨u + 1, by omega, fun r h => ?_⟩
    have Tu := TS.trans Su
    have w := (sixGoalEndsEpochs_ends hχ hr (P u Tu) (sixGoalEndsNever_depart hχ hr (P u Tu) (P (u + 1) (by omega)) hy)).2.2.2.2 m
    have g := sixGoalEndsReturn_wide hχ hr P hy (by omega : T ≤ u + 1) h
    have := hS u Su
    rw [pow_succ]; linarith [g.1, g.2.1]

/-- **A robot that never moves again is in the disc from some round on**, if ways out come again and again. -/
theorem sixGoalEndsReturn_absorb (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (hy : y ∈ fiveQuietInner a b)
    (M : ∀ U, T ≤ U → ∃ r, U ≤ r ∧ SixGoalEndsMoveRound (c r) (c (r + 1))) (rest : ∀ r, T ≤ r → c r y = c T y) : ∃ S, T ≤ S ∧ ∀ r, S ≤ r → InDisc (c r a) (c r b) (c r y) := by
  have H := P T le_rfl
  obtain ⟨J, hJ⟩ := sixGoalEndsNever_power (D := 2 * (c T y 1 - c T a 1) ^ 2) (sixGoalEndsNever_sizePos H hy)
  obtain ⟨S, TS, hS⟩ := sixGoalEndsReturn_power hχ hr P hy M J
  refine ⟨S, TS, fun r h => by_contra fun o => ?_⟩
  have Tr := TS.trans h
  obtain ⟨g1, g2, l⟩ := sixGoalEndsReturn_wide hχ hr P hy le_rfl Tr
  linarith [sixGoalEndsNever_far H (P r Tr) hy (rest r Tr) o g1 g2 l (hS r h)]

/-- **Without low landings all robots between the ends are near from some round on, and every later way out leaves all of them in the disc.** -/
theorem sixGoalEndsReturn_settle (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b)
    (M : ∀ U, T ≤ U → ∃ r, U ≤ r ∧ SixGoalEndsMoveRound (c r) (c (r + 1))) (L : ∀ r, T ≤ r → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b) :
    ∃ S, T ≤ S ∧ ∀ r, S ≤ r → (∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) ∧
      (SixGoalEndsMoveRound (c r) (c (r + 1)) → ∀ z ∈ fiveQuietInner a b, InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z)) := by
  have one : ∀ z ∈ fiveQuietInner a b, ∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsEpochsNear (c r a) (c r b) (c r z) := fun z hz => by
    by_cases h : ∃ u, T ≤ u ∧ c (u + 1) z ≠ c u z
    · obtain ⟨u, Tu, hu⟩ := h
      refine ⟨u + 1, by omega, fun r h => ?_⟩
      induction r, h using Nat.le_induction with
      | base => exact sixGoalEndsReturn_near hχ hr (P u Tu) (P (u + 1) (by omega)) (L u Tu) hz (Or.inl hu)
      | succ r h ih => exact sixGoalEndsReturn_near hχ hr (P r (by omega)) (P (r + 1) (by omega)) (L r (by omega)) hz (Or.inr ih)
    · push Not at h
      obtain ⟨S, TS, hS⟩ := sixGoalEndsReturn_absorb hχ hr P hz M fun r Tr => by
        induction r, Tr using Nat.le_induction with
        | base => rfl
        | succ r Tr ih => exact (h r Tr).trans ih
      exact ⟨S, TS, fun r h => sixGoalEndsEpochs_nearOf (fiveQuiet_lt (P r (TS.trans h))) (hS r h)⟩
  choose! S TS hS using one
  refine ⟨max T ((fiveQuietInner a b).sup S), le_max_left _ _, fun r h => ?_⟩
  have Tr : T ≤ r := (le_max_left _ _).trans h
  have N : ∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r z) := fun z hz => hS z hz r ((Finset.le_sup hz).trans ((le_max_right _ _).trans h))
  exact ⟨N, fun m z hz => sixGoalEndsReturn_wayOut hχ hr four (P r Tr) (P (r + 1) (by omega)) (L r Tr) N m hz⟩

end

noncomputable section Six

open Classical

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {T : ℕ}

/-- Without `Goal3` an end moves again and again. -/
theorem sixGoalEndsReturn_busy (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) : ∀ U, T ≤ U → ∃ r, U ≤ r ∧ SixGoalEndsMoveRound (c r) (c (r + 1)) := by
  intro U TU
  obtain ⟨V, hV⟩ := exists_epochsBetween hr.ssync.2 5681074258 U
  obtain ⟨t, t0, -, E⟩ := epochs_of_between hV
  rcases sixGoalEndsMove_busy hχ hr (fun i hi => (E i hi).1) (j := 0) (by omega) with ⟨r, r1, -, g⟩ | ⟨r, r1, -, g⟩
  · exact absurd g (never r (TU.trans (t0 ▸ r1)))
  · exact ⟨r, t0 ▸ r1, g⟩

/-- **What a fair run of six robots does that keeps the ends `a`, `b` and never reaches `Goal3`**, for every choice: low landings come again and again, or from some round on every way out leaves all four robots in the disc. -/
theorem sixGoalEndsReturn_either (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∀ S, ∃ r, S ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b) ∨ ∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → (sixGoalEndsExitIn (c (r + 1)) a b).card = 4 := by
  by_cases h : ∀ S, ∃ r, S ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨S, hS⟩ := h
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have busy := sixGoalEndsReturn_busy hχ hr never
  obtain ⟨V, hV, G⟩ := sixGoalEndsReturn_settle (T := max S T) hχ hr (sixGoalEndsNever_card ab).le (fun r h => P r ((le_max_right _ _).trans h)) (fun U h => busy U ((le_max_right _ _).trans h))
    fun r h => hS r ((le_max_left _ _).trans h)
  refine ⟨V, (le_max_right _ _).trans hV, fun r h M => ?_⟩
  rw [sixGoalEndsExitIn, Finset.filter_true_of_mem ((G r h).2 M), sixGoalEndsNever_card ab]

/-- At least three of the four in the disc: two robots outside are one. -/
theorem sixGoalEndsReturn_one {p : Config 6} (ab : a ≠ b) (h : 3 ≤ (sixGoalEndsExitIn p a b).card) : ∀ y ∈ fiveQuietInner a b, ∀ z ∈ fiveQuietInner a b, ¬ InDisc (p a) (p b) (p y) → ¬ InDisc (p a) (p b) (p z) → y = z := by
  intro y hy z hz oy oz
  have e := Finset.card_filter_add_card_filter_not (s := fiveQuietInner a b) fun z => InDisc (p a) (p b) (p z)
  rw [sixGoalEndsNever_card ab] at e
  change (sixGoalEndsExitIn p a b).card + _ = 4 at e
  have le : ((fiveQuietInner a b).filter fun z => ¬ InDisc (p a) (p b) (p z)).card ≤ 1 := by omega
  exact Finset.card_le_one.1 le y (Finset.mem_filter.2 ⟨hy, oy⟩) z (Finset.mem_filter.2 ⟨hz, oz⟩)

/-- **At least three robots in the disc all the time**, with the same ends and without `Goal3`: from some round on every way out leaves all four in the disc, and again and again a round leads from four in the disc to exactly three. -/
theorem sixGoalEndsReturn_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → (sixGoalEndsExitIn (c (r + 1)) a b).card = 4) ∧
      ∀ S, ∃ r, S ≤ r ∧ (sixGoalEndsExitIn (c r) a b).card = 4 ∧ (sixGoalEndsExitIn (c (r + 1)) a b).card = 3 := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  have busy := sixGoalEndsReturn_busy hχ hr never
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P busy fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  have G' : ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → (sixGoalEndsExitIn (c (r + 1)) a b).card = 4 := fun r h M => by
    rw [sixGoalEndsExitIn, Finset.filter_true_of_mem ((G r h).2 M), four]
  refine ⟨⟨S, TS, G'⟩, fun U => ?_⟩
  obtain ⟨u, hu, M⟩ := busy (max U S) (TS.trans (le_max_right _ _))
  have Uu := (le_max_left _ _).trans hu
  have Su := (le_max_right _ _).trans hu
  by_contra no
  push Not at no
  have all : ∀ r, u + 1 ≤ r → (sixGoalEndsExitIn (c r) a b).card = 4 := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact G' u Su M
    | succ r h ih =>
      have h1 := no r (by omega) ih
      have h2 := three (r + 1) (by omega)
      have h3 : (sixGoalEndsExitIn (c (r + 1)) a b).card ≤ 4 := four ▸ Finset.card_filter_le _ _
      omega
  obtain ⟨v, hv, M'⟩ := busy (u + 1) (by omega)
  have Tv : T ≤ v := by omega
  obtain ⟨y, hy⟩ : (fiveQuietInner a b).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨z, hz, o⟩ := sixGoalEndsEpochs_needOut hχ hr (P v Tv) (sixGoalEndsNever_depart hχ hr (P v Tv) (P (v + 1) (by omega)) hy) M'
  have e : sixGoalEndsExitIn (c v) a b = fiveQuietInner a b := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [all v hv, four])
  have hz' : z ∈ sixGoalEndsExitIn (c v) a b := by rw [e]; exact hz
  exact o (Finset.mem_filter.1 hz').2

end Six

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsReturn
