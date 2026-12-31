module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFlatRest

@[expose] public section

/-!
# Even teams, case B with both leaders home: a level team at rest with both leaders on the home line and `FlatPosed` is over in time

Hub task 8048, after 8032 (`SevenLastHomeOutFlatRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `FlatRestDeep`: items (1) and (3) of the brief are done for the states in which no follower has a pending move; a smaller residual is left.

**The question.**  In `HalfWrong` the leader `l'` looks from its end `(b', H)`, the places are those of a service on `H`, and some old target (one from an earlier look) is wrong.  `Strayed` for a set `F` with `|F| + 6 ≤ n`: the robots of `F` are followers on their own rows
under `H`, each with a target at least `1/2` and less than `3/2` below it, and the leader of its half has another colour.  8011 and 8032 end the start, or `F` is the set of all followers of the first colour and the start reaches a `Homeline`: all followers level at
`Z = H - 5/2` and both leaders on the home line to this height.  What follows a `Homeline` was open.

## Results

1. **What follows a `Homeline`** (`flatDeep_settled`): if every follower is at its target and both leaders are `FlatPosed`, the start is over in time.  `FlatPosed` holds at the `Homeline`s that are reached here (result 2).
2. **All depths** (`over_or_flatPending`): from a `Strayed` state, whatever the depths of the old targets are, the start is over in time or reaches a `FlatPending` state: a `Homeline` at which **some follower is not at its target**, and all robots of `F` but one still have their old
   targets.
3. **The natural case**, all targets of `F` exactly at `Z` (`FlatPending.natural`): the follower that is not at its target is then the robot `f` that left its row first, or is not in `F`.  So this case is over in time, or it reaches a `Homeline` with such a follower.  Whether that
   happens is open.
4. **The smaller residual** (`over_or_flatDeepRest`): `HalfWrong` with two colours is over in time or `FlatDeepRest`.  It is contained in `FlatRestDeep` (`FlatDeepRest.old`), and what it takes out is over in time.  **It is not a condition on the state at `t` alone**: it asks for
   one later state, up to `T`, that is `FlatPending`.  `over_or_homeFlatDeepRest` is the same for case B with both leaders home.

## Why

* **Before the `Homeline` each leader is `FlatPosed`** (`flatDeep_posed`, `flatDeep_step`): its place and its target are more than `1/10` above `Z`, or its target is outwards and not above its place.  Both leaders have the second colour.  After the fall `l'` has only bad views.  If `l` has a
  good view it takes the first colour, so it is at `H - 3/2` or higher, and so is its target, or it stays (`flatDeep_good`).
* **At the `Homeline` each leader rests or its target is `FlatBelow` the home line.**  If both rest, all robots rest on a home line, which is over.
* **Otherwise the homecoming goes on, or becomes a service on `Z`** (`FlatHomely`, `FlatServing`), in order but for the leaders whose old targets are below the line.  Such a leader stands at its end, so the followers of its half are not served, and they rest on `Z`
  (`flatDeep_half`).  It moves within one epoch.
* **After this move it has no good view up to `T`** (`FlatGone`).  All followers of its half rest on `Z`, and a leader off its base column has no good view with them.  On its base column but under `Z`, no other follower moves (`flatDeep_still`, `flatDeep_rest`), and its own bad looks keep it
  `FlatBelow` (`flatDeep_fall`).  A leader without good views ends the start (`dark_over`, 7857).

## Status

The names of hypotheses are those of 8032.  *Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, `Duo`, Frame and not over up to `T`; with *`ht`*, `t ≤ T`.  *Two*: `hκ`, exactly two colours.
*Frame*: `hF`.  *Low*: `hB`.  *Sizes*: `hN`, `hJ`.  *Epochs*: `hE`, from the state to `T`; `flatDeepEpochs J N` is twice `halfWrongEpochs J N`.  *Eight*: `n8`, `n ≥ 8`.  *Even*: `ho`.  *Team*: `h` or `tm`, `Team` for the places.  *Order*: `hC` or `od`, `Service.InOrder`.
*Slid*: `S : Slid` for places and targets.  *No wait*: `hW`, no complete break.  *No home*: `hH`, no homecoming.  *Off line*: `hN` for `Homeline`, there is none.  *Turn*: `hT`, one look with its new target.  *Crew*: `K : FlatCrew` for `F`, a condition on the start (colours and halves).
*Three*: three followers `k`, `a`, `j` other than the one that looks: `k` on `Z`, `a` of the first colour not above `Z`, `j` of the second on `Z` or on its row under `Z`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`flatDeep_settled`** | Open, Eight, Two, Crew, Low, Sizes, Epochs (`halfWrongEpochs`); `L : Homeline` at `u`; `rest`: every follower is at its target; `P`, `P'`: both leaders are `FlatPosed` at `u` | PROVED: contradiction with Open, so over by `T` |
| **`over_or_flatPending`** | Duo, Two, Frame, Low, Sizes, Epochs; `A : HalfAway` at `s`; `L : Strayed` for `F` at `s` | PROVED: over by `T`, or `FlatPending` |
| **`FlatPending.natural`** | `FlatPending`, Duo; `L : Strayed` for `F` at `s`; `nat`: all targets of `F` at `s` are at `H - 5/2` | PROVED: which follower is not at its target |
| **`over_or_flatDeepRest`** | Duo, Two, Frame, Low, Sizes, Epochs; `h : HalfWrong` at `t` | PROVED: over by `T`, or `FlatDeepRest` at `t` up to `T` |
| `over_or_homeFlatDeepRest` | Duo, Eight, Two, Frame, Low, Sizes; `K : RestRooted` at `s`; `st : s ≤ t`; `first`: no last step from `s` on before `t`; `St : LastStep` at `t`; `home`, `home'`: both leaders on their base columns; `off`: the target of one of them is off its base column; `hE₁`, `hE₂`, `hE₃` (epochs from `t` to `T₁`, `T`, `T'`) | PROVED: over by `T'`, or `HomeFlatDeepRest` for one of the leaders |
| `FlatDeepRest.old`; `FlatDeepStep.flatRestStep`; `HomeFlatDeepRest.homeFlatRestDeep` | the smaller residual | PROVED: containment |
| `flatDeep_step` | Slid, Open, `ht`, Two, Off line; `rf`, `r'`: `f` has the first colour and `l'` the second; `P`, `P'`: both leaders are `FlatPosed` | PROVED, one event: both stay `FlatPosed` |
| `flatDeep_posed` | Team, Order; `hp`: a leader; `mate`: some follower has its colour | PROVED, one state: it is `FlatPosed` |
| `flatDeep_good` | Slid, Team, Even, Two, Off line, No wait; `rf`, `r'` as above; `hS`: `l` has a good view; Turn for `l` | PROVED, one look |
| `FlatHomely.ends` | `S : FlatHomely` at `u`, Open, Eight, Two, Crew, Low, Sizes, Epochs (`halfWrongEpochs`) | PROVED: contradiction with Open |
| `FlatHomely.next` | `FlatHomely` at `t`, Duo, Crew; `hne`: not both leaders on their base columns | PROVED, one event: `FlatHomely`, or `FlatGone` for a leader |
| `FlatHomely.serving` | `FlatHomely` at `t`, Duo, Eight, Crew; `h`, `h'`: both leaders on their base columns | PROVED, one state: `FlatServing` |
| `FlatServing.next` | `FlatServing` at `t`, Open, `ht`, Two, Crew | PROVED, one event: `FlatServing`, or `FlatGone` for a leader |
| `FlatGone.ends` | `G : FlatGone` at `s`, Open, Two, Crew, Low, Sizes, Epochs (`darkEpochs`) | PROVED: contradiction with Open |
| `FlatGone.next` | `FlatGone` at `t`, Open, `ht`, Two, Crew | PROVED, one event: `FlatGone`, and all targets of followers are kept |
| `FlatGone.no_home`; `FlatGone.blind` | `FlatGone` at `t`, Duo, Crew; for `blind` also Two | PROVED, one state: no homecoming; no good view of `l'` |
| `flatDeep_fall` | Open, `ht`, No home; `hl`: `l'` looks; `hS`: its view is not good; `hk`, `zk`: a follower on `Z`; `B`: `l'` is `FlatBelow` | PROVED, one look: its new target is `FlatBelow` |
| `flatDeep_half` | Open, `ht`, Two, Crew, Team, Order; `en`: `l'` at its end; `half`: the followers of its half are on `Z`; `hi`, `oi`, `hl`: one of them looks | PROVED, one look: it stays |
| `flatDeep_go` | Duo, Crew, Team, Order; `hy`: the targets of the followers; `en`; `be`: the target of `l'` is `FlatBelow`; `half`: the followers of its half rest on `Z`; `hl`, `mv`: no look, `l'` moves | PROVED, one move: `FlatGone` |
| `flatDeep_homely_go` | `FlatHomely` at `t`, Crew; `foll`: places and targets of the followers are kept; `hz`, `h1`, `h2`: a leader is `FlatBelow` with its target | PROVED, one move: `FlatGone` |
| `flatDeep_still` | Team, Two, No wait, No home; `hp`, `b0`, `o`, `B`: a leader on its base column and `FlatBelow`; `hi`: a follower; Three; Turn | PROVED, one look: it stays |
| `flatDeep_rest` | Team, Even, Two, No wait, No home; `hp`, `o`: a leader on its base column; `nz`: no base column is `0`; `hi`, `oi`: a follower of its half; Three; Turn | PROVED, one look: it stays |
| `flatDeep_pat`; `flatDeep_service` | the pattern `P` of a final phase, Two, Three in view; Team, `hc` (the colours shown), a leader as in `flatDeep_still`, a follower `k` on `Z` that shows its colour | PROVED, one view: no final phase; no service |
| `flatDeep_start` | Team, Even, `n ≥ 8`; `all`: all followers on `Z`; `ends`: both leaders at their ends; `two`: followers of two colours | PROVED, one state: a service on `Z` in order |
| `flatDeep_mix`, `flatDeep_leave`, `flatDeep_line`, `flatDeep_aim`, `FlatPosed.mix`, `flatDeep_top`, `flatDeep_ne`, `flatDeep_out`, `flatDeep_kinds`, `flatDeep_end`, `flatDeep_stay`, `flatDeep_clean`, `FlatCrew.symm`, `FlatPending.symm` | in their statements | PROVED: helpers |
| `FlatBelow`, `FlatPosed`, `FlatCrew`, `FlatGone`, `FlatHomely`, `FlatServing`, `flatDeepEpochs`, `FlatPending`, `FlatDeepRest`, `FlatDeepStep`, `HomeFlatDeepRest` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.

**Not covered here**, neither proved nor refuted, all in `FlatDeepRest`:

* **A `Homeline` with a follower that is not at its target** (`FlatPending`), the rest of item (1).  In the natural case this follower is the fallen robot `f`, or a follower of the second colour; a last signal with a larger amplitude that is still under way would be such a target.  If
  the old targets of `F` are not all at `H - 5/2`, it can also be another robot of `F` that passes this height.  What follows such a state is open, and so is whether it occurs in an admitted run.
* **More than `n - 6` wrong targets**, for example three or more for `n = 8`.
* **A wrong target of a follower that is not on its own row**: it is on `H`, or between `H` and its row, or below its row.
* **Another depth**: a target above the place, or less than `1/2` below it, or `3/2` or more below it.
* **The leader of its half has its colour**.
* **The leader `l` with a wrong target**, for example straight up from its end.
* **Which of these cases, and which states of `Strayed`, occur** in an admitted run: no run is given.  So it is not proved that `FlatDeepRest` is strictly smaller than `FlatRestDeep`, only that it is contained in it and that the difference is over in time.
* **Whether any of it occurs after a first last step** of case B (7932), and **three or more colours**.
* **`HalfStuck`**, the other alternative of `FlatDeepStep`, and everything else that 7940, 7962, 7988, 8011, 8032 and the files before them list as open: taken over.  So the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenLastHomeOutFlatDeep

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastBadInside (Shown svc_foll rank_ge gate)
open SevenLastAloneAfter (Dark darkEpochs dark_over snd_shown)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (fullEpochs)
open SevenLastHomeOutHalf (halfEpochs steepMoves)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutHalfAway
open SevenLastHomeOutHalfWrong
open SevenLastHomeOutHalfWrongLeft (mix_gt hold hold_in hold_out)
open SevenLastHomeOutHalfWrongEight
open SevenLastHomeOutEightFlat
open SevenLastHomeOutFlatRest

/-! ## 1. Leaders below the home line -/

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β H Z v X ρ γ : ℝ} {a i j k p l l' f : Fin n} {u z : ℝ × ℝ}
  {c d : Fin n → Fin m} {M F : Finset (Fin n)} {V : Fin n → Prop}

/-- **FlatBelow the home line** to `Z`: not inside the base, strictly below the line, and at most `1/10` above `Z`. -/
def FlatBelow (b Z : ℝ) (z : ℝ × ℝ) : Prop := (0 ≤ offs b z.1 ∧ z.2 < Z + offs b z.1 / 4) ∧ z.2 ≤ Z + 1 / 10

theorem flatDeep_mix (hb : b ≠ 0) (hu : FlatBelow b Z u) (hz : FlatBelow b Z z) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : FlatBelow b Z (partWay u z γ) := by
  obtain ⟨⟨u1, u2⟩, u3⟩ := hu
  obtain ⟨⟨z1, z2⟩, z3⟩ := hz
  show (0 ≤ offs b (u.1 + γ * (z.1 - u.1)) ∧ u.2 + γ * (z.2 - u.2) < Z + offs b (u.1 + γ * (z.1 - u.1)) / 4) ∧ u.2 + γ * (z.2 - u.2) ≤ Z + 1 / 10
  rw [offs_mix hb]
  refine ⟨⟨mix_ge g0 g1 u1 z1, ?_⟩, SevenLastInside.mix_le g0 g1 u3 z3⟩
  have := mix_gt (L := 0) g0 g1 (u := Z + offs b u.1 / 4 - u.2) (v := Z + offs b z.1 / 4 - z.2) (by linarith) (by linarith)
  linarith

/-- A leader that leaves the home line for a target below it is below it at once. -/
theorem flatDeep_leave (hb : b ≠ 0) (L : SevenMixed.Line b Z u) (hz : FlatBelow b Z z) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : partWay u z γ = u ∨ FlatBelow b Z (partWay u z γ) := by
  rcases g0.eq_or_lt with rfl | g
  · left; unfold partWay; ext <;> simp
  right
  obtain ⟨⟨u1, u2⟩, u3⟩ := L
  obtain ⟨⟨z1, z2⟩, z3⟩ := hz
  show (0 ≤ offs b (u.1 + γ * (z.1 - u.1)) ∧ u.2 + γ * (z.2 - u.2) < Z + offs b (u.1 + γ * (z.1 - u.1)) / 4) ∧ u.2 + γ * (z.2 - u.2) ≤ Z + 1 / 10
  rw [offs_mix hb]
  refine ⟨⟨mix_ge g0 g1 u1 z1, ?_⟩, SevenLastInside.mix_le g0 g1 (by linarith) z3⟩
  have := mul_pos g (show 0 < Z + offs b z.1 / 4 - z.2 by linarith)
  rw [u3]; linarith

/-- On the home line nothing is below it. -/
theorem flatDeep_line (L : SevenMixed.Line b Z u) : ¬ FlatBelow b Z u := fun h => by linarith [L.2, h.1.2]

/-- **The target of a leader on the home line that went outwards and not up** is its place, or it is below the line. -/
theorem flatDeep_aim (hb : b ≠ 0) (L : SevenMixed.Line b Z u) (Q : min (2 / 5) (offs b u.1) ≤ offs b z.1 ∧ z.2 ≤ u.2) : z = u ∨ FlatBelow b Z z := by
  obtain ⟨⟨u1, u2⟩, u3⟩ := L
  obtain ⟨q1, q2⟩ := Q
  rw [min_eq_right u2] at q1
  by_cases h : z.2 < Z + offs b z.1 / 4
  · exact .inr ⟨⟨u1.trans q1, h⟩, by linarith⟩
  · have h := not_lt.1 h
    exact .inl (Prod.ext (offs_inj hb (by linarith)) (by linarith))

/-- Above the line, place and target; or outwards and not up. -/
def FlatPosed (b Z : ℝ) (u z : ℝ × ℝ) : Prop := (Z + 1 / 10 < u.2 ∧ Z + 1 / 10 < z.2) ∨ (min (2 / 5) (offs b u.1) ≤ offs b z.1 ∧ z.2 ≤ u.2)

theorem FlatPosed.mix (hb : b ≠ 0) (h : FlatPosed b Z u z) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : FlatPosed b Z (partWay u z γ) z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨mix_gt g0 g1 h1 h2, h2⟩
  refine .inr ⟨?_, by show z.2 ≤ u.2 + γ * (z.2 - u.2); exact mix_ge g0 g1 h2 le_rfl⟩
  show min (2 / 5) (offs b (u.1 + γ * (z.1 - u.1))) ≤ _
  rw [offs_mix hb]
  rcases min_le_iff.1 h1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (SevenLastInside.mix_le g0 g1 h le_rfl)

/-- **In an orderly state under `H` every leader whose colour some follower has is `FlatPosed`** for the row `H - 5/2`. -/
theorem flatDeep_posed (h : Team x col e) (hC : Service.InOrder col x y H) (hp : Leads x β p) (mate : ∃ g, Foll n (x g).1 ∧ col g = col p) : FlatPosed β (H - 5 / 2) (x p) (y p) := by
  have ray : ∀ {q : Fin n} {s : ℝ}, Foll n (x q).1 → Own β (x q).1 → 0 ≤ s → s ≤ 1 → H - 5 / 2 + 1 / 10 < (onWay β H (signalFor col x β H q) s).2 := fun hq oq s0 s1 => by
    have : H - 1 / 3 ≤ (onWay β H (signalFor col x β H _) _).2 := (h.way_facts (col := col) (Ξ := H) hp.1 hq oq s0 s1).2.2.2.1.le
    linarith
  rcases hC.1 with ⟨hS, -⟩ | hF
  · obtain ⟨q, hq, oq, s, s', s0, s1, s0', s1', ex, ey, -⟩ := hS.lead β p hp
    rw [ex, ey]; exact .inl ⟨ray hq oq s0 s1, ray hq oq s0' s1'⟩
  · rcases hF.lead β p hp with ⟨-, -, h2⟩ | ⟨-, h2⟩ | ⟨h1, h2, -, h4, -⟩ | ⟨-, ⟨q, hq, oq, s, s', s0, s1, s2, ex, ey⟩ | ⟨h1, -⟩⟩
    · rw [h2]; exact .inr ⟨min_le_right _ _, le_rfl⟩
    · rw [h2]; exact .inr ⟨min_le_right _ _, le_rfl⟩
    · exact .inr ⟨by rw [h1, h2]; exact min_le_right _ _, h4⟩
    · rw [ex, ey]; exact .inl ⟨ray hq oq (s0.trans s1) s2, ray hq oq s0 (s1.trans s2)⟩
    · obtain ⟨g, g1, g2⟩ := mate; exact absurd g2 (h1 g g1)

/-- **A good look of the leader `l` after the fall** of a follower of the first colour: `l` takes the first colour, so its place is `H - 3/2` or higher, and its target too, or it stays. -/
theorem flatDeep_good (S : Slid col e x y b b' l l' f F M H) (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hN : ¬ Homeline x b b' l l' H) (hW : ¬ ∃ H, WaitX x H)
    (rf : (rk (palette col) (col f) : ℝ) = 1) (r' : (rk (palette col) (col l') : ℝ) = 2) (hS : Snd col x l) (hT : Turn col x l ρ z) : H - 3 / 2 ≤ (x l).2 ∧ (z = x l ∨ H - 3 / 2 ≤ z.2) := by
  obtain ⟨a, ha, hin, X, hX⟩ := hS
  have eS : Shown x (fun j => if j = l then a else col j) 0 = SevenSeenInside.seenBy col x l a := by unfold Shown; simp only [sub_zero]
  have hc : ∀ j, Foll n (x j).1 → (fun j => if j = l then a else col j) j = col j := fun j hj => by
    show (if j = l then a else col j) = col j
    exact ite_eq_right fun e' : j = l => h.not_foll S.ld (e' ▸ hj)
  rcases hX with hI | hF
  · exact absurd (by rw [eS]; exact hI) (flat_service (v := 0) (X := X) S h ho hκ hN hc)
  have hF' : InFinal n (palette col) (Shown x (fun j => if j = l then a else col j) 0) X := by rw [eS]; exact hF
  obtain ⟨k, hk, -⟩ := S.pair
  have mk := (S.mark k hk).2.1.foll
  obtain rfl : X = H := by linarith [(S.final h ho hF' hc).1]
  have P : Pat col x (fun j => Foll n (x j).1) _ (X + 0) := pat_of_final hF' hc
  have g1 := (S.rows P (by linarith) hk mk).2
  have ff := S.ff.foll
  have pf := S.place
  have g0 : gap col x (X + 0) f ≠ 0 := by unfold gap; rw [add_zero]; exact (sub_neg.2 pf).ne
  -- `l` takes the colour of `f`
  have ea : a = col f := by
    obtain ⟨β, p, hp, hcol, -⟩ := P.call f ff ff g0
    have hcol : (if p = l then a else col p) = col f := hcol
    by_cases e' : p = l
    · rwa [ite_eq_left e'] at hcol
    · rw [ite_eq_right e'] at hcol
      obtain rfl : p = l' := (S.lane_of h ho hp).2.2.elim (fun h => absurd h.2 e') fun h => h.2
      rw [← hcol, r'] at rf; norm_num at rf
  have ra : row X (rk (palette col) a) = X - 3 / 2 := by unfold row; rw [ea, rf]; ring
  have one : ∀ j, Foll n (x j).1 → gap col x X j ≠ 0 → rowOf col X j = X - 3 / 2 := fun j hj h0 => by
    have := P.one j f hj ff hj ff (by rwa [add_zero]) g0
    rw [row_val, this, rf]; ring
  have low : X - 3 / 2 ≤ (x l).2 := by
    rcases hF.2 b S.ld.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) S.ld.2 with ⟨-, -, h1⟩ | h1 | ⟨-, h1, -⟩ | ⟨h1, -⟩
    · have h1 : (x l).2 = row X (rk (palette col) (if l = l then a else col l)) := h1
      rw [ite_eq_left rfl, ra] at h1; exact h1.ge
    · have h1 : x l = (b, X) := h1
      rw [h1]; show X - 3 / 2 ≤ X; linarith
    · have h1 : row X (rk (palette col) (if l = l then a else col l)) ≤ (x l).2 := h1
      rwa [ite_eq_left rfl, ra] at h1
    · exfalso
      have h1 : (x f).2 = row X (rk (palette col) (if f = l then a else col f)) := h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)) ff
      rw [ite_eq_right fun e' : f = l => h.not_foll S.ld (e' ▸ ff)] at h1
      exact pf.ne h1
  refine ⟨low, ?_⟩
  obtain ⟨zt, γ, g0', g2, hz, -, hzt⟩ := SevenSeenOver.lead_go h ho S.ld hT (flat_home S hκ hN) hW
    (fun β p hp => (hin β hp.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)) hp.2).2) ha hF ⟨k, mk, by rw [add_zero] at g1; rw [g1]; ring⟩
  have key : zt = x l ∨ X - 3 / 2 ≤ zt.2 := by
    rcases hzt with ⟨-, rfl⟩ | ⟨-, -, ⟨f₁, h1, h2, h3⟩ | ⟨-, ⟨h1, -⟩ | ⟨h2, -⟩⟩⟩
    · right; show X - 3 / 2 ≤ X; linarith
    · right
      rw [h3, one f₁ h1 (by rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> norm_num)]
    · exact .inl h1
    · right; rw [h2]; linarith
  rcases key with h1 | h1
  · left; rw [hz, h1]; exact mix_self _ _
  · right; rw [hz]; exact mix_ge g0' g2 low h1

/-! ## 2. Views on a leader below the home line -/

/-- **No final phase is read** if a follower `k` is on `Z`, one of the first colour not above `Z`, and one of the second on `Z` or on its row under `Z`. -/
theorem flatDeep_pat (hκ : (palette col).card = 2) (P : Pat col x V d X) (vk : V k) (fk : Foll n (x k).1) (zk : (x k).2 = Z) (va : V a) (fa : Foll n (x a).1) (ra : (rk (palette col) (col a) : ℝ) = 1)
    (za : (x a).2 ≤ Z) (vj : V j) (fj : Foll n (x j).1) (rj : (rk (palette col) (col j) : ℝ) = 2) (zj : (x j).2 = Z ∨ (x j).2 = Z - 5 / 2) : False := by
  have h1 := abs_le.1 (P.near k vk fk)
  have h2 := abs_le.1 (P.near a va fa)
  have h3 := abs_le.1 (P.near j vj fj)
  unfold gap at h1 h2 h3
  rw [row_val] at h1 h2 h3
  rw [ra] at h2; rw [rj] at h3
  rcases two_ranks hκ (mem_palette col k) with r | r <;> rw [r] at h1
  · rcases zj with zj | zj <;> linarith [h1.1, h1.2, h3.1, h3.2]
  · linarith [h1.1, h1.2, h2.1, h2.2]

/-- **No service is read** while a leader is on its base column under `Z` and a follower is on `Z`. -/
theorem flatDeep_service (h : Team x col e) (hc : ∀ j, Foll n (x j).1 → c j ∈ palette col) (hp : Leads x β p) (b0 : β ≠ 0) (o : offs β (x p).1 = 0) (B : FlatBelow β Z (x p))
    (fk : Foll n (x k).1) (ck : c k = col k) (zk : (x k).2 = Z) : ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have low : (x p).2 < Z := by have := B.1.2; rw [o] at this; linarith
  have hX : (x p).2 - v = X := by
    rcases hI.2.2 β hp.1 _ (Shown.mem p) hp.2 with h1 | ⟨q', hq, hf, hw, ⟨s, s0, s1, h1, h2⟩, -⟩
    · exact congrArg Prod.snd h1
    · obtain ⟨j, rfl⟩ := Shown.ex hq
      have hf : Foll n (x j).1 := hf
      obtain ⟨σ, a, d, hσ, ha, hd, -, hs, he⟩ := sig_form hp.1 (h.onCol hf) hw hf (rk_pos (hc j hf)) (rk_le (palette col) (c j))
      have h1 : (x p).1 - β = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).1 - β) := h1
      have h2 : (x p).2 - v - X = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).2 - X) := h2
      rw [he X] at h1 h2
      simp only at h1 h2
      have e1 : (x p).1 = β := offs_inj b0 (o.trans (offs_base b0).symm)
      have : s = 0 := by
        rw [e1, sub_self] at h1
        rcases mul_eq_zero.1 h1.symm with h | h
        · exact h
        · rcases hσ with rfl | rfl <;> linarith
      rw [this] at h2; linarith
  rcases svc_foll ck fk hI with h1 | h1 | ⟨-, -, -, -, -, -, h1⟩
  · linarith
  · have := rowOf_le col (X + v) k; linarith
  · linarith

/-- **A follower that looks stays** while a leader is on its base column under `Z`. -/
theorem flatDeep_still (h : Team x col e) (hκ : (palette col).card = 2) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hp : Leads x β p) (b0 : β ≠ 0) (o : offs β (x p).1 = 0) (B : FlatBelow β Z (x p))
    (hi : Foll n (x i).1) (ki : k ≠ i) (fk : Foll n (x k).1) (zk : (x k).2 = Z) (ai : a ≠ i) (fa : Foll n (x a).1) (ra : (rk (palette col) (col a) : ℝ) = 1)
    (za : (x a).2 ≤ Z) (ji : j ≠ i) (fj : Foll n (x j).1) (rj : (rk (palette col) (col j) : ℝ) = 2) (zj : (x j).2 = Z ∨ (x j).2 = Z - 5 / 2) (hT : Turn col x i ρ z) : z = x i := by
  rcases gate h hW hH hi hT with h1 | ⟨c, hc, ht, X, hI | hF⟩
  · exact h1
  · exact absurd hI (flatDeep_service h (fun j _ => hc j) hp b0 o B fk (ht k ki fk) zk)
  · exact (flatDeep_pat hκ (pat_of_final (V := fun j => j ≠ i ∧ Foll n (x j).1) hF fun j hj => ht j hj.1 hj.2) ⟨ki, fk⟩ fk zk ⟨ai, fa⟩ fa ra za ⟨ji, fj⟩ fj rj zj).elim

/-- **A follower of the half of a leader on its base column stays** when it looks, with the same three other followers. -/
theorem flatDeep_rest (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hp : Leads x β p) (o : offs β (x p).1 = 0)
    (nz : ∀ β' q, Leads x β' q → β' ≠ 0) (hi : Foll n (x i).1) (oi : Own β (x i).1) (ki : k ≠ i) (fk : Foll n (x k).1) (zk : (x k).2 = Z) (ai : a ≠ i) (fa : Foll n (x a).1)
    (ra : (rk (palette col) (col a) : ℝ) = 1) (za : (x a).2 ≤ Z) (ji : j ≠ i) (fj : Foll n (x j).1) (rj : (rk (palette col) (col j) : ℝ) = 2) (zj : (x j).2 = Z ∨ (x j).2 = Z - 5 / 2)
    (hT : Turn col x i ρ z) : z = x i := by
  rcases SevenSeenService.foll_look h hW hH hi hT with h3 | home | ⟨β', p', hp', ob, Ξ, q, q1, q2, hs, -⟩
  · exact h3
  · rcases look_pat h ho hi hT home with h3 | ⟨a', X, -, P, -⟩
    · exact h3
    · exact (flatDeep_pat hκ P ki fk zk ai fa ra za ji fj rj zj).elim
  · exfalso
    obtain ⟨p0, -⟩ := sig_inside (nz _ _ hp') hp'.1 h hi ob q1 q2 hs
    obtain rfl := own_unique hp'.1 hp.1 (h.onCol hi) ob oi
    obtain rfl := h.lead_one hp' hp
    linarith

/-! ## 3. A level team with both leaders at their ends -/

/-- **All followers on `Z` and both leaders at their ends** is an orderly state under `Z`, at rest. -/
theorem flatDeep_start (h : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (all : ∀ j, Foll n (x j).1 → (x j).2 = Z) (ends : ∀ β p, Leads x β p → x p = (β, Z))
    (two : ∃ f f', Foll n (x f).1 ∧ Foll n (x f').1 ∧ col f ≠ col f') : Service.InOrder col x x Z := by
  have own : ∀ {β p}, Leads x β p → ∃ f, Foll n (x f).1 ∧ Own β (x f).1 := fun {β p} hp => by
    obtain ⟨f, -, -, -, -, hf, -⟩ := SevenLastBadInside.others_of h ho n8 hp.1 p
    exact ⟨f, hf⟩
  refine ⟨.inl ⟨⟨two, fun f hf => ⟨rfl, .inl ⟨rfl, .inl (all f hf)⟩⟩, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp _ _ => ?_⟩
  · obtain ⟨f, ff, fo⟩ := own hp
    exact ⟨f, ff, fo, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact ends β p hp, by rw [onWay_zero]; exact ends β p hp, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨f, ff, fo⟩ := own hp
    have := ordAt_ray (col := col) (Ξ := Z) h hp.1 ff fo le_rfl zero_le_one fun h => absurd h (lt_irrefl _)
    rw [onWay_zero] at this
    rw [ends β p hp]; exact ⟨this, this⟩
  · rw [ends β p hp]; exact Service.row_card_le _ _

/-- In an orderly state no follower and no target of one is above the level. -/
theorem flatDeep_top (hC : Service.InOrder col x y Z) (hf : Foll n (x j).1) : (x j).2 ≤ Z ∧ (y j).2 ≤ Z := by
  have hr := rowOf_le col Z j
  rcases hC.1 with ⟨hS, -⟩ | hF
  · rcases (hS.foll j hf).2 with ⟨h1, h2 | h2⟩ | ⟨-, h2, h3, -⟩
    · rw [h1]; exact ⟨h2.le, h2.le⟩
    · rw [h1]; constructor <;> linarith
    · exact ⟨h3, h2.trans h3⟩
  · obtain ⟨-, h1, h2⟩ := hF.foll j hf
    have h1 := (abs_le.1 h1).2
    have h2 := (abs_le.1 h2).2
    unfold gap at h1 h2
    constructor <;> linarith

end static

/-! ## 4. A leader that has left the home line downwards has no good view -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n}
  {s t u T T' T₁ N J : ℕ} {H B Z : ℝ} {M F Q : Finset (Fin w.1.n)}

/-- **The colours of the followers**, a condition on the start: at most `n - 6` robots are in `F`, all followers outside `F` have the second colour; besides each robot there are a follower of each colour, and a follower in each half. -/
structure FlatCrew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (F : Finset (Fin w.1.n)) : Prop where
  card : (palette w.1.col).card = 2
  few : F.card + 6 ≤ w.1.n
  out : ∀ g, g ∉ F → Fo r α c g → (rk (palette w.1.col) (w.1.col g) : ℝ) = 2
  one : ∀ i, ∃ a, a ≠ i ∧ Fo r α c a ∧ (rk (palette w.1.col) (w.1.col a) : ℝ) = 1
  two : ∀ i, ∃ d, d ≠ i ∧ Fo r α c d ∧ (rk (palette w.1.col) (w.1.col d) : ℝ) = 2
  half : ∀ i, ∃ j, j ≠ i ∧ Fo r α c j ∧ Own b (plc r α c 0 j).1
  half' : ∀ i, ∃ j, j ≠ i ∧ Fo r α c j ∧ Own b' (plc r α c 0 j).1

theorem FlatCrew.symm (K : FlatCrew r α c b b' F) : FlatCrew r α c b' b F := ⟨K.card, K.few, K.out, K.one, K.two, K.half', K.half⟩

/-- A follower is not a leader. -/
theorem flatDeep_ne (D : Duo r α c e b b' l l') (hj : Fo r α c j) : j ≠ l ∧ j ≠ l' :=
  ⟨fun h => hj b (D.lead 0).1 (h ▸ (D.lead 0).2), fun h => hj b' (D.lead' 0).1 (h ▸ (D.lead' 0).2)⟩

/-- **The leader `l'` has left the home line to `Z` downwards**, place and target, while all followers of its half rest on `Z`; besides each robot a follower of the second colour rests on `Z` or on its row; no follower is above `Z` or `3` below it. -/
structure FlatGone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  half : ∀ j, Fo r α c j → Own b' (plc r α c 0 j).1 → (plc r α c t j).2 = Z ∧ tgt r α c t j = plc r α c t j
  mark : ∀ i, ∃ k, k ≠ i ∧ Fo r α c k ∧ (rk (palette w.1.col) (w.1.col k) : ℝ) = 2 ∧ tgt r α c t k = plc r α c t k ∧ ((plc r α c t k).2 = Z ∨ (plc r α c t k).2 = Z - 5 / 2)
  band : ∀ j, Fo r α c j → (Z - 3 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ Z) ∧ Z - 3 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ Z
  lead : FlatBelow b' Z (plc r α c t l') ∧ FlatBelow b' Z (tgt r α c t l')

theorem FlatGone.no_home (G : FlatGone r α c b' l' Z t) (D : Duo r α c e b b' l l') (K : FlatCrew r α c b b' F) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, h1, h2, -⟩
  obtain ⟨k, -, k1, k2⟩ := K.half' l'
  obtain rfl : Z = X := (G.half k k1 k2).1.symm.trans (h1 k (D.inner t k1))
  exact flatDeep_line (h2 b' l' (D.lead' t)) G.lead.1

theorem FlatGone.blind (G : FlatGone r α c b' l' Z t) (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (K : FlatCrew r α c b b' F) : ¬ Snd w.1.col (plc r α c t) l' := by
  intro hS
  have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l' hS
  have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l' hS
  have h := SevenLastMono.team_in D z z'
  have o := le_antisymm z' G.lead.1.1.1
  obtain ⟨k, -, k1, k2⟩ := K.half' l'
  obtain ⟨a, -, a1, a2⟩ := K.one l'
  obtain ⟨j, -, j1, j2, -, j3⟩ := G.mark l'
  have fk := (D.inner t k1).foll
  obtain ⟨c', hc, X, hI | hF⟩ := snd_shown hS
  · have hc' : ∀ j, Foll w.1.n (plc r α c t j).1 → c' j = w.1.col j := fun j hj => hc j fun e' => h.not_foll (D.lead' t) (e' ▸ hj)
    exact flatDeep_service h (fun j hj => by rw [hc' j hj]; exact mem_palette _ _) (D.lead' t) D.b0' o G.lead.1 fk (hc' k fk) (G.half k k1 k2).1 hI
  · exact flatDeep_pat hκ (pat_of_final (V := fun j => j ≠ l') hF fun j hj => hc j hj) (flatDeep_ne D k1).2 fk (G.half k k1 k2).1 (flatDeep_ne D a1).2 (D.inner t a1).foll a2 (G.band a a1).1.2
      (flatDeep_ne D j1).2 (D.inner t j1).foll j2 j3

/-- **A bad look of a leader below the home line** gives a target below it, if some follower is on `Z`. -/
theorem flatDeep_fall (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ X, HomeX (plc r α c t) X) (hS : ¬ Snd w.1.col (plc r α c t) l') (hk : Fo r α c k)
    (zk : (plc r α c t k).2 = Z) (B : FlatBelow b' Z (plc r α c t l')) : FlatBelow b' Z (tgt r α c (t + 1) l') := by
  have D := O.duo
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  obtain ⟨⟨B1, B2⟩, B3⟩ := B
  rcases le_or_gt (offs b' (plc r α c t l').1) (2 / 5) with h | h
  · rw [min_eq_right h] at m1
    exact ⟨⟨B1.trans m1, by linarith⟩, m2.trans B3⟩
  rw [min_eq_left h.le] at m1
  refine ⟨⟨by linarith, ?_⟩, m2.trans B3⟩
  obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, e1, e2, C⟩ := SevenLastSixBelow.look_dest D.n5 (D.lead' t) D.b0' (D.look hl).2.2 hH (O.no_wait ht) hS
  have w1 := hW k (D.inner t hk)
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases C with ⟨ho, -⟩ | ⟨h2, -⟩ | ⟨ho, -⟩ | h2 | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
  · linarith
  · rw [e1, h2, sub_self, mul_zero, add_zero]; linarith
  · linarith
  · linarith
  · have : 2 / 5 < offs b' (tgt r α c (t + 1) l').1 := by rw [e1, h2]; exact mix_gt b0 b1 h (by norm_num)
    linarith
  · rw [e1, h2, sub_self, mul_zero, add_zero]; linarith

/-- **One event** after the leader has left. -/
theorem FlatGone.next (G : FlatGone r α c b' l' Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hκ : (palette w.1.col).card = 2) (K : FlatCrew r α c b b' F) :
    FlatGone r α c b' l' Z (t + 1) ∧ ∀ j, Fo r α c j → tgt r α c (t + 1) j = tgt r α c t j := by
  have D := O.duo
  have hH := G.no_home D K
  obtain ⟨k₀, -, k1, k2⟩ := K.half' l'
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have still : ∀ j, Fo r α c j → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
      by_cases h : j = i
      swap
      · exact tgt_keep D hi h
      subst h
      rw [idle]
      rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
      · exact SevenLastMono.out_stay O ht (D.inner t hj) hT (D.lead t) z
      rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
      · exact SevenLastMono.out_stay O ht (D.inner t hj) hT (D.lead' t) z'
      obtain ⟨k, ki, k1, k2⟩ := K.half' j
      obtain ⟨a, ai, a1, a2⟩ := K.one j
      obtain ⟨d, di, d1, d2, -, d3⟩ := G.mark j
      exact flatDeep_still (SevenLastMono.team_in D z z') hκ (O.no_wait ht) hH (D.lead' t) D.b0' (le_antisymm z' G.lead.1.1.1) G.lead.1 (D.inner t hj).foll ki (D.inner t k1).foll (G.half k k1 k2).1
        ai (D.inner t a1).foll a2 (G.band a a1).1.2 di (D.inner t d1).foll d2 d3 hT
    refine ⟨⟨fun j hj oj => ?_, fun i => ?_, fun j hj => ?_, ?_⟩, still⟩
    · rw [still j hj, eP]; exact G.half j hj oj
    · obtain ⟨k, a1, a2, a3, a4, a5⟩ := G.mark i
      exact ⟨k, a1, a2, a3, by rw [still k a2, eP]; exact a4, by rw [eP]; exact a5⟩
    · rw [still j hj, eP]; exact G.band j hj
    · rw [eP]
      refine ⟨G.lead.1, ?_⟩
      by_cases h : l' = i
      · subst h
        exact flatDeep_fall O ht hi hH (G.blind D hκ K) k1 (G.half k₀ k1 k2).1 G.lead.1
      · rw [tgt_keep D hi h]; exact G.lead.2
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    have rest : ∀ j, tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j := fun j hj => by rw [h1 j, hj, mix_self]
    refine ⟨⟨fun j hj oj => ?_, fun i => ?_, fun j hj => ?_, ?_⟩, fun j _ => h2 j⟩
    · obtain ⟨a1, a2⟩ := G.half j hj oj
      rw [h2 j, rest j a2]; exact ⟨a1, a2⟩
    · obtain ⟨k, a1, a2, a3, a4, a5⟩ := G.mark i
      exact ⟨k, a1, a2, a3, by rw [h2 k, rest k a4]; exact a4, by rw [rest k a4]; exact a5⟩
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := G.band j hj
      rw [h2 j, h1 j]
      exact ⟨⟨mix_ge (hγ j).1 (hγ j).2 a1 a3, SevenLastInside.mix_le (hγ j).1 (hγ j).2 a2 a4⟩, a3, a4⟩
    · rw [h2 l', h1 l']
      exact ⟨flatDeep_mix D.b0' G.lead.1 G.lead.2 (hγ l').1 (hγ l').2, G.lead.2⟩

/-- **From then on the start is over in time.** -/
theorem FlatGone.ends (G : FlatGone r α c b' l' Z s) (O : Opn r α c e b b' l l' T) (hκ : (palette w.1.col).card = 2) (K : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨k, -, k1, k2⟩ := K.half' l'
  have key : ∀ τ, s ≤ τ → τ ≤ T → FlatGone r α c b' l' Z τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ hτ ih => exact fun h => ((ih (by omega)).next O (by omega) hκ K).1
  have dk : Dark r α c l' (Z - 3) Z k s T :=
    ⟨fun τ h1 h2 => (key τ h1 h2).no_home D K, fun τ h1 h2 => (key τ h1 h2).blind D hκ K, fun τ h1 h2 i hi => ((key τ h1 h2).band i (D.inner 0 hi)).1.1,
      fun τ h1 h2 => by obtain ⟨a1, a2⟩ := (key τ h1 h2).half k k1 k2; exact ⟨a1, by rw [a2]; exact a1⟩⟩
  obtain ⟨u', hu, h3⟩ := dark_over D O.frame hB hN hJ k1 dk (by
    rw [hκ]
    have h5 := G.lead.1.2
    have h7 := G.lead.2.2
    have h6 := hB.1
    push_cast
    constructor <;> linarith) hE
  exact O.opn u' hu h3

/-! ## 5. Before it leaves: a homecoming, or a service on `Z` in which its half is not served -/

/-- In an orderly state under `Z` with `l'` at its end, a follower of its half that rests on `Z` stays when it looks; `y` are the targets but for some robots of `Q` that are not followers. -/
theorem flatDeep_half {y : Fin w.1.n → ℝ × ℝ} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hκ : (palette w.1.col).card = 2) (K : FlatCrew r α c b b' F) (tm : Team (plc r α c t) w.1.col e)
    (od : Service.InOrder w.1.col (plc r α c t) y Z) (en : plc r α c t l' = (b', Z)) (half : ∀ j, Fo r α c j → Own b' (plc r α c 0 j).1 → (plc r α c t j).2 = Z) (hi : Fo r α c i)
    (oi : Own b' (plc r α c 0 i).1) (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  obtain ⟨k, ki, k1, k2⟩ := K.half' i
  obtain ⟨a, ai, a1, a2⟩ := K.one i
  obtain ⟨M, m2, hM⟩ := marks_two tm D.even od (D.lead t) (D.lead' t) D.ne F K.few
  obtain ⟨d, dM, di⟩ : ∃ d ∈ M, d ≠ i := by
    obtain ⟨d, h1, d', h2, ne⟩ := Finset.one_lt_card.1 (show 1 < M.card from m2)
    by_cases h : d = i
    · exact ⟨d', h2, fun h' => ne (h.trans h'.symm)⟩
    · exact ⟨d, h1, h⟩
  obtain ⟨d1, d2, -, d4⟩ := hM d dM
  have rd := K.out d d1 (D.inner 0 d2)
  have nz : ∀ β' q, Leads (plc r α c t) β' q → β' ≠ 0 := fun β' q hq => by
    rcases D.third hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact D.b0
    · exact D.b0'
  have hH : ¬ ∃ X, HomeX (plc r α c t) X := by
    rintro ⟨X, -, h1, β, p, hp, hne⟩
    exact hne (offs_inj (nz _ _ hp) ((le_antisymm (SevenLastLeft.order_in tm od hp (nz _ _ hp)) (h1 β p hp).1.1).trans (offs_base (nz _ _ hp)).symm))
  exact flatDeep_rest tm D.even hκ (O.no_wait ht) hH (D.lead' t) (by rw [en]; exact offs_base D.b0') nz (D.inner t hi).foll (by rw [D.column t hi]; exact oi) ki (D.inner t k1).foll (half k k1 k2)
    ai (D.inner t a1).foll a2 (flatDeep_top od (D.inner t a1).foll).1 di d2.foll rd (d4.imp id fun h => by rw [h, row_val, rd]; ring) (D.look hl).2.2

/-- **The first move of `l'`** from an orderly state under `Z`, with its end for its target, leads to `FlatGone`. -/
theorem flatDeep_go {y : Fin w.1.n → ℝ × ℝ} (D : Duo r α c e b b' l l') (K : FlatCrew r α c b b' F) (tm : Team (plc r α c t) w.1.col e)
    (od : Service.InOrder w.1.col (plc r α c t) y Z) (hy : ∀ j, Fo r α c j → y j = tgt r α c t j) (en : plc r α c t l' = (b', Z)) (be : FlatBelow b' Z (tgt r α c t l'))
    (half : ∀ j, Fo r α c j → Own b' (plc r α c 0 j).1 → (plc r α c t j).2 = Z ∧ tgt r α c t j = plc r α c t j) (hl : ¬ ∃ i, r.Looks t i) (mv : plc r α c (t + 1) l' ≠ plc r α c t l') :
    FlatGone r α c b' l' Z (t + 1) := by
  obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
  have rest : ∀ j, tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j := fun j hj => by rw [h1 j, hj, mix_self]
  refine ⟨fun j hj oj => ?_, fun i => ?_, fun j hj => ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := half j hj oj
    rw [h2 j, rest j a2]; exact ⟨a1, a2⟩
  · obtain ⟨M, m2, hM⟩ := marks_two tm D.even od (D.lead t) (D.lead' t) D.ne F K.few
    obtain ⟨d, dM, di⟩ : ∃ d ∈ M, d ≠ i := by
      obtain ⟨d, h1, d', h2, ne⟩ := Finset.one_lt_card.1 (show 1 < M.card from m2)
      by_cases h : d = i
      · exact ⟨d', h2, fun h' => ne (h.trans h'.symm)⟩
      · exact ⟨d, h1, h⟩
    obtain ⟨d1, d2, d3, d4⟩ := hM d dM
    have fd : Fo r α c d := D.inner 0 d2
    have rd := K.out d d1 fd
    rw [hy d fd] at d3
    exact ⟨d, di, fd, rd, by rw [h2 d, rest d d3]; exact d3, by rw [rest d d3]; exact d4.imp id fun h => by rw [h, row_val, rd]; ring⟩
  · have a1 := floor_of_order od (D.inner t hj).foll
    have a2 := flatDeep_top od (D.inner t hj).foll
    rw [hy j hj, row_val] at a1
    rw [hy j hj] at a2
    have a3 : Z - 3 ≤ (plc r α c t j).2 ∧ Z - 3 ≤ (tgt r α c t j).2 := by
      have : (rk (palette w.1.col) (w.1.col j) : ℝ) ≤ 2 := by
        by_cases h : j ∈ F
        · have h3 := rk_le (palette w.1.col) (w.1.col j)
          have h4 := K.card
          rw [h4] at h3; exact_mod_cast h3
        · exact (K.out j h hj).le
      constructor <;> linarith [a1.1, a1.2]
    rw [h2 j, h1 j]
    exact ⟨⟨mix_ge (hγ j).1 (hγ j).2 a3.1 a3.2, SevenLastInside.mix_le (hγ j).1 (hγ j).2 a2.1 a2.2⟩, a3.2, a2.2⟩
  · rw [h2 l']
    refine ⟨?_, be⟩
    have L : SevenMixed.Line b' Z (plc r α c t l') := by
      have o := offs_base D.b0'
      rw [en]
      exact ⟨by simp only [o]; norm_num, by simp only [o]; ring⟩
    rcases flatDeep_leave D.b0' L be (hγ l').1 (hγ l').2 with h | h
    · exact absurd ((h1 l').trans h) mv
    · rwa [h1 l']

/-- At a homecoming a follower that looks stays.  A short copy of `SevenLastHomeOutRising.home_stay`, which is not imported here. -/
theorem flatDeep_stay {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i : Fin n} {ρ X : ℝ} {z : ℝ × ℝ} (hi : Inner n (x i).1) (hT : Turn col x i ρ z) (hH : HomeX x X) : z = x i := by
  obtain ⟨S, σ, β, s, -, hS, hs, -, -, hz, -⟩ := hT
  rcases hs with ⟨-, -, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨hno, -⟩
  · rw [hz, ht]; exact SevenSpan.way_self (x i) β
  · exact absurd hi hu
  · exact absurd ⟨X - (x i).2, (SevenOver.homeAt_iff (SevenSpan.pts_iff hS)).2 (by rwa [sub_add_cancel])⟩ hno

/-- A state in order is over.  A short copy of `SevenLastHomeInNearCalm.calm_over`, which is not imported here. -/
theorem flatDeep_clean {X : ℝ} (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (od : Service.InOrder w.1.col (plc r α c t) (tgt r α c t) X) : Over r α c t :=
  .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β q hq =>
    ((Five.orderly_sound tm od.1).1 β hq.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) hq.2).1, X, od⟩)

/-- **A homecoming to `Z`** in which the leader `l'` has a target below the home line; the other leader goes home or has such a target too. -/
structure FlatHomely (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → (plc r α c t j).2 = Z ∧ tgt r α c t j = plc r α c t j
  lead : SevenMixed.Line b Z (plc r α c t l) ∧ ((SevenMixed.Line b Z (tgt r α c t l) ∧ offs b (tgt r α c t l).1 ≤ offs b (plc r α c t l).1) ∨ FlatBelow b Z (tgt r α c t l))
  lead' : SevenMixed.Line b' Z (plc r α c t l') ∧ FlatBelow b' Z (tgt r α c t l')

/-- **A service on `Z` in order, but for the leaders of `Q`**: these are at their ends with targets below the home line, and their halves rest on `Z`.  `l'` is one of them. -/
structure FlatServing (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (Z : ℝ) (Q : Finset (Fin w.1.n)) (t : ℕ) : Prop where
  tm : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (hold Q (plc r α c t) (tgt r α c t)) Z
  has : l' ∈ Q
  only : ∀ q ∈ Q, q = l ∨ q = l'
  lead : l ∈ Q → (plc r α c t l = (b, Z) ∧ FlatBelow b Z (tgt r α c t l)) ∧ ∀ j, Fo r α c j → Own b (plc r α c 0 j).1 → (plc r α c t j).2 = Z ∧ tgt r α c t j = plc r α c t j
  lead' : (plc r α c t l' = (b', Z) ∧ FlatBelow b' Z (tgt r α c t l')) ∧ ∀ j, Fo r α c j → Own b' (plc r α c 0 j).1 → (plc r α c t j).2 = Z ∧ tgt r α c t j = plc r α c t j

theorem flatDeep_out {q : Fin w.1.n} (D : Duo r α c e b b' l l') (only : ∀ q ∈ Q, q = l ∨ q = l') (hj : Fo r α c q) : q ∉ Q := fun h =>
  (only q h).elim (flatDeep_ne D hj).1 (flatDeep_ne D hj).2

/-- Every robot is a follower or one of the two leaders. -/
theorem flatDeep_kinds (D : Duo r α c e b b' l l') (j : Fin w.1.n) : Fo r α c j ∨ j = l ∨ j = l' := by
  by_cases h : Fo r α c j
  · exact .inl h
  · unfold Fo Inner at h
    push Not at h
    obtain ⟨β, h1, h2⟩ := h
    exact .inr ((D.third (t := 0) ⟨h1, h2⟩).imp (fun h => h.2) fun h => h.2)

/-- At the end of its home line a leader is at `(b, Z)`. -/
theorem flatDeep_end {z : ℝ × ℝ} (hb : b ≠ 0) (L : SevenMixed.Line b Z z) (h : z.1 = b) : z = (b, Z) :=
  Prod.ext h (by have := L.2; rw [h, offs_base hb] at this; show z.2 = Z; linarith)

/-- **When both leaders are at their ends the homecoming is a service on `Z`.** -/
theorem FlatHomely.serving (S : FlatHomely r α c b b' l l' Z t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (K : FlatCrew r α c b b' F) (h : (plc r α c t l).1 = b) (h' : (plc r α c t l').1 = b') :
    ∃ Q, FlatServing r α c e b b' l l' Z Q t := by
  have E := flatDeep_end D.b0 S.lead.1 h
  have E' := flatDeep_end D.b0' S.lead'.1 h'
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [h, offs_base D.b0]) (by rw [h', offs_base D.b0'])
  have od : Service.InOrder w.1.col (plc r α c t) (plc r α c t) Z := by
    refine flatDeep_start tm D.even n8 (fun j hj => (S.foll j (D.inner 0 (inner_of tm hj))).1) (fun β p hp => ?_) ?_
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact E
      · exact E'
    · obtain ⟨a, -, a1, a2⟩ := K.one l
      obtain ⟨d, -, d1, d2⟩ := K.two l
      exact ⟨a, d, (D.inner t a1).foll, (D.inner t d1).foll, fun h => by rw [h, d2] at a2; norm_num at a2⟩
  have key : ∀ Q : Finset (Fin w.1.n), l' ∈ Q → (l ∈ Q ∨ tgt r α c t l = plc r α c t l) → hold Q (plc r α c t) (tgt r α c t) = plc r α c t := fun Q h1 h2 => by
    funext j
    by_cases hj : j ∈ Q
    · exact hold_in hj
    rw [hold_out hj]
    rcases flatDeep_kinds D j with h3 | rfl | rfl
    · exact (S.foll j h3).2
    · exact h2.resolve_left hj
    · exact absurd h1 hj
  rcases S.lead.2 with ⟨h1, h2⟩ | h1
  · have e1 : tgt r α c t l = plc r α c t l := by
      rw [E] at h2 ⊢
      refine flatDeep_end D.b0 h1 (offs_inj D.b0 ((le_antisymm ?_ h1.1.1).trans (offs_base D.b0).symm))
      exact h2.trans (offs_base D.b0).le
    have ne : l ≠ l' := fun e' => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (e' ▸ (D.lead' t).2))
    exact ⟨{l'}, tm, by rw [key _ (Finset.mem_singleton_self _) (.inr e1)]; exact od, Finset.mem_singleton_self _, fun q hq => .inr (Finset.mem_singleton.1 hq),
      fun hm => absurd (Finset.mem_singleton.1 hm) ne, ⟨E', S.lead'.2⟩, fun j hj _ => S.foll j hj⟩
  · have m1 : l ∈ ({l, l'} : Finset (Fin w.1.n)) := by simp
    have m2 : l' ∈ ({l, l'} : Finset (Fin w.1.n)) := by simp
    exact ⟨{l, l'}, tm, by rw [key _ m2 (.inl m1)]; exact od, m2, fun q hq => by simpa using hq,
      fun _ => ⟨⟨E, h1⟩, fun j hj _ => S.foll j hj⟩, ⟨E', S.lead'.2⟩, fun j hj _ => S.foll j hj⟩

/-- **One event of the service**: it goes on, or a leader of `Q` has left. -/
theorem FlatServing.next (S : FlatServing r α c e b b' l l' Z Q t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hκ : (palette w.1.col).card = 2) (K : FlatCrew r α c b b' F) :
    FlatServing r α c e b b' l l' Z Q (t + 1) ∨ FlatGone r α c b' l' Z (t + 1) ∨ FlatGone r α c b l Z (t + 1) := by
  have D := O.duo
  have hy : ∀ j, Fo r α c j → hold Q (plc r α c t) (tgt r α c t) j = tgt r α c t j := fun j hj => hold_out (flatDeep_out D S.only hj)
  have away : ∀ {β : ℝ} {p : Fin w.1.n}, β ≠ 0 → plc r α c t p = (β, Z) → FlatBelow β Z (tgt r α c t p) → tgt r α c t p ≠ plc r α c t p := fun hβ h1 h2 h3 => by
    rw [h3, h1] at h2
    have o := h2.1.2
    simp only [offs_base hβ] at o; linarith
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have n' : l' ≠ i := fun h => away D.b0' S.lead'.1.1 S.lead'.1.2 (h ▸ idle)
    have nl : l ∈ Q → l ≠ i := fun hm h => away D.b0 (S.lead hm).1.1 (S.lead hm).1.2 (h ▸ idle)
    have hi' : i ∉ Q := fun hm => (S.only i hm).elim (fun h => nl (h ▸ hm) h.symm) fun h => n' h.symm
    left
    refine ⟨by rw [eP]; exact S.tm, ?_, S.has, S.only, fun hm => ⟨⟨by rw [eP]; exact (S.lead hm).1.1, by rw [tgt_keep D hi (nl hm)]; exact (S.lead hm).1.2⟩, fun j hj oj => ?_⟩,
      ⟨by rw [eP]; exact S.lead'.1.1, by rw [tgt_keep D hi n']; exact S.lead'.1.2⟩, fun j hj oj => ?_⟩
    · have h1 := order_look S.tm S.order (i := i) (by rw [hold_out hi']; exact idle) hT
      have h2 : hold Q (plc r α c t) (tgt r α c (t + 1)) = Function.update (hold Q (plc r α c t) (tgt r α c t)) i (tgt r α c (t + 1) i) := by
        funext j
        by_cases hj : j = i
        · rw [hj, Function.update_self, hold_out hi']
        · rw [Function.update_of_ne hj]
          by_cases hf : j ∈ Q
          · rw [hold_in hf, hold_in hf]
          · rw [hold_out hf, hold_out hf, tgt_keep D hi hj]
      rw [eP, h2]
      exact h1
    · have H1 := (S.lead hm).2
      rw [eP]
      refine ⟨(H1 j hj oj).1, ?_⟩
      by_cases h : j = i
      · subst h
        exact flatDeep_half O.symm ht hκ K.symm S.tm S.order (S.lead hm).1.1 (fun j hj oj => (H1 j hj oj).1) hj oj hi
      · rw [tgt_keep D hi h]; exact (H1 j hj oj).2
    · have H1 := S.lead'.2
      rw [eP]
      refine ⟨(H1 j hj oj).1, ?_⟩
      by_cases h : j = i
      · subst h
        exact flatDeep_half O ht hκ K S.tm S.order S.lead'.1.1 (fun j hj oj => (H1 j hj oj).1) hj oj hi
      · rw [tgt_keep D hi h]; exact (H1 j hj oj).2
  · by_cases m' : plc r α c (t + 1) l' = plc r α c t l'
    swap
    · exact .inr (.inl (flatDeep_go D K S.tm S.order hy S.lead'.1.1 S.lead'.1.2 S.lead'.2 hl m'))
    by_cases m : l ∈ Q → plc r α c (t + 1) l = plc r α c t l
    swap
    · push Not at m
      obtain ⟨hm, m⟩ := m
      exact .inr (.inr (flatDeep_go D.symm K.symm S.tm S.order hy (S.lead hm).1.1 (S.lead hm).1.2 (S.lead hm).2 hl m))
    left
    obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    have rest : ∀ j, tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j := fun j hj => by rw [h1 j, hj, mix_self]
    have fix : ∀ q ∈ Q, plc r α c (t + 1) q = plc r α c t q := fun q hq => (S.only q hq).elim (fun h => by subst h; exact m hq) fun h => by subst h; exact m'
    obtain ⟨tm, od⟩ := Service.inOrder_stop S.tm S.order hγ
    have ex : (fun j => partWay (plc r α c t j) (hold Q (plc r α c t) (tgt r α c t) j) (γ j)) = plc r α c (t + 1) := by
      funext j
      by_cases hj : j ∈ Q
      · rw [hold_in hj, mix_self, fix j hj]
      · rw [hold_out hj, h1 j]
    have ey : hold Q (plc r α c (t + 1)) (tgt r α c (t + 1)) = hold Q (plc r α c t) (tgt r α c t) := by
      funext j
      by_cases hj : j ∈ Q
      · rw [hold_in hj, hold_in hj, fix j hj]
      · rw [hold_out hj, hold_out hj, h2 j]
    rw [ex] at tm od
    refine ⟨tm, by rw [ey]; exact od, S.has, S.only, fun hm => ⟨⟨by rw [m hm]; exact (S.lead hm).1.1, by rw [h2 l]; exact (S.lead hm).1.2⟩, fun j hj oj => ?_⟩,
      ⟨by rw [m']; exact S.lead'.1.1, by rw [h2 l']; exact S.lead'.1.2⟩, fun j hj oj => ?_⟩
    · obtain ⟨a1, a2⟩ := (S.lead hm).2 j hj oj
      rw [h2 j, rest j a2]; exact ⟨a1, a2⟩
    · obtain ⟨a1, a2⟩ := S.lead'.2 j hj oj
      rw [h2 j, rest j a2]; exact ⟨a1, a2⟩

/-- The first move of `l'` from a homecoming leads to `FlatGone`. -/
theorem flatDeep_homely_go (S : FlatHomely r α c b b' l l' Z t) (K : FlatCrew r α c b b' F) {z : ℝ × ℝ} (foll : ∀ j, Fo r α c j → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j)
    {β : ℝ} {p : Fin w.1.n} (hz : z = plc r α c (t + 1) p) (h1 : FlatBelow β Z z) (h2 : FlatBelow β Z (tgt r α c (t + 1) p)) : FlatGone r α c β p Z (t + 1) := by
  subst hz
  have F1 : ∀ j, Fo r α c j → (plc r α c (t + 1) j).2 = Z ∧ tgt r α c (t + 1) j = plc r α c (t + 1) j := fun j hj => by
    rw [(foll j hj).1, (foll j hj).2]; exact S.foll j hj
  refine ⟨fun j hj _ => F1 j hj, fun i => ?_, fun j hj => ?_, h1, h2⟩
  · obtain ⟨d, d1, d2, d3⟩ := K.two i
    exact ⟨d, d1, d2, d3, (F1 d d2).2, .inl (F1 d d2).1⟩
  · obtain ⟨a1, a2⟩ := F1 j hj
    rw [a2, a1]
    exact ⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩

/-- **One event of the homecoming** while some leader is not at its end: it goes on, or a leader has left the home line. -/
theorem FlatHomely.next (S : FlatHomely r α c b b' l l' Z t) (D : Duo r α c e b b' l l') (K : FlatCrew r α c b b' F) (hne : ¬ ((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b')) :
    FlatHomely r α c b b' l l' Z (t + 1) ∨ FlatGone r α c b' l' Z (t + 1) ∨ FlatGone r α c b l Z (t + 1) := by
  have hH : HomeX (plc r α c t) Z := by
    refine ⟨fun j hj => (S.foll j (D.inner 0 hj)).1, fun β p hp => ?_, ?_⟩
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact S.lead.1
      · exact S.lead'.1
    · by_cases h : (plc r α c t l).1 = b
      · exact ⟨b', l', D.lead' t, fun h' => hne ⟨h, h'⟩⟩
      · exact ⟨b, l, D.lead t, h⟩
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have n' : l' ≠ i := fun h => flatDeep_line S.lead'.1 (by have := S.lead'.2; rw [h, idle] at this; rw [h]; exact this)
    left
    suffices A : (SevenMixed.Line b Z (tgt r α c (t + 1) l) ∧ offs b (tgt r α c (t + 1) l).1 ≤ offs b (plc r α c t l).1) ∨ FlatBelow b Z (tgt r α c (t + 1) l) from
      ⟨fun j hj => by
        rw [eP]
        refine ⟨(S.foll j hj).1, ?_⟩
        by_cases h : j = i
        · subst h; exact flatDeep_stay (D.inner t hj) hT hH
        · rw [tgt_keep D hi h]; exact (S.foll j hj).2, by rw [eP]; exact ⟨S.lead.1, A⟩, by rw [eP, tgt_keep D hi n']; exact S.lead'⟩
    · by_cases h : l = i
      swap
      · rw [tgt_keep D hi h]; exact S.lead.2
      subst h
      left
      obtain ⟨X, hX, σ, s0, s1, hz⟩ := SevenLastMono.home_look D.n5 (D.lead t) hH hT
      obtain ⟨a, -, a1, -⟩ := K.one l
      obtain rfl : X = Z := (hX.1 a (D.inner t a1)).symm.trans (S.foll a a1).1
      obtain ⟨⟨u1, u2⟩, u3⟩ := S.lead.1
      have o : offs b (tgt r α c (t + 1) l).1 = offs b (plc r α c t l).1 + σ * (offs b b - offs b (plc r α c t l).1) := by rw [hz]; exact offs_mix D.b0 _ _ _
      have hh : (tgt r α c (t + 1) l).2 = (plc r α c t l).2 + σ * (X - (plc r α c t l).2) := by rw [hz]; rfl
      rw [offs_base D.b0] at o
      refine ⟨⟨⟨by rw [o]; nlinarith, by rw [o]; nlinarith⟩, by rw [hh, o, u3]; ring⟩, by rw [o]; nlinarith⟩
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    have rest : ∀ j, Fo r α c j → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j := fun j hj => ⟨by rw [h1 j, (S.foll j hj).2, mix_self], h2 j⟩
    rcases flatDeep_leave D.b0' S.lead'.1 S.lead'.2 (hγ l').1 (hγ l').2 with m' | m'
    swap
    · exact .inr (.inl (flatDeep_homely_go S K rest (h1 l').symm m' (by rw [h2 l']; exact S.lead'.2)))
    have L' : SevenMixed.Line b' Z (plc r α c (t + 1) l') ∧ FlatBelow b' Z (tgt r α c (t + 1) l') := by rw [h1 l', m', h2 l']; exact S.lead'
    have F1 : ∀ j, Fo r α c j → (plc r α c (t + 1) j).2 = Z ∧ tgt r α c (t + 1) j = plc r α c (t + 1) j := fun j hj => by rw [(rest j hj).1, (rest j hj).2]; exact S.foll j hj
    rcases S.lead.2 with ⟨a1, a2⟩ | a1
    · left
      refine ⟨F1, ?_, L'⟩
      obtain ⟨⟨u1, u2⟩, u3⟩ := S.lead.1
      obtain ⟨⟨z1, z2⟩, z3⟩ := a1
      have o : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + γ l * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [h1 l]; exact offs_mix D.b0 _ _ _
      have hh : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + γ l * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [h1 l]; rfl
      have g := hγ l
      rw [h2 l]
      exact ⟨⟨⟨by rw [o]; exact mix_ge g.1 g.2 u1 z1, by rw [o]; exact SevenLastInside.mix_le g.1 g.2 u2 z2⟩, by rw [hh, o, u3, z3]; ring⟩, .inl ⟨⟨⟨z1, z2⟩, z3⟩, by rw [o]; exact mix_ge g.1 g.2 a2 le_rfl⟩⟩
    · rcases flatDeep_leave D.b0 S.lead.1 a1 (hγ l).1 (hγ l).2 with m | m
      · exact .inl ⟨F1, by rw [h1 l, m, h2 l]; exact S.lead, L'⟩
      · exact .inr (.inr (flatDeep_homely_go S K rest (h1 l).symm m (by rw [h2 l]; exact a1)))

/-- **From such a homecoming the start is over in time.** -/
theorem FlatHomely.ends (S : FlatHomely r α c b b' l l' Z u) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (K : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T) : False := by
  have D := O.duo
  unfold halfWrongEpochs at hE
  obtain ⟨T₂, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ T₂ := h1
  have h2 := epochs_le E₂
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l'
  have idle : tgt r α c v l' = plc r α c v l' := v5.trans v4.symm
  have key : ∀ τ, u ≤ τ → τ < s₁ → FlatHomely r α c b b' l l' Z τ ∨ ∃ Q, FlatServing r α c e b b' l l' Z Q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ τ hτ ih =>
      intro h
      have gone : FlatGone r α c b' l' Z (τ + 1) ∨ FlatGone r α c b l Z (τ + 1) → False := fun hG => hG.elim
        (fun G => G.ends O hκ K hB hN hJ (epochs_earlier (by omega) E₂)) fun G => G.ends O.symm hκ K.symm hB.symm hN hJ (epochs_earlier (by omega) E₂)
      have serve : ∀ {Q}, FlatServing r α c e b b' l l' Z Q τ → ∃ Q, FlatServing r α c e b b' l l' Z Q (τ + 1) := fun {Q} S' =>
        ⟨Q, (S'.next O (by omega) hκ K).resolve_right gone⟩
      rcases ih (by omega) with S' | ⟨Q, S'⟩
      · by_cases hne : (plc r α c τ l).1 = b ∧ (plc r α c τ l').1 = b'
        · obtain ⟨Q, S''⟩ := S'.serving D n8 K hne.1 hne.2
          exact .inr (serve S'')
        · exact .inl ((S'.next D K hne).resolve_right gone)
      · exact .inr (serve S')
  rcases key v v1 v2 with S' | ⟨Q, S'⟩
  · exact flatDeep_line S'.lead'.1 (idle ▸ S'.lead'.2)
  · have L := S'.lead'.1.2
    rw [idle, S'.lead'.1.1] at L
    have o := L.1.2
    simp only [offs_base D.b0'] at o; linarith

/-- **A home line on which every follower is at its target**, and both leaders are `FlatPosed`: over in time. -/
theorem flatDeep_settled (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (K : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T)
    (L : Homeline (plc r α c u) b b' l l' H) (rest : ∀ j, Fo r α c j → tgt r α c u j = plc r α c u j) (P : FlatPosed b (H - 5 / 2) (plc r α c u l) (tgt r α c u l))
    (P' : FlatPosed b' (H - 5 / 2) (plc r α c u l') (tgt r α c u l')) : False := by
  have D := O.duo
  obtain ⟨h1, h2, h3⟩ := L
  have fo : ∀ j, Fo r α c j → (plc r α c u j).2 = H - 5 / 2 ∧ tgt r α c u j = plc r α c u j := fun j hj => ⟨h1 j (D.inner u hj), rest j hj⟩
  have low : ∀ {β : ℝ} {x : ℝ × ℝ}, SevenMixed.Line β (H - 5 / 2) x → ¬ H - 5 / 2 + 1 / 10 < x.2 := fun L h => by linarith [L.1.2, L.2]
  have A := flatDeep_aim D.b0 h2 (P.resolve_left fun h => low h2 h.1)
  have A' := flatDeep_aim D.b0' h3 (P'.resolve_left fun h => low h3 h.1)
  rcases A' with A' | A'
  swap
  · refine FlatHomely.ends (Z := H - 5 / 2) ⟨fo, ⟨h2, A.imp (fun h => ?_) id⟩, h3, A'⟩ O n8 hκ K hB hN hJ hE
    rw [h]; exact ⟨h2, le_rfl⟩
  rcases A with A | A
  swap
  · exact FlatHomely.ends (Z := H - 5 / 2) ⟨fo, ⟨h3, .inl (by rw [A']; exact ⟨h3, le_rfl⟩)⟩, h2, A⟩ O.symm n8 hκ K.symm hB.symm hN hJ hE
  -- nothing is pending
  refine O.opn u (epochs_le hE) ?_
  by_cases hne : (plc r α c u l).1 = b ∧ (plc r α c u l').1 = b'
  · have tm : Team (plc r α c u) w.1.col e := SevenLastMono.team_in D (by rw [hne.1, offs_base D.b0]) (by rw [hne.2, offs_base D.b0'])
    have ey : tgt r α c u = plc r α c u := by
      funext j
      rcases flatDeep_kinds D j with h | rfl | rfl
      · exact rest j h
      · exact A
      · exact A'
    refine flatDeep_clean (X := H - 5 / 2) D tm ?_
    rw [ey]
    refine flatDeep_start tm D.even n8 (fun j hj => h1 j (inner_of tm hj)) (fun β p hp => ?_) ?_
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact flatDeep_end D.b0 h2 hne.1
      · exact flatDeep_end D.b0' h3 hne.2
    · obtain ⟨a, -, a1, a2⟩ := K.one l
      obtain ⟨d, -, d1, d2⟩ := K.two l
      exact ⟨a, d, (D.inner u a1).foll, (D.inner u d1).foll, fun h => by rw [h, d2] at a2; norm_num at a2⟩
  · refine D.homing_over (H := H - 5 / 2) ⟨h1, fun β p hp => ?_, ?_⟩ (fun g hg => by rw [rest g (D.inner 0 hg)]; exact h1 g hg) ⟨by rw [A]; exact h2, by rw [A]⟩ A'
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2
      · exact h3
    · by_cases h : (plc r α c u l).1 = b
      · exact ⟨b', l', D.lead' u, fun h' => hne ⟨h, h'⟩⟩
      · exact ⟨b, l, D.lead u, h⟩

/-! ## 6. From the fall to the home line -/

/-- **One event after the fall keeps both leaders `FlatPosed`**, outside a `Homeline`. -/
theorem flatDeep_step (S : Slid w.1.col e (plc r α c t) (tgt r α c t) b b' l l' f F M H) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hκ : (palette w.1.col).card = 2)
    (hN : ¬ Homeline (plc r α c t) b b' l l' H) (rf : (rk (palette w.1.col) (w.1.col f) : ℝ) = 1) (r' : (rk (palette w.1.col) (w.1.col l') : ℝ) = 2)
    (P : FlatPosed b (H - 5 / 2) (plc r α c t l) (tgt r α c t l)) (P' : FlatPosed b' (H - 5 / 2) (plc r α c t l') (tgt r α c t l')) :
    FlatPosed b (H - 5 / 2) (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∧ FlatPosed b' (H - 5 / 2) (plc r α c (t + 1) l') (tgt r α c (t + 1) l') := by
  have D := O.duo
  have hH := flat_home S hκ hN
  have team : ∀ {q}, Snd w.1.col (plc r α c t) q → Team (plc r α c t) w.1.col e := fun {q} hS =>
    SevenLastMono.team_in D (not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 q hS) (not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' q hS)
  constructor
  · rcases D.one t l with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, -, eP, hT⟩
    · rw [h1, h2]; exact P.mix D.b0 g0 g1
    rw [eP]
    by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨h1, h2⟩ := flatDeep_good S (team hS) D.even hκ hN (O.no_wait ht) rf r' hS (D.look hl).2.2
      rcases h2 with h2 | h2
      · rw [h2]; exact .inr ⟨min_le_right _ _, le_rfl⟩
      · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr (D.symm.bad_mono hl ⟨hH, hS⟩)
  · rcases D.one t l' with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, -, eP, hT⟩
    · rw [h1, h2]; exact P'.mix D.b0' g0 g1
    rw [eP]
    exact .inr (D.bad_mono hl ⟨hH, fun hS => flat_blind S (team hS) D.even hκ hN hS⟩)

/-- Epochs from a `Strayed` state to the end of the start, or to a `Homeline` with a pending follower. -/
def flatDeepEpochs (J N : ℕ) : ℕ := halfWrongEpochs J N + halfWrongEpochs J N

/-- **What is left**: at some time up to `T` the state is `Flat` with both leaders on the home line, some follower is not at its target, and every robot of `F` but one, `f`, still has its old target. -/
def FlatPending (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) (H : ℝ) (s T : ℕ) : Prop :=
  ∃ u, s ≤ u ∧ u ≤ T ∧ (SevenLastHomeOutHalfWrongEight.Flat r α c F H u ∧ Homeline (plc r α c u) b b' l l' H) ∧ (∃ j, Fo r α c j ∧ tgt r α c u j ≠ plc r α c u j) ∧
    ∃ f ∈ F, ∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c s g

theorem FlatPending.symm (h : FlatPending r α c b b' l l' F H s T) : FlatPending r α c b' b l' l F H s T := by
  obtain ⟨u, h1, h2, ⟨h3, h4⟩, h5⟩ := h
  exact ⟨u, h1, h2, ⟨h3, h4.symm⟩, h5⟩

/-- **A `Strayed` state at a `HalfAway`**, two colours, whatever the depths of the old targets are: over in time, or `FlatPending`. -/
theorem over_or_flatPending (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (A : HalfAway r α c b b' l l' H s) (L : Strayed r α c e b b' l l' F H s) (hE : r.EpochsBetween (flatDeepEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ FlatPending r α c b b' l l' F H s T := by
  unfold flatDeepEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have l2 := epochs_le hE₂
  have early : (∃ u ≤ T₁, Over r α c u) → ∃ u ≤ T, Over r α c u := fun ⟨u, h1, h2⟩ => ⟨u, h1.trans l2, h2⟩
  by_cases hK : Kin r α c F
  · exact .inl (early (over_of_sole D hκ hF hB hN hJ A L (.inl hK) hE₁))
  by_cases hS : Sole r α c l l' F
  · exact .inl (early (over_of_sole D hκ hF hB hN hJ A L (.inr hS) hE₁))
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hO, hP⟩ := hno
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have O₁ : Opn r α c e b b' l l' T₁ := ⟨D, hF, fun u h => hO u (h.trans l2)⟩
  obtain ⟨⟨a₁, a1, a₂, a2, a3, ra₁, ra₂⟩, out, rl, rl'⟩ := flat_colours D hκ hK hS
  have n8 : 8 ≤ w.1.n := by
    have h1 : 1 < F.card := Finset.one_lt_card.2 ⟨a₁, a1, a₂, a2, a3⟩
    have := L.few
    omega
  have one : ∀ g ∈ F, (rk (palette w.1.col) (w.1.col g) : ℝ) = 1 := fun g hg => (flatRest_first D hκ L hK hS (L.lone g hg).ff).1 hg
  have K : FlatCrew r α c b b' F := by
    have halves : ∀ {β}, Base w.1.n β → ∀ i, ∃ j, j ≠ i ∧ Fo r α c j ∧ Own β (plc r α c 0 j).1 := fun hb i => by
      obtain ⟨j, -, -, ji, -, ⟨jf, jo⟩, -⟩ := SevenLastBadInside.others_of L.tm D.even n8 hb i
      have hj := D.inner 0 (inner_of L.tm jf)
      exact ⟨j, ji, hj, by rwa [D.column s hj] at jo⟩
    refine ⟨hκ, L.few, out, fun i => ?_, fun i => ?_, halves (D.lead 0).1, halves (D.lead' 0).1⟩
    · by_cases h : a₁ = i
      · exact ⟨a₂, fun h' => a3 (h.trans h'.symm), (L.lone _ a2).ff, ra₂⟩
      · exact ⟨a₁, h, (L.lone _ a1).ff, ra₁⟩
    · obtain ⟨M, m2, hM⟩ := marks_two L.tm D.even L.order (D.lead s) (D.lead' s) D.ne F L.few
      obtain ⟨d, h1, d', h2, ne⟩ := Finset.one_lt_card.1 (show 1 < M.card from m2)
      by_cases h : d = i
      · exact ⟨d', fun h' => ne (h.trans h'.symm), D.inner 0 (hM d' h2).2.1, out d' (hM d' h2).1 (D.inner 0 (hM d' h2).2.1)⟩
      · exact ⟨d, h, D.inner 0 (hM d h1).2.1, out d (hM d h1).1 (D.inner 0 (hM d h1).2.1)⟩
  have hE' := hE₁
  unfold halfWrongEpochs at hE'
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE'
  have h1 : s₁ ≤ u := h1
  have h2 := epochs_le E₂
  obtain ⟨t, t1, t2, L', same, f, M, S⟩ := flat_enter (fun τ => ∀ g ∈ F, tgt r α c τ g = tgt r α c s g) L D E (fun _ _ => rfl) fun τ _ L' h g hg => (flatRest_hold L' D hg).trans (h g hg)
  have hE₃ : r.EpochsBetween (darkEpochs J N) (t + 1) T₁ := epochs_earlier (by omega) E₂
  have aim : ∀ g ∈ F, tgt r α c (t + 1) g = tgt r α c s g := fun g hg => (flatRest_hold L' D hg).trans (same g hg)
  -- one half
  have half : ∀ {b₁ b₂ : ℝ} {l₁ l₂ : Fin w.1.n}, Opn r α c e b₁ b₂ l₁ l₂ T → Opn r α c e b₁ b₂ l₁ l₂ T₁ → Low r α c B l₁ l₂ → FlatCrew r α c b₁ b₂ F →
      (rk (palette w.1.col) (w.1.col l₁) : ℝ) = 2 → (rk (palette w.1.col) (w.1.col l₂) : ℝ) = 2 → ¬ FlatPending r α c b₁ b₂ l₁ l₂ F H s T →
      Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b₁ b₂ l₁ l₂ f F M H → False := by
    intro b₁ b₂ l₁ l₂ O₂ O₃ hB' K' r₁ r₂ hP' S'
    have D' := O₂.duo
    have fF := S'.fF
    have rf := one f fF
    -- nobody looks at `t`
    have quiet : ¬ ∃ i, r.Looks t i := by
      rintro ⟨i, hi⟩
      have h3 := S'.place
      rw [(D.look hi).2.1, (L'.lone f fF).row] at h3
      exact lt_irrefl _ h3
    obtain ⟨γ, hγ, m1, m2⟩ := move_all D quiet
    have posed : ∀ {β p}, Leads (plc r α c t) β p → β ≠ 0 → (rk (palette w.1.col) (w.1.col p) : ℝ) = 2 → FlatPosed β (H - 5 / 2) (plc r α c (t + 1) p) (tgt r α c (t + 1) p) := fun {β p} hp hβ rp => by
      obtain ⟨d, -, d1, d2⟩ := K.two p
      have h3 := flatDeep_posed L'.tm L'.order hp ⟨d, (D.inner t d1).foll, flat_hue (d2.trans rp.symm)⟩
      rw [hold_out fun hm => D.inner t (L'.lone _ hm).ff _ hp.1 hp.2] at h3
      rw [m1 p, m2 p]
      exact h3.mix hβ (hγ p).1 (hγ p).2
    have no : ∀ τ, t + 1 ≤ τ → τ ≤ T₁ → Slid w.1.col e (plc r α c τ) (tgt r α c τ) b₁ b₂ l₁ l₂ f F M H →
        ((FlatPosed b₁ (H - 5 / 2) (plc r α c τ l₁) (tgt r α c τ l₁) ∧ FlatPosed b₂ (H - 5 / 2) (plc r α c τ l₂) (tgt r α c τ l₂)) ∧ ∀ g ∈ F, g ≠ f → tgt r α c τ g = tgt r α c s g) →
        ¬ Homeline (plc r α c τ) b₁ b₂ l₁ l₂ H := fun τ h3 h4 S'' I hh => by
      by_cases rest : ∀ j, Fo r α c j → tgt r α c τ j = plc r α c τ j
      · exact flatDeep_settled O₂ n8 hκ K' hB' hN hJ (epochs_earlier h4 hE₂) hh rest I.1.1 I.1.2
      · push Not at rest
        exact hP' ⟨τ, by omega, h4.trans l2, ⟨⟨fun j hj => hh.1 j (D.inner τ hj), ⟨f, fF, rf⟩, out⟩, hh⟩, rest, f, fF, I.2⟩
    refine flat_ends (fun τ => (FlatPosed b₁ (H - 5 / 2) (plc r α c τ l₁) (tgt r α c τ l₁) ∧ FlatPosed b₂ (H - 5 / 2) (plc r α c τ l₂) (tgt r α c τ l₂)) ∧ ∀ g ∈ F, g ≠ f → tgt r α c τ g = tgt r α c s g)
      S' O₃ hκ hB' hN hJ hE₃ ⟨⟨posed (D'.lead t) D'.b0 r₁, posed (D'.lead' t) D'.b0' r₂⟩, fun g hg _ => aim g hg⟩ no fun τ h3 h4 S'' I => ?_
    have hN' := no τ h3 h4 S'' I
    exact ⟨flatDeep_step S'' O₃ h4 hκ hN' rf r₂ I.1.1 I.1.2, fun g hg ne => (flatRest_frozen S'' O₃ h4 hκ hN' (L.lone g hg).ff ne).trans (I.2 g hg ne)⟩
  rcases S with S | S
  · exact half O O₁ hB K rl rl' hP S
  · exact half O.symm O₁.symm hB.symm K.symm rl' rl (fun h => hP h.symm) S

/-- **The natural case**, all targets of `F` at `H - 5/2`: a follower that is not at its target in a `FlatPending` state is the fallen robot `f` or is not in `F`. -/
theorem FlatPending.natural (h : FlatPending r α c b b' l l' F H s T) (D : Duo r α c e b b' l l') (L : Strayed r α c e b b' l l' F H s) (nat : ∀ g ∈ F, (tgt r α c s g).2 = H - 5 / 2) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ (SevenLastHomeOutHalfWrongEight.Flat r α c F H u ∧ Homeline (plc r α c u) b b' l l' H) ∧ ∃ f ∈ F, (∀ g ∈ F, g ≠ f → tgt r α c u g = plc r α c u g) ∧
      ∃ j, Fo r α c j ∧ (j = f ∨ j ∉ F) ∧ tgt r α c u j ≠ plc r α c u j := by
  obtain ⟨u, h1, h2, h3, ⟨j, j1, j2⟩, f, fF, old⟩ := h
  have col : ∀ g, Fo r α c g → (tgt r α c u g).1 = (plc r α c u g).1 := fun g hg => by
    have hc : Settle.Cells (tgt r α c u) e := fun j => ((D.stay u).2 j).2
    rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells u) hc (D.inner u hg)), Settle.inner_at D.n5 (D.cells u) (D.inner u hg)]
  have rest : ∀ g ∈ F, Fo r α c g → g ≠ f → tgt r α c u g = plc r α c u g := fun g hg fg ne =>
    Prod.ext (col g fg) (by rw [old g hg ne, nat g hg, h3.1.1 g fg])
  refine ⟨u, h1, h2, h3, f, fF, fun g hg ne => ?_, j, j1, ?_, j2⟩
  · exact rest g hg (L.lone g hg).ff ne
  · by_cases h : j = f
    · exact .inl h
    · exact .inr fun hj => j2 (rest j hj j1 h)

/-! ## 7. A smaller residual -/

/-- **What is left of `FlatRestDeep`**: it holds at `t`, and every `Strayed` state at `t` leads to a `FlatPending` state up to `T`. -/
structure FlatDeepRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  old : FlatRestDeep r α c e b b' l l' H t
  left : ∀ F, Strayed r α c e b b' l l' F H t → FlatPending r α c b b' l l' F H t T

/-- **What `FlatDeepRest` takes out of `FlatRestDeep` is over in time**, two colours. -/
theorem over_or_flatDeepRest (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfWrong r α c b b' l l' H t) (hE : r.EpochsBetween (flatDeepEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ FlatDeepRest r α c e b b' l l' H t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have hE' := hE
  unfold flatDeepEpochs at hE'
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE'
  have h1 := epochs_le hE₂
  exact .inr ⟨(over_or_flatRestDeep D hκ hF hB hN hJ h hE₁).resolve_left fun ⟨u, h2, h3⟩ => hO ⟨u, h2.trans h1, h3⟩,
    fun F L => (over_or_flatPending D hκ hF hB hN hJ h.away L hE).resolve_left hO⟩

/-- `FlatRestStep` with `FlatDeepRest` in place of `FlatRestDeep`; the later state of `FlatDeepRest` is up to `T'`. -/
def FlatDeepStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T T' : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (FlatDeepRest r α c e b b' l l' H σ T' ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

theorem FlatDeepStep.flatRestStep {T' : ℕ} (h : FlatDeepStep r α c e b b' l l' s T T') : FlatRestStep r α c e b b' l l' s T := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp (fun h => h.old) id⟩

/-- **The residual of case B with both leaders home, two colours**: `HomeHalfWrong`, with `FlatDeepStep` for both leaders at every state up to `T₁`. -/
structure HomeFlatDeepRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T T' : ℕ) : Prop where
  old : HomeHalfWrong r α c b b' l l' t T₁ T
  rest : ∀ s ≤ T₁, FlatDeepStep r α c e b b' l l' s T T' ∧ FlatDeepStep r α c e b' b l' l s T T'

/-- **`HomeFlatDeepRest` is contained in `HomeFlatRestDeep`.** -/
theorem HomeFlatDeepRest.homeFlatRestDeep {T' : ℕ} (h : HomeFlatDeepRest r α c e b b' l l' t T₁ T T') : HomeFlatRestDeep r α c e b b' l l' t T₁ T :=
  ⟨h.old, fun s hs => ⟨(h.rest s hs).1.flatRestStep, (h.rest s hs).2.flatRestStep⟩⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, two colours: over in time, or `HomeFlatDeepRest` for one of the leaders.  The hypotheses are those of `SevenLastHomeOutFlatRest.over_or_homeFlatRestDeep`, with twice as many epochs from `T` to `T'`. -/
theorem over_or_homeFlatDeepRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE₃ : r.EpochsBetween (flatDeepEpochs J N) T T') :
    (∃ v ≤ T', Over r α c v) ∨ HomeFlatDeepRest r α c e b b' l l' t T₁ T T' ∨ HomeFlatDeepRest r α c e b' b l' l t T₁ T T' := by
  by_cases hO : ∃ v ≤ T', Over r α c v
  · exact .inl hO
  have hE' := hE₃
  unfold flatDeepEpochs at hE'
  obtain ⟨T₂, hE₄, hE₅⟩ := epochs_add _ hE'
  have h2 := epochs_le hE₅
  have step : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {s : ℕ}, Duo r α c e b b' l l' → Low r α c B l l' → FlatRestStep r α c e b b' l l' s T → FlatDeepStep r α c e b b' l l' s T T' := fun D hB h H S A => by
    obtain ⟨σ, h1, h2, h3⟩ := h H S A
    exact ⟨σ, h1, h2, h3.imp (fun h => (over_or_flatDeepRest D hκ hF hB hN hJ h.old.wrong (epochs_earlier h1 hE₃)).resolve_left hO) id⟩
  rcases (over_or_homeFlatRestDeep D n8 hκ hF hB hN hJ K st first St home home' off hE₁ hE₂ hE₄).resolve_left (fun ⟨v, h3, h4⟩ => hO ⟨v, h3.trans h2, h4⟩) with h | h
  · exact .inr (.inl ⟨h.old, fun s hs => ⟨step D hB (h.rest s hs).1, step D.symm hB.symm (h.rest s hs).2⟩⟩)
  · exact .inr (.inr ⟨h.old, fun s hs => ⟨step D.symm hB.symm (h.rest s hs).1, step D hB (h.rest s hs).2⟩⟩)

end time

end SevenLastHomeOutFlatDeep

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
