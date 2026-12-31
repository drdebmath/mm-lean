module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRind

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Crust`, case (i)

Hub task 7981, after 7945 (`SevenLastHomeOutRind.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: in case (i) of `Crust` an old target of the leader `l` that is not inside ends the start in time, if the half of `l` has a follower at rest on `H` and another one at rest on its own row under `H`; and in some cases beside three followers of its half on `H`.
**Case (i) is not closed**, and there is no number that falls: old targets of followers are left.  The new residual `Core` is a condition on one state and its event, and is contained in `Crust`.

The words of `SevenLastHomeOutRind.lean` are used.  A *homecoming* (`HomeX`), a *good view* (`Snd`: a service or a final phase), a *final view* (`SeesFinal`).  The leaders are `Apart` if they share a colour that no follower has.  *Over in time*: the run is over after the given number of epochs.  `Serves`: a leader looks from its end on `H` and reads a service that is not a
final phase.  Case (i): `l'` looks from its end `(b', H)` with the good view of a service on `H`, and the places and targets do not fit this service.  A **pair** (`Pair`) of the half of `l`: the follower `f` rests on `H`, the follower `g` rests on its own row under `H`.

## Results

1. **`pair_over`**: `n ≥ 5` even, any colours.  Beside a pair of its half, a leader `l` that is not inside, with place and target, and whose target is not exactly `(b, H)`: over in time.  Nothing is asked of `l'`, nor of the other followers and their old targets.
2. **`pair_serves`**: the same with the target exactly `(b, H)`: over in time, or at its next look `l` is at its end and reads a service on `H`, not a final phase; then every follower of its half is on `H` or on its own row.
3. **`crust_core`**: from any `Crust`, over in time, or a **`Core`** at the same time: `Crust`, and the target of `l` is none of those that end the start.  `over_or_homeCore` puts this into case B with both leaders home.
4. **`Core.pending`**: in a `Core` with a pair and `l` not inside, only case (i) is left, `l` rests exactly at its end, and an old target of a follower outside the pair is all that does not fit.

## Why

* **The pair rests on** as long as `l` is not inside (`Pair.next`).  A signal for the two comes only from `l` inside.  A final phase under `X` needs both within `1/4` of their rows under `X` (`pair_clash`): `g` gives `X` within `1/4` of `H`, and `f` gives `X` at least `5/4` above `H`.  If one of the two looks, it does not know its own colour; for `f` the same
  estimate holds.  For `g` the difference of the heights is a half-integer, so both would be off their rows by exactly `1/4`; but only one colour is off its row in a final phase (`crust_read`), and this colour does not fit the ranks.
* **No homecoming**, as the two have different heights, and **no good view of any leader** unless `l` is at `(b, H)` or inside (`Pair.view`): the only service that the pair fits is the one on `H`.
* So `l` outside stays outside; `l` on its base column below `H` stays there or lower, or goes outside (`off_ends`); `l` on its base column above `H` is more than `3/4` above `g` and goes outside at its next look (`Pair.out_over`).  `l` is blind for ever, and `SevenLastHomeOutRejoin.blind_frame` ends the run.
* **Beside three followers of its half that hold `H`** the results of earlier files are used with the leaders exchanged: `SevenLastHomeOutCrossing.past_out`, `SevenLastHomeOutHalf.low_apart`, `SevenLastHomeOutRejoin.shut_ends`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds
for `N`, `J`).  *Pair* is `P : Pair r α c b H s f g`.  *Not inside* is `h0` or `hp` (the place of `l`), and `z0` or `hz` (its target).  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeCore`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeCore` for one of the two leaders; the epochs of `over_or_homeCrust`, `+ coreEpochs` |
| `HomeCore.homeCrust`; `OutCore.outCrust`; `CoreLeft.left`; **`Core.crust`** (a field) | `h`, the smaller residual | PROVED: the residual of 7945, at the same times |
| `outCore_of`; `coreLeft_of` | Open, Eight, Low, `h : OutCrust` up to `σ`; `h : CrustLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutCore`; `CoreLeft`; `coreEpochs` |
| **`crust_core`** | `h : Crust`, Open, Eight, Low, `hE` | PROVED: `Core` at the same time; `coreEpochs` |
| **`Core.pending`** | `h : Core`, Open, `ht`, Pair, Not inside (place and target) | PROVED: 4 above, one state |
| **`Pair.only`** | Pair, `h : Rind`, Open, `ht`, Not inside (place) | PROVED: only case (i), and `l` is at its end, one state |
| **`pair_over`** | Open, Low, Pair, Not inside (place and target), `ne` (the target of `l` is not `(b, H)`), `hE` | PROVED: contradiction; `1 + goneEpochs` |
| **`pair_serves`** | Open, Low, Pair, Not inside (place), `hz` (the target of `l` is `(b, H)`), `hE` | PROVED: 2 above; `1 + goneEpochs` |
| `off_ends` | Open, Low, Pair, Not inside (place), `hz : Off` (the target is outside, or on the base column below `H`), `hE` | PROVED: contradiction; `goneEpochs` |
| `Pair.out_over` | Pair at `v`, Open, Low, `o` (`l` is on its base column), `hi` (on `H` or higher), `vl`, `hS` (it looks and has no good view), `hE` from `v + 1` on | PROVED: contradiction; `goneEpochs` |
| `pair_run` | Open, Pair, Not inside (place and target), `E` (one epoch, up to `u`), `uT : u ≤ T` | PROVED: the next look of `l` comes before `u`, with the pair at rest and the place of `l` not inside |
| **`Pair.next`**; `Pair.stays` | Pair, Open, `ht`, Not inside (place); and also `hi` (`i` is `f` or `g`), `hl` (it looks) | PROVED: the pair rests at `t + 1`; the follower stays, one event |
| **`Pair.view`**; `Pair.good` | Pair, Duo, Not inside (place), `hp : Leads`, `hS : Snd` (the leader `p` has a good view) | PROVED: `l` is at `(b, H)`, and the followers of its half are on `H` or on their rows; the first half of it, one state |
| `Pair.no_final`; `Pair.no_home` | Pair, Duo, and `hp : Leads`; Pair, Duo | PROVED: no final view of `p`; no homecoming, one state |
| `pair_clash` | `h1`, `h2` (`H` and the row of `g` under `H` are within `1/4` of the rows of `f` and `g` under `X`) | PROVED: contradiction, arithmetic |
| `Pair.low`; `Pair.ne` | Pair | PROVED: `g` is `3/2` or more below `H`; `f ≠ g` |
| **`crust_read`** | `h : Team`, `hi : Foll`, `hT : Turn` (one look), `home` (each leader is on its base column) | PROVED: a follower that does not stay has read a final phase in which only one colour is off its row, one look |
| `Off.nonneg`; `Off.ne`; `Off.mix` | `h : Off`; and `hb : b ≠ 0`; `hb`, `h1`, `h2 : Off`, `b0`, `b1` (a part of the way between 0 and 1) | PROVED: not inside; not `(b, H)`; the place on the way is `Off` too |
| `Pair`, `Off`, `Core`, `CoreLeft`, `OutCore`, `HomeCore`, `coreEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `crust_read` repeats the proof of `SevenLastFalls.look_read` with one more clause; that file is not changed.

**Not covered here.**

* **`Core`**, its cases.  Nothing is proved from it on but `pair_serves`; neither a run with it is given, nor a proof that there is none:
  * **(i) with an old target of a follower**, any colours, `Apart` or not, `l` at rest or not: **no progress and no measure**.  That case (i) comes again and again is not excluded, so **item (1) of the task is not closed**.  By hand, not proved: such a follower only goes down, so a number that falls is plausible; what is missing is the time in which the leaders are
    inside and call others, and the final views read while a follower is under way;
  * (i) with `l` not inside and its target not `(b, H)`, if its half has no pair, so that its followers at rest are all on `H`, or none of them is on `H`.  Left are: three that hold `H`, with the target of `l` above the home line (on the base column or outside), or `Below` it with leaders that are `Apart` and `l` not `Shut`; and a half that does not hold `H`;
  * (i) with `l` inside, with its place or its target (item (2) of the task): no progress;
  * (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`: left if the leaders are not `Apart` and (`l` is inside with its place or there is no pair), and if they are `Apart`, `l` `Enters` and there is no pair;
  * (iv) (the leaders are `Apart`): left if `l` is on its base column and `Enters` (item (3) of the task), and there is no pair.
* **Strictness**: `Core` is contained in `Crust`, and what is taken out is over in time; that a `Crust` that is not a `Core` occurs in a run is not proved.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 7945 as they are; later results on them are not joined here.
* Whether `OutCore` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeCore` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutCrust

/-! ## 1. One look of a follower: only one colour is off its row -/

section static

open SevenMixed (Turn)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- **What a follower `i` that moves has read, with the clause on one calling colour** (`Lone`): it takes `a` for its own colour and reads `X`; all followers are within `1/4` of their rows, and if `i` and `f` are both off their rows, then `a` is the colour of `f`.
(`SevenLastFalls.look_read` does not give the last clause.) -/
theorem crust_read (h : Team x col e) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a ∈ palette col, ∃ X, |(x i).2 - row X (rk (palette col) a)| ≤ 1 / 4 ∧
      ∀ f, f ≠ i → Foll n (x f).1 → |gap col x X f| ≤ 1 / 4 ∧ (gap col x X f ≠ 0 → (x i).2 - row X (rk (palette col) a) ≠ 0 → a = col f) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := SevenLooseHalt.inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, -⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd
  obtain ⟨⟨⟨-, hP, -⟩, hLone⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  refine .inr ⟨a, ha, X + (x i).2, by rw [← offi]; exact (hP _ own hi).1, fun f hfi hf => ⟨by rw [← offs f]; exact (hP _ (mem hfi) hf).1, fun h1 h2 => ?_⟩⟩
  rw [← offs f] at h1
  rw [← offi] at h2
  exact hLone _ own _ (mem hfi) hi hf h2 h1

end static

section time

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (Past Falsely goneEpochs)
open SevenLastHomeOutCalled (At SomeFalse OldFoll AllAt Trio Holds Beneath)
open SevenLastHomeOutMeets (Below)
open SevenLastHomeOutFoll (HalfHolds)
open SevenLastHomeOutArrived (Rising)
open SevenLastHomeOutHalfway (Lift Apart)
open SevenLastHomeOutHalf (steepMoves rowOf_sub near_final apart_symm rest_next lowEpochs)
open SevenLastHomeOutRejoin (Shut shut_ends)
open SevenLastHomeOutBlot (ripeEpochs)
open SevenLastHomeOutRipe
open SevenLastHomeOutRind

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p : Fin w.1.n}
  {s t u v σ T N J τ : ℕ} {H B X : ℝ}

/-! ## 2. A pair: one follower on `H`, one on its own row under `H` -/

/-- **A pair of the half of the base `b`**: the follower `f` rests on `H`, and the follower `g` rests on its own row under `H`. -/
structure Pair (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (t : ℕ) (f g : Fin w.1.n) : Prop where
  foll : Fo r α c f ∧ Fo r α c g
  own : Own b (plc r α c 0 f).1 ∧ Own b (plc r α c 0 g).1
  rest : At r α c H t f ∧ At r α c (rowOf w.1.col H g) t g

theorem Pair.low (P : Pair r α c b H t f g) : (plc r α c t g).2 ≤ H - 3 / 2 := by
  rw [P.rest.2.1]; exact rowOf_le _ _ _

theorem Pair.ne (P : Pair r α c b H t f g) : f ≠ g := fun h => by
  have := P.low
  rw [← h, P.rest.1.1] at this; linarith

/-- The followers have two heights: there is no homecoming. -/
theorem Pair.no_home (P : Pair r α c b H t f g) (D : Duo r α c e b b' l l') : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, hX⟩
  have h1 := hX.1 f (D.inner t P.foll.1)
  have h2 := hX.1 g (D.inner t P.foll.2)
  have h3 := P.low
  rw [P.rest.1.1] at h1
  linarith

/-- The two are not both within `1/4` of their rows under one height. -/
theorem pair_clash (h1 : |H - rowOf w.1.col X f| ≤ 1 / 4) (h2 : |rowOf w.1.col H g - rowOf w.1.col X g| ≤ 1 / 4) : False := by
  rw [rowOf_sub] at h2
  have := rowOf_le w.1.col X f
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

/-- **A follower of the pair that looks stays**, if the leader `l` of its half is not inside.  Any colours; nothing is asked of `l'`. -/
theorem Pair.stays (P : Pair r α c b H t f g) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h0 : 0 ≤ offs b (plc r α c t l).1) (hi : i = f ∨ i = g) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have fi : Fo r α c i := by rcases hi with rfl | rfl; exacts [P.foll.1, P.foll.2]
  have oi : Own b (plc r α c 0 i).1 := by rcases hi with rfl | rfl; exacts [P.own.1, P.own.2]
  have hi' := D.inner t fi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z'
  have tm := SevenLastMono.team_in D z z'
  have hb : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z h0).trans (offs_base D.b0).symm)
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (P.no_home D) hi'.foll hT with h | home | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, -⟩
  · exact h
  · refine (crust_read tm hi'.foll hT home).resolve_right ?_
    rintro ⟨a, ha, X, h1, h2⟩
    have k1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ha
    rcases hi with rfl | rfl
    · -- the one on `H` looks
      have h3 := (h2 g P.ne.symm (D.inner t P.foll.2).foll).1
      unfold gap at h3
      rw [P.rest.2.1, rowOf_sub] at h3
      rw [P.rest.1.1] at h1
      unfold row at h1
      linarith [(abs_le.1 h1).2, (abs_le.1 h3).1]
    · -- the one on its row looks
      obtain ⟨h3, h4⟩ := h2 f P.ne (D.inner t P.foll.1).foll
      unfold gap at h3 h4
      rw [P.rest.1.1] at h3 h4
      rw [P.rest.2.1] at h1 h4
      have kf : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
      have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast rk_pos (mem_palette w.1.col i)
      unfold rowOf row at h1 h3 h4
      obtain ⟨m1, m2⟩ := abs_le.1 h1
      obtain ⟨m3, m4⟩ := abs_le.1 h3
      -- the ranks differ by an integer, the heights by a half-integer
      have n1 : (rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) : ℕ) ≤ rk (palette w.1.col) a := by
        have h : (rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) : ℝ) < rk (palette w.1.col) a + 1 := by linarith
        have h' : rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a + 1 := by exact_mod_cast h
        omega
      have n1' : (rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast n1
      have n2 : (rk (palette w.1.col) a : ℝ) ≤ rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) + 1 := by linarith
      have key : a = w.1.col f := by
        refine h4 (fun h => ?_) fun h => ?_
        · have x1 : (rk (palette w.1.col) a : ℝ) < rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) + 1 := by linarith
          have x2 : (rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) : ℝ) < rk (palette w.1.col) a := by linarith
          have y1 : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) + 1 := by exact_mod_cast x1
          have y2 : rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a := by exact_mod_cast x2
          omega
        · have x1 : (rk (palette w.1.col) a : ℝ) < rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) + 1 := by linarith
          have x2 : (rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) : ℝ) < rk (palette w.1.col) a := by linarith
          have y1 : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) + 1 := by exact_mod_cast x1
          have y2 : rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a := by exact_mod_cast x2
          omega
      rw [key] at n1'
      linarith
  · exfalso
    have hβ : β = b := own_unique hp.1 (D.lead t).1 (tm.onCol hi'.foll) hoβ (by rw [D.column t fi]; exact oi)
    subst hβ
    rcases D.third hp with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) hoβ hi'.foll k1 k2 ((congrArg Prod.fst hs).symm.trans hb)
    · exact D.ne h

/-- **One event: the pair rests on**, if `l` is not inside. -/
theorem Pair.next (P : Pair r α c b H t f g) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h0 : 0 ≤ offs b (plc r α c t l).1) : Pair r α c b H (t + 1) f g :=
  ⟨P.foll, P.own, rest_next O.duo P.rest.1 fun hl => by rw [P.stays O ht h0 (.inl rfl) hl], rest_next O.duo P.rest.2 fun hl => by rw [P.stays O ht h0 (.inr rfl) hl]⟩

/-- **Beside the pair no leader reads a final phase.** -/
theorem Pair.no_final (P : Pair r α c b H t f g) (D : Duo r α c e b b' l l') {β : ℝ} (hp : Leads (plc r α c t) β p) : ¬ SeesFinal r α c t p := by
  rintro ⟨a, -, X, hF⟩
  have h1 := near_final D hp hF P.foll.1
  have h2 := near_final D hp hF P.foll.2
  rw [P.rest.1.1] at h1
  rw [P.rest.2.1] at h2
  exact pair_clash h1 h2

/-- **Beside the pair a leader has a good view only of a service on `H`, and if `l` is not inside then, it is exactly at `(b, H)`**, and every follower of its half is on `H` or on its own row under `H`. -/
theorem Pair.view (P : Pair r α c b H t f g) (D : Duo r α c e b b' l l') (h0 : 0 ≤ offs b (plc r α c t l).1) {β : ℝ} (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    plc r α c t l = (b, H) ∧ ∀ j, Fo r α c j → Own b (plc r α c 0 j).1 → (plc r α c t j).2 = H ∨ (plc r α c t j).2 = rowOf w.1.col H j := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have hb : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z h0).trans (offs_base D.b0).symm)
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  swap
  · exact absurd ⟨a, ha, X, hF⟩ (P.no_final D hp)
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) hb).1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have good : ∀ {j}, Fo r α c j → Own b (plc r α c 0 j).1 → (plc r α c t j).2 = X ∨ (plc r α c t j).2 = rowOf w.1.col X j := fun {j} hj oj => by
    have hj' := D.inner t hj
    rcases (Sv.foll j hj'.foll).2 with ⟨-, h⟩ | ⟨-, -, -, β', p', hp', o', hs, -⟩
    · exact h
    · exfalso
      have hβ : β' = b := own_unique hp'.1 (D.lead t).1 (tm.onCol hj'.foll) o' (by rw [D.column t hj]; exact oj)
      subst hβ
      rcases D.third hp' with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact SevenMixed.sig_off hp'.1 (tm.onCol hj'.foll) o' hj'.foll (rk_pos (mem_palette _ j)) (rk_le _ _) ((congrArg Prod.fst hs).symm.trans hb)
      · exact D.ne h
  have g1 := good P.foll.1 P.own.1
  have g2 := good P.foll.2 P.own.2
  rw [P.rest.1.1] at g1
  rw [P.rest.2.1] at g2
  have k1 := rowOf_le w.1.col X f
  have k2 := rowOf_le w.1.col H g
  have k3 := rowOf_sub (w := w) H X g
  have hX : X = H := by
    rcases g1 with h | h
    · exact h.symm
    · rcases g2 with h' | h'
      · linarith
      · linarith
  subst hX
  exact ⟨Prod.ext hb top, fun j => good⟩

theorem Pair.good (P : Pair r α c b H t f g) (D : Duo r α c e b b' l l') (h0 : 0 ≤ offs b (plc r α c t l).1) {β : ℝ} (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    plc r α c t l = (b, H) := (P.view D h0 hp hS).1

/-! ## 3. A leader with an old target beside a pair is blind for ever -/

/-- Outside, or on the base column and below `H`. -/
def Off (b H : ℝ) (z : ℝ × ℝ) : Prop := 0 < offs b z.1 ∨ (offs b z.1 = 0 ∧ z.2 < H)

theorem Off.nonneg {z : ℝ × ℝ} (h : Off b H z) : 0 ≤ offs b z.1 := h.elim le_of_lt fun h => h.1.ge

theorem Off.ne (hb : b ≠ 0) {z : ℝ × ℝ} (h : Off b H z) : z ≠ (b, H) := by
  rintro rfl
  rcases h with h | ⟨-, h⟩
  · rw [offs_base hb] at h; exact lt_irrefl _ h
  · exact lt_irrefl _ h

theorem Off.mix (hb : b ≠ 0) {p z : ℝ × ℝ} {β : ℝ} (h1 : Off b H p) (h2 : Off b H z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Off b H (partWay p z β) := by
  have o : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have n1 := h1.nonneg
  have n2 := h2.nonneg
  unfold Off
  rw [o]
  rcases b0.eq_or_lt with rfl | b0'
  · rw [SevenRowGroups.part_zero, zero_mul, add_zero]; exact h1
  rcases b1.eq_or_lt with rfl | b1'
  · have : partWay p z 1 = z := by unfold partWay; exact Prod.ext (by ring) (by ring)
    rw [this, one_mul, add_sub_cancel]; exact h2
  rcases h1 with h1 | ⟨h1, h1'⟩
  · left; nlinarith [mul_pos (sub_pos.2 b1') h1, mul_nonneg b0 n2]
  rcases h2 with h2 | ⟨h2, h2'⟩
  · left; nlinarith [mul_pos b0' h2, mul_nonneg (sub_nonneg.2 b1) n1]
  · exact .inr ⟨by rw [h1, h2]; ring, SevenLastBadInside.mix_lt b0 b1 h1' h2'⟩

/-- `Pair` with the target of `l` outside, or on its base column below `H`: over in time. -/
theorem off_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (P : Pair r α c b H s f g) (hp : 0 ≤ offs b (plc r α c s l).1) (hz : Off b H (tgt r α c s l))
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  refine SevenLastHomeOutRejoin.blind_frame (g := f) (y := H) O.symm hB.symm hN hJ P.foll.1 (fun t => Pair r α c b H t f g) (Off b H) P (fun t ht K h => K.next O ht h)
    (fun t K => K.rest.1) (fun z h => h.nonneg) (fun p z β h1 h2 b0 b1 => h1.mix D.b0 h2 b0 b1) (fun t K _ => K.no_home D)
    (fun t K h hS => h.ne D.b0 (K.good D h.nonneg (D.lead t) hS)) (fun t _ K hl h hH hS => ?_) hp hz hE
  obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
  rcases h with h | ⟨h, h'⟩
  · exact .inl ((lt_min (by norm_num) h).trans_le m1)
  · rw [h, min_eq_right (by norm_num)] at m1
    rcases m1.eq_or_lt with k | k
    · exact .inr ⟨k.symm, m2.trans_lt h'⟩
    · exact .inl k

/-- Up to the next look of `l` the pair rests on, and `l` does not come inside. -/
theorem pair_run (O : Opn r α c e b b' l l' T) (P : Pair r α c b H s f g) (hp : 0 ≤ offs b (plc r α c s l).1) (hz : 0 ≤ offs b (tgt r α c s l).1) (E : r.EpochsBetween 1 s u) (uT : u ≤ T) :
    ∃ v, s ≤ v ∧ v < u ∧ r.Looks v l ∧ plc r α c v l = tgt r α c s l ∧ Pair r α c b H v f g ∧ 0 ≤ offs b (plc r α c v l).1 := by
  have D := O.duo
  obtain ⟨x', E, hx⟩ := E
  have hx : x' ≤ u := hx
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E l
  have hex : ∃ v, s ≤ v ∧ r.Looks v l := ⟨q, q1, q3⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ q := Nat.find_min' hex ⟨q1, q3⟩
  have run : ∀ τ, s ≤ τ → τ ≤ Nat.find hex → Pair r α c b H τ f g ∧ 0 ≤ offs b (plc r α c τ l).1 ∧ tgt r α c τ l = tgt r α c s l := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨P, hp, rfl⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨P', p, z⟩ := ih (by omega)
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
      · refine ⟨P'.next O (by omega) p, ?_, e2.trans z⟩
        rw [e1, z]
        show 0 ≤ offs b ((plc r α c τ l).1 + β * ((tgt r α c s l).1 - (plc r α c τ l).1))
        rw [offs_mix D.b0]; nlinarith [mul_nonneg b0 hz, mul_nonneg (sub_nonneg.2 b1) p]
      · exact absurd ⟨hτ, h⟩ (Nat.find_min hex (by omega))
  obtain ⟨P', p, z⟩ := run _ g1 le_rfl
  exact ⟨_, g1, by omega, g2, (D.look g2).1.symm.trans z, P', p⟩

/-- **A bad look of `l` from its base column, on `H` or higher, beside the pair**: it goes outside, over in time. -/
theorem Pair.out_over (P : Pair r α c b H v f g) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (o : offs b (plc r α c v l).1 = 0) (hi : H ≤ (plc r α c v l).2) (vl : r.Looks v l) (hS : ¬ Snd w.1.col (plc r α c v) l)
    (hE : r.EpochsBetween (goneEpochs J N) (v + 1) T) : False := by
  have D := O.duo
  have vT : v ≤ T := (Nat.le_succ v).trans (epochs_le hE)
  obtain ⟨-, e1, hT⟩ := D.look vl
  have out : 0 < offs b (tgt r α c (v + 1) l).1 :=
    high_out D.n5 (D.lead v) D.b0 (div_pos D.pos (D.stay v).1) hT (P.no_home D) (O.no_wait vT) hS o (D.inner v P.foll.2) (by linarith [P.low])
  exact off_ends O hB hN hJ (P.next O vT o.ge) (by rw [e1]; exact o.ge) (.inl out) hE

/-- **A leader not inside, with its place and its target, beside a pair of its own half, whose target is not exactly `(b, H)`: over in time.**  Any colours, `n ≥ 5`; nothing is asked of `l'`, which may be inside, nor of the other followers and their old targets. -/
theorem pair_over (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (P : Pair r α c b H s f g) (hp : 0 ≤ offs b (plc r α c s l).1) (hz : 0 ≤ offs b (tgt r α c s l).1)
    (ne : tgt r α c s l ≠ (b, H)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  by_cases h : Off b H (tgt r α c s l)
  · exact off_ends O hB hN hJ P hp h (epochs_fewer hE (Nat.le_add_left _ _))
  unfold Off at h
  push Not at h
  have o : offs b (tgt r α c s l).1 = 0 := le_antisymm h.1 hz
  have tb : (tgt r α c s l).1 = b := offs_inj D.b0 (o.trans (offs_base D.b0).symm)
  have hi : H < (tgt r α c s l).2 := lt_of_le_of_ne (h.2 o) fun h => ne (Prod.ext tb h.symm)
  -- at its next look `l` is above `H`; then it goes outside
  obtain ⟨x, E, hE⟩ := epochs_add 1 hE
  obtain ⟨v, v1, v2, vl, v3, P', p⟩ := pair_run O P hp hz E (epochs_le hE)
  have hS : ¬ Snd w.1.col (plc r α c v) l := fun hS => by
    have := P'.good D p (D.lead v) hS
    rw [v3] at this; exact ne this
  exact P'.out_over O hB hN hJ (by rw [v3]; exact o) (by rw [v3]; linarith) vl hS (epochs_earlier (by omega) hE)

/-- **Beside a pair, `l` not inside with its place, its target exactly `(b, H)`**: over in time, or at its next look `l` is at its end and reads a service on `H` that is not a final phase, and the pair still rests. -/
theorem pair_serves (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (P : Pair r α c b H s f g) (hp : 0 ≤ offs b (plc r α c s l).1) (hz : tgt r α c s l = (b, H))
    (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ Pair r α c b H v f g ∧ Serves r α c b l H v ∧
      ∀ j, Fo r α c j → Own b (plc r α c 0 j).1 → (plc r α c v j).2 = H ∨ (plc r α c v j).2 = rowOf w.1.col H j := by
  have D := O.duo
  obtain ⟨x, E, hE⟩ := epochs_add 1 hE
  have xT := epochs_le hE
  obtain ⟨v, v1, v2, vl, v3, P', p⟩ := pair_run O P hp (by rw [hz]; exact (offs_base D.b0).ge) E xT
  rw [hz] at v3
  have hS : Snd w.1.col (plc r α c v) l := by
    by_contra hS
    exact P'.out_over O hB hN hJ (by rw [v3]; exact offs_base D.b0) (by rw [v3]) vl hS (epochs_earlier (by omega) hE)
  exact ⟨v, v1, by omega, P', ⟨⟨vl, hS⟩, v3, P'.no_final D (D.lead v)⟩, (P'.view D p (D.lead v) hS).2⟩

/-! ## 4. The residual -/

/-- **With a pair and `l` not inside at `Rind`, only case (i) is left**: `l` is at its end `(b, H)`, and `l'` looks from its end and reads a service, not a final phase. -/
theorem Pair.only (P : Pair r α c b H t f g) (h : Rind r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h0 : 0 ≤ offs b (plc r α c t l).1) :
    plc r α c t l = (b, H) ∧ Serves r α c b' l' H t ∧ ¬ (Serve w.1.col (plc r α c t) (tgt r α c t) H ∧ Ord w.1.col (plc r α c t) (tgt r α c t) H) := by
  have D := O.duo
  have no : ¬ SevenLastHomeOutSpoilt.Reading r α c b' t := by
    rintro ⟨Z, ⟨i, a, ⟨-, hl, ne⟩, V, -⟩ | ⟨-, β, p, a, hp, -, ha, hF⟩⟩
    · by_cases hi : i = f ∨ i = g
      · exact ne (P.stays O ht h0 hi hl)
      push Not at hi
      have h1 := (V.others f hi.1.symm (D.inner t P.foll.1).foll).1
      have h2 := (V.others g hi.2.symm (D.inner t P.foll.2).foll).1
      unfold gap at h1 h2
      rw [P.rest.1.1] at h1
      rw [P.rest.2.1] at h2
      exact pair_clash h1 h2
    · exact P.no_final D hp ⟨a, ha, Z, hF⟩
  rcases h.ripe.blot.stain.why with ⟨hr, ⟨h1, h2, -, h4⟩ | ⟨h1, -⟩⟩ | ⟨-, -, h1, -⟩
  · exact ⟨P.good D h0 (D.lead' t) h2, ⟨⟨h1, h2⟩, hr.1, P.no_final D (D.lead' t)⟩, h4⟩
  · exact absurd h1 no
  · exact absurd h1 no

/-- **The residual, a condition on one state and its event**: `Crust`, and the old target of `l` is none of those that end the start.  `pair`: if `l` is not inside, place and target, beside a pair of its half, its target is exactly `(b, H)`.  `past`, `below`: beside three followers of its
half that hold `H`, its target is not `Past` the home line if it is at its end, and, if the place of `l` is `Beneath` it, `Below` this line only if the leaders are `Apart`.  `shut`: it is not `Shut` if the leaders are `Apart`. -/
structure Core (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  crust : Crust r α c b b' l l' H t
  pair : ∀ f g, Pair r α c b H t f g → 0 ≤ offs b (plc r α c t l).1 → 0 ≤ offs b (tgt r α c t l).1 → tgt r α c t l = (b, H)
  past : HalfHolds r α c b H t → plc r α c t l = (b, H) → ¬ Past b H (tgt r α c t l)
  below : HalfHolds r α c b H t → Beneath b H (plc r α c t l) → Below b H (tgt r α c t l) → Apart r α c l l'
  shut : Apart r α c l l' → 0 ≤ offs b (plc r α c t l).1 → ¬ Shut r α c b l t

/-- The epochs of `crust_core`; `S` is `SevenStartEnds.size`, `m` is `steepMoves`. -/
def coreEpochs (J N S m : ℕ) : ℕ := 1 + (goneEpochs J N + lowEpochs J N S m)

/-- **From `Crust`**: over in time, or `Core` at the same time. -/
theorem crust_core (h : Crust r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) t T) :
    Core r α c b b' l l' H t := by
  unfold coreEpochs at hE
  have E1 : r.EpochsBetween (1 + goneEpochs J N) t T := epochs_fewer hE (by omega)
  refine ⟨h, fun f g P p z => ?_, ?_, fun S p z => SevenLastHomeOutHalf.low_apart O n8 hB hN hJ S p z (epochs_fewer hE (by omega)),
    fun A p S => shut_ends O.symm hB.symm hN hJ (apart_symm A) p S (epochs_fewer hE (by omega))⟩
  · by_contra ne
    exact pair_over O hB hN hJ P p z ne E1
  · rintro ⟨g, k, q, C, F⟩ p z
    exact SevenLastHomeOutCrossing.past_out C F p z O.symm hB.symm hN hJ E1

/-- **What is left beside a pair, if `l` is not inside**: case (i), `l` rests exactly at its end, and the only thing that does not fit the service is an old target of a follower outside the pair. -/
theorem Core.pending (h : Core r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1) :
    (plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) ∧ Serves r α c b' l' H t ∧ ∃ j, Fo r α c j ∧ (j ≠ f ∧ j ≠ g) ∧ tgt r α c t j ≠ plc r α c t j := by
  have D := O.duo
  obtain ⟨p, R, no⟩ := P.only h.crust.rind O ht h0
  have z := h.pair f g P h0 z0
  refine ⟨⟨p, z⟩, R, ?_⟩
  by_contra st
  push Not at st
  have hy : tgt r α c t = plc r α c t := funext fun j => by
    by_cases jl : j = l
    · rw [jl, p, z]
    by_cases jl' : j = l'
    · rw [jl']; exact (D.look R.1.1).1
    by_cases jf : j = f
    · rw [jf]; exact SevenLastHomeOutCrossing.foll_rest D P.foll.1 P.rest.1
    by_cases jg : j = g
    · rw [jg]; exact SevenLastHomeOutCrossing.foll_rest D P.foll.2 P.rest.2
    refine st j ?_ ⟨jf, jg⟩
    intro β hβ hw
    rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, h⟩ | ⟨-, h⟩
    exacts [jl h, jl' h]
  rw [hy] at no
  obtain ⟨a, ha, -, X, hI | hF⟩ := id R.1.2
  · obtain ⟨z1, z2⟩ := in_of_snd D R.1.2
    have tm := SevenLastMono.team_in D z1 z2
    have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) (by rw [R.2.1])).1
    rw [R.2.1] at top
    have top : H = X := top
    exact no (by rw [top]; exact SevenSeenService.serve_of tm (D.lead' t) hI)
  · exact R.2.2 ⟨a, ha, X, hF⟩

/-! ## 5. Case B with both leaders home -/

/-- `CrustLeft` with `Core` in place of `Crust`. -/
def CoreLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Core r α c b b' l l' H τ)

theorem CoreLeft.left (h : CoreLeft r α c b b' l l' H s T) : CrustLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Core.crust⟩

theorem coreLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : CrustLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) σ T) : CoreLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (crust_core h3 O n8 hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`OutCrust` with `Core` in place of `Crust`.** -/
structure OutCore (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CoreLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutCore` is contained in `OutCrust`.** -/
theorem OutCore.outCrust (h : OutCore r α c b b' l l' X t T) : OutCrust r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outCore_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutCrust r α c b b' l l' X t σ) (hE : r.EpochsBetween (coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) σ T) : OutCore r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, coreLeft_of O n8 hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutCore`, or `InLess` as it is. -/
def HomeCore (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutCore r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeCore` is contained in `HomeCrust`.** -/
theorem HomeCore.homeCrust (h : HomeCore r α c b b' l l' t T) : HomeCrust r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutCore.outCrust id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeCore` for one of the leaders. -/
theorem over_or_homeCore (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCore r α c b b' l l' t T ∨ HomeCore r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeCrust D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outCore_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outCore_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time

end SevenLastHomeOutCrust

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
