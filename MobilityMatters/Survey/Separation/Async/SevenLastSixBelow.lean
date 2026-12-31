module

public import MobilityMatters.Survey.Separation.Async.SevenLastSixLeft
public import MobilityMatters.Survey.Separation.Async.SevenLastPending

@[expose] public section

/-!
# Even teams, `n ≥ 6`: a last step at rest ends the start in time

Hub task 7655, after 7649 (`SevenLastSixLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Item (3) of the
task is proved, for every even `n ≥ 6`** (`over_of_restStep6`): from a state at rest with both leaders on their base columns and a last step, the start is over in a number of epochs that depends only
on the parameters, and `TwoBeside` is not assumed.  Items (1) and (2), as statements about a state in which `g` is already below `R`, are open; item (3) does not need them, because the case that led
to them (`Begins`, in the one-row start) does not occur there before the start is over.

`SevenLastHeld.Begins`: a service under `R` begins while the follower `g`, next to its base, has an old target at most `1/4` off `R`; all others rest, the leaders at `(β, R)`.

## Results

0. **A last step at rest ends the start in time** (`over_of_oneRow6`, `over_of_restStep6`).  `SevenLastSix.over_or_begins_of_restStep6` left one case, `Begins`, in the one-row start.  It does not occur there before the start is over.  A follower `g` at
   the height `R` of the others gets a target off `R` only if it sees a leader on its base column on **another** row (`look_sent`: the clauses `Needs` and `Settled` of the program), so at least `1` above `R`,
   or below `R`.  As long as no leader has a good view, a leader below `R` does not come up again (`Lull.high`), and a leader on its base column at least `1` above `R` does not come back to the home line
   (`Lull.not_above`): it is more than `3/4` above the lowest follower, so it goes out on its height, and more than `2/5` outside it stays outside.  At the first good view both leaders are on the home line.  So
   `g` has no old target off `R` then (`Lull.keeps_row`), all robots rest, and the start is over.

Results 1 to 8 are from before.  They are about a run that is in the state `Begins`, or about other last steps, and stay true; the first case of result 4 now always holds.

1. **As long as `g` is on `R` it keeps its old target** (`order_until6`), and without this target the service is in order.
2. **An old target above `R` ends the start** (`begins_above_ends`): then `g` leaves the row upwards, and `SevenLastSixLeft.offRow_above_ends` applies.
3. **An old target below `R` is no obstacle for the count of the calls** (`order_of_begins`): it is at least `1` above the row of `g`, so `SevenLooseInner.LooseOrder` holds when the service
   begins.  Hence `SevenLooseInner.over_or_last` bounds all that follows up to a last step or a halt, whatever ranks are called and however often a leader comes back; and
   `SevenHaltSix.over_after_halt` ends a halt.
4. So **in time there is another last step** (`lastStep_of_begins`, `over_or_next_of_restStep6`).  Nothing is assumed of the stretch.  At this last step itself no old target of a follower is
   above its place, and there is no homecoming (`SevenLooseReturn.Loose`, by `SevenLastPending.over_or_first`).
5. **For `n = 6` a service can have a level above the followers at rest** (`lifted_order`, `level_above`).  For `n ≥ 8` the proof of `SevenLastDown.entry_ends` rests on the opposite
   (`SevenLastPairLost.Site.svc`: as long as some follower is above its row, the level is `R`), since a third follower of a half stays at `R`.  So that proof does not carry over to `n = 6`
   by a weaker bound on `n`.

6. **An anchor ends the start** (`over_of_anchor`).  Let `u` be a follower with a follower of its colour closer to each base (`Between`).  No leader can call it as the closest one of its colour, so if it
   rests exactly on its row under `Ξ`, every follower that takes its own colour for its own, and every leader that sees the final phase, reads the level `Ξ`.  With one follower `g` of another
   colour near its row, places and targets, no service is seen.  Then the targets of **all other followers** may be old and wrong: if a target is more than `1/4` off its row, no leader has a
   good view once it has been reached; if all are near and `Fit` forbids one, all followers come to rest and one leader is blind; if all are allowed, `SevenHaltSix.over_of_fit` applies.
   `SevenLastPending.over_of_far` needs three followers of two colours beside the wrong ones; here two are enough.
7. **For `n = 6` the farther follower `u₂` of the other half is `Between`** (`quad_mid`): it lies between `k` and `u₁`.  So `near_ends6`: if `u₂` rests, `g` is near its place in the pattern with
   its target, and the leaders are at home with their targets, the start is over in time, in heights only, with no level named.
8. **A deep old target of `g`** (`over_of_deep`, `deep_ends6`): the others are near one height with their targets, `g` is sent far below them, and one leader is below `u₂`.

At the last step of result 4 moves may be pending, so `over_of_restStep6` does not apply to it.

## Status

`K : Base6` and `M : Nook` as in `SevenLastSix`: an open run of an even team up to `T`, `6 ≤ n`, with the sizes of `N` and `J`; `g` is the nearest follower of the half of `b` and the only one whose
colour is not `a`.  `B : Begins` at `s`.  "First last step after `s`": `LastStep` at `t'`, `s ≤ t' < T`, and none from `s` to `t'`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_restStep6`** (item (3)) | `Duo`, `6 ≤ n`, frame, `Low`, the sizes `hN`, `hJ`; `h0` (all rest at `t`), `hb` (both leaders on their base columns), `LastStep` at `t`; `J + N + 8 + sunkEpochs` epochs: over | PROVED here, over time; **neither `TwoBeside` nor any hypothesis on the stretch** |
| `over_of_oneRow6` | `Duo`, `6 ≤ n`, frame, `Low`, `hN`, `hJ`, `h0`, `hb`; `g` looks and reads a colour `a` that is not its own (`Views`); `one` (the others have the colour `a`), `lev` (and one height); epochs: over | PROVED here, over time |
| `look_sent` | `Team`, `n` even, leaders at home, a look of a follower | PROVED here, one view |
| `look_dest` | `5 ≤ n`, a leader of an end base; no homecoming, no complete break, no good view | PROVED here, one view |
| `Upheld.move`, `Upheld.look`, `Astray.move`, `Astray.look` | numbers; for the looks a case of the break (`BreakTo`), nobody waiting low at `2/5`, the leader not under `R` | PROVED here |
| `Lull.symm`, `Lull.high`, `Lull.event`, `Lull.kept_next`, `Lull.kept`, `Lull.not_above` | `Lull`: open, no good view and no homecoming from `s` to `τ`, leaders at rest on their base columns at `s` and at rest on the home line at `τ`, followers at least at `R - 1/4`, one at `R` | PROVED here, over time |
| `Lull.keeps_row` | `Lull`, `6 ≤ n`; the followers other than `g` have the colour `a` and stay at `R`, `g` within `1/4` of `R`, at rest at `s` and at `R` at `τ` | PROVED here, over time |
| `order_until6` | `K`, `M`, `B`; `u ≤ T`; `g` at the height `R` from `s` to `u` | PROVED here, over time (the induction is that of `SevenLastSixLeft.order_of_begins6`, with a stronger conclusion) |
| `begins_above_ends` | `K`, `M`, `B`; the target of `g` above `R` at `s`; `J + (N + 2) + 2` epochs: `False` | PROVED here, over time |
| `half_of_begins` | `Duo`, `6 ≤ n`, `B`; if `g` is in this half, it is the nearest follower of it | PROVED here, one state |
| `order_of_begins` | `K`, `M`, `B`; the target of `g` not above `R` at `s`: `LooseOrder` | PROVED here, one state |
| `lastStep_of_begins` | `K`, `M`, `B`; `stepEpochs6` epochs: the target of `g` is below `R`, `LooseOrder` at `s`, a first last step after `s`, `Loose` at it | PROVED here, over time; **no hypothesis on the stretch** |
| `over_or_next_of_restStep6` | `Duo`, `6 ≤ n`, frame, `Low`, the sizes `hN`, `hJ`; all rest, leaders on their base columns, `LastStep` at `t`; epochs: over, or `Base6`, `Begins` at some `s ≥ t` and a first last step after `s`, with `Loose` at it | PROVED here, over time; **no hypothesis on the stretch** |
| `sig2`, `lifted_ends`, `lifted_cells`, `lifted_foll`, `foll_lifted`, `lifted_team`, `lifted_lead`, `lifted_sig2`, `lifted_sig3`, `lifted_row0`, `lifted_row1`, `inner_four`, `tint_*` | the places `lifted X` of six robots with the colours `tint` (for the rows the colour named) | PROVED here, one state |
| `lifted_order` | `0 ≤ X ≤ 3/2`: the places `lifted X`, all at rest, are a service in order under `X` | PROVED here, one state |
| **`level_above`** | none: a counterexample, `n = 6`, one follower `g` of rank `2`, to "the level of a service is the height `R` of the farther followers" | PROVED here, one state; that a run from `Begins` comes to such a state is a **computation**, see below |
| `way_lt`, `way_gt`, `way_ge` | two numbers on one side of `c`, a stop between them | PROVED here |
| `Anchor.off`, `Anchor.level`, `Anchor.own`, `Anchor.shift` | `Anchor`; a reading (`SevenLastFalls.Views`), for `level` of the own colour, for `own` with the place at most `1/4` off the row | PROVED here, one view |
| `Anchor.look_near`, `Anchor.look_any`, `Anchor.stuck`, `Anchor.frozen` | `Anchor`, `Team`, `n` even, leaders at home, a look of a follower; its height near the row; or below `Ξ - 1/4` and not too deep; or far below `u` and two colours; or near, with a forbidden height of `f` | PROVED here, one view |
| `Anchor.reads`, `Anchor.final`, `Anchor.final_low`, `Anchor.blind`, `Anchor.other_blind` | `Anchor`, `Team`, a leader; a view of the final phase, or a good view with leaders at home and: `g` of another colour and all below `Ξ - 1/4`, or a leader below `u` | PROVED here, one view |
| `Moor.*` (`symm`, `anchor`, `no_home`, `home_at`, `zero_of_good`, `rim_next`, `home_or_stay`, `event`, `next`, `keeps`, `holds`, `column`, `blind_ends`), `Moored.symm` | `Moor`, `Moored`; `t ≤ T`; for the last two epochs, for the last one a blind leader | PROVED here, over time |
| **`over_of_anchor`** | `Duo`, `6 ≤ n`, frame, `Low`, the sizes `hN`, `hJ`, `hD`; `hP` (each leader's colour is that of a follower); at `t`: `hb` (leaders on their base columns with their targets), `u` on its row and at rest, `Between`; `g` of another colour, at most `1/4` off its row, place and target; `low` (all followers below `Ξ - 1/4`), `dp` (at most `D₀` below their rows); epochs | PROVED here, over time; **no condition on the other targets** |
| `over_of_deep` | the same without `6 ≤ n` and `hD`; `two` (only the colours of `u` and `g`); all but `g` near their rows with their targets; `g` more than `1/2` below `u` with its target, this more than `1/4` below its row; `l'` below `u`, place and target; epochs | PROVED here, over time |
| `quad_mid` | `Duo`, `Quad` (six robots, `SevenLastSix.quad_ex`) | PROVED here, one state |
| **`near_ends6`**, `deep_ends6` | `K : Base6`, `Quad`; at `t`: `hb`, `u₂` at rest, and the conditions of the two theorems before, in heights over `u₂`; epochs: `False` | PROVED here, over time |
| Item (1), from `Begins` or any state with `g` below `R` and its leader sent to the signal point of `g`: the start is over in time | | OPEN as a statement about this state; not needed for item (3) |
| Item (2), the same with the leader at `(b, R)` | | OPEN as a statement about this state; not needed for item (3) |
| What the first last step after `s` looks like (the four kinds below) | | OPEN, no Lean statement |
| That the start ends after it | the conditions of `near_ends6` or `deep_ends6` at this time | PROVED; that they hold there is OPEN |

**What `near_ends6` and `deep_ends6` leave of a last step after `Begins`** (all three OPEN; none is needed for item (3)).  (i) A leader on its base column that still has an old target off this column.  (ii) That `u₂` rests, exactly on its row, and that `g` is never
called for a wrong rank: not proved.  That `u₂` is at `R` or on its row all the way from `Begins` is **not** true in a computation, see below.  (iii) Kind (K1) below, where `g` climbs back to the others.

Not treated: a last step while robots move; a last step at rest of a leader while the other leader is off its base column (`hb` excludes it); odd teams.

## Computation, not proof

The program of task 7649 (`ownscratch/lane3/t7655`, `ownscratch/lane2/t7655`), `n = 6`, two colours, literal rule, equality modulo a prime, a state not followed once a leader is outside or `4.5` under `R`, or once the program finds
no more proof that the start is open.  About 5 CPU-minutes.

* The two classes of task 7649 that were cut are now complete (`6500663` and `4323276` states): no cycle.
* **A correction to task 7649**: "every level read by a leader is `R`" came from its choice of stops, which had no stop of `g` on its way down.  If `g` may stop at `R - 3/4`, `R - 1` and
  `R - 5/4`, a leader reads the level `R + 3/2` (rank `1` for `a`, rank `2` for `g`): the others rest at `R`, `g` is at `R - 5/4`, and a leader of the colour of `g` is on its base column below `R`.
  Of the four parts with these stops two were cut after 45 s; no cycle in what was seen.
* **How a run from `Begins` comes to a service above `R`** (`ownscratch/lane2/t7655/script.cpp`, each look by the literal rule; both orders of the ranks, all four colourings of the leaders).  `g` lands
  below `R` while its leader `l` is on its way; `l'`, at the signal point for its nearest follower `u1`, has a bad view and gets a target far below, but does not move yet; `l` arrives, and `g` and `u1`
  are called; `l'` and then `l` go down to one height; `g` and `u1` come to their rows under `X`; both leaders go outwards on this height and stop at the columns of the signals for the farther
  followers `k` and `u2`.  Then all views are good, with the level `X > R`, and `k` and `u2` are called under `X`.  The common height is free in an interval, so `X` is not one of finitely many levels.
* From these states, 40 classes, all complete (`exo.cpp`, one common height, a finite set of stops): no cycle, and no service that begins with both leaders on their base columns.
* The last steps that were seen are of four kinds.  (K1) `g`, within `1/4` below `R`, takes `a` for its colour and climbs; all others are at `R`, both leaders at `(β, R)`.  (K2) The level is `R + 3/2`, as above.
  (K3) The level is `R`, and the followers are near their rows; `k` and the nearest follower of the other half may both have old targets for a wrong rank.
  (K4) The level is `X > R` as above, and `g`, `u1` and sometimes `k` have old targets under `R`.

* **Last steps and the two theorems.**  In all last steps printed by these programs (a finite set of stops, one common height of the leaders) `u₂` is at rest.  In kinds (K3) and (K4) the place and the target of
  `g` are near its row, so `near_ends6` applies whenever both leaders have their targets on their base columns.  Many last steps have a leader with an old target off its column (case (i) above).

* **A wrong call after `Begins`** (`ownscratch/lane1/t7655/wrong.cpp`, one script, literal rule, `n = 6`, rank `1` for `a` and `2` for `g`, four colourings of the leaders, the first common height `-1/4`,
  `-11/40` or `-14/50`): `u₂`, at rest at `R`, is called for the rank of `g`, and this is its first call.  This run is started in `Begins`; the program does not show a way there from a state at rest.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastSixBelow

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenOver (HomeX WaitX)
open SevenRowGroups (offs_base)
open SevenSeenService (halfOf mem_half below)
open SevenLooseHalt (inner_of)
open SevenLooseHalves (Nearest nearest_ex)
open SevenLoosePending (HalfKept AllSink half_of_shallow)
open SevenLooseInner (LooseOrder LastStep boundLast)
open SevenHaltSix (haltEpochs)
open SevenLastMono (team_in sunkEpochs)
open SevenLastHeld (Begins NextToBase order_look ray_of_order)
open SevenLastSix (Base6 Nook nook_ex over_or_begins_of_restStep6)
open SevenLastSixLeft (order_of_begins6 offRow_of_order offRow_above_ends)
open SevenLastFalls (gap_eq rk_close Views look_read)
open SevenSeenInside (seenBy)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k : Fin w.1.n}
  {s t u T N J : ℕ} {H R : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ} {a : Fin w.1.m}

/-- **From `Begins`, as long as `g` is on `R`**: the service without the old target of `g` is in order, `g` does not look, so it keeps this target, and the others of its half are on `R`.
(`SevenLastSixLeft.order_of_begins6` gives one such time; here are all of them, with the target.) -/
theorem order_until6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) (B : Begins r α c g R s) (hu : u ≤ T)
    (u3 : ∀ t, s ≤ t → t < u → (plc r α c t g).2 = R) :
    ∀ t, s ≤ t → t < u → (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R) ∧
      (|(tgt r α c t g).2 - R| ≤ 1 / 4 ∧ tgt r α c t g = tgt r α c s g) ∧
      ∀ j, j ≠ g → Inner w.1.n (plc r α c t j).1 → Own b (plc r α c t j).1 → (plc r α c t j).2 = R := by
  have O := K.O
  have D := O.duo
  obtain ⟨b1, ⟨b2, b3, -⟩, b4, -⟩ := B
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    have z : offs b (plc r α c s l).1 = 0 ∧ offs b' (plc r α c s l').1 = 0 := by
      rw [(b4 b l (D.lead s)).1, (b4 b' l' (D.lead' s)).1]
      exact ⟨offs_base D.b0, offs_base D.b0'⟩
    have tm := team_in D z.1.le z.2.le
    have hy : Function.update (tgt r α c s) g (plc r α c s g) = plc r α c s := by
      funext i
      by_cases hi : i = g
      · rw [hi, Function.update_self]
      rw [Function.update_of_ne hi]
      rcases tm.foll_or i with hf | ⟨β, hf⟩
      · exact (b1 i hi (inner_of tm hf)).2
      · exact (b4 β i hf).2
    refine ⟨⟨tm, ?_⟩, ⟨b3, rfl⟩, fun j hj hi _ => (b1 j hj hi).1⟩
    rw [hy]
    have two : ∃ f f', Foll w.1.n (plc r α c s f).1 ∧ Foll w.1.n (plc r α c s f').1 ∧ w.1.col f ≠ w.1.col f' :=
      ⟨k, g, (M.f0 s).foll, (M.fg s).foll, by rw [K.one _ M.n0 (M.f0 0)]; exact K.ne⟩
    refine ⟨.inl ⟨⟨two, fun f hf => ⟨rfl, .inl ⟨rfl, .inl ?_⟩⟩, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp _ _ => ?_⟩
    · by_cases hfg : f = g
      · rw [hfg]; exact b2
      · exact (b1 f hfg (inner_of tm hf)).1
    · obtain ⟨f, hf, hfo, -⟩ := tm.served_ne hp.1 p
      exact ⟨f, hf, hfo, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact (b4 β p hp).1, by rw [onWay_zero]; exact (b4 β p hp).1,
        fun hx => absurd hx (lt_irrefl _), fun hx => absurd hx (lt_irrefl _)⟩
    · rw [(b4 β p hp).1]; exact ⟨ordAt_base tm hp.1, ordAt_base tm hp.1⟩
    · rw [(b4 β p hp).1]
      exact Service.row_card_le _ _
  | succ t ht ih =>
    intro htu
    obtain ⟨⟨h1', h2'⟩, ⟨h4, h4'⟩, h5⟩ := ih (by omega)
    have g0 := u3 t ht (by omega)
    have g1 := u3 (t + 1) (by omega) htu
    by_cases hL : ∃ i, r.Looks t i
    · obtain ⟨i, hi⟩ := hL
      obtain ⟨q1, q2, q3⟩ := D.look hi
      by_cases hig : i = g
      · -- `g` looks: no old target is left, and the state is clean
        exfalso
        rw [hig] at q1
        rw [← q1, Function.update_eq_self] at h2'
        exact O.3 t (by omega) (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => h1'.lead_near hp, R, h2'⟩))
      have oth : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
        rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
        · exact h
        · exact absurd (SevenNoSink.looks_same hj' hi) hj
      have hk := order_look h1' h2' q3 (by rw [Function.update_of_ne hig]; exact q1)
      have ey : Function.update (tgt r α c (t + 1)) g (plc r α c t g) = Function.update (Function.update (tgt r α c t) g (plc r α c t g)) i (tgt r α c (t + 1) i) := by
        funext j
        by_cases hj : j = g
        · rw [hj, Function.update_self, Function.update_of_ne (Ne.symm hig), Function.update_self]
        rw [Function.update_of_ne hj]
        by_cases hji : j = i
        · rw [hji, Function.update_self]
        · rw [Function.update_of_ne hji, Function.update_of_ne hj, oth j hji]
      refine ⟨⟨by rw [q2]; exact h1', ?_⟩, by rw [oth g (Ne.symm hig)]; exact ⟨h4, h4'⟩, by rw [q2]; exact h5⟩
      rw [q2, ey]
      exact hk
    have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
      fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
    choose β β0 β1 e1 e2 using mv
    have eg : plc r α c (t + 1) g = plc r α c t g := Prod.ext (D.column (t + 1) (M.fg t)) (g1.trans g0.symm)
    have hk := Service.inOrder_stop h1' h2' (s := β) fun i => ⟨β0 i, β1 i⟩
    have ex : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) g (plc r α c t g) j) (β j)) = plc r α c (t + 1) := by
      funext j
      by_cases hj : j = g
      · rw [hj, Function.update_self, mix_self, eg]
      · rw [Function.update_of_ne hj, e1]
    have ey : Function.update (tgt r α c (t + 1)) g (plc r α c (t + 1) g) = Function.update (tgt r α c t) g (plc r α c t g) := by rw [eg, funext e2]
    rw [ex] at hk
    refine ⟨⟨hk.1, by rw [ey]; exact hk.2⟩, by rw [e2]; exact ⟨h4, h4'⟩, fun j hj hi ho => ?_⟩
    have hi' := D.inner t hi
    rw [D.column (t + 1) hi'] at ho
    have h6 := (ray_of_order h1' h2' (D.lead t) (M.fg t).foll (M.og t) g0 fun k hk hf ho => M.close t k hk (inner_of h1' hf) ho).2 j hj hi'.foll ho
    rw [Function.update_of_ne hj] at h6
    rw [e1, h6, mix_self]; exact h5 j hj hi' ho


/-- **An old target above the row ends the start**: if `g` has a target above `R` when the service begins, the start is over in time. -/
theorem begins_above_ends (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) (B : Begins r α c g R s) (hg : R < (tgt r α c s g).2)
    (hE : r.EpochsBetween (J + (N + 2) + 2) s T) : False := by
  obtain ⟨v, E₁, E₂⟩ := hE
  have hv := epochs_le E₂
  obtain ⟨t, h1, h2, -, -, -, h6⟩ := order_of_begins6 K M B E₁ hv
  have ex : ∃ q, s ≤ q ∧ (plc r α c q g).2 ≠ R := ⟨t + 1, by omega, h6⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Nat.find ex := ⟨_, rfl⟩
  have u1 := Nat.find_spec ex
  have u2 : u ≤ t + 1 := hu ▸ Nat.find_min' ex ⟨by omega, h6⟩
  have u3 : ∀ q, s ≤ q → q < u → (plc r α c q g).2 = R := fun q q1 q2 => by
    by_contra h
    exact absurd (Nat.find_min' ex ⟨q1, h⟩) (not_le.2 (hu ▸ q2))
  rw [← hu] at u1
  have hs : u ≠ s := fun h => u1.2 (h ▸ B.2.1.1)
  obtain ⟨q, rfl⟩ : ∃ q, u = q + 1 := ⟨u - 1, by omega⟩
  obtain ⟨p1, ⟨p2, p3⟩, p4⟩ := order_until6 K M B (by omega) u3 q (by omega) (by omega)
  obtain ⟨mv, L⟩ := offRow_of_order K M p1 ⟨u3 q (by omega) (by omega), p2⟩ p4 u1.2
  obtain ⟨β, -, -, -, m2⟩ := mv g
  have h7 := L.side
  rw [m2, p3] at h7
  exact offRow_above_ends K M L (sub_pos.1 ((mul_pos_iff_of_pos_right (sub_pos.2 hg)).1 h7)) (epochs_earlier (by omega) E₂)

/-- One half when the service begins: its nearest follower has at most the shallow old target, and the others rest. -/
theorem half_of_begins (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (B : Begins r α c g R s) (near : Own b' (plc r α c s g).1 → ∀ k, k ≠ g → Inner w.1.n (plc r α c s k).1 →
    Own b' (plc r α c s k).1 → |(plc r α c s g).1 - b'| < |(plc r α c s k).1 - b'|) : HalfKept r α c b' l' s := by
  obtain ⟨b1, ⟨b2, b3, -⟩, b4, -⟩ := B
  have tm : Team (plc r α c s) w.1.col e := by
    refine team_in D (le_of_eq ?_) (le_of_eq ?_)
    · rw [(b4 b l (D.lead s)).1]; exact offs_base D.b0
    · rw [(b4 b' l' (D.lead' s)).1]; exact offs_base D.b0'
  obtain ⟨ν, a, V, -⟩ := nearest_ex tm (D.cells s) hn D.even (D.lead' s).1
  have inn : ∀ {f}, f ∈ halfOf (plc r α c s) b' → Inner w.1.n (plc r α c s f).1 := fun hf => inner_of tm (mem_half.1 hf).1
  -- a member of the half other than `ν` is not `g`
  have ng : ∀ f ∈ halfOf (plc r α c s) b', f ≠ ν → f ≠ g := fun f hf hne hfg => by
    subst hfg
    exact lt_asymm (V.min f hf hne) (near (mem_half.1 hf).2 ν (Ne.symm hne) (inn V.mem) (mem_half.1 V.mem).2)
  have hl := b4 b' l' (D.lead' s)
  refine half_of_shallow (X := R) V hl.2 (fun f hf hne => (b1 f (ng f hf hne) (inn hf)).2) (fun f hf hne => .inl (b1 f (ng f hf hne) (inn hf)).1) ?_ (by rw [hl.1]) ?_
  · by_cases h : ν = g
    · rw [h, b2]
    · rw [(b1 ν h (inn V.mem)).1]
  · have h1 : (3 / 2 : ℝ) ≤ below w.1.col ν := by
      have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col ν) := by exact_mod_cast rk_pos (mem_palette w.1.col ν)
      unfold below; linarith
    by_cases h : ν = g
    · rw [h] at h1 ⊢; linarith [(abs_le.1 b3).1]
    · rw [(b1 ν h (inn V.mem)).2, (b1 ν h (inn V.mem)).1]; linarith

/-- **When the service begins, `LooseOrder` holds**, if the old target of `g` is not above `R`. -/
theorem order_of_begins (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) (B : Begins r α c g R s) (hg : (tgt r α c s g).2 ≤ R) :
    LooseOrder r α c b b' l l' s := by
  have D := K.O.duo
  have way : ∀ {β p}, β ≠ 0 → Leads (plc r α c s) β p → SevenLooseReturn.Stray r α c β p s := fun {β p} h0 hp => by
    obtain ⟨h1, h2⟩ := B.2.2.1 β p hp
    have h3 : offs β (plc r α c s p).1 = 0 := by rw [h1]; exact offs_base h0
    exact .inl ⟨h3.le, fun h => by rw [h2, h3] at h; exact absurd h (lt_irrefl _)⟩
  refine ⟨⟨fun f hf => ?_, way D.b0 (D.lead s), way D.b0' (D.lead' s)⟩, half_of_begins D.symm K.n6 B fun _ => M.close s, half_of_begins D K.n6 B fun h => ?_⟩
  · by_cases h : f = g
    · rw [h, B.2.1.1]; exact hg
    · rw [(B.1 f h hf).2]
  · exact absurd (own_unique (D.lead s).1 (D.lead' s).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells s) (M.fg s)⟩ (M.og s) h) D.ne

/-- The epochs from `Begins` to the next last step. -/
def stepEpochs6 (n κ : ℕ) (ρ H : ℝ) (N J S : ℕ) : ℕ := boundLast n κ ρ H N + (haltEpochs J N S + (J + (N + 2) + 2))

/-- **From `Begins`, for the half of `g`: in time there is a last step.** -/
theorem lastStep_of_begins (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) (B : Begins r α c g R s)
    (hE : r.EpochsBetween (stepEpochs6 w.1.n (palette w.1.col).card (δ / α) H N J (SevenStartEnds.size δ w.1)) s T) :
    (tgt r α c s g).2 < R ∧ LooseOrder r α c b b' l l' s ∧ ∃ t, s ≤ t ∧ t < T ∧ LastStep r α c t ∧ (∀ q, s ≤ q → q < t → ¬ LastStep r α c q) ∧
      SevenLooseReturn.Loose r α c b b' l l' t := by
  have O := K.O
  have D := O.duo
  have hg : (tgt r α c s g).2 ≤ R := by
    by_contra h
    exact begins_above_ends K M B (not_le.1 h) (epochs_fewer hE (by unfold stepEpochs6; omega))
  have hg' : (tgt r α c s g).2 ≠ R := fun h => B.2.1.2.2 (Prod.ext (by
    have hc : Settle.Cells (tgt r α c s) e := fun j => ((D.stay s).2 j).2
    rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells s) hc (M.fg s)), Settle.inner_at D.n5 (D.cells s) (M.fg s)]) (h.trans B.2.1.1.symm))
  have L := order_of_begins K M B hg
  refine ⟨lt_of_le_of_ne hg hg', L, ?_⟩
  have hJ : 4 * ((palette w.1.col).card : ℝ) + 4 ≤ J * (δ / α) := by
    have h1 := K.hJ
    have h2 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have h3 : 0 ≤ H := K.low.1
    linarith
  rcases SevenLastPending.over_or_first (k := 1) D K.n6 O.frame K.low K.hN hJ L (epochs_fewer hE (by unfold stepEpochs6; omega)) with ⟨u, hu, h⟩ | ⟨t, h1, h2, h3, h4, E⟩
  · exact absurd h (O.opn u hu)
  · obtain ⟨u, E₁, E₂⟩ := E
    have := E₁.1
    have := epochs_le E₂
    exact ⟨t, h1, by obtain ⟨q, _, _, _⟩ := SevenSeenService.Sys.look_in E₁ l; omega, h2, h3, h4⟩

/-- **From a last step at rest to the next last step**, every even `n ≥ 6`. -/
theorem over_or_next_of_restStep6 (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1) + stepEpochs6 w.1.n (palette w.1.col).card (δ / α) H N J (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ g a R s t', t ≤ s ∧ s ≤ t' ∧ t' < T ∧ Base6 r α c e b b' l l' g a H N J (plc r α c t) T ∧ Begins r α c g R s ∧ (tgt r α c s g).2 < R ∧
      LooseOrder r α c b b' l l' s ∧ LastStep r α c t' ∧ (∀ q, s ≤ q → q < t' → ¬ LastStep r α c q) ∧ SevenLooseReturn.Loose r α c b b' l l' t' := by
  by_cases hO : ∀ u ≤ T, ¬ Over r α c u
  swap
  · push Not at hO
    exact .inl hO
  obtain ⟨v, E₁, E₂⟩ := epochs_add _ hE
  have hv := epochs_le E₂
  rcases over_or_begins_of_restStep6 D hn hF hH hN hJ h0 hb h E₁ with ⟨u, hu, h⟩ | ⟨g, a, R, s, K, C, h1, h2, B, -⟩
  · exact .inl ⟨u, hu.trans hv, h⟩
  have K : Base6 r α c e b b' l l' g a H N J (plc r α c t) T := ⟨⟨D, hF, hO⟩, K.n6, K.low, K.hN, K.hJ, K.hP, K.tm, K.cells, K.hg, K.mem, K.ne, K.one⟩
  have E₂ := epochs_earlier h2 E₂
  have ho : Own b (plc r α c t g).1 ∨ Own b' (plc r α c t g).1 := by
    by_contra hno
    rw [not_or] at hno
    exact D.ne (not_own_one (D.lead 0).1 (D.lead' 0).1 hno.1 hno.2)
  rcases ho with ho | ho
  · obtain ⟨k, M⟩ := nook_ex K ho C
    obtain ⟨h3, L, t', h4, h5, h6, h7, h8⟩ := lastStep_of_begins K M B E₂
    exact .inr ⟨g, a, R, s, t', h1, h4, h5, K, B, h3, L, h6, h7, h8⟩
  · obtain ⟨k, M⟩ := nook_ex K.symm ho C
    obtain ⟨h3, L, t', h4, h5, h6, h7, h8⟩ := lastStep_of_begins K.symm M B E₂
    exact .inr ⟨g, a, R, s, t', h1, h4, h5, K, B, h3, L.symm, h6, h7, ⟨h8.sink, h8.way', h8.way⟩⟩

/-! ## An anchor: a follower at rest on its row that no leader can call

`u` has a follower of its colour closer to each base, so it is never the closest one of its colour; it rests on its row under `Ξ`.  With one follower `g` of another colour near its row, this
fixes the level that is read, whatever the targets of all others are. -/

section anchor

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β Ξ X ρ D₀ : ℝ} {p p' i f g u : Fin n} {a : Fin m} {z : ℝ × ℝ}

theorem way_lt {x y c s : ℝ} (hx : x < c) (hy : y < c) (s0 : 0 ≤ s) (s1 : s ≤ 1) : x + s * (y - x) < c := by
  rcases s1.eq_or_lt with rfl | s1
  · linarith
  · nlinarith [mul_nonneg s0 (sub_nonneg.2 hy.le), mul_pos (sub_pos.2 s1) (sub_pos.2 hx)]

theorem way_gt {x y c s : ℝ} (hx : c < x) (hy : c < y) (s0 : 0 ≤ s) (s1 : s ≤ 1) : c < x + s * (y - x) := by
  have := way_lt (neg_lt_neg hx) (neg_lt_neg hy) s0 s1
  linarith

theorem way_ge {x y c s : ℝ} (hx : c ≤ x) (hy : c ≤ y) (s0 : 0 ≤ s) (s1 : s ≤ 1) : c ≤ x + s * (y - x) := by
  nlinarith [mul_nonneg s0 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 hx)]

/-- For each base, a follower of the colour of `u` is closer to it than `u`. -/
def Between (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (u : Fin n) : Prop :=
  ∀ β, Base n β → ∃ k, Inner n (x k).1 ∧ col k = col u ∧ |(x k).1 - β| < |(x u).1 - β|

/-- `u` is on its row under `Ξ` and `Between`; another follower `g` is at most `1/4` off its row. -/
structure Anchor (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) (u g : Fin n) : Prop where
  fu : Foll n (x u).1
  fg : Foll n (x g).1
  ne : g ≠ u
  mid : Between col x u
  zero : gap col x Ξ u = 0
  near : |gap col x Ξ g| ≤ 1 / 4

theorem Anchor.off (A : Anchor col x Ξ u g) (hX : X ≠ Ξ) : gap col x X u ≠ 0 := by
  rw [SevenHaltSix.gap_shift (Ξ := Ξ), A.zero, zero_sub]; exact neg_ne_zero.2 (sub_ne_zero.2 hX)

/-- **Who takes its own colour for its own reads the level `Ξ`.** -/
theorem Anchor.level (A : Anchor col x Ξ u g) (V : Views col x i a X) (h : a = col i) : X = Ξ := by
  by_contra hX
  have u1 := A.off hX
  by_cases hu : u = i
  · subst hu
    obtain ⟨β, p, hp, hc, -, H⟩ := V.own.2 (by rw [h]; exact u1)
    obtain ⟨k, hk, kc, lt⟩ := A.mid β hp.1
    exact absurd (H k (by rintro rfl; exact lt_irrefl _ lt) hk.foll (kc.trans h.symm)) (not_le.2 lt)
  · obtain ⟨β, p, hp, hc, -, H, H'⟩ := (V.others u hu A.fu).2 u1
    obtain ⟨k, hk, kc, lt⟩ := A.mid β hp.1
    by_cases hki : k = i
    · subst hki; exact absurd (H' (h.trans kc)) (not_le.2 lt)
    · exact absurd (H k hki hk.foll kc) (not_le.2 lt)

/-- **Who is near its row reads its own colour.** -/
theorem Anchor.own (A : Anchor col x Ξ u g) (V : Views col x i a X) (hi : |gap col x Ξ i| ≤ 1 / 4) : a = col i := by
  refine rk_close V.mem (mem_palette col i) ?_
  have o1 := abs_le.1 V.own.1
  have i1 := abs_le.1 hi
  unfold row at o1
  rw [abs_lt]
  by_cases hu : u = i
  · subst hu
    have j1 := abs_le.1 A.near
    have j2 := abs_le.1 (V.others g A.ne A.fg).1
    have u0 := A.zero
    rw [SevenHaltSix.gap_shift (Ξ := Ξ)] at j2
    rw [gap_eq] at u0
    constructor <;> linarith [o1.1, o1.2, j1.1, j1.2, j2.1, j2.2]
  · have j2 := abs_le.1 (V.others u hu A.fu).1
    rw [SevenHaltSix.gap_shift (Ξ := Ξ), A.zero] at j2
    rw [gap_eq] at i1
    constructor <;> linarith [o1.1, o1.2, i1.1, i1.2, j2.1, j2.2]

/-- Every reading of a follower is at most `1/4` off `Ξ`. -/
theorem Anchor.shift (A : Anchor col x Ξ u g) (V : Views col x i a X) : |X - Ξ| ≤ 1 / 4 := by
  by_cases hu : u = i
  · subst hu
    rw [A.level V (A.own V (by rw [A.zero, abs_zero]; norm_num)), sub_self, abs_zero]; norm_num
  · have j2 := abs_le.1 (V.others u hu A.fu).1
    rw [SevenHaltSix.gap_shift (Ξ := Ξ), A.zero] at j2
    exact abs_le.2 ⟨by linarith [j2.2], by linarith [j2.1]⟩

/-- **A follower near its row stays near it, and `u` stays exactly on it.** -/
theorem Anchor.look_near (A : Anchor col x Ξ u g) (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hi : Foll n (x i).1)
    (hT : Turn col x i ρ z) (near : |gap col x Ξ i| ≤ 1 / 4) : |z.2 - rowOf col Ξ i| ≤ 1 / 4 ∧ (i = u → z.2 - rowOf col Ξ i = 0) := by
  rcases look_read h ho hi hT home with rfl | ⟨a, X, V, β, s, b0, b1, hz, hs, hs'⟩
  · exact ⟨near, by rintro rfl; exact A.zero⟩
  obtain rfl := A.own V near
  obtain rfl := A.level V rfl
  have e1 : z.2 - rowOf col X i = gap col x X i + β * (s - gap col x X i) := by rw [hz]; unfold gap rowOf; ring
  refine ⟨?_, ?_⟩
  · have := SevenLastFalls.near_mix (q := 0) (by simpa using near) (by simpa using hs) b0 b1
    rw [e1]; simpa using this
  · rintro rfl
    have s0 : s = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hc, H⟩ := hs' h0
      obtain ⟨k, hk, kc, lt⟩ := A.mid β hp.1
      exact absurd (H k (by rintro rfl; exact lt_irrefl _ lt) hk.foll kc) (not_le.2 lt)
    rw [e1, A.zero, s0]; ring

/-- **A look of any follower**: a height more than `1/4` off its row stays so, on the same side; it stays below `Ξ - 1/4`, and not too deep. -/
theorem Anchor.look_any (A : Anchor col x Ξ u g) (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hi : Foll n (x i).1)
    (hT : Turn col x i ρ z) (low : (x i).2 < Ξ - 1 / 4) (deep : -D₀ ≤ gap col x Ξ i) (hD : (palette col).card + 1 / 2 ≤ D₀) :
    (gap col x Ξ i < -(1 / 4) → z.2 - rowOf col Ξ i < -(1 / 4)) ∧ (1 / 4 < gap col x Ξ i → 1 / 4 < z.2 - rowOf col Ξ i) ∧ z.2 < Ξ - 1 / 4 ∧
      -D₀ ≤ z.2 - rowOf col Ξ i := by
  rcases look_read h ho hi hT home with rfl | ⟨a, X, V, β, s, b0, b1, hz, hs, -⟩
  · exact ⟨id, id, low, deep⟩
  obtain ⟨X1, X2⟩ := abs_le.1 (A.shift V)
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have a1 : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
  have a2 : (rk (palette col) a : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
  have i1 : (1 : ℝ) ≤ rk (palette col) (col i) := by exact_mod_cast rk_pos (mem_palette col i)
  obtain ⟨q, hq⟩ : ∃ q, q = row X (rk (palette col) a) + s := ⟨_, rfl⟩
  have q1 : q = X - rk (palette col) a - 1 / 2 + s := by rw [hq]; unfold row; ring
  rw [← hq] at hz
  have e0 : gap col x Ξ i = (x i).2 + rk (palette col) (col i) + 1 / 2 - Ξ := gap_eq
  have e1 : z.2 - rowOf col Ξ i = gap col x Ξ i + β * ((q + rk (palette col) (col i) + 1 / 2 - Ξ) - gap col x Ξ i) := by rw [hz]; unfold gap rowOf row; ring
  unfold row at o1 o2
  -- a colour that is not its own is at least one row away
  have far : a = col i → |gap col x Ξ i| ≤ 1 / 4 := fun hc => by
    obtain rfl := A.level V hc
    have := V.own.1
    rw [hc] at this; exact this
  have rows : a ≠ col i → (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) a ∨ (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col i) := fun hc => by
    rcases Nat.lt_trichotomy (rk (palette col) (col i)) (rk (palette col) a) with hlt | h | hlt
    · left; exact_mod_cast hlt
    · exact absurd (rk_eq_of_mem (mem_palette col i) V.mem h).symm hc
    · right; exact_mod_cast hlt
  refine ⟨fun h1 => ?_, fun h1 => ?_, ?_, ?_⟩
  · have hc : a ≠ col i := fun hc => by linarith [(abs_le.1 (far hc)).1]
    have h2 : q + rk (palette col) (col i) + 1 / 2 - Ξ < -(1 / 4) := by rcases rows hc with h | h <;> linarith
    rw [e1]; exact way_lt h1 h2 b0 b1
  · have hc : a ≠ col i := fun hc => by linarith [(abs_le.1 (far hc)).2]
    have h2 : 1 / 4 < q + rk (palette col) (col i) + 1 / 2 - Ξ := by rcases rows hc with h | h <;> linarith
    rw [e1]; exact way_gt h1 h2 b0 b1
  · have h2 : q < Ξ - 1 / 4 := by linarith
    rw [hz]; exact way_lt low h2 b0 b1
  · have h2 : -D₀ ≤ q + rk (palette col) (col i) + 1 / 2 - Ξ := by linarith
    rw [e1]; exact way_ge deep h2 b0 b1

/-- A view of the final phase has the level `Ξ`. -/
theorem Anchor.reads (A : Anchor col x Ξ u g) (h : Team x col e) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p a) X) : X = Ξ := by
  by_contra hX
  obtain ⟨β, hb, H, -⟩ := (SevenHaltSix.reads_of_final h hp hI).1 u A.fu (A.off hX)
  obtain ⟨k, hk, kc, lt⟩ := A.mid β hb
  exact absurd (H k hk.foll kc) (not_le.2 lt)

/-- **A good view of a leader is one of the final phase with the level `Ξ`**, if all followers are below `Ξ - 1/4` and `g` has another colour than `u`. -/
theorem Anchor.final (A : Anchor col x Ξ u g) (ne : col g ≠ col u) (h : Team x col e) (home : ∀ b l, Leads x b l → (x l).1 = b) (low : ∀ k, Foll n (x k).1 → (x k).2 < Ξ - 1 / 4)
    (hp : Leads x β p) (hS : Snd col x p) : ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x p a) Ξ := by
  obtain ⟨a, ha, X, hI⟩ : ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X := by
    obtain ⟨a, ha, -, X, hX | hX⟩ := id hS
    swap
    · exact ⟨a, ha, X, hX⟩
    obtain ⟨-, hG, -⟩ := hX
    have good : ∀ k, Foll n (x k).1 → (x k).2 = X ∨ gap col x X k = 0 := fun k hk => by
      rcases hG _ (SevenSeenInside.mem_seenBy (SevenLooseHalt.ne_of h hk hp)) hk with (h1 | h1) | ⟨β', hβ, hog, -, q₁, hq₁, hw, h1⟩
      · exact .inl h1
      · exact .inr (sub_eq_zero.2 h1)
      · exfalso
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq₁
        have h2 := home β' j ⟨hβ, hw⟩
        exact SevenMixed.sig_off hβ (h.onCol hk) hog hk (rk_pos (mem_palette col k)) (rk_le _ _) ((congrArg Prod.fst h1).symm.trans h2)
    have u0 := A.zero
    have g0 := abs_le.1 A.near
    have r1 : (1 : ℝ) ≤ rk (palette col) (col u) := by exact_mod_cast rk_pos (mem_palette col u)
    rw [gap_eq] at u0 g0
    rcases good u A.fu with hu | hu
    · exfalso
      rcases good g A.fg with hg | hg
      · exact ne (rk_close (mem_palette col g) (mem_palette col u) (abs_lt.2 ⟨by linarith [g0.1, g0.2], by linarith [g0.1, g0.2]⟩))
      · rw [gap_eq] at hg; linarith [g0.1, g0.2]
    · refine SevenHaltSix.final_of_good h home (Ξ := X) (fun k hk => ?_) hp hS
      rw [gap_eq] at hu
      have : gap col x X k = 0 := (good k hk).resolve_left fun hkX => by linarith [low k hk]
      rw [this, abs_zero]; norm_num
  obtain rfl := A.reads h hp hI
  exact ⟨a, ha, hI⟩

/-- **A leader at home below `u` leaves only the final phase**: then a good view of a leader is one of the final phase with the level `Ξ`, whatever the other followers do. -/
theorem Anchor.final_low (A : Anchor col x Ξ u g) (h : Team x col e) (home : ∀ b l, Leads x b l → (x l).1 = b) {q : Fin n} {β' : ℝ} (hq : Leads x β' q)
    (low : (x q).2 < (x u).2) (hp : Leads x β p) (hS : Snd col x p) : ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x p a) Ξ := by
  obtain ⟨a, ha, -, X, hX | hX⟩ := id hS
  · exfalso
    have e1 : (x q).2 = X := congrArg Prod.snd (SevenLastMono.service_home h hp hX hq (home _ _ hq))
    have r1 : (1 : ℝ) ≤ rk (palette col) (col u) := by exact_mod_cast rk_pos (mem_palette col u)
    rcases SevenLastMono.service_good h hp hX A.fu fun b l hl _ => home b l hl with h1 | h1
    · linarith
    · rw [gap_eq] at h1; linarith
  · obtain rfl := A.reads h hp hX
    exact ⟨a, ha, hX⟩

/-- **A follower `f` more than `1/2` below `u`, and more than `1/4` below its own row, stays where it is**, if there are no colours but those of `u` and `f`. -/
theorem Anchor.stuck (A : Anchor col x Ξ u g) (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hf : Foll n (x f).1)
    (hT : Turn col x f ρ z) (two : ∀ i, col i = col u ∨ col i = col f) (h1 : (x f).2 < (x u).2 - 1 / 2) (h2 : gap col x Ξ f < -(1 / 4)) : z = x f := by
  rcases look_read h ho hf hT home with hz | ⟨a, X, V, -⟩
  · exact hz
  exfalso
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 V.mem
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  rcases two j with hc | hc
  · obtain ⟨s1, s2⟩ := abs_le.1 (A.shift V)
    have u0 := A.zero
    rw [gap_eq] at u0
    rw [hc] at o1; unfold row at o1; linarith
  · obtain rfl := A.level V hc
    rw [hc] at o1
    have : (x f).2 - row X (rk (palette col) (col f)) = gap col x X f := rfl
    linarith

/-- **No leader has a good view while some follower is more than `1/4` off its row.** -/
theorem Anchor.blind (A : Anchor col x Ξ u g) (ne : col g ≠ col u) (h : Team x col e) (home : ∀ b l, Leads x b l → (x l).1 = b) (low : ∀ k, Foll n (x k).1 → (x k).2 < Ξ - 1 / 4)
    (hf : Foll n (x f).1) (hd : 1 / 4 < |gap col x Ξ f|) (hp : Leads x β p) : ¬ Snd col x p := fun hS => by
  obtain ⟨a, -, hI⟩ := A.final ne h home low hp hS
  have := SevenSeenInside.final_near hI (inner_of h hf) (SevenLooseHalt.ne_of h hf hp)
  rw [SevenSeenOver.lev_gap] at this
  exact absurd this (not_le.2 hd)

/-- **A follower near its row at a height that `Fit` forbids freezes every follower near its row.** -/
theorem Anchor.frozen (A : Anchor col x Ξ u g) (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hi : Foll n (x i).1)
    (hT : Turn col x i ρ z) (near : |gap col x Ξ i| ≤ 1 / 4) (hf : Foll n (x f).1) (bad : ¬ SevenHaltSix.Fit col x f (gap col x Ξ f)) : z = x i := by
  rcases look_read h ho hi hT home with hz | ⟨a, X, V, -⟩
  · exact hz
  exfalso
  obtain rfl := A.own V near
  obtain rfl := A.level V rfl
  by_cases hif : i = f
  · subst hif
    refine bad ⟨V.own.1, fun h0 => ?_⟩
    obtain ⟨β, p, hp, hc, ht, H⟩ := V.own.2 h0
    refine ⟨β, p, hp, ⟨hi, hc.symm, fun k hk hkc => ?_⟩, ht⟩
    by_cases hki : k = i
    · rw [hki]
    · exact H k hki hk (hkc.trans hc)
  · obtain ⟨h1, h2⟩ := V.others f (Ne.symm hif) hf
    refine bad ⟨h1, fun h0 => ?_⟩
    obtain ⟨β, p, hp, hc, ht, H, H'⟩ := h2 h0
    refine ⟨β, p, hp, ⟨hf, hc.symm, fun k hk hkc => ?_⟩, ht⟩
    by_cases hki : k = i
    · rw [hki]; exact H' (by rw [← hki]; exact hkc.trans hc)
    · exact H k hki hk (hkc.trans hc)

/-- **Then one of the two leaders is blind**: the followers have the same heights in `x` and `x'`; if `p` has a good view in `x`, the other leader has none in `x'`. -/
theorem Anchor.other_blind (A : Anchor col x Ξ u g) (A' : Anchor col x' Ξ u g) (ne : col g ≠ col u) (h : Team x col e) (h' : Team x' col e)
    (home : ∀ b l, Leads x b l → (x l).1 = b) (home' : ∀ b l, Leads x' b l → (x' l).1 = b) (low : ∀ k, Foll n (x k).1 → (x k).2 < Ξ - 1 / 4)
    (same : ∀ j, Foll n (x j).1 → (x' j).2 = (x j).2) (hf : Foll n (x f).1) (bad : ¬ SevenHaltSix.Fit col x f (gap col x Ξ f)) {β' : ℝ} (hp : Leads x β p)
    (hp' : Leads x' β' p') (hne : p ≠ p') (hS : Snd col x p) : ¬ Snd col x' p' := by
  intro hS'
  obtain ⟨a, -, hI⟩ := A.final ne h home low hp hS
  obtain ⟨a', -, hI'⟩ := A'.final ne h' home' (fun k hk => by have hk := (h.same_foll h').1 hk; rw [same k hk]; exact low k hk) hp' hS'
  refine bad ⟨by rw [← SevenSeenOver.lev_gap]; exact SevenSeenInside.final_near hI (inner_of h hf) (SevenLooseHalt.ne_of h hf hp), fun h0 => ?_⟩
  obtain ⟨β₁, q, hq, hc, h3, h4⟩ := SevenSeenInside.final_off hI (inner_of h hf) (SevenLooseHalt.ne_of h hf hp) (SevenHaltSix.lev_ne h0)
  have ht := SevenHaltSix.towards_lev h4
  have hqc : col f = col q := by
    by_cases hqp : q = p
    · subst hqp
      have hf' := (h.same_foll h').2 hf
      have sg : gap col x' Ξ f = gap col x Ξ f := by unfold gap; rw [same f hf]
      obtain ⟨β₂, q₂, hq₂, hc₂, -, k4⟩ := SevenSeenInside.final_off hI' (inner_of h' hf') (SevenLooseHalt.ne_of h' hf' hp') (SevenHaltSix.lev_ne (by rw [sg]; exact h0))
      have ht₂ := SevenHaltSix.towards_lev k4
      rw [sg] at ht₂
      obtain rfl := h'.towards_one hq₂.1 hq.1 hf' ht₂ (SevenHaltSix.towards_same h h' hf ht) (mul_self_pos.2 h0)
      obtain rfl := h'.lead_one hq₂ ((h.same_lead h').2 hq)
      rw [ite_eq_right hne] at hc₂
      exact hc₂.symm
    · rw [ite_eq_right hqp] at hc; exact hc.symm
  exact ⟨β₁, q, hq, ⟨hf, hqc, fun k hk hkc => h3 k (SevenLooseHalt.ne_of h hk hp) (inner_of h hk) (hkc.trans hqc.symm)⟩, ht⟩

end anchor

/-! ## An anchor over time -/

section moored

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i u : Fin w.1.n}
  {s t T N J : ℕ} {Ξ B D₀ H : ℝ}

/-- What does not change: an open run, `u` and `g`. -/
structure Moor (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' u g : Fin w.1.n) (B D₀ : ℝ) (N T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  nonneg : 0 ≤ B
  rel : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l t ∧ SevenLooseBreak.Rel r α c B l' t
  size : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)
  iu : Inner w.1.n (plc r α c 0 u).1
  ig : Inner w.1.n (plc r α c 0 g).1
  ne : w.1.col g ≠ w.1.col u
  mid : Between w.1.col (plc r α c 0) u
  deep : (palette w.1.col).card + 1 / 2 ≤ D₀

/-- **The state that lasts**: `u` rests on its row under `Ξ`; `g` is near its row with its target; all followers are below `Ξ - 1/4` and not too deep; the leaders are on their base columns or
outside. -/
structure Moored (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' u g : Fin w.1.n) (Ξ D₀ : ℝ) (t : ℕ) : Prop where
  u0 : gap w.1.col (plc r α c t) Ξ u = 0
  u1 : (tgt r α c t u).2 - rowOf w.1.col Ξ u = 0
  g0 : |gap w.1.col (plc r α c t) Ξ g| ≤ 1 / 4
  g1 : |(tgt r α c t g).2 - rowOf w.1.col Ξ g| ≤ 1 / 4
  low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < Ξ - 1 / 4 ∧ (tgt r α c t i).2 < Ξ - 1 / 4
  dp : ∀ i, Inner w.1.n (plc r α c t i).1 → -D₀ ≤ gap w.1.col (plc r α c t) Ξ i ∧ -D₀ ≤ (tgt r α c t i).2 - rowOf w.1.col Ξ i
  rim : SevenHaltSix.Rim r α c b l t
  rim' : SevenHaltSix.Rim r α c b' l' t

theorem Moored.symm (S : Moored r α c b b' l l' u g Ξ D₀ t) : Moored r α c b' b l' l u g Ξ D₀ t := ⟨S.u0, S.u1, S.g0, S.g1, S.low, S.dp, S.rim', S.rim⟩

namespace Moor

variable (A : Moor r α c e b b' l l' u g B D₀ N T)
include A

theorem symm : Moor r α c e b' b l' l u g B D₀ N T := ⟨A.opn.symm, A.nonneg, fun t ht => (A.rel t ht).symm, A.size, A.iu, A.ig, A.ne, A.mid, A.deep⟩

theorem anchor (S : Moored r α c b b' l l' u g Ξ D₀ t) : Anchor w.1.col (plc r α c t) Ξ u g := by
  have D := A.opn.duo
  refine ⟨(D.inner t A.iu).foll, (D.inner t A.ig).foll, fun h => A.ne (by rw [h]), fun β hb => ?_, S.u0, S.g0⟩
  obtain ⟨k, hk, kc, lt⟩ := A.mid β hb
  exact ⟨k, D.inner t hk, kc, by rw [D.column t hk, D.column t A.iu]; exact lt⟩

theorem no_home (S : Moored r α c b b' l l' u g Ξ D₀ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH, -⟩
  have D := A.opn.duo
  exact A.ne (SevenHaltSix.level_colour S.g0 (by rw [S.u0, abs_zero]; norm_num) ((hH g (D.inner t A.ig)).trans (hH u (D.inner t A.iu)).symm))

/-- What the places look like while both leaders are exactly on their base columns. -/
theorem home_at (S : Moored r α c b b' l l' u g Ξ D₀ t) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ ∀ k, Foll w.1.n (plc r α c t k).1 → (plc r α c t k).2 < Ξ - 1 / 4 := by
  have K := SevenHaltSix.at_home (Ξ := Ξ) (K := fun _ _ => True) A.opn.duo (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  exact ⟨K.team, K.home, fun k hk => (S.low k (inner_of K.team hk)).1⟩

/-- A good view of any robot needs both leaders exactly on their base columns. -/
theorem zero_of_good (S : Moored r α c b b' l l' u g Ξ D₀ t) (hS : Snd w.1.col (plc r α c t) i) : offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  exact ⟨le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 i hS) S.rim.1,
    le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' i hS) S.rim'.1⟩

theorem rim_next (S : Moored r α c b b' l l' u g Ξ D₀ t) (ht : t ≤ T) : SevenHaltSix.Rim r α c b' l' (t + 1) := by
  have D := A.opn.duo
  obtain ⟨R1, R2, R3⟩ := S.rim'
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact SevenReturns.offs_mix D.b0' _ _ _
    unfold SevenHaltSix.Rim
    rw [e2, e3]
    refine ⟨by nlinarith, R2, fun h3 => ?_⟩
    by_contra h4
    have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) R2
    have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => h4 (R3 h)) R1
    rw [h5, h6] at h3
    simp at h3
  · unfold SevenHaltSix.Rim
    rw [e2]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨z1, z2⟩ := A.zero_of_good S hS
      obtain ⟨tm, home, low⟩ := A.home_at S z1 z2
      obtain ⟨a, ha, hI⟩ := (A.anchor S).final A.ne tm home low (D.lead' t) hS
      have h3 := (SevenHaltSix.final_look tm D.even (D.lead' t) home hT (A.opn.no_wait ht) ha hI ⟨u, (A.anchor S).fu, S.u0⟩).1
      rw [h3, z2, offs_base D.b0']
      exact ⟨le_rfl, le_rfl, id⟩
    · have h3 := (D.bad_mono hl ⟨A.no_home S, hS⟩).1
      exact ⟨R1, (le_min (by norm_num) R1).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩

/-- A follower that looks while a leader is outside stays. -/
theorem home_or_stay (S : Moored r α c b b' l l' u g Ξ D₀ t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) :
    tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  have out : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → tgt r α c (t + 1) i = plc r α c t i :=
    fun hp h3 => SevenLastMono.out_stay A.opn ht hi hT hp h3
  rcases S.rim.1.eq_or_lt with z1 | z1
  · rcases S.rim'.1.eq_or_lt with z2 | z2
    · exact .inr ⟨z1.symm, z2.symm⟩
    · exact .inl (out (D.lead' t) z2)
  · exact .inl (out (D.lead t) z1)

/-- One event of a follower, in heights above its row: a stop on its way, or a look from its target, which changes nothing unless both leaders are at home. -/
theorem event (S : Moored r α c b b' l l' u g Ξ D₀ t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1) :
    (∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c (t + 1) i = tgt r α c t i ∧ (tgt r α c t i = plc r α c t i → plc r α c (t + 1) i = plc r α c t i) ∧
      gap w.1.col (plc r α c (t + 1)) Ξ i = gap w.1.col (plc r α c t) Ξ i + β * ((tgt r α c t i).2 - rowOf w.1.col Ξ i - gap w.1.col (plc r α c t) Ξ i)) ∨
    (tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) i = plc r α c t i ∧ (tgt r α c (t + 1) i = plc r α c t i ∨
      (offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0) ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i))) := by
  rcases A.opn.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
  · refine .inl ⟨β, b0, b1, e2, fun h => by rw [e1, h, mix_self], ?_⟩
    unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
  · exact .inr ⟨e0, congrFun e2 i, (A.home_or_stay S ht hi hT).imp id fun h => ⟨h, hT⟩⟩

/-- **One event keeps the state.** -/
theorem next (S : Moored r α c b b' l l' u g Ξ D₀ t) (ht : t ≤ T) : Moored r α c b b' l l' u g Ξ D₀ (t + 1) := by
  have D := A.opn.duo
  have C := A.anchor S
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 → |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4 →
      |gap w.1.col (plc r α c (t + 1)) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4 := by
    intro i hi h1 h2
    rcases A.event S ht hi with ⟨β, b0, b1, e1, -, e2⟩ | ⟨-, e2, h | ⟨⟨z1, z2⟩, hT⟩⟩
    · rw [e1, e2]
      have := SevenLastFalls.near_mix (q := 0) (by simpa using h1) (by simpa using h2) b0 b1
      exact ⟨by simpa using this, h2⟩
    · rw [h]; unfold gap; rw [e2]; exact ⟨h1, h1⟩
    · obtain ⟨tm, home, -⟩ := A.home_at S z1 z2
      refine ⟨by unfold gap; rw [e2]; exact h1, (C.look_near tm D.even home hi.foll hT h1).1⟩
  have hu := D.inner t A.iu
  have uu : gap w.1.col (plc r α c (t + 1)) Ξ u = 0 ∧ (tgt r α c (t + 1) u).2 - rowOf w.1.col Ξ u = 0 := by
    rcases A.event S ht hu with ⟨β, b0, b1, e1, -, e2⟩ | ⟨-, e2, h | ⟨⟨z1, z2⟩, hT⟩⟩
    · rw [e1, e2, S.u0, S.u1]; exact ⟨by ring, rfl⟩
    · rw [h]; unfold gap; rw [e2]; exact ⟨S.u0, S.u0⟩
    · obtain ⟨tm, home, -⟩ := A.home_at S z1 z2
      exact ⟨by unfold gap; rw [e2]; exact S.u0, (C.look_near tm D.even home hu.foll hT (by rw [S.u0, abs_zero]; norm_num)).2 rfl⟩
  have gg := near g (D.inner t A.ig) S.g0 S.g1
  have rest : ∀ i, Inner w.1.n (plc r α c t i).1 → ((plc r α c (t + 1) i).2 < Ξ - 1 / 4 ∧ (tgt r α c (t + 1) i).2 < Ξ - 1 / 4) ∧
      -D₀ ≤ gap w.1.col (plc r α c (t + 1)) Ξ i ∧ -D₀ ≤ (tgt r α c (t + 1) i).2 - rowOf w.1.col Ξ i := by
    intro i hi
    obtain ⟨l1, l2⟩ := S.low i hi
    obtain ⟨d1, d2⟩ := S.dp i hi
    rcases A.event S ht hi with ⟨β, b0, b1, e1, -, e2⟩ | ⟨-, e2, h | ⟨⟨z1, z2⟩, hT⟩⟩
    · have e3 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by unfold gap at e2; linarith
      rw [e1, e2, e3]
      exact ⟨⟨way_lt l1 l2 b0 b1, l2⟩, way_ge d1 d2 b0 b1, d2⟩
    · rw [h]; unfold gap; rw [e2]; exact ⟨⟨l1, l1⟩, d1, d1⟩
    · obtain ⟨tm, home, -⟩ := A.home_at S z1 z2
      obtain ⟨-, -, k1, k2⟩ := C.look_any tm D.even home hi.foll hT l1 d1 A.deep
      unfold gap; rw [e2]; exact ⟨⟨l1, k1⟩, d1, k2⟩
  exact ⟨uu.1, uu.2, gg.1, gg.2, fun i hi => (rest i (D.inner t hi)).1, fun i hi => (rest i (D.inner t hi)).2, A.symm.rim_next S.symm ht, A.rim_next S ht⟩

theorem keeps (S : Moored r α c b b' l l' u g Ξ D₀ s) : ∀ t, s ≤ t → t ≤ T → Moored r α c b b' l l' u g Ξ D₀ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => A.next (ih (by omega)) (by omega)

/-- **What targets keep, places get within one epoch.**  `P i` is a set of heights of `i` above its row that is closed under stops on the way and under looks. -/
theorem holds {P : Fin w.1.n → ℝ → Prop} (S : Moored r α c b b' l l' u g Ξ D₀ s)
    (cv : ∀ i (v v' β : ℝ), P i v → P i v' → 0 ≤ β → β ≤ 1 → P i (v + β * (v' - v)))
    (look : ∀ t i z, Moored r α c b b' l l' u g Ξ D₀ t → Inner w.1.n (plc r α c t i).1 → Team (plc r α c t) w.1.col e →
      (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → Turn w.1.col (plc r α c t) i (δ / α) z → P i (gap w.1.col (plc r α c t) Ξ i) →
      P i (z.2 - rowOf w.1.col Ξ i))
    (h : ∀ i, Inner w.1.n (plc r α c 0 i).1 → P i ((tgt r α c s i).2 - rowOf w.1.col Ξ i)) :
    (∀ t, s ≤ t → t ≤ T → ∀ i, Inner w.1.n (plc r α c 0 i).1 → P i ((tgt r α c t i).2 - rowOf w.1.col Ξ i)) ∧
      ∀ v, r.Epoch s v → ∀ t, v ≤ t → t ≤ T → ∀ i, Inner w.1.n (plc r α c 0 i).1 → P i (gap w.1.col (plc r α c t) Ξ i) := by
  have D := A.opn.duo
  have k1 : ∀ t, s ≤ t → t ≤ T → ∀ i, Inner w.1.n (plc r α c 0 i).1 → P i ((tgt r α c t i).2 - rowOf w.1.col Ξ i) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih =>
      intro hT i hi
      have i1 := ih (by omega) i hi
      have S' := A.keeps S t ht (by omega)
      rcases A.event S' (by omega) (D.inner t hi) with ⟨-, -, -, e1, -, -⟩ | ⟨e0, -, h | ⟨⟨z1, z2⟩, hTu⟩⟩
      · rw [e1]; exact i1
      · rw [h, ← e0]; exact i1
      · obtain ⟨tm, home, -⟩ := A.home_at S' z1 z2
        exact look t i _ S' (D.inner t hi) tm home hTu (by rw [e0] at i1; exact i1)
  refine ⟨k1, fun v E t hv hT i hi => ?_⟩
  obtain ⟨q, q1, q2, -, q3, -⟩ := SevenLooseCut.next_look D E i
  have key : ∀ t, q ≤ t → t ≤ T → P i (gap w.1.col (plc r α c t) Ξ i) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; unfold gap; rw [q3]; exact h i hi
    | succ t ht ih =>
      intro hT
      have i1 := ih (by omega)
      rcases A.event (A.keeps S t (by omega) (by omega)) (by omega) (D.inner t hi) with ⟨β, b0, b1, -, -, e2⟩ | ⟨-, e2, -⟩
      · rw [e2]; exact cv _ _ _ _ i1 (k1 t (by omega) (by omega) i hi) b0 b1
      · unfold gap; rw [e2]; exact i1
  exact key t (by omega) hT

/-- A leader outside ends the start, so the leader is on its base column with its target, up to `N + 3` epochs before the end. -/
theorem column (S : Moored r α c b b' l l' u g Ξ D₀ t) (hE : r.EpochsBetween (N + 2 + 1) t T) : offs b' (plc r α c t l').1 = 0 ∧ offs b' (tgt r α c t l').1 = 0 := by
  obtain ⟨R1, R2, R3⟩ := S.rim'
  have z : offs b' (tgt r α c t l').1 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) R2
    obtain ⟨q, E, hE⟩ := hE
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look A.opn.duo E l'
    exact A.opn.outside_end A.nonneg A.rel (s := v) ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩ (fun τ m1 m2 => A.no_home (A.keeps S τ (by omega) m2)) A.size
      (epochs_earlier v2.le hE)
  exact ⟨le_antisymm (not_lt.1 fun h => (R3 h).ne' z) R1, z⟩

/-- **A blind leader ends the start.** -/
theorem blind_ends (S : Moored r α c b b' l l' u g Ξ D₀ s) (hB : ∀ τ, s ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l')
    (hJ : B + 3 * (palette w.1.col).card + 3 + D₀ ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := A.opn.duo
  have hu := epochs_le hE
  refine SevenLastMono.blind_end (F := Ξ - (palette w.1.col).card - 1 / 2 - D₀) (y := rowOf w.1.col Ξ u) A.opn A.nonneg A.rel A.size A.iu J s S.rim'
    (fun τ h1 h2 => ⟨A.no_home (A.keeps S τ h1 h2), hB τ h1 h2⟩) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_ hE
  · have h3 := ((A.keeps S τ h1 h2).dp i hi).1
    have h4 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    rw [gap_eq] at h3; linarith
  · have K := A.keeps S τ h1 h2
    have h3 : (plc r α c τ u).2 - rowOf w.1.col Ξ u = 0 := K.u0
    rw [h3, K.u1, abs_zero]; norm_num
  · have h1 := ((A.rel s hu).2 u (D.inner s A.iu)).2.1
    have h2 := (S.low u (D.inner s A.iu)).1
    linarith

end Moor

/-- **An anchor ends the start in time**, every even `n ≥ 6`, **moves of all followers pending, with no condition on the targets of the followers beside `u` and `g`** but a bound on
their depth.  Both leaders are on their base columns with their targets, at any height. -/
theorem over_of_anchor (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 + D₀ ≤ J * (δ / α))
    (hD : (palette w.1.col).card + 1 / 2 ≤ D₀) (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (hu : Inner w.1.n (plc r α c t u).1) (hg : Inner w.1.n (plc r α c t g).1) (ne : w.1.col g ≠ w.1.col u) (mid : Between w.1.col (plc r α c t) u)
    (u0 : gap w.1.col (plc r α c t) Ξ u = 0) (u1 : (tgt r α c t u).2 - rowOf w.1.col Ξ u = 0)
    (g0 : |gap w.1.col (plc r α c t) Ξ g| ≤ 1 / 4) (g1 : |(tgt r α c t g).2 - rowOf w.1.col Ξ g| ≤ 1 / 4)
    (low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < Ξ - 1 / 4 ∧ (tgt r α c t i).2 < Ξ - 1 / 4)
    (dp : ∀ i, Inner w.1.n (plc r α c t i).1 → -D₀ ≤ gap w.1.col (plc r α c t) Ξ i ∧ -D₀ ≤ (tgt r α c t i).2 - rowOf w.1.col Ξ i)
    (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1) + 2) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have back : ∀ {i τ}, Inner w.1.n (plc r α c τ i).1 → Inner w.1.n (plc r α c 0 i).1 := fun h => D.inner 0 h
  have A : Moor r α c e b b' l l' u g (H + 4 * (palette w.1.col).card + 5) D₀ N T := by
    refine ⟨O, hB, hR, by linarith, back hu, back hg, ne, fun β hβ => ?_, hD⟩
    obtain ⟨k, hk, kc, lt⟩ := mid β hβ
    exact ⟨k, back hk, kc, by rw [D.column 0 hk, D.column 0 hu]; exact lt⟩
  have S : Moored r α c b b' l l' u g Ξ D₀ t :=
    ⟨u0, u1, g0, g1, low, dp, SevenHaltSix.rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, SevenHaltSix.rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2⟩
  have tm₀ : Team (plc r α c t) w.1.col e := team_in D (by rw [(hb _ _ (D.lead t)).1, offs_base D.b0]) (by rw [(hb _ _ (D.lead' t)).1, offs_base D.b0'])
  have eh : J + N + 4 ≤ haltEpochs J N (SevenStartEnds.size δ w.1) := by unfold haltEpochs; omega
  obtain ⟨t₁, E₁, F₁⟩ := hE
  have F₁ : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1) + 1) t₁ T := F₁
  have q1 : t ≤ t₁ := epochs_le (a := 1) ⟨t₁, E₁, le_rfl⟩
  have q2 := epochs_le F₁
  have hJ' : H + 4 * (palette w.1.col).card + 5 + 3 * (palette w.1.col).card + 3 + D₀ ≤ J * (δ / α) := by linarith
  by_cases far : ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ 1 / 4 < |(tgt r α c t f).2 - rowOf w.1.col Ξ f|
  · -- a target more than `1/4` off its row: no good view once it has been reached
    obtain ⟨f, hf, hd⟩ := far
    have key : ∀ τ, t₁ ≤ τ → τ ≤ T → 1 / 4 < |gap w.1.col (plc r α c τ) Ξ f| := by
      rcases lt_abs.1 hd with hd | hd
      · have := (A.holds (P := fun i v => i = f → 1 / 4 < v) S (fun i v v' β h1 h2 b0 b1 hi => way_gt (h1 hi) (h2 hi) b0 b1)
          (fun τ i z S' hi tm home hT h1 hif => ((A.anchor S').look_any tm D.even home hi.foll hT (S'.low i hi).1 (S'.dp i hi).1 hD).2.1 (h1 hif))
          (fun i _ hif => by rw [hif]; exact hd)).2 t₁ E₁
        exact fun τ h1 h2 => lt_abs.2 (.inl (this τ h1 h2 f hf rfl))
      · have := (A.holds (P := fun i v => i = f → v < -(1 / 4)) S (fun i v v' β h1 h2 b0 b1 hi => way_lt (h1 hi) (h2 hi) b0 b1)
          (fun τ i z S' hi tm home hT h1 hif => ((A.anchor S').look_any tm D.even home hi.foll hT (S'.low i hi).1 (S'.dp i hi).1 hD).1 (h1 hif))
          (fun i _ hif => by rw [hif]; linarith)).2 t₁ E₁
        exact fun τ h1 h2 => lt_abs.2 (.inr (by linarith [this τ h1 h2 f hf rfl]))
    refine A.blind_ends (A.keeps S t₁ q1 q2) (fun τ h1 h2 hS => ?_) hJ' (epochs_fewer F₁ (by omega))
    have S' := A.keeps S τ (by omega) h2
    obtain ⟨z1, z2⟩ := A.zero_of_good S' hS
    obtain ⟨tm, home, lw⟩ := A.home_at S' z1 z2
    exact (A.anchor S').blind ne tm home lw (D.inner τ hf).foll (key τ h1 h2) (D.lead' τ) hS
  push Not at far
  by_cases fit : ∀ f, Inner w.1.n (plc r α c 0 f).1 → SevenHaltSix.Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Ξ f)
  · -- all targets are allowed
    obtain ⟨k1, k2⟩ := A.holds (P := fun i v => (i = u → v = 0) ∧ SevenHaltSix.Fit w.1.col (plc r α c t) i v) S
      (fun i v v' β h1 h2 b0 b1 => ⟨fun hi => by rw [h1.1 hi, h2.1 hi]; ring, h1.2.mix h2.2 b0 b1⟩)
      (fun τ i z S' hi tm home hT h1 => by
        have C := A.anchor S'
        by_cases hiu : i = u
        · have := (C.look_near tm D.even home hi.foll hT (h1.2.1)).2 hiu
          rw [this]; exact ⟨fun _ => rfl, SevenHaltSix.Fit.zero⟩
        · refine ⟨fun h => absurd h hiu, (SevenHaltSix.fit_look tm D.even hi.foll hT home (h1.2.same tm₀ tm) ⟨u, Ne.symm hiu, C.fu, C.zero, fun β p hp hc => ?_⟩).same tm tm₀⟩
          obtain ⟨k, hk, kc, lt⟩ := C.mid β hp.1
          exact absurd (hc.2.2 k hk.foll (kc.trans hc.2.1)) (not_le.2 lt))
      (fun i hi => ⟨fun h => by rw [h]; exact u1, fit i hi⟩)
    have S₁ := A.keeps S t₁ q1 q2
    have c' := A.column S₁ (epochs_fewer F₁ (by omega))
    have c₁ := A.symm.column S₁.symm (epochs_fewer F₁ (by omega))
    have tm := team_in D c₁.1.le c'.1.le
    refine hO (SevenHaltSix.over_of_fit (Ξ := Ξ) (R := H + 4 * (palette w.1.col).card + 5) D hn hF hH hN (by linarith) hP (fun β p hp => ?_)
      (fun f hf => ⟨(k2 t₁ E₁ t₁ le_rfl q2 f (back hf)).2.same tm₀ tm, (k1 t₁ q1 q2 f (back hf)).2.same tm₀ tm⟩) (epochs_fewer F₁ (Nat.le_succ _)))
    have lw := (S₁.low u (D.inner t₁ A.iu)).1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨SevenHaltSix.base_of_offs D.b0 c₁.1, SevenHaltSix.base_of_offs D.b0 c₁.2, by linarith [((hR t₁ q2).1 u (D.inner t₁ A.iu)).2.1]⟩
    · exact ⟨SevenHaltSix.base_of_offs D.b0' c'.1, SevenHaltSix.base_of_offs D.b0' c'.2, by linarith [((hR t₁ q2).2 u (D.inner t₁ A.iu)).2.1]⟩
  -- all targets are near their rows, one of them is forbidden
  push Not at fit
  obtain ⟨f, hf, bad⟩ := fit
  obtain ⟨d, hd⟩ : ∃ d, d = (tgt r α c t f).2 - rowOf w.1.col Ξ f := ⟨_, rfl⟩
  rw [← hd] at bad
  obtain ⟨-, k2⟩ := A.holds (P := fun i v => |v| ≤ 1 / 4 ∧ (i = f → v = d)) S
    (fun i v v' β h1 h2 b0 b1 => ⟨by
      have := SevenLastFalls.near_mix (q := 0) (by simpa using h1.1) (by simpa using h2.1) b0 b1
      simpa using this, fun hi => by rw [h1.2 hi, h2.2 hi]; ring⟩)
    (fun τ i z S' hi tm home hT h1 => by
      have C := A.anchor S'
      refine ⟨(C.look_near tm D.even home hi.foll hT h1.1).1, fun hif => ?_⟩
      have := C.frozen tm D.even home hi.foll hT h1.1 hi.foll (by rw [h1.2 hif, hif]; exact fun h => bad (h.same tm tm₀))
      rw [this]; exact h1.2 hif)
    (fun i hi => ⟨far i hi, fun h => by rw [h, hd]⟩)
  have near := k2 t₁ E₁
  -- from `t₁` on nobody gets a new target
  have stay : ∀ i, Inner w.1.n (plc r α c 0 i).1 → ∀ q, t₁ ≤ q → tgt r α c q i = plc r α c q i → ∀ τ, q ≤ τ → τ ≤ T → plc r α c τ i = plc r α c q i ∧ tgt r α c τ i = plc r α c q i := by
    intro i hi q hq h0 τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, h0⟩
    | succ τ hτ ih =>
      intro hT
      obtain ⟨i1, i2⟩ := ih (by omega)
      have S' := A.keeps S τ (by omega) (by omega)
      rcases A.event S' (by omega) (D.inner τ hi) with ⟨-, -, -, e1, e2, -⟩ | ⟨-, e2, h | ⟨⟨z1, z2⟩, hTu⟩⟩
      · exact ⟨(e2 (i2.trans i1.symm)).trans i1, e1.trans i2⟩
      · exact ⟨e2.trans i1, h.trans i1⟩
      · obtain ⟨tm, home, -⟩ := A.home_at S' z1 z2
        refine ⟨e2.trans i1, ((A.anchor S').frozen tm D.even home (D.inner τ hi).foll hTu (near τ (by omega) (by omega) i hi).1 (D.inner τ hf).foll ?_).trans i1⟩
        rw [(near τ (by omega) (by omega) f hf).2 rfl]; exact fun h => bad (h.same tm tm₀)
  obtain ⟨t₂, E₂, F₂⟩ : r.EpochsBetween (J + (N + 2 + 1) + 1 + 1) t₁ T := epochs_fewer F₁ (by omega)
  have F₂ : r.EpochsBetween (J + (N + 2 + 1) + 1) t₂ T := F₂
  have q3 : t₁ ≤ t₂ := epochs_le (a := 1) ⟨t₂, E₂, le_rfl⟩
  have q4 := epochs_le F₂
  have rest : ∀ i, Inner w.1.n (plc r α c 0 i).1 → ∀ τ, t₂ ≤ τ → τ ≤ T → plc r α c τ i = plc r α c t₂ i := by
    intro i hi τ h1 h2
    obtain ⟨q, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₂ i
    have := stay i hi q v1 (v4.trans v3.symm)
    exact (this τ (by omega) h2).1.trans (this t₂ v2.le q4).1.symm
  have S₂ := A.keeps S t₂ (by omega) q4
  have one : (∀ τ, t₂ ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l') ∨ ∀ τ, t₂ ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l := by
    by_contra hno
    push Not at hno
    obtain ⟨⟨τ, h1, h2, hS⟩, τ', h1', h2', hS'⟩ := hno
    have K := A.keeps S τ (by omega) h2
    have K' := A.keeps S τ' (by omega) h2'
    obtain ⟨z1, z2⟩ := A.zero_of_good K hS
    obtain ⟨z1', z2'⟩ := A.zero_of_good K' hS'
    obtain ⟨tm, home, lw⟩ := A.home_at K z1 z2
    obtain ⟨tm', home', -⟩ := A.home_at K' z1' z2'
    have hne : l' ≠ l := fun h => D.ne (wide_unique D.n5 (D.lead τ).1 (D.lead' τ).1 (D.lead τ).2 (h ▸ (D.lead' τ).2))
    refine (A.anchor K).other_blind (A.anchor K') ne tm tm' home home' lw (fun j hj => ?_) (D.inner τ hf).foll ?_ (D.lead' τ) (D.lead τ') hne hS hS'
    · have hj := back (inner_of tm hj)
      rw [rest j hj τ h1 h2, rest j hj τ' h1' h2']
    · rw [(near τ (by omega) h2 f hf).2 rfl]; exact fun h => bad (h.same tm tm₀)
  rcases one with h | h
  · exact A.blind_ends S₂ h hJ' F₂
  · exact A.symm.blind_ends S₂.symm h hJ' F₂

/-- **The state while `g` has a deep old target**: `u` rests on its row under `Ξ`; the followers beside `g` are near their rows, places and targets; `g` is more than `1/2` below `u`, place and
target, and its target more than `1/4` below its row; the leader `l'` is below `u`, place and target; both leaders are on their base columns or outside. -/
structure Deep (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' u g : Fin w.1.n) (Ξ D₀ y : ℝ) (t : ℕ) : Prop where
  u0 : (plc r α c t u).2 = y ∧ (tgt r α c t u).2 = y
  near : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4
  gp : (plc r α c t g).2 < y - 1 / 2 ∧ (tgt r α c t g).2 < y - 1 / 2
  gt : (tgt r α c t g).2 - rowOf w.1.col Ξ g < -(1 / 4)
  dp : -D₀ ≤ gap w.1.col (plc r α c t) Ξ g ∧ -D₀ ≤ (tgt r α c t g).2 - rowOf w.1.col Ξ g
  low : (plc r α c t l').2 < y ∧ (tgt r α c t l').2 < y
  rim : SevenHaltSix.Rim r α c b l t
  rim' : SevenHaltSix.Rim r α c b' l' t

/-- **A deep old target of `g` and a leader below the others: the start is over in time**, every even `n`.  All followers but `g` are near their rows with their targets, `u` rests on its row
and is `Between`; `g` is more than `1/2` below `u` with its target, and the target is more than `1/4` below its row.  Both leaders are on their base columns with their targets, `l'` below `u`. -/
theorem over_of_deep {k : Fin w.1.n} (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 + D₀ ≤ J * (δ / α))
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (two : ∀ i, w.1.col i = w.1.col u ∨ w.1.col i = w.1.col g)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (hu : Inner w.1.n (plc r α c t u).1) (hg : Inner w.1.n (plc r α c t g).1) (hk : Inner w.1.n (plc r α c t k).1) (ku : k ≠ u) (kg : k ≠ g) (ug : u ≠ g)
    (mid : Between w.1.col (plc r α c t) u) (u0 : gap w.1.col (plc r α c t) Ξ u = 0) (u1 : tgt r α c t u = plc r α c t u)
    (near : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4)
    (gp : (plc r α c t g).2 < (plc r α c t u).2 - 1 / 2 ∧ (tgt r α c t g).2 < (plc r α c t u).2 - 1 / 2) (gt : (tgt r α c t g).2 - rowOf w.1.col Ξ g < -(1 / 4))
    (dp : -D₀ ≤ gap w.1.col (plc r α c t) Ξ g ∧ -D₀ ≤ (tgt r α c t g).2 - rowOf w.1.col Ξ g)
    (low : (plc r α c t l').2 < (plc r α c t u).2 ∧ (tgt r α c t l').2 < (plc r α c t u).2) (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have back : ∀ {i τ}, Inner w.1.n (plc r α c τ i).1 → Inner w.1.n (plc r α c 0 i).1 := fun h => D.inner 0 h
  obtain ⟨y, hy⟩ : ∃ y, y = (plc r α c t u).2 := ⟨_, rfl⟩
  rw [← hy] at gp low
  have hyΞ : y = rowOf w.1.col Ξ u := by rw [hy]; exact sub_eq_zero.1 u0
  have S : Deep r α c b b' l l' u g Ξ D₀ y t := ⟨⟨hy.symm, by rw [u1, hy]⟩, near, gp, gt, dp, low,
    SevenHaltSix.rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, SevenHaltSix.rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2⟩
  have anchor : ∀ {τ}, Deep r α c b b' l l' u g Ξ D₀ y τ → Anchor w.1.col (plc r α c τ) Ξ u k := fun {τ} S => by
    refine ⟨(D.inner τ (back hu)).foll, (D.inner τ (back hk)).foll, ku, fun β hβ => ?_, by unfold gap; rw [S.u0.1, hyΞ, sub_self], (S.near k kg (D.inner τ (back hk))).1⟩
    obtain ⟨j, hj, jc, lt⟩ := mid β hβ
    exact ⟨j, D.inner τ (back hj), jc, by rw [D.column τ hj, D.column τ hu]; exact lt⟩
  have no_home : ∀ {τ}, Deep r α c b b' l l' u g Ξ D₀ y τ → ¬ ∃ H, HomeX (plc r α c τ) H := by
    rintro τ S ⟨H, hH, -⟩
    linarith [hH u (D.inner τ (back hu)), hH g (D.inner τ (back hg)), S.gp.1, S.u0.1]
  have zero : ∀ {τ i}, Deep r α c b b' l l' u g Ξ D₀ y τ → Snd w.1.col (plc r α c τ) i → offs b (plc r α c τ l).1 = 0 ∧ offs b' (plc r α c τ l').1 = 0 := fun {τ i} S hS =>
    ⟨le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead τ) h D.b0 i hS) S.rim.1, le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' τ) h D.b0' i hS) S.rim'.1⟩
  have at_home : ∀ {τ}, offs b (plc r α c τ l).1 = 0 → offs b' (plc r α c τ l').1 = 0 → Team (plc r α c τ) w.1.col e ∧ ∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β :=
    fun {τ} z1 z2 => by
      have K := SevenHaltSix.at_home (Ξ := Ξ) (K := fun _ _ => True) D (fun _ _ => ⟨trivial, trivial⟩) z1 z2
      exact ⟨K.team, K.home⟩
  -- a look of a leader
  have lead : ∀ {τ β p}, τ ≤ T → Deep r α c b b' l l' u g Ξ D₀ y τ → Leads (plc r α c τ) β p → r.Looks τ p → 0 ≤ offs β (plc r α c τ p).1 → Snd w.1.col (plc r α c τ) p →
      (tgt r α c (τ + 1) p).1 = β ∧ (tgt r α c (τ + 1) p).2 ≤ (plc r α c τ p).2 := fun {τ β p} hτ S hp hl _ hS => by
    obtain ⟨z1, z2⟩ := zero S hS
    obtain ⟨tm, home⟩ := at_home z1 z2
    obtain ⟨a, ha, hI⟩ := (anchor S).final_low tm home (D.lead' τ) (by rw [S.u0.1]; exact S.low.1) hp hS
    obtain ⟨h1, h2⟩ := SevenHaltSix.final_look tm D.even hp home (D.look hl).2.2 (O.no_wait hτ) ha hI ⟨u, (anchor S).fu, (anchor S).zero⟩
    refine ⟨h1, h2 fun β q hq => ?_⟩
    obtain ⟨f, f1, f2⟩ := hP q ((D.third hq).imp And.right And.right)
    exact ⟨f, (D.inner τ f1).foll, f2⟩
  have next : ∀ τ, τ ≤ T → Deep r α c b b' l l' u g Ξ D₀ y τ → Deep r α c b b' l l' u g Ξ D₀ y (τ + 1) := by
    intro τ hτ S
    have C := anchor S
    have ev : ∀ i, Inner w.1.n (plc r α c τ i).1 → (∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c (τ + 1) i = tgt r α c τ i ∧
        (plc r α c (τ + 1) i).2 = (plc r α c τ i).2 + β * ((tgt r α c τ i).2 - (plc r α c τ i).2)) ∨
        (tgt r α c τ i = plc r α c τ i ∧ plc r α c (τ + 1) i = plc r α c τ i ∧ (tgt r α c (τ + 1) i = plc r α c τ i ∨
          (Team (plc r α c τ) w.1.col e ∧ ∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β) ∧ Turn w.1.col (plc r α c τ) i (δ / α) (tgt r α c (τ + 1) i))) := by
      intro i hi
      rcases D.one τ i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
      · exact .inl ⟨β, b0, b1, e2, by rw [e1]; rfl⟩
      refine .inr ⟨e0, congrFun e2 i, ?_⟩
      have out : ∀ {β p}, Leads (plc r α c τ) β p → 0 < offs β (plc r α c τ p).1 → tgt r α c (τ + 1) i = plc r α c τ i :=
        fun hp h3 => SevenLastMono.out_stay O hτ hi hT hp h3
      rcases S.rim.1.eq_or_lt with z1 | z1
      · rcases S.rim'.1.eq_or_lt with z2 | z2
        · exact .inr ⟨at_home z1.symm z2.symm, hT⟩
        · exact .inl (out (D.lead' τ) z2)
      · exact .inl (out (D.lead τ) z1)
    have rims : ∀ {β p}, Leads (plc r α c τ) β p → β ≠ 0 → SevenHaltSix.Rim r α c β p τ → SevenHaltSix.Rim r α c β p (τ + 1) := by
      rintro β p hp hβ ⟨R1, R2, R3⟩
      rcases D.one τ p with ⟨s, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · have e3 : offs β (plc r α c (τ + 1) p).1 = offs β (plc r α c τ p).1 + s * (offs β (tgt r α c τ p).1 - offs β (plc r α c τ p).1) := by
          rw [e1]; exact SevenReturns.offs_mix hβ _ _ _
        unfold SevenHaltSix.Rim
        rw [e2, e3]
        refine ⟨by nlinarith, R2, fun h3 => ?_⟩
        by_contra h4
        have h5 : offs β (tgt r α c τ p).1 = 0 := le_antisymm (not_lt.1 h4) R2
        have h6 : offs β (plc r α c τ p).1 = 0 := le_antisymm (not_lt.1 fun h => h4 (R3 h)) R1
        rw [h5, h6] at h3
        simp at h3
      · unfold SevenHaltSix.Rim
        rw [e2]
        by_cases hS : Snd w.1.col (plc r α c τ) p
        · rw [(lead hτ S hp hl R1 hS).1, offs_base hβ]
          refine ⟨R1, le_rfl, fun h => absurd hS ?_⟩
          exact SevenMixed.out_not_snd hp h hβ p
        · have h3 : min (2 / 5) (offs β (plc r α c τ p).1) ≤ offs β (tgt r α c (τ + 1) p).1 := by
            rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (D.symm.bad_mono hl ⟨no_home S, hS⟩).1
            · exact (D.bad_mono hl ⟨no_home S, hS⟩).1
          exact ⟨R1, (le_min (by norm_num) R1).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩
    have gg : ((plc r α c (τ + 1) g).2 < y - 1 / 2 ∧ (tgt r α c (τ + 1) g).2 < y - 1 / 2) ∧ (tgt r α c (τ + 1) g).2 - rowOf w.1.col Ξ g < -(1 / 4) ∧
        -D₀ ≤ gap w.1.col (plc r α c (τ + 1)) Ξ g ∧ -D₀ ≤ (tgt r α c (τ + 1) g).2 - rowOf w.1.col Ξ g := by
      have ig := D.inner τ (back hg)
      rcases ev g ig with ⟨β, b0, b1, e1, e2⟩ | ⟨e0, e2, h⟩
      · unfold gap; rw [e1, e2]
        refine ⟨⟨way_lt S.gp.1 S.gp.2 b0 b1, S.gp.2⟩, S.gt, ?_, S.dp.2⟩
        have := way_ge S.dp.1 S.dp.2 b0 b1
        unfold gap at this; linarith
      · have g0 : gap w.1.col (plc r α c τ) Ξ g < -(1 / 4) := by have := S.gt; rw [e0] at this; exact this
        have : tgt r α c (τ + 1) g = plc r α c τ g := by
          rcases h with h | ⟨⟨tm, home⟩, hT⟩
          · exact h
          · exact C.stuck tm D.even home ig.foll hT two (by rw [S.u0.1]; exact S.gp.1) g0
        unfold gap; rw [this, e2]; exact ⟨⟨S.gp.1, S.gp.1⟩, g0, S.dp.1, S.dp.1⟩
    have nn : ∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → (|gap w.1.col (plc r α c (τ + 1)) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c (τ + 1) i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4) ∧
        (i = u → (plc r α c (τ + 1) u).2 = y ∧ (tgt r α c (τ + 1) u).2 = y) := by
      intro i hig hi
      obtain ⟨h1, h2⟩ := S.near i hig hi
      rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e0, e2, h⟩
      · refine ⟨⟨?_, by rw [e1]; exact h2⟩, ?_⟩
        · have := SevenLastFalls.near_mix (q := 0) (by simpa using h1) (by simpa using h2) b0 b1
          unfold gap at this ⊢; rw [e2]
          rw [show (plc r α c τ i).2 + β * ((tgt r α c τ i).2 - (plc r α c τ i).2) - rowOf w.1.col Ξ i = (plc r α c τ i).2 - rowOf w.1.col Ξ i +
            β * ((tgt r α c τ i).2 - rowOf w.1.col Ξ i - ((plc r α c τ i).2 - rowOf w.1.col Ξ i)) - 0 by ring]
          exact this
        · rintro rfl; rw [e1, e2, S.u0.1, S.u0.2]; exact ⟨by ring, rfl⟩
      · have key : |(tgt r α c (τ + 1) i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4 ∧ (i = u → (tgt r α c (τ + 1) i).2 - rowOf w.1.col Ξ i = 0) := by
          rcases h with h | ⟨⟨tm, home⟩, hT⟩
          · rw [h]; exact ⟨h1, by rintro rfl; exact C.zero⟩
          · exact C.look_near tm D.even home hi.foll hT h1
        refine ⟨⟨by unfold gap; rw [e2]; exact h1, key.1⟩, ?_⟩
        rintro rfl
        exact ⟨by rw [e2]; exact S.u0.1, by rw [hyΞ]; exact sub_eq_zero.1 (key.2 rfl)⟩
    have ll : (plc r α c (τ + 1) l').2 < y ∧ (tgt r α c (τ + 1) l').2 < y := by
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rw [e2, e1]; exact ⟨way_lt S.low.1 S.low.2 b0 b1, S.low.2⟩
      · refine ⟨by rw [e2]; exact S.low.1, lt_of_le_of_lt ?_ S.low.1⟩
        by_cases hS : Snd w.1.col (plc r α c τ) l'
        · exact (lead hτ S (D.lead' τ) hl S.rim'.1 hS).2
        · exact (D.bad_mono hl ⟨no_home S, hS⟩).2
    exact ⟨(nn u ug (D.inner τ (back hu))).2 rfl, fun i hig hi => (nn i hig (D.inner τ hi)).1, gg.1, gg.2.1, gg.2.2, ll, rims (D.lead τ) D.b0 S.rim, rims (D.lead' τ) D.b0' S.rim'⟩
  have keeps : ∀ τ, t ≤ τ → τ ≤ T → Deep r α c b b' l l' u g Ξ D₀ y τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => next τ (by omega) (ih (by omega))
  rw [show J + N + 5 = J + (N + 2 + 1) + 1 + 1 by ring] at hE
  obtain ⟨t₁, E₁, F₁⟩ := hE
  have F₁ : r.EpochsBetween (J + (N + 2 + 1) + 1) t₁ T := F₁
  have q2 := epochs_le F₁
  obtain ⟨q, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E₁ g
  -- once `g` has landed it is off its row for ever
  have land : ∀ τ, q ≤ τ → τ ≤ T → gap w.1.col (plc r α c τ) Ξ g < -(1 / 4) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; unfold gap; rw [v3]; exact gt
    | succ τ hτ ih =>
      intro hT
      have i1 := ih (by omega)
      have i2 := (keeps τ (by omega) (by omega)).gt
      rcases D.one τ g with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
      · have := way_lt i1 i2 b0 b1
        unfold gap at this ⊢; rw [e1]
        show (plc r α c τ g).2 + β * ((tgt r α c τ g).2 - (plc r α c τ g).2) - _ < _
        linarith
      · rw [e2]; exact i1
  have S₁ := keeps t₁ (by omega) q2
  refine SevenLastMono.blind_end (B := H + 4 * (palette w.1.col).card + 5) (F := Ξ - (palette w.1.col).card - 1 / 2 - D₀) (y := y) O hB hR (by linarith) (back hu) J t₁ S₁.rim'
    (fun τ h1 h2 => ?_) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_ F₁
  · have K := keeps τ (by omega) h2
    refine ⟨no_home K, fun hS => ?_⟩
    obtain ⟨z1, z2⟩ := zero K hS
    obtain ⟨tm, home⟩ := at_home z1 z2
    obtain ⟨a, -, hI⟩ := (anchor K).final_low tm home (D.lead' τ) (by rw [K.u0.1]; exact K.low.1) (D.lead' τ) hS
    have hf := (D.inner τ (back hg)).foll
    have := SevenSeenInside.final_near hI (inner_of tm hf) (SevenLooseHalt.ne_of tm hf (D.lead' τ))
    rw [SevenSeenOver.lev_gap] at this
    linarith [(abs_le.1 this).1, land τ (by omega) h2]
  · have K := keeps τ (by omega) h2
    have h4 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    have h3 : -D₀ ≤ gap w.1.col (plc r α c τ) Ξ i := by
      by_cases hig : i = g
      · rw [hig]; exact K.dp.1
      · linarith [(abs_le.1 (K.near i hig hi).1).1]
    rw [gap_eq] at h3; linarith
  · have K := keeps τ (by omega) h2
    rw [K.u0.1, K.u0.2, sub_self, abs_zero]; norm_num
  · have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col u) := by exact_mod_cast rk_pos (mem_palette w.1.col u)
    have h4 : y ≤ Ξ := by rw [hyΞ]; unfold rowOf row; linarith
    linarith [S₁.low.2]

end moored

/-! ## Six robots: the farther follower of the other half is an anchor -/

section sixEnds

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k u₁ u₂ : Fin w.1.n}
  {t T N J : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} {a : Fin w.1.m}

/-- `u₂` lies between `k` and `u₁`, which have its colour. -/
theorem quad_mid (D : Duo r α c e b b' l l') (G : SevenLastSix.Quad r α c b' b g k u₁ u₂) (t : ℕ) : Between w.1.col (plc r α c t) u₂ := by
  intro β hβ
  have h1 : ∃ j, Inner w.1.n (plc r α c t j).1 ∧ w.1.col j = w.1.col u₂ ∧ |(plc r α c t j).1 - b| < |(plc r α c t u₂).1 - b| :=
    ⟨k, G.fk t, G.c2.symm, (SevenLastSix.halves_apart D t (G.fk t) (G.f2 t) (G.ok t) (G.o2 t)).2.1⟩
  have h2 : ∃ j, Inner w.1.n (plc r α c t j).1 ∧ w.1.col j = w.1.col u₂ ∧ |(plc r α c t j).1 - b'| < |(plc r α c t u₂).1 - b'| :=
    ⟨u₁, G.f1 t, G.c1.trans G.c2.symm, G.lt t⟩
  rcases (base_even D.even).1 hβ with h | h <;> rcases (base_even D.even).1 (D.lead t).1 with h3 | h3 <;> rcases (base_even D.even).1 (D.lead' t).1 with h4 | h4 <;> first
    | exact absurd (h3.trans h4.symm) D.ne
    | (rw [h.trans h3.symm]; exact h1)
    | (rw [h.trans h4.symm]; exact h2)

/-- **`n = 6`: the farther follower `u₂` of the other half rests, `g` is near its place in the pattern: the start is over in time**, in heights only.  At some time both leaders are on their base
columns with their targets, at any height; `u₂` rests; the height of `g` over `u₂` is at most `1/4` off that of their rows, place and target; no follower is, or is sent, higher than
`1/4` below the level that the place of `u₂` gives; and the places are not too deep.  The targets of `k` and `u₁` may be old and for a wrong rank, both at once. -/
theorem near_ends6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (G : SevenLastSix.Quad r α c b' b g k u₁ u₂)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (rest : tgt r α c t u₂ = plc r α c t u₂)
    (gp : |(plc r α c t g).2 - (plc r α c t u₂).2 - (rk (palette w.1.col) (w.1.col u₂) - rk (palette w.1.col) (w.1.col g))| ≤ 1 / 4)
    (gt : |(tgt r α c t g).2 - (plc r α c t u₂).2 - (rk (palette w.1.col) (w.1.col u₂) - rk (palette w.1.col) (w.1.col g))| ≤ 1 / 4)
    (low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < (plc r α c t u₂).2 + rk (palette w.1.col) (w.1.col u₂) + 1 / 4 ∧
      (tgt r α c t i).2 < (plc r α c t u₂).2 + rk (palette w.1.col) (w.1.col u₂) + 1 / 4)
    (deep : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t u₂).2 - 2 * (palette w.1.col).card - 2 ≤ (plc r α c t i).2)
    (hE : r.EpochsBetween (haltEpochs (J + J) N (SevenStartEnds.size δ w.1) + 2) t T) : False := by
  have O := K.O
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hJ := K.hJ
  have hH0 := K.low.1
  have tT := epochs_le hE
  have rr : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) ∧ (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := fun i =>
    ⟨by exact_mod_cast rk_pos (mem_palette w.1.col i), by exact_mod_cast rk_le _ _⟩
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, Ξ = (plc r α c t u₂).2 + rk (palette w.1.col) (w.1.col u₂) + 1 / 2 := ⟨_, rfl⟩
  have rw₁ : ∀ i, rowOf w.1.col Ξ i = Ξ - rk (palette w.1.col) (w.1.col i) - 1 / 2 := fun i => by unfold rowOf row; ring
  have u0 : gap w.1.col (plc r α c t) Ξ u₂ = 0 := by unfold gap; rw [rw₁, hΞ]; ring
  obtain ⟨v, hv, h⟩ := over_of_anchor (Ξ := Ξ) (D₀ := 4 * (palette w.1.col).card + 3) D K.n6 O.frame K.low K.hN (J := J + J) (by push_cast; linarith) (by linarith) K.hP hb
    (G.f2 t) (G.fg t) (by rw [G.c2]; exact G.ne.symm) (quad_mid D G t) u0 (by rw [rest]; exact u0)
    (by unfold gap; rw [rw₁, hΞ]; convert gp using 2; ring) (by rw [rw₁, hΞ]; convert gt using 2; ring)
    (fun i hi => by obtain ⟨h1, h2⟩ := low i hi; constructor <;> linarith)
    (fun i hi => by
      have h1 := deep i hi
      have h2 := SevenLastPending.depth O (D.inner 0 hi) t tT
      have h3 := rr i
      have h4 := rr u₂
      unfold gap; rw [rw₁, hΞ]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]) hE
  exact O.opn v hv h

/-- **`n = 6`: `u₂` rests, `k` and `u₁` are at most `1/4` off its height with their targets, `g` is more than `1/2` below with its target, and its target is more than `1/4` below its place in the
pattern; one leader is below `u₂`: the start is over in time.**  Both leaders are on their base columns with their targets. -/
theorem deep_ends6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (G : SevenLastSix.Quad r α c b' b g k u₁ u₂)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (rest : tgt r α c t u₂ = plc r α c t u₂)
    (near : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → |(plc r α c t i).2 - (plc r α c t u₂).2| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - (plc r α c t u₂).2| ≤ 1 / 4)
    (gp : (plc r α c t g).2 < (plc r α c t u₂).2 - 1 / 2 ∧ (tgt r α c t g).2 < (plc r α c t u₂).2 - 1 / 2)
    (gt : (tgt r α c t g).2 - (plc r α c t u₂).2 - (rk (palette w.1.col) (w.1.col u₂) - rk (palette w.1.col) (w.1.col g)) < -(1 / 4))
    (deep : (plc r α c t u₂).2 - 2 * (palette w.1.col).card - 2 ≤ (plc r α c t g).2)
    (low : ((plc r α c t l).2 < (plc r α c t u₂).2 ∧ (tgt r α c t l).2 < (plc r α c t u₂).2) ∨
      ((plc r α c t l').2 < (plc r α c t u₂).2 ∧ (tgt r α c t l').2 < (plc r α c t u₂).2)) (hE : r.EpochsBetween (J + J + N + 5) t T) : False := by
  have O := K.O
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hJ := K.hJ
  have hH0 := K.low.1
  have tT := epochs_le hE
  have rr : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) ∧ (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := fun i =>
    ⟨by exact_mod_cast rk_pos (mem_palette w.1.col i), by exact_mod_cast rk_le _ _⟩
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, Ξ = (plc r α c t u₂).2 + rk (palette w.1.col) (w.1.col u₂) + 1 / 2 := ⟨_, rfl⟩
  have rw₁ : ∀ i, rowOf w.1.col Ξ i = Ξ - rk (palette w.1.col) (w.1.col i) - 1 / 2 := fun i => by unfold rowOf row; ring
  have u0 : gap w.1.col (plc r α c t) Ξ u₂ = 0 := by unfold gap; rw [rw₁, hΞ]; ring
  have cg : w.1.col u₂ ≠ w.1.col g := by rw [G.c2]; exact G.ne
  have ca : w.1.col u₂ = a := K.one _ (fun h => cg (by rw [h])) (G.f2 0)
  have two : ∀ i, w.1.col i = w.1.col u₂ ∨ w.1.col i = w.1.col g := fun i => by
    rw [ca]; exact SevenLastSixLeft.two_only K i
  have tg := SevenLastPending.depth O (G.fg 0) t tT
  have r1 := rr g
  have r2 := rr u₂
  have gd : -(4 * (palette w.1.col).card + 3 : ℝ) ≤ gap w.1.col (plc r α c t) Ξ g ∧ -(4 * (palette w.1.col).card + 3 : ℝ) ≤ (tgt r α c t g).2 - rowOf w.1.col Ξ g := by
    unfold gap; rw [rw₁, hΞ]; constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]
  have nr : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4 := fun i hi h => by
    have hc : w.1.col i = w.1.col u₂ := by rw [ca]; exact K.one i hi (D.inner 0 h)
    obtain ⟨h1, h2⟩ := near i hi h
    unfold gap; rw [rw₁, hΞ, hc]
    exact ⟨by convert h1 using 2; ring, by convert h2 using 2; ring⟩
  have gt' : (tgt r α c t g).2 - rowOf w.1.col Ξ g < -(1 / 4) := by rw [rw₁, hΞ]; linarith
  have ku : k ≠ u₂ := (SevenLastSix.halves_apart D t (G.fk t) (G.f2 t) (G.ok t) (G.o2 t)).1
  have kg : k ≠ g := fun h => G.ne (by rw [h])
  have ug : u₂ ≠ g := fun h => cg (by rw [h])
  have hJ' : H + 7 * (palette w.1.col).card + 8 + (4 * (palette w.1.col).card + 3) ≤ ((J + J : ℕ) : ℝ) * (δ / α) := by push_cast; linarith
  rcases low with low | low
  · obtain ⟨v, hv, h⟩ := over_of_deep (Ξ := Ξ) (J := J + J) D.symm O.frame K.low.symm K.hN hJ' (fun p hp => K.hP p hp.symm) two hb (G.f2 t) (G.fg t) (G.fk t)
      ku kg ug (quad_mid D G t) u0 rest nr gp gt' gd low hE
    exact O.opn v hv h
  · obtain ⟨v, hv, h⟩ := over_of_deep (Ξ := Ξ) (J := J + J) D O.frame K.low K.hN hJ' K.hP two hb (G.f2 t) (G.fg t) (G.fk t)
      ku kg ug (quad_mid D G t) u0 rest nr gp gt' gd low hE
    exact O.opn v hv h

end sixEnds

/-! ## Six robots: a service under a level above the followers at rest

For `n ≥ 8` every service that is seen in this part of the run has the level `R` (`SevenLastPairLost.Site.svc`): a third follower of a half rests there.  For `n = 6` this is false. -/

section six

open SevenLooseRun (st Ends cells6 leads0 leads5 five6 base6 fol6)

/-- The colours: `g` is robot `1`, next to the left base; it has the greater rank, and so has the left leader. -/
def tint : Fin 6 → Fin 2 := ![1, 1, 0, 0, 0, 0]

theorem tint_pal : palette tint = Finset.univ := by unfold palette; decide
theorem tint_card : (palette tint).card = 2 := by rw [tint_pal]; rfl
theorem tint_rk0 : rk (palette tint) 0 = 1 := by rw [tint_pal]; unfold rk; decide
theorem tint_rk1 : rk (palette tint) 1 = 2 := by rw [tint_pal]; unfold rk; decide

theorem inner_four : ∀ j : Fin 6, j ≠ 0 → j ≠ 5 → j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide

/-- The left leader at the signal point for robot `2` under `X`. -/
def leftAt (X : ℝ) : ℝ × ℝ := (-(5 / 2) + √2 / 6, X - √2 / 6)
/-- The right leader at the signal point for robot `3` under `X`. -/
def rightAt (X : ℝ) : ℝ × ℝ := (5 / 2 - √2 / 6, X - √2 / 6)

/-- **The places**: robots `2` and `3`, the farther followers of their halves, are at the height `0`; the nearer ones, `1` and `4`, are exactly on their rows under `X`; both leaders are at signal
points under `X`. -/
def lifted (X : ℝ) : Fin 6 → ℝ × ℝ := st (leftAt X) (rightAt X) (X - 5 / 2) 0 0 (X - 3 / 2)

theorem sig2 (X : ℝ) : sig 6 2 (-(5 / 2)) X (-(1 / 2)) 1 = leftAt X := by
  have h : ang 6 2 (-(5 / 2)) (-(1 / 2)) 1 = Real.pi / 4 := by
    unfold ang; rw [show (-(1 / 2) - -(5 / 2) : ℝ) = 2 by norm_num, abs_of_pos (by norm_num)]; push_cast; ring
  unfold sig leftAt; rw [h, show (-(1 / 2) - -(5 / 2) : ℝ) = 2 by norm_num, Real.sign_of_pos (by norm_num), Real.cos_pi_div_four, Real.sin_pi_div_four]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem lifted_ends (X : ℝ) : Ends (leftAt X) (rightAt X) := by
  obtain ⟨-, h1, h2⟩ := SevenLooseInner.q3
  unfold Ends leftAt rightAt; simp only; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem lifted_cells (X : ℝ) : Settle.Cells (lifted X) (Equiv.refl _) := cells6 (lifted_ends X)

theorem lifted_foll {X : ℝ} {j : Fin 6} : Foll 6 (lifted X j).1 → j ≠ 0 ∧ j ≠ 5 := fun h => by
  refine ⟨fun hj => ?_, fun hj => ?_⟩ <;> subst hj
  · refine h _ (SevenLooseRun.baseL) ?_
    obtain ⟨-, h1, h2⟩ := SevenLooseInner.q3
    show |(-(5 / 2) + √2 / 6 : ℝ) - -(5 / 2)| < 1 / 3
    rw [abs_lt]; constructor <;> linarith
  · refine h _ (SevenLooseRun.baseR) ?_
    obtain ⟨-, h1, h2⟩ := SevenLooseInner.q3
    show |(5 / 2 - √2 / 6 : ℝ) - 5 / 2| < 1 / 3
    rw [abs_lt]; constructor <;> linarith

theorem foll_lifted (X : ℝ) {j : Fin 6} (h : j ≠ 0 ∧ j ≠ 5) : Foll 6 (lifted X j).1 := ((SevenRowGroups.fol_iff five6 (lifted_cells X)).1 (fol6.2 h)).foll

theorem lifted_team (X : ℝ) : Team (lifted X) tint (Equiv.refl _) := by
  refine ⟨five6, fun j => ?_, by decide, by decide⟩
  rcases lifted_cells X j with h | h
  · refine .inl ⟨h.1, ?_⟩
    have hl : Leads (lifted X) _ j := ⟨h.1, h.2⟩
    by_contra hn
    have hf : Foll 6 (lifted X j).1 := fun β hβ hN => hn (by rwa [← wide_unique five6 hβ h.1 (wide_of_near hN) h.2])
    exact ((SevenRowGroups.fol_iff five6 (lifted_cells X)).1 (fol6.2 (lifted_foll hf))) _ h.1 h.2
  · exact .inr h

theorem lifted_lead {X b : ℝ} {p : Fin 6} (h : Leads (lifted X) b p) : (b = 5 / 2 ∧ p = 5) ∨ (b = -(5 / 2) ∧ p = 0) := by
  rcases (base6 b).1 h.1 with rfl | rfl
  · exact .inl ⟨rfl, Settle.lead_one five6 (lifted_cells X) h (leads5 (lifted_ends X))⟩
  · exact .inr ⟨rfl, Settle.lead_one five6 (lifted_cells X) h (leads0 (lifted_ends X))⟩

theorem lifted_sig2 (X : ℝ) : signalFor tint (lifted X) (-(5 / 2)) X 2 = leftAt X := by
  unfold signalFor; rw [tint_card, show tint 2 = 0 by decide, tint_rk0]; exact sig2 X
theorem lifted_sig3 (X : ℝ) : signalFor tint (lifted X) (5 / 2) X 3 = rightAt X := by
  unfold signalFor; rw [tint_card, show tint 3 = 0 by decide, tint_rk0]; exact SevenLooseInner.sig3 X

theorem lifted_row0 (X : ℝ) {j : Fin 6} (h : tint j = 0) : rowOf tint X j = X - 3 / 2 := by
  unfold rowOf row; rw [h, tint_rk0]; push_cast; ring
theorem lifted_row1 (X : ℝ) {j : Fin 6} (h : tint j = 1) : rowOf tint X j = X - 5 / 2 := by
  unfold rowOf row; rw [h, tint_rk1]; push_cast; ring

/-- **A service in order under `X`**, for every `X` from `0` to `3/2`. -/
theorem lifted_order {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 3 / 2) : Service.InOrder tint (lifted X) (lifted X) X := by
  have tm := lifted_team X
  have r2 : rowOf tint X 2 = X - 3 / 2 := lifted_row0 X (by decide)
  have r3 : rowOf tint X 3 = X - 3 / 2 := lifted_row0 X (by decide)
  have f2 := foll_lifted X (j := 2) (by decide)
  have f3 := foll_lifted X (j := 3) (by decide)
  have o2 : Own (-(5 / 2)) (lifted X 2).1 := by show (0 : ℝ) ≤ -(1 / 2) * -(5 / 2); norm_num
  have o3 : Own (5 / 2) (lifted X 3).1 := by show (0 : ℝ) ≤ 1 / 2 * (5 / 2); norm_num
  have c2 : Clear tint (lifted X) (-(5 / 2)) X 2 := fun j hj ho hlt => by
    obtain ⟨n0, n5⟩ := lifted_foll hj
    have := inner_four j n0 n5
    rcases this with rfl | rfl | rfl | rfl
    · exact (lifted_row1 X (by decide)).symm
    · exact absurd hlt (lt_irrefl _)
    · have ho : (0 : ℝ) ≤ 1 / 2 * -(5 / 2) := ho; norm_num at ho
    · have ho : (0 : ℝ) ≤ 3 / 2 * -(5 / 2) := ho; norm_num at ho
  have c3 : Clear tint (lifted X) (5 / 2) X 3 := fun j hj ho hlt => by
    obtain ⟨n0, n5⟩ := lifted_foll hj
    have := inner_four j n0 n5
    rcases this with rfl | rfl | rfl | rfl
    · have ho : (0 : ℝ) ≤ -(3 / 2) * (5 / 2) := ho; norm_num at ho
    · have ho : (0 : ℝ) ≤ -(1 / 2) * (5 / 2) := ho; norm_num at ho
    · exact absurd hlt (lt_irrefl _)
    · exact (lifted_row0 X (by decide)).symm
  have e5 : lifted X 5 = onWay (5 / 2) X (signalFor tint (lifted X) (5 / 2) X 3) 1 := by rw [onWay_one, lifted_sig3]; rfl
  have e0 : lifted X 0 = onWay (-(5 / 2)) X (signalFor tint (lifted X) (-(5 / 2)) X 2) 1 := by rw [onWay_one, lifted_sig2]; rfl
  refine ⟨.inl ⟨⟨⟨1, 2, foll_lifted X (by decide), f2, by decide⟩, fun f hf => ⟨rfl, ?_⟩, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp ha _ => ?_⟩
  · obtain ⟨n0, n5⟩ := lifted_foll hf
    have := inner_four f n0 n5
    rcases this with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, .inr (lifted_row1 X (by decide)).symm⟩
    · exact .inr ⟨by rw [r2]; show X - 3 / 2 ≤ 0; linarith, le_rfl, h0, _, 0, leads0 (lifted_ends X), o2, (lifted_sig2 X).symm, rfl⟩
    · exact .inr ⟨by rw [r3]; show X - 3 / 2 ≤ 0; linarith, le_rfl, h0, _, 5, leads5 (lifted_ends X), o3, (lifted_sig3 X).symm, rfl⟩
    · exact .inl ⟨rfl, .inr (lifted_row0 X (by decide)).symm⟩
  · rcases lifted_lead hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨3, f3, o3, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, e5, e5, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨2, f2, o2, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, e0, e0, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · rcases lifted_lead hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := ordAt_ray (Ξ := X) tm hp.1 f3 o3 zero_le_one le_rfl fun _ => c3
      rw [← e5] at this; exact ⟨this, this⟩
    · have := ordAt_ray (Ξ := X) tm hp.1 f2 o2 zero_le_one le_rfl fun _ => c2
      rw [← e0] at this; exact ⟨this, this⟩
  · exfalso
    rcases lifted_lead hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha 2 f2 (by decide)
    · exact ha 1 (foll_lifted X (by decide)) (by decide)

/-- **For six robots the level of a service need not be the height `R` of the followers at rest**, although `g` is the only follower of its colour, the farther follower of each half is at `R`, all
followers are between `R - 5/2` and `R`, and both leaders are strictly inside and at most `1/3` below `R`.  Here `R = 0`, and the level is `1/30`. -/
theorem level_above : ¬ ∀ (col : Fin 6 → Fin 2) (x : Fin 6 → ℝ × ℝ) (R X : ℝ), Team x col (Equiv.refl _) → (∀ f, Foll 6 (x f).1 → f ≠ 1 → col f ≠ col 1) →
    ((x 2).2 = R ∧ (x 3).2 = R) → (∀ f, Foll 6 (x f).1 → R - 5 / 2 ≤ (x f).2 ∧ (x f).2 ≤ R) →
    (∀ β p, Leads x β p → offs β (x p).1 < 0 ∧ R - 1 / 3 ≤ (x p).2 ∧ (x p).2 ≤ R) → Service.InOrder col x x X → X = R := by
  intro h
  obtain ⟨-, q1, q2⟩ := SevenLooseInner.q3
  have key := h tint (lifted (1 / 30)) 0 (1 / 30) (lifted_team _) (fun f hf hf1 => ?_) ⟨rfl, rfl⟩ (fun f hf => ?_) (fun β p hp => ?_) (lifted_order (by norm_num) (by norm_num))
  · norm_num at key
  · have := lifted_foll hf
    revert hf1 this; clear hf; revert f; decide
  · obtain ⟨n0, n5⟩ := lifted_foll hf
    have := inner_four f n0 n5
    rcases this with rfl | rfl | rfl | rfl
    · show (0 : ℝ) - 5 / 2 ≤ 1 / 30 - 5 / 2 ∧ (1 / 30 - 5 / 2 : ℝ) ≤ 0; norm_num
    · show (0 : ℝ) - 5 / 2 ≤ 0 ∧ (0 : ℝ) ≤ 0; norm_num
    · show (0 : ℝ) - 5 / 2 ≤ 0 ∧ (0 : ℝ) ≤ 0; norm_num
    · show (0 : ℝ) - 5 / 2 ≤ 1 / 30 - 3 / 2 ∧ (1 / 30 - 3 / 2 : ℝ) ≤ 0; norm_num
  · rcases lifted_lead hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e1 : (lifted (1 / 30) 5).1 = 5 / 2 - √2 / 6 := rfl
      have e2 : (lifted (1 / 30) 5).2 = 1 / 30 - √2 / 6 := rfl
      rw [SevenLooseInner.offs_r, e1, e2]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have e1 : (lifted (1 / 30) 0).1 = -(5 / 2) + √2 / 6 := rfl
      have e2 : (lifted (1 / 30) 0).2 = 1 / 30 - √2 / 6 := rfl
      have e3 : offs (-(5 / 2)) (-(5 / 2) + √2 / 6) = -(√2 / 6) := by
        unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]; ring
      rw [e1, e2, e3]; refine ⟨?_, ?_, ?_⟩ <;> linarith

end six

/-! ## A last step at rest ends in time

A follower that looks from the row and goes off it sees a leader on **another** row, at least `1` away.  Such a leader never comes back to the home line before a good view. -/

section restStep

open SevenLastMono (Under Below falls_on rest_or_under drift_home lost_close views_row foreign_far over_of_quiet others_frozen service_of_good over_of_restGood stay_or_home home_in)
open SevenRowGroups (ne_zero)
open SevenHaltSix (Rim)
open SevenLoosePending (team_le)
open SevenLastSix (under_ends6)
open SevenLastHeld (row_read)
open SevenReturns (offs_mix)

section looks

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- **One look of a follower while the leaders are on their base columns**: as `SevenLastFalls.look_read`, but if the target is meant to be off the row of the colour it takes for its own, then
some leader is on its base column at the level or on **another row**. -/
theorem look_sent (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧
      (s ≠ 0 → ∃ β p, Leads x β p ∧ (x p).2 ≠ row X (rk (palette col) a) ∧ ((x p).2 = X ∨ ∃ k : ℕ, (x p).2 = row X k)) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := inner_of h hi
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
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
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
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → Three.Settled n (palette col) W X a → ∃ β p, Leads x β p ∧ (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) ∧
      ((x p).2 = X + (x i).2 ∨ ∃ k : ℕ, (x p).2 = row (X + (x i).2) k) := by
    rintro β ⟨hβ, -, q, hq, q1, -, q3⟩ hSt
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      have nr : Near (x p).1 β := by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num
      have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) a) := q3
      have hr : ∀ k : ℕ, row (X + (x i).2) k = row X k + (x i).2 := fun k => by unfold row; ring
      refine ⟨β, p, ⟨hβ, wide_of_near nr⟩, fun h => q3 (by rw [h, hr]; ring), ?_⟩
      rcases (hSt.1 β hβ _ hq nr).2 with h | ⟨k, -, -, h⟩
      · have h : (x p).2 - (x i).2 = X := h
        exact .inl (by linarith)
      · have h : (x p).2 - (x i).2 = row X k := h
        exact .inr ⟨k, by rw [hr]; linarith⟩
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have V : Views col x i a (X + (x i).2) := by
    refine ⟨ha, fun f hfi hf => ?_, ?_⟩
    · have h1 := hP _ (mem hfi) hf
      rw [offs f] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = col f := hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offs f] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc, fun hc => hC.2.1 _ own hi hc⟩
    · have h1 := hP _ own hi
      rw [offi] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = a := hLg _ own hi β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offi] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc⟩
  rcases hS with ⟨⟨⟨β', hN⟩, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), fun _ => needs β' hN hSt⟩
  · exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), fun _ => needs β' hN hSt⟩
  · exact .inl (stay ht)
  · exact .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), fun h => absurd rfl h⟩


/-- The destinations `(o₁, h₁)` of a break from `(o, h)`, for followers of least height `W`; `q` says that another leader is `2/5` outside and at most `1/10` above `W`. -/
def BreakTo (q : Prop) (κ W o h o₁ h₁ : ℝ) : Prop :=
  (o = 2 / 5 ∧ q) ∨ (o₁ = o ∧ h₁ = h) ∨ (o = 2 / 5 ∧ o₁ = 1 / 2 ∧ h₁ = h) ∨ h ≤ W - 2 * κ - 2 ∨ (W + 3 / 4 < h ∧ o₁ = 1 / 2 ∧ h₁ = h) ∨
    (o ≠ 2 / 5 ∧ o₁ = o ∧ (o < 2 / 5 → h ≤ W + 3 / 4))

/-- **One look of a leader in a view that is not good**, with the conditions of each case of the break. -/
theorem look_dest (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i) :
    ∃ W, (∃ g, Inner n (x g).1 ∧ (x g).2 = W) ∧ (∀ g, Inner n (x g).1 → W ≤ (x g).2) ∧ ∃ o₁ h₁ β, 0 ≤ β ∧ β ≤ 1 ∧
      offs b z.1 = offs b (x i).1 + β * (o₁ - offs b (x i).1) ∧ z.2 = (x i).2 + β * (h₁ - (x i).2) ∧
      BreakTo (∃ b' j, Leads x b' j ∧ offs b' (x j).1 = 2 / 5 ∧ (x j).2 ≤ W + 1 / 10) (palette col).card W (offs b (x i).1) (x i).2 o₁ h₁ := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hWt
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  refine ⟨w + (x i).2, ?_, fun g hg => ?_, offs b' t.1, t.2 + (x i).2, β, b0, b1, ?_, by rw [hz]; rfl, ?_⟩
  · obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
    exact ⟨j, h2, by rw [← hqw]; show (x j).2 = (x j).2 - (x i).2 + (x i).2; ring⟩
  · have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
    have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
    change w ≤ (x g).2 - (x i).2 at this
    linarith
  · rw [hz]; unfold partWay; simp only; exact offs_mix hb _ _ _
  · have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := SevenReturns.offs_half hb
    rcases hB with ⟨h, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, h3, h4⟩, rfl⟩ | ⟨-, ⟨h5, rfl⟩ | ⟨h5, rfl⟩⟩⟩ |
      ⟨h, ⟨h5, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨h6, rfl⟩⟩⟩
    · obtain ⟨j, -, rfl⟩ := (hQ l).1 hlQ
      have h4 : (x j).2 - (x i).2 ≤ w + 1 / 10 := h4
      exact .inl ⟨h, b'', j, ⟨hb'', hw''⟩, ho, by linarith⟩
    · exact .inr (.inl ⟨rfl, zero_add _⟩)
    · exact .inr (.inr (.inl ⟨h, half, zero_add _⟩))
    · exact .inr (.inr (.inr (.inl (by linarith))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨by linarith [h6.2], half, zero_add _⟩))))
    · refine .inr (.inr (.inr (.inr (.inr ⟨h, rfl, fun h7 => ?_⟩))))
      have : ¬ w + 3 / 4 < 0 := fun h' => h6 ⟨h7, h'⟩
      linarith [not_lt.1 this]

end looks

/-- **A leader that has not been at `2/5` close above the row**, from its place `(o, z)` to its target `(u, y)`: on one column less than `2/5` outside, and then it rests or is at most `3/4` above `R`;
or on one height more than `1/2` above `R`; or more than `2/5` outside. -/
def Upheld (R o z u y : ℝ) : Prop := (u = o ∧ o < 2 / 5 ∧ (y = z ∨ z ≤ R + 3 / 4)) ∨ (y = z ∧ R + 1 / 2 < z) ∨ (2 / 5 < o ∧ 2 / 5 < u)

/-- **A leader that is lost for the row**: on one height at least `1` above `R`, or more than `2/5` outside. -/
def Astray (R o z u y : ℝ) : Prop := (y = z ∧ R + 1 ≤ z) ∨ (2 / 5 < o ∧ 2 / 5 < u)

theorem Upheld.move {R o z u y β : ℝ} (h : Upheld R o z u y) (hy : y ≤ z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Upheld R (o + β * (u - o)) (z + β * (y - z)) u y := by
  rcases h with ⟨rfl, h2, h3⟩ | ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨by ring, by linarith [show u + β * (u - u) = u by ring], ?_⟩
    rcases h3 with rfl | h3
    · exact .inl (by ring)
    · exact .inr (by nlinarith)
  · exact .inr (.inl ⟨by ring, by linarith [show y + β * (y - y) = y by ring]⟩)
  · exact .inr (.inr ⟨way_gt h1 h2 b0 b1, h2⟩)

theorem Astray.move {R o z u y β : ℝ} (h : Astray R o z u y) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Astray R (o + β * (u - o)) (z + β * (y - z)) u y := by
  rcases h with ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨by ring, by linarith [show y + β * (y - y) = y by ring]⟩
  · exact .inr ⟨way_gt h1 h2 b0 b1, h2⟩

theorem Upheld.look {q : Prop} {κ W R o z o₁ h₁ β : ℝ} (h : Upheld R o z o z) (hq : ¬ q) (hκ : 0 ≤ κ) (hz : R ≤ z) (w0 : R - 1 / 4 ≤ W) (w1 : W ≤ R)
    (hD : BreakTo q κ W o z o₁ h₁) : Upheld R o z (o + β * (o₁ - o)) (z + β * (h₁ - z)) := by
  rcases hD with ⟨-, h1⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | h1 | ⟨h1, h2, rfl⟩ | ⟨h1, rfl, h3⟩
  · exact absurd h1 hq
  · rw [sub_self, sub_self, mul_zero, add_zero, add_zero]; exact h
  · refine .inr (.inl ⟨by ring, ?_⟩)
    rcases h with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · exact h
    · linarith
  · linarith
  · exact .inr (.inl ⟨by ring, by linarith⟩)
  · rcases lt_or_gt_of_ne h1 with h4 | h4
    · exact .inl ⟨by ring, h4, .inr (by linarith [h3 h4])⟩
    · exact .inr (.inr ⟨h4, by linarith [show o₁ + β * (o₁ - o₁) = o₁ by ring]⟩)

theorem Astray.look {q : Prop} {κ W R o z o₁ h₁ β : ℝ} (h : Astray R o z o z) (hq : ¬ q) (hκ : 0 ≤ κ) (hz : R ≤ z) (w1 : W ≤ R) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hD : BreakTo q κ W o z o₁ h₁) : Astray R o z (o + β * (o₁ - o)) (z + β * (h₁ - z)) := by
  have out : o₁ = 1 / 2 → h₁ = z → Astray R o z (o + β * (o₁ - o)) (z + β * (h₁ - z)) := by
    rintro rfl rfl
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact .inl ⟨by ring, h⟩
    · exact .inr ⟨h, way_gt h (by norm_num) b0 b1⟩
  rcases hD with ⟨-, h1⟩ | ⟨rfl, rfl⟩ | ⟨-, h2, h3⟩ | h1 | ⟨-, h2, h3⟩ | ⟨h1, rfl, h3⟩
  · exact absurd h1 hq
  · rw [sub_self, sub_self, mul_zero, add_zero, add_zero]; exact h
  · exact out h2 h3
  · linarith
  · exact out h2 h3
  · rcases lt_or_gt_of_ne h1 with h4 | h4
    · rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · linarith [h3 h4]
      · linarith
    · exact .inr ⟨h4, by linarith [show o₁ + β * (o₁ - o₁) = o₁ by ring]⟩

variable {b₀ : ℝ} {τ σ : ℕ}

/-- **A stretch from `s` to `τ` without a good view** in an open run: both leaders rest on their base columns at `s`, and rest on the home line to `R` at `τ`; all followers are at least at `R - 1/4`, and one
is at `R`. -/
structure Lull (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (R : ℝ) (T s τ : ℕ) : Prop where
  O : Opn r α c e b b' l l' T
  le : τ ≤ T
  quiet : ∀ σ, s ≤ σ → σ < τ → SevenLastMono.Quiet r α c l l' σ
  rims : ∀ σ, s ≤ σ → σ ≤ τ → Rim r α c b l σ ∧ Rim r α c b' l' σ
  foot : ∀ σ, s ≤ σ → σ ≤ τ → ∀ i, Inner w.1.n (plc r α c σ i).1 → R - 1 / 4 ≤ (plc r α c σ i).2
  on : ∀ σ, s ≤ σ → σ ≤ τ → ∃ i, Inner w.1.n (plc r α c σ i).1 ∧ (plc r α c σ i).2 = R
  first : tgt r α c s l = plc r α c s l ∧ offs b (plc r α c s l).1 = 0
  first' : tgt r α c s l' = plc r α c s l' ∧ offs b' (plc r α c s l').1 = 0
  last : tgt r α c τ l = plc r α c τ l ∧ offs b (plc r α c τ l).1 ≤ 2 / 5 ∧ (plc r α c τ l).2 = R + offs b (plc r α c τ l).1 / 4
  last' : tgt r α c τ l' = plc r α c τ l' ∧ offs b' (plc r α c τ l').1 ≤ 2 / 5 ∧ (plc r α c τ l').2 = R + offs b' (plc r α c τ l').1 / 4

namespace Lull

variable (U : Lull r α c e b b' l l' R T s τ)

include U

theorem symm : Lull r α c e b' b l' l R T s τ :=
  ⟨U.O.symm, U.le, fun σ h1 h2 => ⟨(U.quiet σ h1 h2).1, (U.quiet σ h1 h2).2.2, (U.quiet σ h1 h2).2.1⟩, fun σ h1 h2 => (U.rims σ h1 h2).symm, U.foot, U.on, U.first', U.first, U.last', U.last⟩

/-- In the stretch no leader is under `R`: it would not come up again. -/
theorem high (h1 : s ≤ σ) (h2 : σ ≤ τ) : R ≤ (tgt r α c σ l').2 ∧ (tgt r α c σ l').2 ≤ (plc r α c σ l').2 := by
  have D := U.O.duo
  refine ⟨?_, (falls_on D U.first'.1 σ h1 fun ρ h3 h4 => U.quiet ρ h3 (by omega)).1⟩
  have h3 := (D.aim_run (s := s) (T := τ) (o := min (2 / 5) (offs b' (tgt r α c σ l').1)) (h := (tgt r α c σ l').2) (fun t h3 h4 _ => ⟨(U.quiet t h3 h4).1, (U.quiet t h3 h4).2.2⟩)
    (min_le_left _ _) h1 (min_le_right _ _) le_rfl τ h2 le_rfl).2
  have h4 := (U.rims τ (h1.trans h2) le_rfl).2.1
  rw [U.last'.1, U.last'.2.2] at h3
  linarith

/-- One event for the leader `l'`: it moves, or it looks and breaks; no leader waits at `2/5` close above the row. -/
theorem event (h1 : s ≤ σ) (h2 : σ < τ) (K : Upheld R (offs b (plc r α c σ l).1) (plc r α c σ l).2 (offs b (tgt r α c σ l).1) (tgt r α c σ l).2)
    (K' : Upheld R (offs b' (plc r α c σ l').1) (plc r α c σ l').2 (offs b' (tgt r α c σ l').1) (tgt r α c σ l').2) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ offs b' (plc r α c (σ + 1) l').1 = offs b' (plc r α c σ l').1 + β * (offs b' (tgt r α c σ l').1 - offs b' (plc r α c σ l').1) ∧
      (plc r α c (σ + 1) l').2 = (plc r α c σ l').2 + β * ((tgt r α c σ l').2 - (plc r α c σ l').2) ∧ tgt r α c (σ + 1) l' = tgt r α c σ l') ∨
    (tgt r α c σ l' = plc r α c σ l' ∧ plc r α c (σ + 1) l' = plc r α c σ l' ∧ ∃ (q : Prop) (W o₁ h₁ β : ℝ), ¬ q ∧ R - 1 / 4 ≤ W ∧ W ≤ R ∧ 0 ≤ β ∧ β ≤ 1 ∧
      offs b' (tgt r α c (σ + 1) l').1 = offs b' (plc r α c σ l').1 + β * (o₁ - offs b' (plc r α c σ l').1) ∧
      (tgt r α c (σ + 1) l').2 = (plc r α c σ l').2 + β * (h₁ - (plc r α c σ l').2) ∧ BreakTo q (palette w.1.col).card W (offs b' (plc r α c σ l').1) (plc r α c σ l').2 o₁ h₁) := by
  have D := U.O.duo
  rcases D.one σ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl ⟨β, b0, b1, by rw [e1]; exact offs_mix D.b0' _ _ _, by rw [e1]; rfl, e2⟩
  · obtain ⟨W, ⟨f, f1, f2⟩, h3, o₁, h₁, β, b0, b1, k1, k2, k3⟩ := look_dest D.n5 (D.lead' σ) D.b0' hT (U.quiet σ h1 h2).1 (U.O.no_wait (by have := U.le; omega)) (U.quiet σ h1 h2).2.2
    obtain ⟨i, i1, i2⟩ := U.on σ h1 h2.le
    have w1 : W ≤ R := i2 ▸ h3 i i1
    refine .inr ⟨e0, by rw [e1], _, W, o₁, h₁, β, ?_, by rw [← f2]; exact U.foot σ h1 h2.le f f1, w1, b0, b1, k1, k2, k3⟩
    have low : ∀ {o z u y : ℝ}, Upheld R o z u y → o = 2 / 5 → z ≤ W + 1 / 10 → False := fun h h5 h6 => by
      rcases h with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ <;> linarith
    rintro ⟨β', j, hj, j1, j2⟩
    rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact low K j1 j2
    · exact low K' j1 j2

theorem kept_next (h1 : s ≤ σ) (h2 : σ < τ) (K : Upheld R (offs b (plc r α c σ l).1) (plc r α c σ l).2 (offs b (tgt r α c σ l).1) (tgt r α c σ l).2)
    (K' : Upheld R (offs b' (plc r α c σ l').1) (plc r α c σ l').2 (offs b' (tgt r α c σ l').1) (tgt r α c σ l').2) :
    Upheld R (offs b' (plc r α c (σ + 1) l').1) (plc r α c (σ + 1) l').2 (offs b' (tgt r α c (σ + 1) l').1) (tgt r α c (σ + 1) l').2 := by
  obtain ⟨y1, y2⟩ := U.high h1 h2.le
  rcases U.event h1 h2 K K' with ⟨β, b0, b1, e1, e2, e3⟩ | ⟨e0, e1, q, W, o₁, h₁, β, hq, w0, w1, b0, b1, e2, e3, hD⟩
  · rw [e1, e2, e3]; exact K'.move y2 b0 b1
  · rw [e0] at K'
    rw [e1, e2, e3]; exact K'.look hq (Nat.cast_nonneg _) (y1.trans y2) w0 w1 hD

theorem kept (h1 : s ≤ σ) : σ ≤ τ → Upheld R (offs b (plc r α c σ l).1) (plc r α c σ l).2 (offs b (tgt r α c σ l).1) (tgt r α c σ l).2 ∧
    Upheld R (offs b' (plc r α c σ l').1) (plc r α c σ l').2 (offs b' (tgt r α c σ l').1) (tgt r α c σ l').2 := by
  induction σ, h1 using Nat.le_induction with
  | base =>
    intro _
    refine ⟨?_, ?_⟩
    · rw [U.first.1]; exact .inl ⟨rfl, by rw [U.first.2]; norm_num, .inl rfl⟩
    · rw [U.first'.1]; exact .inl ⟨rfl, by rw [U.first'.2]; norm_num, .inl rfl⟩
  | succ σ h1 ih =>
    intro h2
    obtain ⟨k1, k2⟩ := ih (by omega)
    exact ⟨U.symm.kept_next h1 (by omega) k2 k1, U.kept_next h1 (by omega) k1 k2⟩

/-- **A leader on its base column at least `1` above the row does not come back to the home line** without a good view. -/
theorem not_above (h1 : s ≤ σ) (h2 : σ ≤ τ) (h3 : offs b' (plc r α c σ l').1 = 0) : (plc r α c σ l').2 < R + 1 := by
  by_contra h
  have h4 := not_lt.1 h
  have A : ∀ ρ, σ ≤ ρ → ρ ≤ τ → Astray R (offs b' (plc r α c ρ l').1) (plc r α c ρ l').2 (offs b' (tgt r α c ρ l').1) (tgt r α c ρ l').2 := by
    intro ρ h5
    induction ρ, h5 using Nat.le_induction with
    | base =>
      intro _
      rcases (U.kept h1 h2).2 with ⟨-, -, h | h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl ⟨h, h4⟩
      · linarith
      · exact .inl ⟨h, h4⟩
      · rw [h3] at h; norm_num at h
    | succ ρ h5 ih =>
      intro h6
      have A := ih (by omega)
      obtain ⟨y1, y2⟩ := U.high (h1.trans h5) (show ρ ≤ τ by omega)
      obtain ⟨k1, k2⟩ := U.kept (h1.trans h5) (by omega)
      rcases U.event (h1.trans h5) (by omega) k1 k2 with ⟨β, b0, b1, e1, e2, e3⟩ | ⟨e0, e1, q, W, o₁, h₁, β, hq, w0, w1, b0, b1, e2, e3, hD⟩
      · rw [e1, e2, e3]; exact A.move b0 b1
      · rw [e0] at A
        rw [e1, e2, e3]; exact A.look hq (Nat.cast_nonneg _) (y1.trans y2) w1 b0 b1 hD
  obtain ⟨-, k1, k2⟩ := U.last'
  rcases A τ h2 le_rfl with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith

/-- **In such a stretch no follower gets a target off the row from the row**: if the followers other than `g` have the colour `a` and rest at `R`, and `g` is at `R` at the end, then its target is on `R`. -/
theorem keeps_row {a : Fin w.1.m} (hn : 6 ≤ w.1.n) (hg : Inner w.1.n (plc r α c s g).1) (ha : a ∈ palette w.1.col)
    (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c s i).1 → w.1.col i = a) (froz : ∀ σ, s ≤ σ → σ ≤ τ → ∀ i, i ≠ g → Inner w.1.n (plc r α c s i).1 → (plc r α c σ i).2 = R)
    (near : ∀ σ, s ≤ σ → σ ≤ τ → |(plc r α c σ g).2 - R| ≤ 1 / 4) (h0 : tgt r α c s g = plc r α c s g) (hs : s ≤ τ) (hR : (plc r α c τ g).2 = R) :
    (tgt r α c τ g).2 = R := by
  have D := U.O.duo
  have key : ∀ σ, s ≤ σ → σ ≤ τ → (tgt r α c σ g).2 = R ∨ ((plc r α c σ g).2 < R ∧ (tgt r α c σ g).2 < R) ∨ (R < (plc r α c σ g).2 ∧ R < (tgt r α c σ g).2) := by
    have same : ∀ {y z : ℝ}, z = y → z = R ∨ (y < R ∧ z < R) ∨ (R < y ∧ R < z) := by
      rintro y z rfl
      rcases lt_trichotomy z R with h | h | h
      · exact .inr (.inl ⟨h, h⟩)
      · exact .inl h
      · exact .inr (.inr ⟨h, h⟩)
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact fun _ => same (by rw [h0])
    | succ σ hσ ih =>
      intro h
      have ih := ih (by omega)
      rcases D.one σ g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
      · rw [e2]
        have e3 : (plc r α c (σ + 1) g).2 = (plc r α c σ g).2 + β * ((tgt r α c σ g).2 - (plc r α c σ g).2) := by rw [e1]; rfl
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl h1
        · refine .inr (.inl ⟨?_, h2⟩)
          have := way_gt (c := -R) (neg_lt_neg h1) (neg_lt_neg h2) b0 b1
          rw [e3]; linarith
        · exact .inr (.inr ⟨by rw [e3]; exact way_gt h1 h2 b0 b1, h2⟩)
      · obtain ⟨R₁, R₂⟩ := U.rims σ hσ (by omega)
        have hi := D.inner σ hg
        rw [show (plc r α c (σ + 1) g).2 = (plc r α c σ g).2 by rw [e2]]
        rcases stay_or_home U.O (by have := U.le; omega) R₁ R₂ hi hT with h1 | ⟨z1, z2⟩
        · exact same (by rw [h1])
        have tm := team_in D z1.le z2.le
        rcases look_sent tm D.even hi.foll hT (home_in D z1 z2) with h1 | ⟨a', X, V, β, d, b0, b1, hz, hd⟩
        · exact same (by rw [h1])
        have hX := row_read V tm hn D.even (fun j hj hj' => one j hj (D.inner s (inner_of tm hj'))) (fun j hj hj' => froz σ hσ (by omega) j hj (D.inner s (inner_of tm hj')))
        obtain rfl : a' = a := by
          have v := abs_le.1 V.own.1
          have n1 := abs_le.1 (near σ hσ (by omega))
          refine rk_close V.mem ha (abs_lt.2 ?_)
          unfold row at v hX
          constructor <;> linarith [v.1, v.2, n1.1, n1.2]
        have hd0 : d = 0 := by
          by_contra hne
          obtain ⟨β', p, hp, p1, p2⟩ := hd hne
          have up : R ≤ (plc r α c σ p).2 ∧ (plc r α c σ p).2 < R + 1 := by
            rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · obtain ⟨y1, y2⟩ := U.symm.high hσ (show σ ≤ τ by omega)
              exact ⟨y1.trans y2, U.symm.not_above hσ (by omega) z1⟩
            · obtain ⟨y1, y2⟩ := U.high hσ (show σ ≤ τ by omega)
              exact ⟨y1.trans y2, U.not_above hσ (by omega) z2⟩
          rw [← hX] at p1
          rcases p2 with h1 | ⟨k, h1⟩
          · have h2 : (0 : ℝ) ≤ rk (palette w.1.col) a' := Nat.cast_nonneg _
            have h3 : (1 : ℝ) ≤ rk (palette w.1.col) a' := by exact_mod_cast rk_pos V.mem
            unfold row at hX; linarith
          · unfold row at hX h1
            rcases Nat.lt_trichotomy k (rk (palette w.1.col) a') with h2 | h2 | h2
            · have : (k : ℝ) + 1 ≤ rk (palette w.1.col) a' := by exact_mod_cast h2
              linarith
            · exact p1 (by rw [h1, hX, h2])
            · have : (rk (palette w.1.col) a' : ℝ) + 1 ≤ k := by exact_mod_cast h2
              linarith
        rw [hd0, ← hX, add_zero] at hz
        rcases b1.eq_or_lt with rfl | b1
        · exact .inl (by rw [hz]; ring)
        · rcases lt_trichotomy (plc r α c σ g).2 R with h1 | h1 | h1
          · exact .inr (.inl ⟨h1, by rw [hz]; nlinarith⟩)
          · exact .inl (by rw [hz, h1]; ring)
          · exact .inr (.inr ⟨h1, by rw [hz]; nlinarith⟩)
  rcases key τ hs le_rfl with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd hR h.ne
  · exact absurd hR h.ne'

end Lull

/-- **The one-row start for even `n ≥ 6` ends in time.**  All robots rest and the leaders are at home; `g` looks and takes the foreign colour `a` for its own; the others have the colour `a` and one height.
(The proof is that of `SevenLastSix.over_or_begins6` up to the first good view; there `Lull.keeps_row` shows that `g` has no old target off the row, so `SevenLastHeld.Begins` does not occur.) -/
theorem over_of_oneRow6 {a : Fin w.1.m} {X : ℝ} (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (lev : ∀ i j, i ≠ g → j ≠ g → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → (plc r α c t i).2 = (plc r α c t j).2)
    (hE : r.EpochsBetween (J + N + 4 + (3 + sunkEpochs J N (SevenStartEnds.size δ w.1))) t T) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hO
  obtain ⟨T₀, E₁, E₂⟩ := epochs_add _ hE
  have hT₀ := epochs_le E₂
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have row0 : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = row X (rk (palette w.1.col) a) := fun i hi hi' =>
    views_row V tm hn D.even (fun j hj hj' => one j hj (inner_of tm hj')) (fun j k hj hk hj' hk' => lev j k hj hk (inner_of tm hj') (inner_of tm hk')) hi hi'.foll
  generalize hRow : row X (rk (palette w.1.col) a) = R at row0
  -- the followers have the colours of both leaders
  have hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p := by
    have two : ∀ {i j k : Fin w.1.n}, (∃ β, Leads (plc r α c t) β i) → (∃ β, Leads (plc r α c t) β j) → (∃ β, Leads (plc r α c t) β k) → j ≠ i → k = i ∨ k = j := by
      rintro i j k ⟨β₁, h1⟩ ⟨β₂, h2⟩ ⟨β₃, h3⟩ hne
      rcases D.third h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases D.third h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases D.third h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
    intro p hp
    have hp' : ∃ β, Leads (plc r α c t) β p := by
      rcases hp with rfl | rfl
      · exact ⟨b, D.lead t⟩
      · exact ⟨b', D.lead' t⟩
    obtain ⟨j, j1, j2⟩ := tm.twice p
    rcases tm.foll_or j with hj | hj
    · exact ⟨j, D.inner 0 (inner_of tm hj), j2⟩
    obtain ⟨k, k1, k2⟩ := tm.twice g
    have hk : ∃ β, Leads (plc r α c t) β k := (tm.foll_or k).resolve_left fun h => ha ((one k k1 (inner_of tm h)).symm.trans k2)
    refine ⟨g, D.inner 0 hg, k2.symm.trans ?_⟩
    rcases two hp' hj hk j1 with rfl | rfl
    · rfl
    · exact j2
  have far : 3 / 4 ≤ |gap w.1.col (plc r α c t) X g| := foreign_far V ha
  have rk1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have rk2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have rk3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have rk4 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have c0 := abs_le.1 (lost_close V (.inl rfl))
  have hc0 := c0
  rw [gap_eq] at hc0
  refine hO ?_
  suffices h : ∃ u ≤ T₀, Over r α c u by
    obtain ⟨u, h1, h2⟩ := h
    exact ⟨u, h1.trans hT₀, h2⟩
  refine over_of_quiet (D₀ := (palette w.1.col).card) (Ξ := X) D hn hF hH hN (by linarith) (fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩) hg
    (fun i hi hi' => ⟨V.calm hi hi'.foll, by rw [h0]; exact V.calm hi hi'.foll⟩) (D.look hl).1 far (abs_le.2 ⟨by linarith [c0.1], by linarith [c0.2]⟩) (by linarith [hc0.2])
    ?_ E₁
  intro O τ h1 h2 S Q
  by_contra hQ
  have Sτ := S τ h1 le_rfl
  have frozen := others_frozen O hn tm hg V ha one (fun i _ _ => by rw [h0]) h2 S τ h1 le_rfl
  have back : ∀ {k}, Inner w.1.n (plc r α c τ k).1 → Inner w.1.n (plc r α c t k).1 := fun h => D.inner t h
  have rowτ : ∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → (plc r α c τ i).2 = R ∧ tgt r α c τ i = plc r α c τ i := fun i hi hi' => by
    obtain ⟨k1, k2⟩ := frozen i hi (back hi')
    rw [k2, k1]; exact ⟨row0 i hi (back hi'), rfl⟩
  have near := abs_le.1 (lost_close V Sτ.2)
  rw [gap_eq] at near
  -- the first time that is not quiet: all are on the home line
  have line : (plc r α c τ g).2 = R ∧ (∀ β p, Leads (plc r α c τ) β p →
      (0 ≤ offs β (plc r α c τ p).1 ∧ offs β (plc r α c τ p).1 ≤ 2 / 5) ∧ (plc r α c τ p).2 = R + offs β (plc r α c τ p).1 / 4) ∧
      (tgt r α c τ = plc r α c τ → Over r α c τ) := by
    by_cases hH' : ∃ H, HomeX (plc r α c τ) H
    · obtain ⟨H', hH'⟩ := hH'
      obtain ⟨k, -, kg, -, hk⟩ := SevenHaltSix.foll_ne tm hn D.even g g g
      obtain rfl : R = H' := (rowτ k kg (D.inner τ (inner_of tm hk))).1.symm.trans (hH'.1 k (D.inner τ (inner_of tm hk)))
      refine ⟨hH'.1 g (D.inner τ hg), hH'.2.1, fun h => ?_⟩
      exact D.homing_over hH' (fun i hi => by rw [h]; exact hH'.1 i hi) ⟨by rw [h]; exact hH'.2.1 b l (D.lead τ), by rw [h]⟩ (by rw [h])
    · obtain ⟨p, ⟨β, hp⟩, hS⟩ : ∃ p, (∃ β, Leads (plc r α c τ) β p) ∧ Snd w.1.col (plc r α c τ) p := by
        by_contra hno
        push Not at hno
        exact hQ ⟨hH', hno l ⟨b, D.lead τ⟩, hno l' ⟨b', D.lead' τ⟩⟩
      have z1 : offs b (plc r α c τ l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead τ) h D.b0 p hS) Sτ.1.rim.1
      have z2 : offs b' (plc r α c τ l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' τ) h D.b0' p hS) Sτ.1.rim'.1
      obtain ⟨tm', home, hgf, hK⟩ := drift_home D tm (D.inner 0 hg) Sτ.1 z1 z2
      obtain ⟨-, -, -, k2, k3⟩ := service_of_good tm' hn D.even home hK hgf (Sτ.2.far far) Sτ.1.low.1 (fun j hj hj' => one j hj (back (inner_of tm' hj'))) hp hS
      rw [hRow] at k2 k3
      refine ⟨k2.resolve_right fun k => ?_, fun β p hp => ?_, fun h => over_of_restGood D hn h home hK hgf (Sτ.2.far far) hp hS⟩
      · rw [gap_eq, ← hRow] at k
        unfold row at k
        linarith [near.1]
      · rw [k3 β p hp]
        show (0 ≤ offs β β ∧ offs β β ≤ 2 / 5) ∧ R = R + offs β β / 4
        rw [offs_base (ne_zero D.n5 D.even hp.1)]; norm_num
  obtain ⟨gR, line, atRest⟩ := line
  have O' : Opn r α c e b b' l l' T := ⟨D, hF, fun u h1 h2 => hO ⟨u, h1, h2⟩⟩
  have K : Base6 r α c e b b' l l' g a H N J (plc r α c t) T := ⟨O', hn, hH, hN, hJ, hP, tm, D.cells t, D.inner 0 hg, V.mem, ha,
    fun i hi hi' => one i hi (D.inner t hi')⟩
  have E₃ := epochs_earlier h2 E₂
  have E₄ := epochs_fewer E₃ (Nat.le_add_left _ _)
  have low : ∀ β p, Leads (plc r α c τ) β p → Below β R (plc r α c τ p) := fun β p hp => by
    unfold Below; rw [min_eq_left (line β p hp).1.2, (line β p hp).2]
  have near' := abs_le.1 (lost_close V Sτ.1.lost)
  have hrow : rowOf w.1.col X g = X - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := rfl
  have hR' : R = X - (rk (palette w.1.col) a + 1 / 2) := hRow.symm
  have gt : |(tgt r α c τ g).2 - R| ≤ 1 / 4 := abs_le.2 ⟨by linarith [near'.1], by linarith [near'.2]⟩
  have gp : |(plc r α c τ g).2 - R| ≤ 1 / 4 := by rw [gR, sub_self, abs_zero]; norm_num
  have k' := line b' l' (D.lead' τ)
  have k := line b l (D.lead τ)
  have u' := (rest_or_under D.b0' k'.1.2 k'.2 (falls_on D (by rw [h0]) τ h1 Q)).resolve_right fun h =>
    under_ends6 K rowτ gp gt Sτ.1.rim.1 Sτ.1.rim.2.1 Sτ.1.rim' (low _ _ (D.lead' τ)) h E₄
  have u := (rest_or_under D.b0 k.1.2 k.2 (falls_on D.symm (by rw [h0]) τ h1 fun σ h3 h4 => ⟨(Q σ h3 h4).1, (Q σ h3 h4).2.2, (Q σ h3 h4).2.1⟩)).resolve_right fun h =>
    under_ends6 K.symm rowτ gp gt Sτ.1.rim'.1 Sτ.1.rim'.2.1 Sτ.1.rim (low _ _ (D.lead τ)) h E₄
  have hgr : (tgt r α c τ g).2 ≠ R := fun h => hO ⟨τ, h2.trans hT₀, atRest (funext fun i => by
    by_cases hi : Inner w.1.n (plc r α c τ i).1
    · by_cases hig : i = g
      · rw [hig]
        have hc' : Settle.Cells (tgt r α c τ) e := fun j => ((D.stay τ).2 j).2
        refine Prod.ext ?_ (h.trans gR.symm)
        rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells τ) hc' (D.inner τ hg)), Settle.inner_at D.n5 (D.cells τ) (D.inner τ hg)]
      · exact (rowτ i hig hi).2
    · unfold Inner at hi
      push Not at hi
      obtain ⟨β, h3, h4⟩ := hi
      rcases D.third ⟨h3, h4⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact u
      · exact u')⟩
  have ends : ∀ β p, Leads (plc r α c τ) β p → offs β (plc r α c τ p).1 ≤ 2 / 5 ∧ (plc r α c τ p).2 = R + offs β (plc r α c τ p).1 / 4 := fun β p hp => ⟨(line β p hp).1.2, (line β p hp).2⟩
  have frz : ∀ σ, t ≤ σ → σ ≤ τ → ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c σ i).2 = R := fun σ h7 h8 i hi hi' => by
    rw [(others_frozen O hn tm hg V ha one (fun i _ _ => by rw [h0]) h2 S σ h7 h8 i hi hi').1]; exact row0 i hi hi'
  have nearg : ∀ σ, t ≤ σ → σ ≤ τ → |(plc r α c σ g).2 - R| ≤ 1 / 4 := fun σ h7 h8 => by
    have h9 := abs_le.1 (lost_close V (S σ h7 h8).2)
    rw [gap_eq] at h9
    exact abs_le.2 ⟨by linarith [h9.1], by linarith [h9.2]⟩
  obtain ⟨f₀, -, f1, -, f2⟩ := SevenHaltSix.foll_ne tm hn D.even g g g
  have U : Lull r α c e b b' l l' R T t τ := ⟨O', h2.trans hT₀, Q, fun σ h7 h8 => ⟨(S σ h7 h8).1.rim, (S σ h7 h8).1.rim'⟩, fun σ h7 h8 i hi => by
      by_cases hig : i = g
      · rw [hig]; linarith [(abs_le.1 (nearg σ h7 h8)).1]
      · rw [frz σ h7 h8 i hig (D.inner t hi)]; linarith,
    fun σ h7 h8 => ⟨f₀, D.inner σ (inner_of tm f2), frz σ h7 h8 f₀ f1 (inner_of tm f2)⟩,
    ⟨by rw [h0], by rw [hb b l (D.lead t)]; exact offs_base D.b0⟩, ⟨by rw [h0], by rw [hb b' l' (D.lead' t)]; exact offs_base D.b0'⟩,
    ⟨u, ends b l (D.lead τ)⟩, ⟨u', ends b' l' (D.lead' τ)⟩⟩
  exact hgr (U.keeps_row hn hg V.mem one frz nearg (by rw [h0]) h1 gR)


/-- **Item (3): a last step at rest for even `n ≥ 6`: the start is over in time**, in a number of epochs that depends only on the parameters.  No case is left: `TwoBeside` is not assumed. -/
theorem over_of_restStep6 (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    ∃ u ≤ T, Over r α c u := by
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  refine SevenLastMono.over_of_restStep_of D hn hF hH hN hJ h0 hb (fun g a X hc V ha => ?_) h (epochs_fewer hE (by unfold sunkEpochs; omega))
  by_cases hU : SevenLastMono.Uneven r α c t g
  · exact SevenLastMono.over_of_uneven D hn hF hH hN hJ h0 hb hc V ha hU (epochs_fewer hE (by omega))
  unfold SevenLastMono.Uneven at hU
  push Not at hU
  -- one row: the others have one colour, the one that `g` reads, or `SevenLastMono.over_of_foreign_open` applies
  by_cases one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a
  swap
  · push Not at one
    obtain ⟨i, h1, h2, h3⟩ := one
    exact SevenLastMono.over_of_foreign_open D hn hF hH hN hJ (fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩) hc.1 hc.2.1 V ha
      (fun i hi hi' => by rw [h0]; exact V.calm hi hi'.foll) (.inl ⟨i, h1, h2, h3⟩) (epochs_fewer hE (by omega))
  exact over_of_oneRow6 D hn hF hH hN hJ h0 hb hc.1 hc.2.1 V ha one (fun i j h1 h2 h3 h4 => (hU.1 i j h1 h2 h3 h4).2) (epochs_fewer hE (by omega))


end restStep

end SevenLastSixBelow
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
