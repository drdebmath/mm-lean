module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCallAfter
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutAjar

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `CallAfterLeft`, the target of `l'` old and the followers at rest or low

Hub task 8060, after 8041 (`SevenLastHomeOutCallAfter.lean`), 8021 (`SevenLastHomeOutStateStuck.lean`), 7939 (`SevenLastHomeOutAjar.lean`) and 7904 (`SevenLastHomeOutSoon.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (2) of the task is closed in full; items (1) and (3) are cut to smaller conditions on one state; item (4) is not touched.

The words of 8041 are used.  `StuckOld` (7904): a leader looks and reads a service on `H` while some robot has an *old target* (a target that is not its place); both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H` or on its own row under `H`.  A robot is *pending* if it has an old target.
`CallReady` (7932): `StuckOld` with `l'` pending and a follower of the half of `l` on `H`.  The leaders are `Apart` if they share a colour that no follower has.  `By` means within `1/4` of `H`, place and target.  `HalfHolds`: three followers of the half are by `H`, one of them at rest on it (`SevenLastHomeOutFoll.lean`).

## Results

1. **`callLeft_ends`: from a `StuckOld` that is `CallLeftShut` for `l'` the start is over within `callLeftEpochs` epochs.**  `CallLeftShut` is a condition on the state at one time: `l'` is pending, and one of these holds:
   * (a) no follower is pending, and the leaders are `Apart`;
   * (b) the leaders are not `Apart`, the half of `l'` holds `H` with all its followers `By` it, and no follower aims above `H + 1/4`.  **Followers may be pending here**;
   * (c) no follower is pending, the target of `l'` is outside its base, and for every `i` two followers of different colours are left besides `i` (`CallLeftHues`).
2. **`callLeft_top_shut`: item (2) in full.**  If `l'` is pending, no follower is, and *some* follower of the half of `l'` is on `H`, the state is `CallLeftShut`, whatever the colours are.  This covers item (2) (all followers on `H`, one colour for all but two) and all of `CallAfterSole` of 8041.
3. **`callLeftOpen_of`: a smaller residual.**  `CallLeftOpen` is `StuckOld` without the states that are `CallLeftShut` for `l'` or for `l`.  It is contained in `CallAfterLeft` of 8041 (`CallLeftOpen.after`), and what is taken out is settled: there the start is over.  **`over_or_homeCallLeft`** is the reduction of case B to it.
4. **`CallLeftOpen.ready`: the residual with `l'` pending, spelt out.**  It is `CallReady`; and
   * no follower is pending, the leaders are not `Apart`, all followers of the half of `l'` are on their rows, and the target of `l'` is straight below its end, or all followers but one have one colour; or
   * a follower is pending; and the leaders are `Apart`, or a follower aims above `H + 1/4`, or a follower of the half of `l'` is on its row, or one of this half is pending.

## Why

* **(a)** With its end as the target of `l'`, the state is in order under `H` (`callLeft_old`).  This is the state `Old` of 7939, and `old_ends` applies.
* **(b)** The half of `l'` holds `H`, so by `StuckOld` the target of `l'` is straight below its end.  Then `l'` goes down beside its half, and `sunk_of` of `SevenLastHomeOutServed.lean` says that the leaders are `Apart`.  It asks nothing of the followers of the other half but that they are not high.
* **Item (2)**: without a rift in the half of `l'` all its followers are on `H` if one is.  If the leaders are not `Apart`, (b) applies; if they are, (a).
* **(c)** Until `l'` leaves, the state stays in order and a follower `k` of its half stays at least `1` under `H` (`CallLeftWait`).  When `l'` leaves, it is outside at once, and from then on nobody has a good view, followers that look stay, and `l'` stays outside.
  In a service at most one follower does not rest at this time, and two of the others are at different heights; in a final phase two followers of different colours stay near different rows (`CallLeftOut`).  So after one more epoch it is no homecoming for ever, and `outside_ends` applies.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`); *Eight* is `n8 : 8 ≤ n`; *Low* is `hB : Low r α c B l l'` with `hN : B + 6 * colours + 9 + 2 * (δ / α) ≤ N * (δ / α)`, and *LowJ* is Low with
`hJ : B + 8 * colours + 10 ≤ J * (δ / α)`.  *Stuck* is `h : StuckOld` at `t`; *Old target* is `hz` (the target of `l'` is not its end); *Rest* is `rest` (no follower is pending).  `hE` gives epochs from the time named to `T`; "contradiction" means that the start is over by `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `callLeft_hues` | Open, Stuck | PROVED: followers of two colours |
| `callLeft_old` | Open, Stuck, Old target, Rest | PROVED: `Old` at `t` |
| `callLeft_called` | `S : Old`, Duo, `Sv : Serve` (with the end as the target of `l'`), `hf` (`f` is a follower) | PROVED: `f` rests on `H` or its row, or is of the half of `l`, which is at its signal point |
| `CallLeftWait.aim` | `S : CallLeftWait` at `t`, Duo, `hk` (`k` is a follower) | PROVED: the target of `k` is at least `1` under `H` |
| `CallLeftOut.apart` | `S : CallLeftOut`, `ne` (`p`, `q` have different colours) | PROVED: different heights |
| `callLeft_gap` | `h`, `h'` (place and target within `1/4` of the row), `b0`, `b1`, `e1` (a part of the way) | PROVED: the new place too |
| `CallLeftOut.next` | `S : CallLeftOut` at `t`, Open, `ht : t ≤ T`, `hp`, `hq` (followers), `ne` | PROVED: the same at `t + 1` |
| `CallLeftOut.ends` | `S : CallLeftOut` at `s`, Open, Low, `hp`, `hq`, `ne`, `hE` (`1 + (N + 2)`) | PROVED: contradiction |
| `CallLeftWait.leaves` | `S : CallLeftWait` at `t`, Open, Low, `hk`, `ok` (`k` is a follower of the half of `l'`), `hue : CallLeftHues`, `z` (the target of `l'` is outside), `nl` (nobody looks at `t`), `h2` (its target stays), `a0`, `h3` (it goes a part of its way), `hE` from `t + 1` (`1 + (N + 2)`) | PROVED: contradiction |
| `CallLeftWait.ends` | `S : CallLeftWait` at `s`, Open, Low, `hk`, `ok`, `hue`, `z` at `s`, `hE` (`1 + (1 + (N + 2))`) | PROVED: contradiction |
| `callLeft_level` | Open, Eight, LowJ, Stuck, Old target, `hh : HalfHolds` (half of `l'`), `near` (its followers are `By` `H`), `low` (no follower aims above `H + 1/4`), `hE` (`goneEpochs + keptEpochs`) | PROVED: the leaders are `Apart` |
| **`callLeft_ends`** | Open, Eight, LowJ, Stuck, `S : CallLeftShut` at `t`, `hE` (`callLeftEpochs`) | PROVED: contradiction |
| **`callLeft_top_shut`** | Open, Eight, Stuck, Old target, Rest, `hf`, `of`, `fH` (`f` is a follower of the half of `l'` on `H`) | PROVED: `CallLeftShut` |
| `CallLeftOpen.symm` | `h : CallLeftOpen` | PROVED: the same with the two leaders exchanged |
| **`CallLeftOpen.after`** | `h : CallLeftOpen`, Open, Eight | PROVED: `CallAfterLeft` (containment) |
| **`callLeftOpen_of`** | Open, Eight, LowJ, Stuck, `hE` (`callLeftEpochs`) | PROVED: `CallLeftOpen` at `t` |
| **`CallLeftOpen.ready`** | `h : CallLeftOpen`, Open, Eight, `ht : t ≤ T`, Old target | PROVED: result 4 |
| **`over_or_homeCallLeft`** | Duo, Eight, `hF : IsFrame` at the start, LowJ, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step in `[s, t)`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (a target is off its base column), `hE₁` (`fullEpochs` from `t` to `T₁`), `hE₂` (`callLeftEpochs` from `T₁` to `T`) | PROVED: over by `T`, or `HomeCallLeft` up to `T₁` for one of the two leaders |
| `CallLeftWait`, `CallLeftOut`, `CallLeftHues`, `CallLeftShut`, `callLeftEpochs`, `CallLeftOpen`, `HomeCallLeft` | | DEFINED |

The table is complete.  No search and no simulation was run for this file; everything above is a proof.

**Not covered here.**

* **Item (1), `CallReady` with no pending follower and no follower of the half of `l'` on `H`, leaders not `Apart`**: open if the target of `l'` is straight below its end; and open if it is outside and all followers but one have one colour.  With the target straight below, `l'` can pass the row of its own colour while all followers are near their rows, and then there may be a good view of a final phase.
* **Item (3), `CallReady` with a pending follower**: open in each of these cases: the leaders are `Apart`; a follower aims above `H + 1/4`; a follower of the half of `l'` is on its row; a follower of the half of `l'` is pending (closed only if this half holds `H`, is `By` it, no follower aims above `H + 1/4` and the leaders are not `Apart`).
* **Item (4), a `StuckOld` with a pending follower and both leaders at rest**: it is wholly in `CallLeftOpen`; it is neither excluded nor given by a run, and what follows it is open.
* **None of the open cases is shown to be reached, and none is excluded.**  No admitted run that is never over is given.  It is also not shown that a run reaches a `CallLeftShut` state that is not already `CallAfterSole` of 8041; so containment is proved, and strictness for states of admitted runs is not.
* **Whether `CallReady` occurs at or after a first last step of case B** is open, as in 8041; so it is not shown that `HomeCallLeft` is strictly smaller than `HomeCallAfter`.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  **Leaders that are `Apart` in a `Level` state** outside `StuckOld`.
* **`HalfServed`** and its parts `HalfAway` and `HalfStuck`, and **`Rejoin`**: other tasks, not touched.
* **`Meets`** outside the cases of 7904 (too few followers at rest on `H`; the other leader `l` inside, above `H`, going down or outside), as listed in 7932; **`Back`** with no follower at rest on `H`; **`Ended`**; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutCallLeft

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (rk_close)
open SevenLastHomeOutLess (Fo Hues one_hue)
open SevenLastHomeOutBack (goneEpochs)
open SevenLastHomeOutCalled (Beneath At By trio_ex)
open SevenLastHomeOutMeets (Below)
open SevenLastHomeOutFoll (HalfHolds halfHolds_of)
open SevenLastHomeOutHalfway (Apart keptEpochs)
open SevenLastHomeOutServed (Level sunk_of)
open SevenLastHomeOutSwing (guard_of end_not_below own_not rest_from)
open SevenLastHomeOutSoon (StuckOld HomeStuck fullEpochs no_rift)
open SevenLastHomeOutStuckLast (CallReady stuck_look stuck_symm)
open SevenLastHomeOutRegained (signal_one)
open SevenLastHomeOutSkewed (order_next lead_ne foll_ne)
open SevenLastHomeOutHalf (apart_symm)
open SevenLastHomeOutAjar (Old old_ends oldEpochs climbMoves)
open SevenLastHomeOutCallAfter (CallAfterSole CallAfterLeft HomeCallAfter callAfterLeft_of over_or_homeCallAfter)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f k p q : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B : ℝ}

/-! ## 1. The state without the old target of `l'` -/

/-- A `StuckOld` shows followers of two colours. -/
theorem callLeft_hues (O : Opn r α c e b b' l l' T) (h : StuckOld r α c b b' l l' H t) : Hues r α c := by
  obtain ⟨K, K0, G⟩ := guard_of (T := T) O h.firm
  obtain ⟨x, y, M⟩ := G.mark t K0
  exact ⟨x, y, M.1, M.2.1, M.2.2.1⟩

/-- **If `l'` alone has an old target, the state with its end as its target is in order under `H`** (`Old`).  No follower on `H` in the half of `l'` is asked for. -/
theorem callLeft_old (O : Opn r α c e b b' l l' T) (h : StuckOld r α c b b' l l' H t) (hz : tgt r α c t l' ≠ (b', H)) (rest : ∀ f, Fo r α c f → tgt r α c t f = plc r α c t f) :
    Old r α c b' e l' H t := by
  have D := O.duo
  obtain ⟨-, zl, hS⟩ := stuck_look h D hz
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨K, K0, G⟩ := guard_of (T := T) O h.firm
  obtain ⟨x, y, M⟩ := G.mark t K0
  refine ⟨h.home.2, (h.lead'.resolve_left hz).1.1, tm, ?_⟩
  have eq : Function.update (tgt r α c t) l' (b', H) = plc r α c t := funext fun j => by
    by_cases h' : j = l'
    · subst h'; rw [Function.update_self, h.home.2]
    rw [Function.update_of_ne h']
    by_cases h1 : j = l
    · subst h1; rw [zl, h.home.1]
    refine rest j fun β hβ hw => ?_
    rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, k⟩ | ⟨-, k⟩
    exacts [h1 k, h' k]
  rw [eq]
  have hp := D.lead t
  obtain ⟨a, ha, -, Z, hI | hF⟩ := hS
  swap
  · exfalso
    have near : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4 := fun {j} hj => by
      have h1 := SevenSeenInside.final_near hF (D.inner t hj) fun h' => D.inner t hj b hp.1 (h' ▸ hp.2)
      rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - Z = gap w.1.col (plc r α c t) Z j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1
    exact M.2.2.1 (one_hue (near M.1) (near M.2.1) M.2.2.2)
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) (by rw [h.home.2])).1
  rw [h.home.2] at top
  obtain rfl : H = Z := top
  have hs := SevenSeenService.serve_of tm hp hI
  exact ⟨.inl hs, SevenSeenService.serve_notLow tm hs.1⟩

/-- **Who does not rest in the service while `l'` is at its end** is of the half of `l`, and `l` is at its signal point. -/
theorem callLeft_called (S : Old r α c b' e l' H t) (D : Duo r α c e b b' l l') (Sv : Serve w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', H)) H) (hf : Fo r α c f) :
    (tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f)) ∨
      (Own b (plc r α c t f).1 ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b H f) := by
  have ff := (D.inner t hf).foll
  have h := (Sv.foll f ff).2
  rw [Function.update_of_ne (foll_ne D hf).2] at h
  rcases h with h | ⟨-, -, -, β, p, hp, ho, hs, -⟩
  · exact .inl h
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨ho, hs⟩
  · exfalso
    rw [S.place] at hs
    exact SevenMixed.sig_off hp.1 (S.team.onCol ff) ho ff (rk_pos (mem_palette w.1.col f)) (rk_le _ _) (congrArg Prod.fst hs).symm

/-- **Before `l'` leaves**: `Old`, and the follower `k` is at least `1` under `H`. -/
structure CallLeftWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (H : ℝ) (k : Fin w.1.n) (t : ℕ) : Prop where
  old : Old r α c b' e l' H t
  under : (plc r α c t k).2 ≤ H - 1

/-- Its target is as low. -/
theorem CallLeftWait.aim (S : CallLeftWait r α c b' e l' H k t) (D : Duo r α c e b b' l l') (hk : Fo r α c k) : (tgt r α c t k).2 ≤ H - 1 := by
  have u := S.under
  have ff := (D.inner t hk).foll
  have ne := (foll_ne D hk).2
  rcases S.old.order.1 with ⟨Sv, -⟩ | F
  · have h := (Sv.foll k ff).2
    rw [Function.update_of_ne ne] at h
    rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
    · rw [h]; exact u
    · exact h.trans u
  · have h := (abs_le.1 (F.foll k ff).2.2).2
    have := rowOf_le w.1.col H k
    unfold gap at h
    rw [Function.update_of_ne ne] at h
    linarith

/-! ## 2. A target outside -/

/-- **`l'` is outside, place and target, and the followers `p`, `q` are near their rows under `H`.** -/
structure CallLeftOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (p q : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  first : |gap w.1.col (plc r α c t) H p| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) H p| ≤ 1 / 4
  second : |gap w.1.col (plc r α c t) H q| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) H q| ≤ 1 / 4

/-- Two followers of different colours near their rows are at different heights. -/
theorem CallLeftOut.apart (S : CallLeftOut r α c b' l' H p q t) (ne : w.1.col p ≠ w.1.col q) : (plc r α c t p).2 ≠ (plc r α c t q).2 := fun h =>
  ne (one_hue S.first.1 S.second.1 (by rw [h, sub_self, abs_zero]; norm_num))

/-- One move keeps a follower near its row. -/
theorem callLeft_gap {x y x' : Fin w.1.n → ℝ × ℝ} {β : ℝ} (h : |gap w.1.col x H f| ≤ 1 / 4) (h' : |gap w.1.col y H f| ≤ 1 / 4) (b0 : 0 ≤ β) (b1 : β ≤ 1) (e1 : x' f = partWay (x f) (y f) β) :
    |gap w.1.col x' H f| ≤ 1 / 4 := by
  have e2 : gap w.1.col x' H f = gap w.1.col x H f + β * (gap w.1.col y H f - gap w.1.col x H f) := by
    unfold gap; rw [e1]; show (x f).2 + β * ((y f).2 - (x f).2) - _ = _; ring
  obtain ⟨a1, a2⟩ := abs_le.1 h
  obtain ⟨a3, a4⟩ := abs_le.1 h'
  rw [e2]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- **It stays so**: nobody has a good view, and it is no homecoming. -/
theorem CallLeftOut.next (S : CallLeftOut r α c b' l' H p q t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : Fo r α c p) (hq : Fo r α c q) (ne : w.1.col p ≠ w.1.col q) :
    CallLeftOut r α c b' l' H p q (t + 1) := by
  have D := O.duo
  have near : ∀ {f}, Fo r α c f → |gap w.1.col (plc r α c t) H f| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) H f| ≤ 1 / 4 →
      |gap w.1.col (plc r α c (t + 1)) H f| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c (t + 1)) H f| ≤ 1 / 4 := fun {f} hf h => by
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · exact ⟨callLeft_gap h.1 h.2 b0 b1 e1, by unfold gap; rw [e2]; exact h.2⟩
    · have e2 := SevenLastInsideOld.out_still O ht (D.inner t hf) hT (D.lead' t) S.out.1
      exact ⟨by unfold gap; rw [e1]; exact h.1, by unfold gap; rw [e2]; exact h.1⟩
  refine ⟨?_, near hp S.first, near hq S.second⟩
  obtain ⟨i1, i2⟩ := S.out
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    rw [e2, e3]
    refine ⟨?_, i2⟩
    rcases b1.eq_or_lt with rfl | b1
    · linarith
    · nlinarith [mul_nonneg b0 i2.le, mul_pos (sub_pos.2 b1) i1]
  · have hH : ¬ ∃ Z, HomeX (plc r α c t) Z := fun ⟨Z, hZ⟩ => S.apart ne ((hZ.1 p (D.inner t hp)).trans (hZ.1 q (D.inner t hq)).symm)
    rw [e1]
    exact ⟨i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead' t) i1 D.b0' l'⟩).1⟩

/-- **From there the start is over in time.** -/
theorem CallLeftOut.ends (S : CallLeftOut r α c b' l' H p q s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hp : Fo r α c p) (hq : Fo r α c q) (ne : w.1.col p ≠ w.1.col q) (hE : r.EpochsBetween (1 + (N + 2)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have s1 := E.1
  have run : ∀ τ, s ≤ τ → τ ≤ T → CallLeftOut r α c b' l' H p q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun k => (ih (by omega)).next O (by omega) hp hq ne
  have rest : ∀ {f}, Fo r α c f → tgt r α c u f = plc r α c u f := fun {f} hf =>
    rest_from D E (v := u) (fun τ a1 a2 hl => SevenLastInsideOld.out_still O (by omega) (D.inner τ hf) (D.look hl).2.2 (D.lead' τ) (run τ a1 (by omega)).out.1) u hu le_rfl
  have R := run u (by omega) hT
  exact SevenLastHeld.outside_ends O hB hN R.out (D.inner u hp) (D.inner u hq) (rest hp) (rest hq) (R.apart ne) hE

/-- **Two colours are left without any one follower**: for every `i` two followers of different colours other than `i`. -/
def CallLeftHues (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) : Prop :=
  ∀ i, ∃ x y, (x ≠ i ∧ y ≠ i) ∧ (Fo r α c x ∧ Fo r α c y) ∧ w.1.col x ≠ w.1.col y

/-- **The first move of `l'` to a target outside ends the start.** -/
theorem CallLeftWait.leaves (S : CallLeftWait r α c b' e l' H k t) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hk : Fo r α c k) (ok : Own b' (plc r α c 0 k).1) (hue : CallLeftHues r α c) (z : 0 < offs b' (tgt r α c t l').1) (nl : ∀ i, ¬ r.Looks t i) (h2 : tgt r α c (t + 1) l' = tgt r α c t l')
    {a : ℝ} (a0 : 0 < a) (h3 : plc r α c (t + 1) l' = partWay (b', H) (tgt r α c t l') a) (hE : r.EpochsBetween (1 + (N + 2)) (t + 1) T) : False := by
  have D := O.duo
  have out : 0 < offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1 := by
    rw [h2]
    refine ⟨?_, z⟩
    rw [h3]; show 0 < offs b' (b' + a * (_ - b'))
    rw [offs_mix D.b0', offs_base D.b0', sub_zero, zero_add]
    exact mul_pos a0 z
  have go : ∀ i, ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i := fun i =>
    (D.one t i).resolve_right fun h => nl i h.1
  rcases S.old.order.1 with ⟨Sv, -⟩ | F
  · -- the service: all but one follower rest
    have still : ∀ {f}, tgt r α c t f = plc r α c t f → plc r α c (t + 1) f = plc r α c t f ∧ tgt r α c (t + 1) f = plc r α c (t + 1) f := fun {f} h => by
      obtain ⟨β, -, -, e1, e2⟩ := go f
      have e3 : plc r α c (t + 1) f = plc r α c t f := by rw [e1, h]; exact mix_self _ _
      exact ⟨e3, by rw [e2, e3, h]⟩
    have two : ∀ {f g}, Fo r α c f → Fo r α c g → tgt r α c t f = plc r α c t f → tgt r α c t g = plc r α c t g → (plc r α c t f).2 ≠ (plc r α c t g).2 → False := fun {f g} hf hg rf rg ne => by
      obtain ⟨f1, f2⟩ := still rf
      obtain ⟨g1, g2⟩ := still rg
      exact SevenLastHeld.outside_ends O hB hN out (D.inner _ hf) (D.inner _ hg) f2 g2 (by rw [f1, g1]; exact ne) (epochs_fewer hE (by omega))
    have read := fun {f} (hf : Fo r α c f) => callLeft_called S.old D Sv hf
    obtain ⟨d, hd⟩ : ∃ d, ∀ f, Fo r α c f → f ≠ d → tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f) := by
      by_cases h : ∃ d, Fo r α c d ∧ Own b (plc r α c t d).1 ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b H d
      · obtain ⟨d, d1, d2, d3⟩ := h
        exact ⟨d, fun f hf fd => (read hf).resolve_right fun k => fd (signal_one S.old.team (D.lead t).1 (D.inner t hf).foll k.1 (D.inner t d1).foll d2 k.2 d3)⟩
      · exact ⟨l, fun f hf _ => (read hf).resolve_right fun k => h ⟨f, hf, k⟩⟩
    have rk : tgt r α c t k = plc r α c t k := ((read hk).resolve_right fun h => own_not D hk (by rw [← D.column t hk]; exact h.1) ok).1
    obtain ⟨x, y, ⟨xd, yd⟩, ⟨hx, hy⟩, ne⟩ := hue d
    obtain ⟨rx, px⟩ := hd x hx xd
    obtain ⟨ry, py⟩ := hd y hy yd
    have low := S.under
    have lx := rowOf_le w.1.col H x
    have ly := rowOf_le w.1.col H y
    rcases px with px | px
    · exact two hx hk rx rk (by rw [px]; intro h; linarith)
    rcases py with py | py
    · exact two hy hk ry rk (by rw [py]; intro h; linarith)
    refine two hx hy rx ry fun h => ne (rk_close (mem_palette w.1.col x) (mem_palette w.1.col y) ?_)
    rw [px, py] at h
    unfold rowOf row at h
    rw [abs_lt]; constructor <;> linarith
  · -- the final phase: all followers are near their rows
    obtain ⟨p, q, -, ⟨hp, hq⟩, ne⟩ := hue l
    have near : ∀ {f}, Fo r α c f → |gap w.1.col (plc r α c (t + 1)) H f| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c (t + 1)) H f| ≤ 1 / 4 := fun {f} hf => by
      obtain ⟨-, g1, g2⟩ := F.foll f (D.inner t hf).foll
      have g2 : |gap w.1.col (tgt r α c t) H f| ≤ 1 / 4 := by
        unfold gap at g2 ⊢
        rwa [Function.update_of_ne (foll_ne D hf).2] at g2
      obtain ⟨β, b0, b1, e1, e2⟩ := go f
      exact ⟨callLeft_gap g1 g2 b0 b1 e1, by unfold gap; rw [e2]; exact g2⟩
    exact CallLeftOut.ends ⟨out, near hp, near hq⟩ O hB hN hp hq ne hE

/-- **`l'` at its end with its target outside, in a state that is in order else**, beside a follower `k` of its half that is under `H`: over in time. -/
theorem CallLeftWait.ends (S : CallLeftWait r α c b' e l' H k s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hk : Fo r α c k) (ok : Own b' (plc r α c 0 k).1) (hue : CallLeftHues r α c) (z : 0 < offs b' (tgt r α c s l').1) (hE : r.EpochsBetween (1 + (1 + (N + 2))) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  have run : ∀ τ, s ≤ τ → τ ≤ v → CallLeftWait r α c b' e l' H k τ ∧ tgt r α c τ l' = tgt r α c s l' := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, rfl⟩
    | succ τ hτ ih =>
      intro hv
      obtain ⟨i1, i2⟩ := ih (by omega)
      have ne : tgt r α c τ l' ≠ (b', H) := fun h => end_not_below D.b0' (h ▸ i1.old.aim)
      rcases order_next D i1.old.place ne i1.old.team i1.old.order with ⟨h1, h2, h3, h4⟩ | ⟨nl, h2, a, a0, -, h3⟩
      · refine ⟨⟨⟨h1, by rw [h2]; exact i1.old.aim, h3, h4⟩, ?_⟩, h2.trans i2⟩
        have a1 := i1.under
        have a2 := i1.aim D hk
        rcases D.one τ k with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1]; show (plc r α c τ k).2 + β * ((tgt r α c τ k).2 - (plc r α c τ k).2) ≤ _
          nlinarith [mul_nonneg b0 (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)]
        · rw [e1]; exact a1
      · exact (i1.leaves O hB hN hk ok hue (by rw [i2]; exact z) nl h2 a0 h3 (epochs_earlier (by omega) hE)).elim
  obtain ⟨k1, k2⟩ := run v v1 le_rfl
  have h := S.old.aim
  rw [← k2, ← (k2.trans v4.symm), v4, ← v3, k1.old.place] at h
  exact end_not_below D.b0' h

/-! ## 3. The states that are taken out -/

/-- **What is taken out of `StuckOld`, for a leader `l'` with an old target**: (`Apart`: the leaders share a colour that no follower has)
no follower has an old target and the leaders are `Apart`; or they are not `Apart`, the half of `l'` holds `H`, all its followers are within `1/4` of `H`, and no follower aims above `H + 1/4`, but old targets of followers are allowed;
or no follower has an old target, the target of `l'` is outside, and two colours are left without any one follower. -/
structure CallLeftShut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  old : tgt r α c t l' ≠ (b', H)
  kind : ((∀ f, Fo r α c f → tgt r α c t f = plc r α c t f) ∧ Apart r α c l l') ∨
    (¬ Apart r α c l l' ∧ HalfHolds r α c b' H t ∧ (∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → By r α c H t f) ∧ ∀ f, Fo r α c f → (tgt r α c t f).2 ≤ H + 1 / 4) ∨
    ((∀ f, Fo r α c f → tgt r α c t f = plc r α c t f) ∧ 0 < offs b' (tgt r α c t l').1 ∧ CallLeftHues r α c)

/-- The epochs that suffice for all three. -/
def callLeftEpochs (J N S m : ℕ) : ℕ := (goneEpochs J N + keptEpochs J N S) + SevenLastHomeOutAjar.oldEpochs J N S m + (1 + (1 + (N + 2)))

/-- **Half of `l'` by `H`, leaders not `Apart`: over in time**, also with old targets of followers. -/
theorem callLeft_level (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t) (hz : tgt r α c t l' ≠ (b', H)) (hh : HalfHolds r α c b' H t)
    (near : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → By r α c H t f) (low : ∀ f, Fo r α c f → (tgt r α c t f).2 ≤ H + 1 / 4)
    (hE : r.EpochsBetween (goneEpochs J N + keptEpochs J N (SevenStartEnds.size δ w.1)) t T) : Apart r α c l l' := by
  have D := O.duo
  obtain ⟨⟨bz, -⟩, -, col⟩ := h.lead'.resolve_left hz
  obtain ⟨-, zl, -⟩ := stuck_look h D hz
  have z0 : offs b' (tgt r α c t l').1 = 0 := by rw [col hh]; exact offs_base D.b0'
  have p0 : offs b' (plc r α c t l').1 = 0 := by rw [h.home.2]; exact offs_base D.b0'
  have q0 : offs b (plc r α c t l).1 = 0 := by rw [h.home.1]; exact offs_base D.b0
  refine apart_symm ((sunk_of O.symm n8 hB.symm hN hJ hE (by rw [h.home.2]; exact SevenLastHomeOutMeets.beneath_end b' H D.b0') bz hh).2
    ⟨near, fun j hj => ⟨?_, low j hj⟩, ⟨by rw [h.home.2], bz.lt z0⟩, ⟨by rw [h.home.1], by rw [zl]⟩, fun k => absurd p0 k.ne', fun k => absurd q0 k.ne'⟩)
  rcases h.rows j hj with k | k
  · rw [k]; linarith
  · rw [k]; linarith [rowOf_le w.1.col H j]

/-- **From these states the start is over in time.** -/
theorem callLeft_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t) (S : CallLeftShut r α c b' l l' H t)
    (hE : r.EpochsBetween (callLeftEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) t T) : False := by
  have D := O.duo
  unfold callLeftEpochs at hE
  rcases S.kind with ⟨rest, A⟩ | ⟨A, hh, near, low⟩ | ⟨rest, z, hue⟩
  · exact old_ends O n8 hB hN hJ A (callLeft_hues O h) (callLeft_old O h S.old rest) (epochs_fewer hE (by omega))
  · exact A (callLeft_level O n8 hB hN hJ h S.old hh near low (epochs_fewer hE (by omega)))
  · obtain ⟨-, rift, col⟩ := h.lead'.resolve_left S.old
    obtain ⟨g, _, _, C⟩ := trio_ex D n8
    have hg := C.foll.1
    have og := C.own.1
    rcases no_rift rift h.rows with a | a
    · have := col (halfHolds_of D n8 fun f hf of => a f hf of (rest f hf))
      rw [this, offs_base D.b0'] at z
      exact lt_irrefl _ z
    · refine CallLeftWait.ends ⟨callLeft_old O h S.old rest, ?_⟩ O hB hN hg og hue z (epochs_fewer hE (by omega))
      rw [(a g hg og (rest g hg)).1]; linarith [rowOf_le w.1.col H g]

/-- **Item (2) in full, and more: `l'` has an old target, no follower has one, and a follower of the half of `l'` is on `H`.**  The start is over in time, whatever the colours are. -/
theorem callLeft_top_shut (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h : StuckOld r α c b b' l l' H t) (hz : tgt r α c t l' ≠ (b', H)) (rest : ∀ f, Fo r α c f → tgt r α c t f = plc r α c t f)
    (hf : Fo r α c f) (of : Own b' (plc r α c 0 f).1) (fH : (plc r α c t f).2 = H) : CallLeftShut r α c b' l l' H t := by
  have D := O.duo
  refine ⟨hz, ?_⟩
  by_cases A : Apart r α c l l'
  · exact .inl ⟨rest, A⟩
  rcases no_rift (h.lead'.resolve_left hz).2.1 h.rows with a | a
  · have a' := fun f hf of => a f hf of (rest f hf)
    refine .inr (.inl ⟨A, halfHolds_of D n8 a', fun f hf of => (a' f hf of).by, fun f hf => ?_⟩)
    rw [rest f hf]
    rcases h.rows f hf with k | k
    · rw [k]; linarith
    · rw [k]; linarith [rowOf_le w.1.col H f]
  · have := (a f hf of (rest f hf)).1
    linarith [rowOf_le w.1.col H f]

/-! ## 4. The residual -/

/-- **What is left of `StuckOld`**: neither leader is `CallLeftShut`. -/
structure CallLeftOpen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  stuck : StuckOld r α c b b' l l' H t
  not_right : ¬ CallLeftShut r α c b' l l' H t
  not_left : ¬ CallLeftShut r α c b l' l H t

theorem CallLeftOpen.symm (h : CallLeftOpen r α c b b' l l' H t) : CallLeftOpen r α c b' b l' l H t := ⟨stuck_symm h.stuck, h.not_left, h.not_right⟩

/-- **It is contained in `CallAfterLeft`**, the residual of 8041. -/
theorem CallLeftOpen.after (h : CallLeftOpen r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) : CallAfterLeft r α c b b' l l' H t := by
  refine ⟨h.stuck, fun S => ?_, fun S => ?_⟩
  · obtain ⟨g, hg, og, gH⟩ := S.top
    exact h.not_right (callLeft_top_shut O n8 h.stuck S.old S.rest hg og gH)
  · obtain ⟨g, hg, og, gH⟩ := S.top
    exact h.not_left (callLeft_top_shut O.symm n8 (stuck_symm h.stuck) S.old S.rest hg og gH)

/-- **From every `StuckOld` the start is over in time, or the state itself is `CallLeftOpen`.** -/
theorem callLeftOpen_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t)
    (hE : r.EpochsBetween (callLeftEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) t T) : CallLeftOpen r α c b b' l l' H t :=
  ⟨h, fun S => callLeft_ends O n8 hB hN hJ h S hE, fun S => callLeft_ends O.symm n8 hB.symm hN hJ (stuck_symm h) S hE⟩

/-- **The residual with an old target of `l'`, spelt out**: it is `CallReady`, and
* no follower has an old target, the leaders are not `Apart`, all followers of the half of `l'` are on their rows, and the target of `l'` is straight below its end or all followers but one have one colour; or
* some follower has an old target; and the leaders are `Apart`, or a follower aims above `H + 1/4`, or one of the half of `l'` is on its row, or one of the half of `l'` has an old target. -/
theorem CallLeftOpen.ready (h : CallLeftOpen r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hz : tgt r α c t l' ≠ (b', H)) :
    CallReady r α c b b' l l' H t ∧
      (((∀ f, Fo r α c f → tgt r α c t f = plc r α c t f) ∧ ¬ Apart r α c l l' ∧ (∀ g, Fo r α c g → Own b' (plc r α c 0 g).1 → (plc r α c t g).2 = rowOf w.1.col H g) ∧
          ((tgt r α c t l').1 = b' ∨ ∃ i, ∀ x y, (x ≠ i ∧ y ≠ i) → (Fo r α c x ∧ Fo r α c y) → w.1.col x = w.1.col y)) ∨
        ((∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f) ∧ (Apart r α c l l' ∨ (∃ f, Fo r α c f ∧ H + 1 / 4 < (tgt r α c t f).2) ∨
          (∃ g, Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ (plc r α c t g).2 = rowOf w.1.col H g) ∨ ∃ g, Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ tgt r α c t g ≠ plc r α c t g))) := by
  have D := O.duo
  refine ⟨((h.after O n8).ready O ht hz).1, ?_⟩
  by_cases h1 : ∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f
  · refine .inr ⟨h1, ?_⟩
    by_contra no
    push Not at no
    obtain ⟨A, a1, a2, a3⟩ := no
    have at' : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → At r α c H t f := fun f hf of => by
      have k := (h.stuck.rows f hf).resolve_right (a2 f hf of)
      exact ⟨k, by rw [a3 f hf of]; exact k⟩
    exact h.not_right ⟨hz, .inr (.inl ⟨A, halfHolds_of D n8 at', fun f hf of => (at' f hf of).by, a1⟩)⟩
  have rest : ∀ f, Fo r α c f → tgt r α c t f = plc r α c t f := fun f hf => not_not.1 fun k => h1 ⟨f, hf, k⟩
  refine .inl ⟨rest, fun A => h.not_right ⟨hz, .inl ⟨rest, A⟩⟩, fun g hg og => (h.stuck.rows g hg).resolve_left fun k => h.not_right (callLeft_top_shut O n8 h.stuck hz rest hg og k), ?_⟩
  by_contra no
  push Not at no
  obtain ⟨a1, a2⟩ := no
  have z0 := (h.stuck.lead'.resolve_left hz).1.1.1
  refine h.not_right ⟨hz, .inr (.inr ⟨rest, lt_of_le_of_ne z0 fun k => a1 (offs_inj D.b0' (k.symm.trans (offs_base D.b0').symm)), fun i => ?_⟩)⟩
  obtain ⟨x, y, k1, k2, k3⟩ := a2 i
  exact ⟨x, y, k1, k2, k3⟩

/-- **The residual for case B**: `HomeCallAfter`, and every `StuckOld` up to `T₁` is `CallLeftOpen`. -/
structure HomeCallLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ : ℕ) : Prop where
  after : HomeCallAfter r α c b b' l l' t T₁
  left : ∀ σ ≤ T₁, ∀ H, StuckOld r α c b b' l l' H σ → CallLeftOpen r α c b b' l l' H σ

/-- **Case B, both leaders home at a first last step, a target off its base column: over in time, or `HomeCallLeft`** for one of the two leaders. -/
theorem over_or_homeCallLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (callLeftEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCallLeft r α c b b' l l' t T₁ ∨ HomeCallLeft r α c b' b l' l t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeCallAfter D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (by unfold callLeftEpochs; omega)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun σ hσ H k => callLeftOpen_of O n8 hB hN hJ k (epochs_earlier hσ hE₂)⟩)
  · exact .inr (.inr ⟨h, fun σ hσ H k => callLeftOpen_of O.symm n8 hB.symm hN hJ k (epochs_earlier hσ hE₂)⟩)

end time

end SevenLastHomeOutCallLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
