module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsRest

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `CutsRest` is cut to `CutsWay`

Hub task 7982, after 7950 (`SevenLastHomeOutCutsRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task (`l'` at its end with an old target outside, all shielded followers of its half under way) is cut, not closed; of item (3)
(`l'` strictly inside) only the part with a target more than `2/5` outside is closed; item (2) (`l'` at rest at its end) is open.  `CutsWay` is not shown to end, nor shown to be impossible, also with exactly two colours.

## Results

`κ` is the number of colours.  In 3 and 4, `l'` is exactly at its end `(b', H)`, and its old target is outside, level with `H`.  A follower is *shielded* from a leader if another follower with the colour of that leader is nearer to its base (`CutsRestShield`).

1. **`cutsWay_span`**: at each time of an open run the target of each follower is at most `1/2` above its place, and at most `κ + 1/2` below it.
2. **`cutsWay_far_ends`, `cutsWay_aim`**: a leader whose target is more than `2/5` outside ends the start in time, wherever the leader is, for any colours and whatever the other robots do.  So in an open run no leader has such a target, as long as `1 + goneEpochs` epochs
   are left.
3. **`cutsWay_low_ends`**: one follower of the half of `l'` is shielded from both leaders and more than `5/4` below `H`, at rest or **under way**, and `l` does not go in: over in time.  By 1 this holds for each such follower on its row, whatever its target.
4. **`cutsWay_line_ends`**: one follower of the half of `l'` is shielded from both leaders, and it is above `H - min(2/5, o)/4` with its place and its target, where `o` is how far the target of `l'` is outside; `l` does not go in: over in time.
5. **`CutsWay`**, a condition on one state: `CutsRest` (a field, so the containment holds by definition); `aim`: the target of `l'` is at most `2/5` outside; `down`: if `l'` is at its end with its target `o > 0` outside, each follower of its half that is shielded from both
   leaders is on `H`, with its target at `H - o/4` or lower.  `cutsWay_of`: `CutsRest` is over in time, or it is `CutsWay` at the same time.
6. **`cutsWay_rising`, `cutsWay_rising_two`**: from `Rising`, over in time, or a `Reunion` or `CutsWay`; with exactly two colours only `CutsWay`.
7. **The residual** (`cutsWay_over_or_home`): `cutsRest_over_or_home` with `CutsWay` in place of `CutsRest`.  It is contained in the old one (`CutsWayHome.rest`).

**What is smaller.**  In `CutsRest` a follower shielded from both leaders could be under way from its row, or from `H` to any lower target, and the target of `l'` could be anywhere outside.  The states taken out are over in time: those with the target of `l'` more than `2/5`
outside (for any place of `l'`); and, with `l'` at its end and its target outside, those with such a follower on its row, or on its way from `H` to a target above `H - o/4`.  In an open run no state is over, so these are not states that are over already.  No run that reaches
one of them is given, and it is not shown that one exists.

## Why

* **Span** (`cutsWay_look`).  In a homecoming, and while a leader is outside, followers stay.  A follower that is called goes down, at most to the row of the lowest rank.  In a final phase it is within `1/4` of the row that it reads, and its target is that row or `1/4` off it.
* **More than `2/5` outside** (`CutsWayOut`).  A homecoming needs `l'` at most `2/5` outside, so when `l'` looks at its target it reads none.  It then stays more than `2/5` outside, or it comes back to `2/5` since all followers are `2κ + 2` or more above it.  While `l'` is
  outside no follower gets a new target, so by the span the follower stays above `l'` for ever.  `l'` is never read at home again, and the start ends (`cutsWay_blind`).
* **A shielded follower that is under way keeps its target** while `l'` is at its end (`cutsRest_still`) and while `l'` is outside.  `l'` leaves its end level with `H`.  A follower on its row is `3/2` or more below `H`, so its target is `1` or more below `H`, and `l'` is more
  than `3/4` above both: no homecoming.
* **The home line** (`CutsWayLine`).  At `o` outside and at the height `h`, `l'` can read only a homecoming at `h - o/4`.  Its bad looks never raise this height.  So a follower that is above it with its place and its target excludes every homecoming.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where it is named.  *Eight* is `n8 : 8 ≤ n`.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* is `hE`, the number of epochs that is named in the last column.  *End* is `pl` (`l'` is at `(b', H)`) and `P0` (its target is outside, at the
height `H`).  *Shielded* is `hf` (`f` is in the half of `l'`), `h1`, `h2` (`f` is shielded from `l` and from `l'`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`cutsWay_over_or_home`** | Duo, Eight, `hF : IsFrame`, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders exactly on their base columns at `t`), `off` (the target of a leader is off its base column), Epochs | PROVED: over in time, or `CutsWayHome` for one of the two leaders; `cutsWayHomeEpochs` |
| `CutsWayHome.rest`, `CutsWayBack.rest`, `CutsWayLeaves.rest` | `h`, the new residual | PROVED: contained in `CutsRestHome`, `CutsRestOut`, `CutsRestLeaves` |
| `cutsWayBack_of` | `h : CutsRestOut` up to `T₁`, Open, Eight, Low, Epochs from `T₁` | PROVED: `CutsWayBack`; `1 + goneEpochs` |
| `cutsWayLeaves_of` | `h : CutsRestLeaves` up to `T₁`, Open, Eight, Low, Epochs from `T₁` | PROVED: `CutsWayLeaves`; `1 + goneEpochs` |
| **`cutsWay_rising_two`** | Open, Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, Epochs | PROVED: `CutsWay` at some `u`; `cutsWayRisingEpochs` |
| **`cutsWay_rising`** | Open, Eight, Low, `h : Rising` at `s`, Epochs | PROVED: `Reunion` or `CutsWay` at some `u`; `cutsWayRisingEpochs` |
| `CutsWay.goes_down` | `h : CutsWay` at `t`, Open, `ht`, `p`, `o` (`l'` is at its end with its target outside), Shielded | PROVED: `f` is on `H`, its target between `H - κ - 1/2` and `H - o/4` |
| **`cutsWay_of`** | `h : CutsRest` at `t`, Open, Eight, Low, Epochs | PROVED: `CutsWay` at `t`; `1 + goneEpochs` |
| **`cutsWay_line_ends`** | Open, End at `s`, Shielded, `fH` (`f` and its target are above `H - min(2/5, o)/4`), `o : Outward` (`l` does not go in), Low, Epochs | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| **`cutsWay_low_ends`** | Open, End at `s`, Shielded, `fH` (`f` is more than `5/4` below `H`), `o : Outward`, Low, Epochs | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `CutsWayWait.arrives` | `S : CutsWayWait` at `s`, Open, `P0`, Shielded, `E`, `hu`, `uT` (an epoch from `s` that ends by `u ≤ T`) | PROVED: `l'` is at its target by `u`, and the state still holds |
| `CutsWayWait.next` | `S : CutsWayWait`, Open, `ht`, `P0`, Shielded | PROVED, one event |
| `CutsWayLine.ends` | `S : CutsWayLine` at `s`, Open, `hg` (`g` is a follower), Low, Epochs | PROVED: contradiction; `goneEpochs` |
| `CutsWayLine.next`, `CutsWayLine.no_home` | `S : CutsWayLine`, Open and `ht` (for `no_home`: Duo), `hg` | PROVED, one event; one state |
| **`cutsWay_aim`** | Open, Low, Epochs | PROVED: the targets of both leaders are at most `2/5` outside at `s`; `1 + goneEpochs` |
| **`cutsWay_far_ends`** | Open, `o` (the target of `l'` is more than `2/5` outside at `s`), Low, Epochs | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `CutsWayOut.ends` | `S : CutsWayOut` at `s`, Open, `hg`, Low, Epochs | PROVED: contradiction; `goneEpochs` |
| `CutsWayOut.next`, `CutsWayOut.no_home` | `S : CutsWayOut`, Open, `ht`, `hg` | PROVED, one event; one state |
| `cutsWay_blind` | Open, `calm` (from `s` on no homecoming, and `l'` is outside), `hg`, Low, Epochs | PROVED: contradiction; `goneEpochs` |
| `cutsWay_frozen` | Open, `ht`, `hf` (`f` is a follower), `o` (`l'` is outside) | PROVED, one event |
| **`cutsWay_span`** | Open, `hf`, `t ≤ T` | PROVED |
| `cutsWay_look` | Open, `ht`, `hf`, `hl` (`f` looks) | PROVED, one look |
| `CutsWayOut`, `CutsWayLine`, `CutsWayWait`, `CutsWay`, `CutsWayLeaves`, `CutsWayBack`, `CutsWayHome`, `cutsWayRisingEpochs`, `cutsWayHomeEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  `CutsWayOut.no_home` and `CutsWayOut.next` follow `High.no_home` and `High.next` of `SevenLastHomeOutCutsEnd.lean`, for a follower that need not rest; section 5 follows section 6 of `SevenLastHomeOutCutsRest.lean` with the new state.  The files
before this one are accepted and were not changed.

**Not covered here.**

* **`CutsWay`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  In `CutsWay` there are left:
  - `l'` at its end with an old target `o` outside, `0 < o ≤ 2/5` (item (1)), and an old target of a follower that does not fit.  Each follower of the half of `l'` that is shielded from both leaders goes down from `H` to `H - o/4` or lower.  What blocks: all followers may be at
    `H - o/4` at the moment when `l'` looks at its target, and `l'` then reads a homecoming; or `l'` goes straight down after a bad look while the followers go down too, and reads a lower homecoming later;
  - in the same case, the followers of this half that are not shielded from one of the leaders: one on `H` that is shielded from `l` has its target below `H` (`CutsRest.high`); nothing else is proved for them.  In particular nothing is proved here if no follower of the half of
    `l'` is shielded from both leaders and the target of `l'` is at most `2/5` outside;
  - `l'` at rest at its end, and an old target of a follower that does not fit (item (2));
  - `l'` at its end with an old target inside, or straight down (while its half does not hold `H`);
  - `l'` strictly inside, with any target at most `2/5` outside, or not outside (item (3)).

  If the half of `l` is not `Mixed`, the look may still be one of `l'` with a follower more than `1/4` below `H`; nothing new is proved for this half.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task.
* **`Inside`**: taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `CutsWayBack` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `CutsWayHome` is stated for one only.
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

namespace SevenLastHomeOutCutsWay

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeOld (in_of_snd)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutArrived (Rising Inside breaks_at)
open SevenLastHomeOutHalf (Reunion)
open SevenLastHomeOutRegained (no_signal_home)
open SevenLastHomeOutCuts
open SevenLastHomeOutCutsEnd (Outward high_ends course_level row_under)
open SevenLastHomeOutCutsLast (CutsLast)
open SevenLastHomeOutCutsRest

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B X a y : ℝ} {P : ℝ × ℝ}

/-! ## 1. How far the target of a follower is -/

/-- **One look of a follower**, whatever the other robots do: its target is at most `1/2` above its place, and at most `κ + 1/2` below it, for `κ` colours. -/
theorem cutsWay_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : Fo r α c f) (hl : r.Looks t f) :
    (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2 + 1 / 2 ∧ (plc r α c t f).2 ≤ (tgt r α c (t + 1) f).2 + (palette w.1.col).card + 1 / 2 := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi := D.inner t hf
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have stay : tgt r α c (t + 1) f = plc r α c t f → (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2 + 1 / 2 ∧
      (plc r α c t f).2 ≤ (tgt r α c (t + 1) f).2 + (palette w.1.col).card + 1 / 2 := fun h => by
    rw [h]; constructor <;> linarith
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact stay (SevenLastHomeOutRising.home_stay hi hT hH.choose_spec)
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact stay (SevenLastInsideOld.out_still O ht hi hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact stay (SevenLastInsideOld.out_still O ht hi hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi.foll hT with h | h | ⟨-, -, -, -, Ξ, k, -, k2, -, -, c1, c2, c3⟩
  · exact stay h
  · rcases SevenLastFalls.look_read tm D.even hi.foll hT h with h | ⟨d, X, V, β, v, b0, b1, ez, v1, -⟩
    · exact stay h
    have h1 := abs_le.1 V.own.1
    have h2 := abs_le.1 v1
    have h3 := mul_nonneg b0 (by linarith [h1.1, h2.2] : 0 ≤ 1 / 2 - (row X (rk (palette w.1.col) d) + v - (plc r α c t f).2))
    have h4 := mul_nonneg b0 (by linarith [h1.2, h2.1] : 0 ≤ 1 / 2 + (row X (rk (palette w.1.col) d) + v - (plc r α c t f).2))
    rw [ez]
    constructor <;> linarith
  · have k2 : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
    unfold row at c2
    constructor <;> linarith

/-- **The span of the followers**: at each time of an open run the target of each follower is at most `1/2` above its place, and at most `κ + 1/2` below it. -/
theorem cutsWay_span (O : Opn r α c e b b' l l' T) (hf : Fo r α c f) : ∀ t ≤ T,
    (tgt r α c t f).2 ≤ (plc r α c t f).2 + 1 / 2 ∧ (plc r α c t f).2 ≤ (tgt r α c t f).2 + (palette w.1.col).card + 1 / 2 := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro t
  induction t with
  | zero => intro _; rw [O.idle]; constructor <;> linarith
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih (by omega)
    rcases O.duo.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
      have k1 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)
      have k2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)
      have k3 := mul_nonneg b0 hκ
      rw [e2, k]
      constructor <;> nlinarith
    · rw [e1]; exact cutsWay_look O (by omega) hf hl

/-! ## 2. A leader that stays outside -/

/-- **While a leader is outside the target of a follower does not change**: one event moves the follower on its way, or not at all. -/
theorem cutsWay_frozen (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : Fo r α c f) (o : 0 < offs b' (plc r α c t l').1) :
    ∃ β, (0 ≤ β ∧ β ≤ 1) ∧ (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) ∧ (tgt r α c (t + 1) f).2 = (tgt r α c t f).2 := by
  have D := O.duo
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact ⟨β, ⟨b0, b1⟩, by rw [e1]; rfl, by rw [e2]⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [e1]; ring, by rw [SevenLastInsideOld.out_still O ht (D.inner t hf) hT (D.lead' t) o, e0]⟩

/-- **A leader that is outside from `s` on, without any homecoming**: over in time.  After one epoch a follower rests, and `blind_over` applies. -/
theorem cutsWay_blind (O : Opn r α c e b b' l l' T) (calm : ∀ τ, s ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ 0 < offs b' (plc r α c τ l').1) (hg : Fo r α c g) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  unfold goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E g
  have rest : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ g).2 = (tgt r α c s g).2 ∧ (tgt r α c τ g).2 = (tgt r α c s g).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨by rw [v3], by rw [v4]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨β, -, e1, e2⟩ := cutsWay_frozen O (by omega) hg (calm τ (by omega) (by omega)).2
      exact ⟨by rw [e1, h1, h2]; ring, e2.trans h2⟩
  exact SevenLastHomeAlone.blind_over (g := g) (v := v) O hB hN hJ hg (fun τ a1 a2 => (calm τ (by omega) a2).1)
    (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (calm τ (by omega) a2).2 D.b0' l') rest (epochs_earlier (by omega : v ≤ u) hE)

/-- **`l'` is outside, one follower `g` is between `a` and `a + 2κ + 2` with its target, and no homecoming can come**: `g` is not above `y`, `l'` is more than `3/4` above `y`, and `l` does not go in; or `l'` is more than `2/5` outside; or `l'` is below `a`; or both
leaders are `2/5` or more outside; each time with the targets. -/
structure CutsWayOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' a y : ℝ) (l l' g : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  low : a ≤ (plc r α c t g).2 ∧ a ≤ (tgt r α c t g).2
  top : (plc r α c t g).2 < a + 2 * (palette w.1.col).card + 2 ∧ (tgt r α c t g).2 < a + 2 * (palette w.1.col).card + 2
  kind : ((((plc r α c t g).2 ≤ y ∧ (tgt r α c t g).2 ≤ y) ∧ Outward r α c b l t) ∧ y + 3 / 4 < (plc r α c t l').2 ∧ y + 3 / 4 < (tgt r α c t l').2) ∨
    (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) ∨
    ((plc r α c t l').2 < a ∧ (tgt r α c t l').2 < a) ∨
    ((2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) ∧ 2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1)

/-- No homecoming in such a state. -/
theorem CutsWayOut.no_home (S : CutsWayOut r α c b b' a y l l' g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨X, hX⟩
  have D := O.duo
  have gX := hX.1 g (D.inner t hg)
  obtain ⟨⟨a1, a2⟩, a3⟩ := hX.2.1 b' l' (D.lead' t)
  rcases S.kind with ⟨⟨⟨h, -⟩, -⟩, h', -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, h', -⟩
  · linarith
  · linarith
  · linarith [S.low.1]
  · obtain ⟨⟨c1, c2⟩, c3⟩ := hX.2.1 b l (D.lead t)
    have o' := le_antisymm a2 h
    have o := le_antisymm c2 h'
    refine O.no_wait ht ⟨X + 1 / 10, fun β q hq => ?_, fun f hf => ?_⟩
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨o, by rw [c3, o]; norm_num⟩
      · exact ⟨o', by rw [a3, o']; norm_num⟩
    · rw [hX.1 f hf]; linarith

/-- **The state lasts.** -/
theorem CutsWayOut.next (S : CutsWayOut r α c b b' a y l l' g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) : CutsWayOut r α c b b' a y l l' g (t + 1) := by
  have D := O.duo
  have nh := S.no_home O ht hg
  obtain ⟨o1, o2⟩ := S.out
  obtain ⟨l1, l2⟩ := S.low
  obtain ⟨t1, t2⟩ := S.top
  have blind : ∀ p, ¬ Snd w.1.col (plc r α c t) p := fun p => SevenMixed.out_not_snd (D.lead' t) o1 D.b0' p
  -- the follower goes on
  obtain ⟨γ, ⟨g0, g1⟩, eg, eg'⟩ := cutsWay_frozen O ht hg o1
  have low : a ≤ (plc r α c (t + 1) g).2 ∧ a ≤ (tgt r α c (t + 1) g).2 := by
    rw [eg, eg']; exact ⟨SevenLastBadInside.mix_ge g0 g1 l1 l2, l2⟩
  have top : (plc r α c (t + 1) g).2 < a + 2 * (palette w.1.col).card + 2 ∧ (tgt r α c (t + 1) g).2 < a + 2 * (palette w.1.col).card + 2 := by
    rw [eg, eg']; exact ⟨SevenLastBadInside.mix_lt g0 g1 t1 t2, t2⟩
  have le : (plc r α c t g).2 ≤ y ∧ (tgt r α c t g).2 ≤ y → (plc r α c (t + 1) g).2 ≤ y ∧ (tgt r α c (t + 1) g).2 ≤ y := fun ⟨h1, h2⟩ => by
    rw [eg, eg']
    exact ⟨by nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)], h2⟩
  -- the leader `l`
  have other : Outward r α c b l t → Outward r α c b l (t + 1) := fun h => cutsRest_outward h D nh
  have far : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1 → 2 / 5 ≤ offs b (plc r α c (t + 1) l).1 ∧ 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1 := fun h1 h2 => by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, h2⟩
      show 2 / 5 ≤ offs b (_ + β * (_ - _))
      rw [offs_mix D.b0]; exact SevenLastBadInside.mix_ge b0 b1 h1 h2
    · rw [e1]; exact ⟨h1, (le_min le_rfl h1).trans (D.symm.bad_mono hl ⟨nh, blind l⟩).1⟩
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · -- `l'` moves
    have k1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have k2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    refine ⟨⟨by rw [k1]; exact SevenGoodForever.lt_mix b0 b1 o1 o2, by rw [e2]; exact o2⟩, low, top, ?_⟩
    rw [e2, k1, k2]
    rcases S.kind with ⟨⟨h0, h⟩, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
    · exact .inl ⟨⟨le h0, other h⟩, SevenGoodForever.lt_mix b0 b1 h1 h2, h2⟩
    · exact .inr (.inl ⟨SevenGoodForever.lt_mix b0 b1 h1 h2, h2⟩)
    · exact .inr (.inr (.inl ⟨SevenLastBadInside.mix_lt b0 b1 h1 h2, h2⟩))
    · exact .inr (.inr (.inr ⟨⟨SevenLastBadInside.mix_ge b0 b1 h1 h2, h2⟩, far h3 h4⟩))
  · -- `l'` looks
    obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨nh, blind l'⟩
    refine ⟨by rw [e1]; exact ⟨o1, (lt_min (by norm_num) o1).trans_le m1⟩, low, top, ?_⟩
    obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O ht hl nh (blind l')
    have Wg : W ≤ (plc r α c t g).2 := hW g (D.inner t hg)
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have hle := le
    rw [e1] at far hle ⊢
    rcases S.kind with ⟨⟨h0, h'⟩, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, h3, h4⟩
    · have level : h₁ = (plc r α c t l').2 → (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := fun k => by rw [q2, k]; ring
      have keep : h₁ = (plc r α c t l').2 → _ := fun k => (⟨⟨hle h0, other h'⟩, h, by rw [level k]; exact h⟩ :
        (((plc r α c t g).2 ≤ y ∧ (tgt r α c (t + 1) g).2 ≤ y) ∧ Outward r α c b l (t + 1)) ∧ y + 3 / 4 < (plc r α c t l').2 ∧ y + 3 / 4 < (tgt r α c (t + 1) l').2)
      rcases hA with ⟨⟨a1, a2⟩, a3 | ⟨β', q, hq, a4, a5, -, -⟩⟩ | ⟨-, -, a3⟩ | ⟨a1, -, -⟩ | ⟨-, -, a3⟩ | ⟨⟨a1, a2⟩, -, a3, -⟩
      · exact .inl (keep a3)
      · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        swap
        · exact absurd rfl a4
        have f2 : 2 / 5 ≤ offs β' (tgt r α c t q).1 := by
          have := h' (by rw [a5]; norm_num)
          rwa [a5, min_self] at this
        exact .inr (.inr (.inr ⟨⟨a1.ge, by rw [q1, a2, a1]; norm_num⟩, far a5.ge f2⟩))
      · exact .inl (keep a3)
      · linarith [h0.1]
      · exact .inl (keep a3)
      · have a4 : 2 / 5 < offs b' (plc r α c t l').1 := by
          by_contra a4
          exact a2 ⟨lt_of_le_of_ne (not_lt.1 a4) a1, by linarith [h0.1]⟩
        exact .inr (.inl ⟨a4, by rw [q1, a3]; linarith⟩)
    · rcases hA with ⟨⟨a1, -⟩, -⟩ | ⟨a1, -⟩ | ⟨a1, -, -⟩ | ⟨⟨a1, -⟩, -⟩ | ⟨-, -, a3, -⟩
      · linarith
      · linarith
      · exact .inr (.inr (.inl ⟨by linarith, by linarith⟩))
      · linarith
      · exact .inr (.inl ⟨h, by rw [q1, a3]; linarith⟩)
    · exact .inr (.inr (.inl ⟨h, m2.trans_lt h⟩))
    · exact .inr (.inr (.inr ⟨⟨h, (le_min le_rfl h).trans m1⟩, far h3 h4⟩))

/-- **From this state the start is over in time.** -/
theorem CutsWayOut.ends (S : CutsWayOut r α c b b' a y l l' g s) (O : Opn r α c e b b' l l' T) (hg : Fo r α c g) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have run : ∀ t, s ≤ t → t ≤ T → CutsWayOut r α c b b' a y l l' g t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) hg
  exact cutsWay_blind O (fun τ a1 a2 => ⟨(run τ a1 a2).no_home O a2 hg, (run τ a1 a2).out.1⟩) hg hB hN hJ hE

/-- **A leader whose target is more than `2/5` outside ends the start in time**, wherever the leader is and whatever the other robots do. -/
theorem cutsWay_far_ends (O : Opn r α c e b b' l l' T) (o : 2 / 5 < offs b' (tgt r α c s l').1) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, x4⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  obtain ⟨h1, h2⟩ := cutsWay_span O hg x (by omega)
  have S : CutsWayOut r α c b b' (min (plc r α c x g).2 (tgt r α c x g).2) 0 l l' g x := by
    refine ⟨by rw [x3, x4]; constructor <;> linarith, ⟨min_le_left _ _, min_le_right _ _⟩, ?_, .inr (.inl (by rw [x3, x4]; exact ⟨o, o⟩))⟩
    rcases min_choice (plc r α c x g).2 (tgt r α c x g).2 with h | h <;> rw [h] <;> constructor <;> linarith
  exact S.ends O hg hB hN hJ (epochs_earlier (by omega : x ≤ u) hE)

/-- **In an open run no leader has its target more than `2/5` outside**, as long as `1 + goneEpochs` epochs are left. -/
theorem cutsWay_aim (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : offs b (tgt r α c s l).1 ≤ 2 / 5 ∧ offs b' (tgt r α c s l').1 ≤ 2 / 5 :=
  ⟨not_lt.1 fun h => cutsWay_far_ends O.symm h hB.symm hN hJ hE, not_lt.1 fun h => cutsWay_far_ends O h hB hN hJ hE⟩

/-- **`l'` is outside and below its home line for `a`, and `g` is not below `a`**, each with its target. -/
structure CutsWayLine (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' a : ℝ) (l' g : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  low : a ≤ (plc r α c t g).2 ∧ a ≤ (tgt r α c t g).2
  line : (plc r α c t l').2 < a + min (2 / 5) (offs b' (plc r α c t l').1) / 4 ∧ (tgt r α c t l').2 < a + min (2 / 5) (offs b' (tgt r α c t l').1) / 4

/-- No homecoming in such a state. -/
theorem CutsWayLine.no_home (S : CutsWayLine r α c b' a l' g t) (D : Duo r α c e b b' l l') (hg : Fo r α c g) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨X, hX⟩
  have gX := hX.1 g (D.inner t hg)
  obtain ⟨⟨-, a2⟩, a3⟩ := hX.2.1 b' l' (D.lead' t)
  have h := S.line.1
  rw [min_eq_right a2] at h
  linarith [S.low.1]

/-- **The state lasts.** -/
theorem CutsWayLine.next (S : CutsWayLine r α c b' a l' g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) : CutsWayLine r α c b' a l' g (t + 1) := by
  have D := O.duo
  have nh := S.no_home D hg
  obtain ⟨o1, o2⟩ := S.out
  obtain ⟨l1, l2⟩ := S.low
  obtain ⟨h1, h2⟩ := S.line
  obtain ⟨γ, ⟨g0, g1⟩, eg, eg'⟩ := cutsWay_frozen O ht hg o1
  have low : a ≤ (plc r α c (t + 1) g).2 ∧ a ≤ (tgt r α c (t + 1) g).2 := by
    rw [eg, eg']; exact ⟨SevenLastBadInside.mix_ge g0 g1 l1 l2, l2⟩
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have k2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    refine ⟨⟨by rw [k1]; exact SevenGoodForever.lt_mix b0 b1 o1 o2, by rw [e2]; exact o2⟩, low, ?_, by rw [e2]; exact h2⟩
    have b1' := sub_nonneg.2 b1
    have m : (1 - β) * min (2 / 5) (offs b' (plc r α c t l').1) + β * min (2 / 5) (offs b' (tgt r α c t l').1) ≤ min (2 / 5) (offs b' (plc r α c (t + 1) l').1) := by
      refine le_min ?_ ?_
      · linarith [mul_le_mul_of_nonneg_left (min_le_left (2 / 5) (offs b' (plc r α c t l').1)) b1', mul_le_mul_of_nonneg_left (min_le_left (2 / 5) (offs b' (tgt r α c t l').1)) b0]
      · rw [k1]
        linarith [mul_le_mul_of_nonneg_left (min_le_right (2 / 5) (offs b' (plc r α c t l').1)) b1', mul_le_mul_of_nonneg_left (min_le_right (2 / 5) (offs b' (tgt r α c t l').1)) b0]
    have k := SevenLastBadInside.mix_lt b0 b1 (sub_neg.2 h1) (sub_neg.2 h2)
    rw [k2]
    linarith
  · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨nh, SevenMixed.out_not_snd (D.lead' t) o1 D.b0' l'⟩
    rw [← e1] at m1 m2
    have m3 := le_min (min_le_left (2 / 5) (offs b' (plc r α c (t + 1) l').1)) m1
    refine ⟨⟨by rw [e1]; exact o1, (lt_min (by norm_num) (by rw [e1]; exact o1)).trans_le m1⟩, low, by rw [e1]; exact h1, ?_⟩
    rw [e1] at m2 m3
    linarith

/-- **From this state the start is over in time.** -/
theorem CutsWayLine.ends (S : CutsWayLine r α c b' a l' g s) (O : Opn r α c e b b' l l' T) (hg : Fo r α c g) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have run : ∀ t, s ≤ t → t ≤ T → CutsWayLine r α c b' a l' g t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) hg
  exact cutsWay_blind O (fun τ a1 a2 => ⟨(run τ a1 a2).no_home O.duo hg, (run τ a1 a2).out.1⟩) hg hB hN hJ hE

/-! ## 3. `l'` leaves its end, beside a shielded follower that is under way -/

/-- **Until `l'` looks**: it has the target `P`, and is at its end `(b', H)`, or outside at the height `H`; `f` is between `a` and `y` with its target; and if `y` is more than `1/10` below `H`, then `l` does not go in. -/
structure CutsWayWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H a y : ℝ) (l l' f : Fin w.1.n) (P : ℝ × ℝ) (t : ℕ) : Prop where
  aim : tgt r α c t l' = P
  place : plc r α c t l' = (b', H) ∨ (0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 = H)
  low : a ≤ (plc r α c t f).2 ∧ a ≤ (tgt r α c t f).2
  top : (plc r α c t f).2 ≤ y ∧ (tgt r α c t f).2 ≤ y
  other : y + 1 / 10 < H → Outward r α c b l t

/-- **One event**, if `f` is shielded from both leaders: the state lasts, or `l'` is at `P`. -/
theorem CutsWayWait.next (S : CutsWayWait r α c b b' H a y l l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (P0 : 0 < offs b' P.1 ∧ P.2 = H) (hf : InHalf r α c b' f)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b' l' f) : plc r α c t l' = P ∨ CutsWayWait r α c b b' H a y l l' f P (t + 1) := by
  have D := O.duo
  obtain ⟨l1, l2⟩ := S.low
  obtain ⟨t1, t2⟩ := S.top
  -- the target of `f` stays
  obtain ⟨γ, ⟨g0, g1⟩, eg, eg'⟩ : ∃ β, (0 ≤ β ∧ β ≤ 1) ∧ (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) ∧ (tgt r α c (t + 1) f).2 = (tgt r α c t f).2 := by
    rcases S.place with p | ⟨p, -⟩
    · rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · exact ⟨β, ⟨b0, b1⟩, by rw [e1]; rfl, by rw [e2]⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [e1]; ring, by rw [cutsRest_still O ht p hf h1 h2 hl, e0]⟩
    · exact cutsWay_frozen O ht hf.1 p
  have other : y + 1 / 10 < H → Outward r α c b l (t + 1) := fun hy => by
    refine cutsRest_outward (S.other hy) D fun ⟨X, hX⟩ => ?_
    have a1 := hX.1 f (D.inner t hf.1)
    obtain ⟨⟨-, a2⟩, a3⟩ := hX.2.1 b' l' (D.lead' t)
    have a4 : (plc r α c t l').2 = H := by
      rcases S.place with p | ⟨-, p⟩
      · rw [p]
      · exact p
    linarith
  have move : plc r α c t l' = P ∨ (tgt r α c (t + 1) l' = P ∧ (plc r α c (t + 1) l' = (b', H) ∨ (0 < offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 = H))) := by
    rcases S.place with p | ⟨p, p'⟩
    · obtain ⟨m1, m2 | ⟨m2, m3, m4⟩⟩ := cutsRest_leave D p S.aim ⟨P0.1, P0.2.le⟩
      · exact .inr ⟨m1, .inl m2⟩
      · exact .inr ⟨m1, .inr ⟨m2, le_antisymm m4 (P0.2 ▸ m3)⟩⟩
    · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
      · refine .inr ⟨e2.trans S.aim, .inr ?_⟩
        rw [e1, S.aim]
        refine ⟨?_, ?_⟩
        · show 0 < offs b' (_ + β * (_ - _))
          rw [offs_mix D.b0']; exact SevenGoodForever.lt_mix b0 b1 p P0.1
        · show (plc r α c t l').2 + β * (P.2 - (plc r α c t l').2) = H
          rw [p', P0.2]; ring
      · exact .inl (e0.symm.trans S.aim)
  rcases move with h | ⟨m1, m2⟩
  · exact .inl h
  refine .inr ⟨m1, m2, ?_, ?_, other⟩
  · rw [eg, eg']; exact ⟨SevenLastBadInside.mix_ge g0 g1 l1 l2, l2⟩
  · rw [eg, eg']
    exact ⟨by nlinarith [mul_nonneg g0 (sub_nonneg.2 t2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 t1)], t2⟩

/-- **Within an epoch `l'` is at `P`**, and `f` is still between `a` and `y` with its target. -/
theorem CutsWayWait.arrives {u u' : ℕ} (S : CutsWayWait r α c b b' H a y l l' f P s) (O : Opn r α c e b b' l l' T) (P0 : 0 < offs b' P.1 ∧ P.2 = H) (hf : InHalf r α c b' f)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b' l' f) (E : r.Epoch s u') (hu : u' ≤ u) (uT : u ≤ T) :
    ∃ τ ≤ u, plc r α c τ l' = P ∧ CutsWayWait r α c b b' H a y l l' f P τ := by
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look O.duo E l'
  have all : ∀ t, s ≤ t → t ≤ T → CutsWayWait r α c b b' H a y l l' f P t ∨ ∃ τ ≤ t, plc r α c τ l' = P ∧ CutsWayWait r α c b b' H a y l l' f P τ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with k | ⟨τ, k1, k2⟩
      · rcases k.next O (by omega) P0 hf h1 h2 with k' | k'
        · exact .inr ⟨t, by omega, k', k⟩
        · exact .inl k'
      · exact .inr ⟨τ, by omega, k2⟩
  rcases all x x1 (by omega) with h | ⟨τ, k1, k2⟩
  · exact ⟨x, by omega, x3.trans S.aim, h⟩
  · exact ⟨τ, by omega, k2⟩

/-- **`l'` exactly at its end with an old target outside, level with `H`; one follower of its half is shielded from both leaders and more than `5/4` below `H`, resting or under way; `l` does not go in**: over in time.  Nothing is asked of the other followers. -/
theorem cutsWay_low_ends (O : Opn r α c e b b' l l' T) (pl : plc r α c s l' = (b', H)) (P0 : 0 < offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 = H) (hf : InHalf r α c b' f)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b' l' f) (fH : (plc r α c s f).2 < H - 5 / 4) (o : Outward r α c b l s) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hsT := epochs_le hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨k1, k2⟩ := cutsWay_span O hf.1 s hsT
  have S : CutsWayWait r α c b b' H (min (plc r α c s f).2 (tgt r α c s f).2) (max (plc r α c s f).2 (tgt r α c s f).2) l l' f (tgt r α c s l') s :=
    ⟨rfl, .inl pl, ⟨min_le_left _ _, min_le_right _ _⟩, ⟨le_max_left _ _, le_max_right _ _⟩, fun _ => o⟩
  have y1 : max (plc r α c s f).2 (tgt r α c s f).2 < H - 3 / 4 := max_lt (by linarith) (by linarith)
  have y2 : max (plc r α c s f).2 (tgt r α c s f).2 < min (plc r α c s f).2 (tgt r α c s f).2 + 2 * (palette w.1.col).card + 2 := by
    rcases min_choice (plc r α c s f).2 (tgt r α c s f).2 with h | h <;> rw [h] <;> exact max_lt (by linarith) (by linarith)
  obtain ⟨τ, h3, h4, S⟩ := S.arrives O P0 hf h1 h2 E hu (epochs_le hE)
  have K : CutsWayOut r α c b b' (min (plc r α c s f).2 (tgt r α c s f).2) (max (plc r α c s f).2 (tgt r α c s f).2) l l' f τ := by
    refine ⟨by rw [h4, S.aim]; exact ⟨P0.1, P0.1⟩, S.low, ⟨S.top.1.trans_lt y2, S.top.2.trans_lt y2⟩, .inl ⟨⟨S.top, S.other (by linarith)⟩, ?_⟩⟩
    rw [h4, S.aim, P0.2]
    constructor <;> linarith
  exact K.ends O hf.1 hB hN hJ (epochs_earlier h3 hE)

/-- **`l'` exactly at its end with an old target outside, level with `H`; one follower of its half is shielded from both leaders and is above the height of the homecoming that `l'` can read at its target, with its place and its target**: over in time. -/
theorem cutsWay_line_ends (O : Opn r α c e b b' l l' T) (pl : plc r α c s l' = (b', H)) (P0 : 0 < offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 = H) (hf : InHalf r α c b' f)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b' l' f)
    (fH : H - min (2 / 5) (offs b' (tgt r α c s l').1) / 4 < (plc r α c s f).2 ∧ H - min (2 / 5) (offs b' (tgt r α c s l').1) / 4 < (tgt r α c s f).2) (o : Outward r α c b l s) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have S : CutsWayWait r α c b b' H (min (plc r α c s f).2 (tgt r α c s f).2) (max (plc r α c s f).2 (tgt r α c s f).2) l l' f (tgt r α c s l') s :=
    ⟨rfl, .inl pl, ⟨min_le_left _ _, min_le_right _ _⟩, ⟨le_max_left _ _, le_max_right _ _⟩, fun _ => o⟩
  have k := lt_min fH.1 fH.2
  obtain ⟨τ, h3, h4, S⟩ := S.arrives O P0 hf h1 h2 E hu (epochs_le hE)
  have K : CutsWayLine r α c b' (min (plc r α c s f).2 (tgt r α c s f).2) l' f τ := by
    refine ⟨by rw [h4, S.aim]; exact ⟨P0.1, P0.1⟩, S.low, ?_⟩
    rw [h4, S.aim, P0.2]
    constructor <;> linarith
  exact K.ends O hf.1 hB hN hJ (epochs_earlier h3 hE)

/-! ## 4. The cut of `CutsRest` -/

/-- **The residual of `CutsRest`, a condition on one state** (and on the columns and colours, which never change): `CutsRest`; and
* `aim`: the target of `l'` is at most `2/5` outside, wherever `l'` is;
* `down`: if `l'` is exactly at its end with its target outside, then each follower of its half that is shielded from both leaders is on `H`, and its target is at the height of the homecoming that `l'` can read at its target, or lower. -/
structure CutsWay (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  rest : CutsRest r α c b b' l l' H t
  aim : offs b' (tgt r α c t l').1 ≤ 2 / 5
  down : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ∀ f, InHalf r α c b' f → CutsRestShield r α c b l f → CutsRestShield r α c b' l' f →
    (plc r α c t f).2 = H ∧ (tgt r α c t f).2 ≤ H - offs b' (tgt r α c t l').1 / 4

/-- **`CutsRest` is over in time, or it is `CutsWay`** at the same time. -/
theorem cutsWay_of (h : CutsRest r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) t T) :
    CutsWay r α c b b' l l' H t := by
  have D := O.duo
  have aim := (cutsWay_aim O hB hN hJ hE).2
  refine ⟨h, aim, fun p o f hf h1 h2 => ?_⟩
  have q := course_level h.last.ends.cuts.course D p o
  have out : Outward r α c b l t := fun h0 => by
    rw [h.last.ends.cuts.spoilt.rest.1, offs_base D.b0] at h0
    exact absurd h0 (lt_irrefl _)
  rcases cutsRest_place h.last D n8 p hf with e1 | e1
  · refine ⟨e1, not_lt.1 fun k => cutsWay_line_ends O p ⟨o, q⟩ hf h1 h2 ?_ out hB hN hJ hE⟩
    rw [min_eq_right aim, e1]
    exact ⟨by linarith, k⟩
  · have k := row_under (w := w) H f
    exact (cutsWay_low_ends O p ⟨o, q⟩ hf h1 h2 (by linarith) out hB hN hJ hE).elim

/-- **What `CutsWay` says about a follower of the half of `l'` that is shielded from both leaders**, while `l'` is at its end with its target outside: it goes down from `H`, past the height of the homecoming at the target of `l'` or to it, and by at most `κ + 1/2`. -/
theorem CutsWay.goes_down (h : CutsWay r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) (hf : InHalf r α c b' f)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b' l' f) :
    (plc r α c t f).2 = H ∧ H - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ H - offs b' (tgt r α c t l').1 / 4 := by
  obtain ⟨k1, k2⟩ := h.down p o f hf h1 h2
  have := (cutsWay_span O hf.1 t ht).2
  exact ⟨k1, by linarith, k2⟩

/-- The epochs of `cutsWay_rising`. -/
@[irreducible] def cutsWayRisingEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsRestRisingEpochs n κ ρ B J N S + (1 + goneEpochs J N)

/-- **From `Rising`: over in time, or a `Reunion`, or `CutsWay`.** -/
theorem cutsWay_rising (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsWayRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ CutsWay r α c b b' l l' H u) := by
  unfold cutsWayRisingEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h0 := epochs_le hE₂
  obtain ⟨u, h1, h2, h3⟩ := cutsRest_rising (O.mono h0) n8 hB hN hJ h hE₁
  exact ⟨u, h1, h2.trans h0, h3.imp id fun h3 => cutsWay_of h3 O n8 hB hN hJ (epochs_earlier h2 hE₂)⟩

/-- **With exactly two colours only `CutsWay` is left.** -/
theorem cutsWay_rising_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsWayRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ CutsWay r α c b b' l l' H u := by
  obtain ⟨u, h1, h3, ⟨X, h4⟩ | h4⟩ := cutsWay_rising O n8 hB hN hJ h hE
  · have := h4.apart.three h.hues
    omega
  · exact ⟨u, h1, h3, h4⟩

/-! ## 5. The residual of case B with both leaders home -/

/-- **`CutsRestLeaves` with `CutsWay` in place of `CutsRest`.** -/
def CutsWayLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ CutsWay r α c b b' l l' H τ)))

/-- `CutsWayLeaves` is contained in `CutsRestLeaves`. -/
theorem CutsWayLeaves.rest (h : CutsWayLeaves r α c b b' l l' H s T) : CutsRestLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => k.rest⟩⟩

/-- `CutsRestLeaves` up to `T₁`, and `1 + goneEpochs` more: `CutsWayLeaves`. -/
theorem cutsWayLeaves_of (h : CutsRestLeaves r α c b b' l l' H s T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) T₁ T) :
    CutsWayLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · exact .inr ⟨τ, a1, a2.trans h0, a3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => cutsWay_of k O n8 hB hN hJ (epochs_earlier a2 hE)⟩⟩

/-- **`CutsRestOut` with `CutsWayLeaves` in place of `CutsRestLeaves`.** -/
structure CutsWayBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CutsWayLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `CutsWayBack` is contained in `CutsRestOut`. -/
theorem CutsWayBack.rest (h : CutsWayBack r α c b b' l l' X t T) : CutsRestOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.rest⟩⟩, k'⟩) id⟩

/-- `CutsRestOut` up to `T₁`, and `1 + goneEpochs` more: `CutsWayBack`. -/
theorem cutsWayBack_of (h : CutsRestOut r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) T₁ T) :
    CutsWayBack r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, k⟩, k'⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, k2⟩
  · exact .inl ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, cutsWayLeaves_of a3 O n8 hB hN hJ hE⟩⟩, k'⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `CutsWayBack`, or `InLess` as it is. -/
def CutsWayHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (CutsWayBack r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`CutsWayHome` is contained in `CutsRestHome`**, the residual of task 7950. -/
theorem CutsWayHome.rest (h : CutsWayHome r α c b b' l l' t T) : CutsRestHome r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp CutsWayBack.rest id⟩

/-- The epochs of `cutsWay_over_or_home`. -/
def cutsWayHomeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsRestHomeEpochs n κ ρ B J N S + (1 + goneEpochs J N)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `CutsWayHome` for one of the leaders.  This is `cutsRest_over_or_home` with `CutsWay` in place of `CutsRest`. -/
theorem cutsWay_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (cutsWayHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ CutsWayHome r α c b b' l l' t T ∨ CutsWayHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold cutsWayHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases cutsRest_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => cutsWayBack_of h O n8 hB hN hJ hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => cutsWayBack_of h O.symm n8 hB.symm hN hJ hE₂) id⟩)

end time
end SevenLastHomeOutCutsWay
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
