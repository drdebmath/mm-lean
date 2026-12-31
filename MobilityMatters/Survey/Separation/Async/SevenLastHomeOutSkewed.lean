module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutStale

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: what is left of `Skewed`

Hub task 7924, after 7907 (`SevenLastHomeOutStale.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: a smaller residual, `Dropped`, a condition on one state.  Case (I) without case (F) is taken out; case (F) is
reduced to one form, which stays open.

**`Skewed`** (7907): `l` rests exactly at `(b, H)` and sees a service on `H`; its followers rest on `H`; `l'` is not outside; the places are those of a service on `H`; and (F) a follower of the half of `l'` has an old target that does not fit this
service, or (I) `l'` has an old target, and its place or this target is inside.  An *old target* is one from a look before the present state.  A leader is *outside* if it is off its base column on the side away from the followers, *inside* if it is off on
the other side.

## Results

1. **The residual** `Dropped`: `Skewed`, and a follower `f` of the half of `l'` is exactly on its own row under `H` with an old target strictly below this row.  With its place as the target of `f` all is in order for `H`, with the target of `l'` as it is;
   or `l'` is exactly at `(b', H)` with an old target that is not inside, and all is in order with `(b', H)` in its place.  `Dropped` implies `Skewed` (its field `skewed`).
2. **After a leader that drops off a homecoming** (`falsely_or_dropped`): over in time, or a false start, `Halfway`, `Lift` and `Dropped`, in this order.  So the `Skewed` states that are not `Dropped` need not be treated any more:
   * **case (I) without case (F)**: if the target of each follower of the half of `l'` fits, the state is not `Dropped` (`not_dropped_of_fits`).  An old target of `l'` that is inside is left only beside such an `f`, and then it is in order for the service
     (`Dropped.lead_target`);
   * **case (F) with no target strictly below the own row** (`not_dropped_of_above`).
3. **Case B with both leaders home** (`over_or_homeDropped`): over in time, or `HomeDropped`, which is `HomeSkewed` with `Dropped` in place of `Skewed`, on the same times (`HomeDropped.homeSkewed`).

Neither item (1) nor item (2) of the task is done in full, and item (3) is not reached.

## Why

* **Up to the first good look of `l'`** after the drop all followers rest on `H` (`flat_run`).  From then on, while `l` has not left `(b, H)`, all but its old target is in order (`Wait`, `wait_of`).
* **At most one follower is called up to the first `Lift`** (`Tracked`).  After `l` has left, `l'` has no good view, and a bad look does not take it inside from its base column.  If it is inside it goes straight down, or it is so low that it gives no
  signal for `H`.  On its way straight down it may cross the circle of the signal points for `f` once more; so `f` may be called for a rank that is not its own, and to a height below its own row.  Another follower is not called: two signal points in one column belong
  to followers in one column; and a third follower of the half rests on `H`, so the level read is `H`, under which `f`, once below `H`, does not fit.
* **The last step uses the `Lift` to come**: a follower with place and target below its row under `Z` stays below it; but at the `Lift` all are on these rows.  So there is no such follower before (`Beneath`).
* **At the `Lift`** `l'` is home, and all followers but `f` rest on `H`.  This lasts (`Calm`) until `l'` sees the service on `H`.  Then `f` is on its row under `H`.  If `l` is on its way or about to leave, it never comes back to `(b, H)` (`Spent`).  If `l` and `f` rest,
  the start is over.  Else only the target of `f` is not in order (`Drops`), until `f` leaves its row; then it stays below it (`Sunk`) and there is no service on `H` again.  So the first `Regained` is `Dropped`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s`
on before `t`).  *Home* is `home`, `home'` (both leaders on their base columns at `t`), *Read* is `R : Reads` at `t`.  *Stand* is `K : Stand` (what is fixed since the `Lift`: the leaders share a colour no follower has, the half of `l` has one colour, that of
`g`, and some follower has another).  *Aloft* is `S : Aloft` at `t`, *None* is `no : ¬ Regained` at `t`.  *F* is `hf` (`f` is a follower), *Other* is `cf` (`f` has another colour than `g`).  `hE` is the number of epochs, given in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeDropped`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeDropped` for one of the two leaders; `allDroppedEpochs` |
| **`over_or_outDropped`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutDropped`; `allDroppedEpochs` |
| **`OutDropped.outSkewed`**; **`HomeDropped.homeSkewed`** | `h`, the smaller residual | PROVED: the residual of 7907 |
| `dropped_of_called` | Open (no `ht`), Eight, Low, `h : OutCalled` up to `T₁`, `hE` from `T₁` | PROVED: `OutDropped`; `dropAllEpochs` |
| **`falsely_or_dropped`** | Open (no `ht`), Eight, Low, `h : Falsely` at `σ`, `hE` | PROVED: the half of `l` is not `Mixed`, and there are a false start, `Halfway`, `Lift` and `Dropped`, in this order; `dropAllEpochs` |
| **`aloft_or_dropped`** | Aloft at `s`, `C : Calm` at `s`, Open (no `ht`), Eight, Stand, `hf` (`f` in the half of `l'`), Other, `out` (`l'` is not on its way inside from outside), Low, `hE` | PROVED: a `Dropped`; `callEpochs` |
| `Calm.dropped` | `C : Calm`, `Sk : Skewed`, Duo, `hf` (`f` in the half of `l'`), `lo` (`f` is below `H`) | PROVED: `Dropped`, one state |
| **`not_dropped_of_fits`** | `h` (the target of each follower of the half of `l'` fits) | PROVED, one state |
| **`not_dropped_of_above`** | `h` (each target of a follower of the half of `l'` is at least at the height of its row) | PROVED, one state |
| **`Dropped.lead_target`** | `h : Dropped`, Duo | PROVED, one state |
| `Calm.next` | `C : Calm`, Aloft, Open, Stand, None, F, Other | PROVED: `Calm`, `Drops`, `Sunk` or `Spent`; one event |
| `Calm.on_row` | `C : Calm`, Duo, `tm : Team`, `Sv : Serve`, `pl`, `pl'` (both leaders at their corners), F, `lo` | PROVED, one state |
| `Spent.next` | `h : Spent`, Aloft, Open, Stand, None, F, Other | PROVED, one event |
| `Drops.next` | `S : Drops`, Duo | PROVED: `Drops` or `Sunk`; one event |
| `Sunk.next` | `h : Sunk`, Aloft, Open, Stand, F | PROVED, one event |
| `blind_low` | Aloft, Open (no `ht`), Stand, None, F, `lo` (`f` is below its row under `Z`), `hl` (`l` looks) | PROVED: no good view |
| `aloft_look` | Aloft, Open, Stand, `hi`, `hl` (the follower `i` looks) | PROVED, one look |
| **`tracked_run`** | Open (no `ht`), Eight, Stand, `W : Wait` at `s`, `P2` (the old target of `l` is below `H`), `sv`, `vT` (`s ≤ v ≤ T`), `half` (the half of `l` rests on `H` at `s`), `base` (`l` not inside, `l'` not above `H`, no homecoming, up to `v`), `ng` (no good look of `l'` before `v` with `l` below `H`), `low` (`l` stays below `H`), `rows` (at `v` all followers are on their rows under `Z`) | PROVED: `Tracked` at `v` |
| `Wait.tracked` | `S : Wait`, Duo, Stand, `gH` (`g` is on `H`), `hQ` (nobody is `Beneath`) | PROVED, one state |
| `order_next` | Duo, `pk`, `tk` (`k` is at `C` with another target), `tm : Team`, `od` (all else in order) | PROVED, one event |
| **`Tracked.next`** | `S : Tracked`, Open, Eight, Stand, `Pl : Plain`, `hQ`, `ng` (no good look of `l'` now) | PROVED, one event |
| `Tracked.foll_look` | `S : Tracked`, Open, Eight, Stand, `Pl : Plain`, `hQ`, `hi`, `hl` (the follower `i` looks), `hq`, `hq'` (the new targets) | PROVED, one look |
| `Tracked.lead_look` | `S : Tracked`, Open, `Pl : Plain`, `hl`, `hS` (a bad look of `l'`) | PROVED, one look |
| `Track.move` | `S : Track`, `hb : b' ≠ 0`, `b0`, `b1` (`0 ≤ β ≤ 1`), `h` (each height moves towards its target) | PROVED: numbers |
| `beneath_next` | Open, Stand, `S : Plain`, `hj` (`j` is a follower), `h : Beneath` | PROVED, one event |
| `look` | Open, Stand, `rest` (the half of `l` is on `H`), `p0` (`l` not inside), `calm` (no homecoming), `hi`, `hl` (the follower `i` looks) | PROVED, one look |
| `falls_first` | `S : Falls` at `t`, Open (no `ht`), Eight, Low, `hx` (`l` goes straight), `hE` | PROVED: `falls_served` with the states before |
| `flat_run` | Open (no `ht`), Stand, `τT : τ ≤ T`, `F` (`Falls` from `s` to `τ`), `h` (all followers rest on `H` at `s`) | PROVED: they do up to `τ` |
| `wait_of` | `F : FalseStart`, `al` (the target of `l'`), `h` (all followers rest on `H`), Duo, Eight, `hu : Hues` | PROVED: `Wait`, one state |
| `near_low`; `near_under` | Stand, (`near_low`: `hj`), `h1`, `h2` (two heights near the row of the leaders' colour), `h` | PROVED: numbers |
| `near_low'` | `h1`, `h2`, `h` | PROVED: numbers |
| `third_half` | Duo, Eight, `tm : Team` | PROVED |
| `same_col` | Duo, `hf`, `hj` (two followers), `h` (one column) | PROVED |
| `lead_ne`; `foll_ne` | Duo; Duo, `hf` | PROVED |
| `Track.congr`, `keep_side`, `Deep.mix`, `straight_mix` | as stated | PROVED: numbers |
| `Plain`, `Beneath`, `Deep`, `Leg`, `Hold`, `Track`, `Tracked`, `Wait`, `Calm`, `Drops`, `Sunk`, `Away`, `Spent`, `Dropped`, `OutDropped`, `HomeDropped`, `callEpochs`, `dropAllEpochs`, `allDroppedEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`Dropped`**: what follows it, and whether it occurs.  This is the open rest of item (1), case (F).  With it comes the open rest of item (2), case (I): `l'` inside, or on its way inside, in order for the service, while the target of `f` is below its row.
* **Item (3)**: no admitted run that reaches `Stale` or `Dropped` is given, nor a proof that there is none.  The calls for a wrong rank show how `Dropped` might come about; that is no run.  No run that is never over was found.
* **`Called`**, with an old target of a follower or of `l`: taken over from `SevenLastHomeOutBack.lean` as it is; it is its own task.
* That `Dropped` is strictly smaller than `Skewed` is not proved: no state of a run is given that is `Skewed` and not `Dropped`.  Proved is that it implies `Skewed`, and `not_dropped_of_fits`, `not_dropped_of_above`.
* Whether `Halfway` or `Lift` occurs at a first last step is not known.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeDropped` is stated for one only.
* **A leader off its base column at `t`**, and case C of the reduction (both targets on the base columns).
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

namespace SevenLastHomeOutSkewed

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy mem_seenBy)
open SevenSeenService (SeesFinal mem_half halfOf)
open SevenNoSink (looks_same)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Two FalseStart Falls Drop)
open SevenLastHomeOutBack (OutCalled Falsely)
open SevenLastHomeOutFalse (Halfway Mixed Served half_two falseEpochs servedEpochs)
open SevenLastHomeFew (hull)
open SevenLastHomeOutHalfway
open SevenLastHomeOutLift
open SevenLastHomeOutRegained
open SevenLastHomeOutStale (tgt_line half_or own_at sig_eq sig_facts foll_of low_row columnEpochs OutSkewed HomeSkewed Skewed stale_skewed)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i j k m f : Fin w.1.n}
  {s t σ τ u v T T₁ N J : ℕ} {H B X Z β L : ℝ} {P Q Q' : ℝ × ℝ} {p q p' q' : Fin w.1.n → ℝ}

/-! ## 1. One look of a follower -/

/-- Two followers in one column are one robot. -/
theorem same_col (D : Duo r α c e b b' l l') (hf : Fo r α c f) (hj : Fo r α c j) (h : (plc r α c t f).1 = (plc r α c t j).1) : f = j := by
  rw [Settle.inner_at D.n5 (D.cells t) (D.inner t hf), Settle.inner_at D.n5 (D.cells t) (D.inner t hj)] at h
  have : ((e f : ℕ) : ℝ) = ((e j : ℕ) : ℝ) := by linarith
  exact e.injective (Fin.ext (by exact_mod_cast this))

/-- The two leaders are two robots. -/
theorem lead_ne (D : Duo r α c e b b' l l') : l ≠ l' := fun h =>
  D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (by rw [h]; exact (D.lead' 0).2))

theorem foll_ne (D : Duo r α c e b b' l l') (hf : Fo r α c f) : f ≠ l ∧ f ≠ l' :=
  ⟨fun h => hf b (D.lead 0).1 (h ▸ (D.lead 0).2), fun h => hf b' (D.lead' 0).1 (h ▸ (D.lead' 0).2)⟩

/-- Near the row of the colour of the leaders and not above its own row under `Z`, a follower is below this row, and so is each height near the leaders' row. -/
theorem near_low (K : Stand r α c b l l' g H Z) (hj : Fo r α c j) {y z : ℝ} (h1 : |y - leadRow w H g l| ≤ 1 / 4) (h2 : |z - leadRow w H g l| ≤ 1 / 4) (h : y ≤ rowOf w.1.col Z j) :
    z < rowOf w.1.col Z j := by
  have lev := K.level.1
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  unfold leadRow at a1 a2 a3 a4
  unfold rowOf row at h ⊢
  rcases rank_ne (K.apart.2 j hj) with k | k <;> linarith

/-- Near the row of the colour of the leaders and below its own row under `H`: the same. -/
theorem near_low' {y z : ℝ} (h1 : |y - leadRow w H g l| ≤ 1 / 4) (h2 : |z - leadRow w H g l| ≤ 1 / 4) (h : y ≤ rowOf w.1.col H j) : z < rowOf w.1.col H j := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  unfold leadRow at a1 a2 a3 a4
  unfold rowOf row at h ⊢
  have k : (rk (palette w.1.col) (w.1.col g) : ℝ) + rk (palette w.1.col) (w.1.col j) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by
    have : (rk (palette w.1.col) (w.1.col g) : ℝ) + rk (palette w.1.col) (w.1.col j) < rk (palette w.1.col) (w.1.col l) := by linarith
    have : rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col j) < rk (palette w.1.col) (w.1.col l) := by exact_mod_cast this
    exact_mod_cast this
  linarith

/-- Near the row of the colour of the leaders and below `H`: the same. -/
theorem near_under (K : Stand r α c b l l' g H Z) {y z : ℝ} (h1 : |y - leadRow w H g l| ≤ 1 / 4) (h2 : |z - leadRow w H g l| ≤ 1 / 4) (h : y ≤ H) : z < H := by
  have := near_low K K.mg.1 h1 h2 (by rw [K.lev]; exact h)
  rwa [K.lev] at this

/-- **One look of a follower**, `l` not inside and its half on `H`: it stays; or both leaders are on their base columns and it takes the colour of the leaders for its own; or it obeys a call of `l'`, for some rank `k`. -/
theorem look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (rest : ∀ j, InHalf r α c b j → (plc r α c t j).2 = H) (p0 : 0 ≤ offs b (plc r α c t l).1)
    (calm : ¬ ∃ H, HomeX (plc r α c t) H) (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨
    (offs b' (plc r α c t l').1 = 0 ∧ |(plc r α c t i).2 - leadRow w H g l| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - leadRow w H g l| ≤ 1 / 4) ∨
    ∃ (Ξ : ℝ) (k : ℕ), (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ InHalf r α c b' i ∧ Team (plc r α c t) w.1.col e ∧ plc r α c t l' = sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 i).1 k ∧
      (∀ G, InHalf r α c b' G → G ≠ i → (plc r α c t G).2 = Ξ ∨ (plc r α c t G).2 = rowOf w.1.col Ξ G) ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z])
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z'])
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨h, -, ⟨mh, hc⟩, -, d, -⟩ := id K.mid
  have gh : g ≠ h := fun h' => by rw [h'] at d; exact lt_irrefl _ d
  have gH := rest g K.mg
  have hH : |(plc r α c t h).2 - H| ≤ 1 / 4 := by rw [rest h mh, sub_self, abs_zero]; norm_num
  rcases SevenSeenService.foll_look tm (O.no_wait ht) calm hi'.foll hT with k | k | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, good, -, -, low⟩
  · exact .inl (by rw [k])
  · have hx := k b' l' (D.lead' t)
    rcases SevenLastFalls.look_read tm D.even hi'.foll hT k with k | ⟨a, X, V, γ, s, g0, g1, ez, hs, hs0⟩
    · exact .inl (by rw [k])
    obtain ⟨hr, ha⟩ := apart_read D K.apart K.mg.1 mh.1 gh hc gH hH V
    by_cases al : a = w.1.col l
    · right; left
      have er : row X (rk (palette w.1.col) a) = leadRow w H g l := by
        unfold leadRow; rw [al, ← hr]; unfold rowOf row; ring
      have ow := V.own.1
      rw [er] at ow ez
      refine ⟨by rw [hx, offs_base D.b0'], ow, ?_⟩
      obtain ⟨a1, a2⟩ := abs_le.1 ow
      obtain ⟨a3, a4⟩ := abs_le.1 hs
      have := hull a1 a2 a3 a4 g0 g1
      rw [ez, show (plc r α c t i).2 + γ * (leadRow w H g l + s - (plc r α c t i).2) - leadRow w H g l =
        ((plc r α c t i).2 - leadRow w H g l) + γ * (s - ((plc r α c t i).2 - leadRow w H g l)) by ring]
      exact abs_le.2 this
    · left
      have e0 := ha.resolve_left al
      have s0 : s = 0 := by
        by_contra hn
        obtain ⟨β, p, hp, hpc, -⟩ := hs0 hn
        exact al (hpc.symm.trans (lead_col D K.apart hp))
      rw [ez, s0, ← e0]; ring
  · right; right
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd p0 (not_le.2 sg)
    exact ⟨Ξ, k, ⟨k1, k2⟩, ⟨hi, by rw [← D.column t hi]; exact own⟩, tm, by rw [hs, D.column t hi],
      fun G hG h => good G (D.inner t hG.1).foll (own_at D hG) h, low⟩

/-! ## 2. The state from the false start to the first `Lift` -/

/-- **What is known at all times** from the false start to the first `Lift`: the half of `l` rests on `H`, `l` is not inside, `l'` is not above `H`, and there is no homecoming. -/
structure Plain (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  half : ∀ j, InHalf r α c b j → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H
  lead : 0 ≤ offs b (plc r α c t l).1
  top : (plc r α c t l').2 ≤ H
  calm : ¬ ∃ H, HomeX (plc r α c t) H

/-- Place and target of `j` are below its row under `Z`. -/
def Beneath (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (t : ℕ) (j : Fin w.1.n) : Prop := (plc r α c t j).2 < rowOf w.1.col Z j ∧ (tgt r α c t j).2 < rowOf w.1.col Z j

/-- **`Beneath` lasts.** -/
theorem beneath_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (S : Plain r α c b l l' H t) (hj : Fo r α c j) (h : Beneath r α c Z t j) : Beneath r α c Z (t + 1) j := by
  have D := O.duo
  obtain ⟨h1, h2⟩ := h
  unfold Beneath
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨SevenLastBadInside.mix_lt b0 b1 h1 h2, h2⟩
  · rw [e1]
    refine ⟨h1, ?_⟩
    rcases look O ht K (fun j hj => (S.half j hj).1) S.lead S.calm hj hl with k | ⟨-, k1, k2⟩ | ⟨-, -, -, -, -, -, -, k⟩
    · rw [k]; exact h1
    · exact near_low K hj k1 k2 h1.le
    · exact k.trans_lt h1

/-- `l'` is so low that it gives no signal of a service on `H`, and it does not go inside from its base column. -/
def Deep (b' H : ℝ) (P Q : ℝ × ℝ) : Prop := (P.2 < H - 1 / 3 ∧ Q.2 < H - 1 / 3) ∧ (0 ≤ offs b' P.1 → 0 ≤ offs b' Q.1)

/-- **The way of `l'` as long as nobody was called**: not inside; or straight down; or outwards on one way of the service; or `Deep`. -/
def Leg (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (P Q : ℝ × ℝ) : Prop :=
  (0 ≤ offs b' P.1 ∧ 0 ≤ offs b' Q.1) ∨ (Q.1 = P.1 ∧ Q.2 ≤ P.2) ∨
    (∃ f, InHalf r α c b' f ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ s' ∧ s' ≤ 1) ∧ P = onWay b' H (signalFor w.1.col (plc r α c 0) b' H f) s ∧ Q = onWay b' H (signalFor w.1.col (plc r α c 0) b' H f) s') ∨
    Deep b' H P Q

/-- **The way of `l'` while the called follower `f` is still on `H`**: it is inside, in a column of a signal for `f`, and goes straight down; or `Deep`. -/
def Hold (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (f : Fin w.1.n) (P Q : ℝ × ℝ) : Prop :=
  (Q.1 = P.1 ∧ offs b' P.1 < 0 ∧ ∃ (Ξ : ℝ) (k : ℕ), (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ P.1 = (sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 f).1 k).1) ∨ Deep b' H P Q

/-- **At most one follower is called**: all followers rest on `H`, but for one `f` of the half of `l'`, which is on `H` with a target not above, or below `H` with its target below `H`, not above its place or near the row `L` of the colour
of the leaders.  `P`, `Q` are place and target of `l'`; `p`, `q` the heights of places and targets. -/
def Track (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H L : ℝ) (P Q : ℝ × ℝ) (p q : Fin w.1.n → ℝ) : Prop :=
  ((∀ j, Fo r α c j → p j = H ∧ q j = H) ∧ Leg r α c b' H P Q) ∨
  ∃ f, InHalf r α c b' f ∧ (∀ j, Fo r α c j → j ≠ f → p j = H ∧ q j = H) ∧
    ((p f = H ∧ q f ≤ H ∧ Hold r α c b' H f P Q) ∨
      (p f < H ∧ q f < H ∧ (q f ≤ p f ∨ (|p f - L| ≤ 1 / 4 ∧ |q f - L| ≤ 1 / 4)) ∧ (0 ≤ offs b' P.1 → 0 ≤ offs b' Q.1)))

/-- `Track` in the run. -/
def Tracked (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (g l l' : Fin w.1.n) (t : ℕ) : Prop :=
  Track r α c b' H (leadRow w H g l) (plc r α c t l') (tgt r α c t l') (fun j => (plc r α c t j).2) fun j => (tgt r α c t j).2

theorem Track.congr (S : Track r α c b' H L P Q p q) (h : ∀ j, Fo r α c j → p' j = p j ∧ q' j = q j) : Track r α c b' H L P Q p' q' := by
  rcases S with ⟨h1, h2⟩ | ⟨f, hf, h1, h2⟩
  · exact .inl ⟨fun j hj => by rw [(h j hj).1, (h j hj).2]; exact h1 j hj, h2⟩
  · refine .inr ⟨f, hf, fun j hj hn => by rw [(h j hj).1, (h j hj).2]; exact h1 j hj hn, ?_⟩
    rw [(h f hf.1).1, (h f hf.1).2]; exact h2

theorem keep_side (hb : b' ≠ 0) (h : 0 ≤ offs b' P.1 → 0 ≤ offs b' Q.1) (b0 : 0 ≤ β) (b1 : β ≤ 1) : 0 ≤ offs b' (partWay P Q β).1 → 0 ≤ offs b' Q.1 := fun k => by
  have k : 0 ≤ offs b' (P.1 + β * (Q.1 - P.1)) := k
  by_contra h2
  have h3 : offs b' P.1 < 0 := not_le.1 fun h' => h2 (h h')
  rw [offs_mix hb] at k
  exact absurd k (not_le.2 (SevenLastBadInside.mix_lt b0 b1 h3 (not_le.1 h2)))

theorem Deep.mix (hb : b' ≠ 0) (h : Deep b' H P Q) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Deep b' H (partWay P Q β) Q :=
  ⟨⟨SevenLastBadInside.mix_lt b0 b1 h.1.1 h.1.2, h.1.2⟩, keep_side hb h.2 b0 b1⟩

theorem straight_mix (h : Q.1 = P.1) : (partWay P Q β).1 = P.1 := by show P.1 + β * (Q.1 - P.1) = P.1; rw [h]; ring

/-- **The robots move**: `Track` is kept. -/
theorem Track.move (S : Track r α c b' H L P Q p q) (hb : b' ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : ∀ j, ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ p' j = p j + a * (q j - p j)) :
    Track r α c b' H L (partWay P Q β) Q p' q := by
  have rest : ∀ {j}, p j = H ∧ q j = H → p' j = H ∧ q j = H := fun {j} hj => by
    obtain ⟨a, -, -, ha⟩ := h j
    rw [ha, hj.1, hj.2]; exact ⟨by ring, rfl⟩
  rcases S with ⟨h1, h2⟩ | ⟨f, hf, h1, h2⟩
  · refine .inl ⟨fun j hj => rest (h1 j hj), ?_⟩
    rcases h2 with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨f, hf, s, s', ⟨s0, ss, s1⟩, rfl, rfl⟩ | k
    · refine .inl ⟨?_, k2⟩
      show 0 ≤ offs b' (_ + β * (_ - _))
      rw [offs_mix hb]; exact Settle.le_mix b0 b1 k1 k2
    · exact .inr (.inl ⟨by rw [straight_mix k1]; exact k1, Settle.le_mix b0 b1 k2 le_rfl⟩)
    · exact .inr (.inr (.inl ⟨f, hf, s + β * (s' - s), s', ⟨Settle.le_mix b0 b1 s0 (s0.trans ss), Settle.mix_le b0 b1 ss le_rfl, s1⟩, mix_onWay _ _ _ _ _ _, rfl⟩))
    · exact .inr (.inr (.inr (k.mix hb b0 b1)))
  · refine .inr ⟨f, hf, fun j hj hn => rest (h1 j hj hn), ?_⟩
    obtain ⟨a, a0, a1, ha⟩ := h f
    rcases h2 with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3, k4⟩
    · by_cases pf : p' f = H
      · refine .inl ⟨pf, k2, k3.imp (fun ⟨m1, m2, m3⟩ => ?_) fun m => m.mix hb b0 b1⟩
        rw [straight_mix m1]; exact ⟨m1, m2, m3⟩
      · have q1 : q f < H := lt_of_le_of_ne k2 fun h' => pf (by rw [ha, k1, h']; ring)
        have p1 : p' f ≤ H := by rw [ha]; exact Settle.mix_le a0 a1 k1.le k2
        refine .inr ⟨lt_of_le_of_ne p1 pf, q1, .inl (by rw [ha]; exact Settle.le_mix a0 a1 (by rw [k1]; exact k2) le_rfl), ?_⟩
        rcases k3 with ⟨m1, m2, -⟩ | m
        · rw [straight_mix m1]; exact fun h' => absurd h' (not_le.2 m2)
        · exact keep_side hb m.2 b0 b1
    · refine .inr ⟨by rw [ha]; exact SevenLastBadInside.mix_lt a0 a1 k1 k2, k2, k3.imp (fun m => ?_) fun ⟨m1, m2⟩ => ⟨by rw [ha]; exact near_mix m1 m2 a0 a1, m2⟩, keep_side hb k4 b0 b1⟩
      rw [ha]; exact Settle.le_mix a0 a1 m le_rfl

/-- **A bad look of `l'`**: `Track` is kept.  With all followers on `H` it goes straight down, for no follower is `3/4` lower. -/
theorem Tracked.lead_look (S : Tracked r α c b' H g l l' t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (Pl : Plain r α c b l l' H t) (hl : r.Looks t l') (hS : ¬ Snd w.1.col (plc r α c t) l') :
    Track r α c b' H (leadRow w H g l) (plc r α c t l') (tgt r α c (t + 1) l') (fun j => (plc r α c t j).2) fun j => (tgt r α c t j).2 := by
  have D := O.duo
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨Pl.calm, hS⟩
  have side : 0 ≤ offs b' (plc r α c t l').1 → 0 ≤ offs b' (tgt r α c (t + 1) l').1 := fun h => (le_min (by norm_num) h).trans m1
  have top := Pl.top
  have κ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  -- with all followers on `H`
  have down : offs b' (plc r α c t l').1 < 0 → (∀ j, Fo r α c j → (plc r α c t j).2 = H) →
      (tgt r α c (t + 1) l').1 = (plc r α c t l').1 ∨ Deep b' H (plc r α c t l') (tgt r α c (t + 1) l') := fun h all => by
    obtain ⟨W, ⟨⟨g₀, hg₀, eW⟩, -⟩, h'⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' (D.look hl).2.2 (by linarith) Pl.calm (O.no_wait ht) hS
    rw [all g₀ (D.inner 0 hg₀)] at eW
    rcases h' with h' | ⟨-, -, h'⟩ | ⟨h', -, -⟩
    · exact .inr ⟨⟨by linarith, by linarith⟩, side⟩
    · linarith
    · exact .inl h'
  rcases S with ⟨h1, h2⟩ | ⟨f, hf, h1, ⟨k1, k2, k3⟩ | ⟨k1, k2, k3, -⟩⟩
  · refine .inl ⟨h1, ?_⟩
    rcases le_or_gt 0 (offs b' (plc r α c t l').1) with h | h
    · exact .inl ⟨h, side h⟩
    · rcases down h fun j hj => (h1 j hj).1 with h' | h'
      exacts [.inr (.inl ⟨h', m2⟩), .inr (.inr (.inr h'))]
  · refine .inr ⟨f, hf, h1, .inl ⟨k1, k2, ?_⟩⟩
    rcases k3 with ⟨-, n2, n3⟩ | n
    · rcases down n2 fun j hj => by
          by_cases jf : j = f
          · rw [jf]; exact k1
          · exact (h1 j hj jf).1 with h' | h'
      exacts [.inl ⟨h', n2, n3⟩, .inr h']
    · exact .inr ⟨⟨n.1.1, m2.trans_lt n.1.1⟩, side⟩
  · exact .inr ⟨f, hf, h1, .inr ⟨k1, k2, k3, side⟩⟩

/-- In each half there is a follower besides any two robots, `n ≥ 8`. -/
theorem third_half (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (i j : Fin w.1.n) : ∃ G, InHalf r α c b' G ∧ G ≠ i ∧ G ≠ j := by
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
  obtain ⟨p, hp, q, hq, k, hk, pq, pk, qk⟩ := Finset.two_lt_card.1 (by omega : 2 < (halfOf (plc r α c t) b').card)
  have get : ∀ {j}, j ∈ halfOf (plc r α c t) b' → InHalf r α c b' j := fun {j} hj => by
    obtain ⟨k3, k4⟩ := mem_half.1 hj
    have k5 := inner_of tm k3
    exact ⟨D.inner 0 k5, by rw [D.column 0 k5]; exact k4⟩
  by_contra no
  have a : ∀ G, InHalf r α c b' G → G = i ∨ G = j := fun G hG => by
    by_contra h
    exact no ⟨G, hG, fun k => h (.inl k), fun k => h (.inr k)⟩
  rcases a p (get hp) with h1 | h1 <;> rcases a q (get hq) with h2 | h2 <;> rcases a k (get hk) with h3 | h3 <;> first
    | exact pq (h1.trans h2.symm)
    | exact pk (h1.trans h3.symm)
    | exact qk (h2.trans h3.symm)

/-- **A look of a follower**: `Track` is kept, so nobody is called while another follower is under way.  `hQ`: nobody is `Beneath`, since all are on their rows under `Z` at the `Lift` to come. -/
theorem Tracked.foll_look (S : Tracked r α c b' H g l l' t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (Pl : Plain r α c b l l' H t)
    (hQ : ∀ j, Fo r α c j → ¬ Beneath r α c Z t j) (hi : Fo r α c i) (hl : r.Looks t i) (hq : ∀ j, j ≠ i → q' j = (tgt r α c t j).2) (hq' : q' i = (tgt r α c (t + 1) i).2) :
    Track r α c b' H (leadRow w H g l) (plc r α c t l') (tgt r α c t l') (fun j => (plc r α c t j).2) q' := by
  have D := O.duo
  have far := leadRow_far (H := H) K.apart K.mg.1
  have eH : ∀ {j}, (plc r α c t j).2 = H → ¬ |(plc r α c t j).2 - leadRow w H g l| ≤ 1 / 4 := fun h => by rw [h]; exact far
  rcases look O ht K (fun j hj => (Pl.half j hj).1) Pl.lead Pl.calm hi hl with h | ⟨-, n1, n2⟩ | ⟨Ξ, k, ⟨k1, k2⟩, mi, tm, hs, good, low⟩
  · -- it stays
    rw [h] at hq'
    rcases S with ⟨h1, h2⟩ | ⟨f, hf, h1, h2⟩
    · refine .inl ⟨fun j hj => ⟨(h1 j hj).1, ?_⟩, h2⟩
      by_cases ji : j = i
      · rw [ji, hq']; exact (h1 i hi).1
      · rw [hq j ji]; exact (h1 j hj).2
    · refine .inr ⟨f, hf, fun j hj hn => ⟨(h1 j hj hn).1, ?_⟩, ?_⟩
      · by_cases ji : j = i
        · rw [ji] at hn ⊢; rw [hq']; exact (h1 i hi hn).1
        · rw [hq j ji]; exact (h1 j hj hn).2
      · by_cases fi : f = i
        · rw [fi] at h2 ⊢
          rw [hq']
          exact h2.imp (fun ⟨a1, _, a3⟩ => ⟨a1, le_of_eq a1, a3⟩) fun ⟨a1, _, _, a4⟩ => ⟨a1, a1, .inl le_rfl, a4⟩
        · rw [hq f fi]; exact h2
  · -- it takes the colour of the leaders
    rcases S with ⟨h1, -⟩ | ⟨f, hf, h1, h2⟩
    · exact absurd n1 (eH (h1 i hi).1)
    by_cases fi : i = f
    swap
    · exact absurd n1 (eH (h1 i hi fi).1)
    rw [← fi] at hf h1 h2
    rcases h2 with ⟨a1, -⟩ | ⟨a1, -, -, a4⟩
    · exact absurd n1 (eH a1)
    refine .inr ⟨i, hf, fun j hj hn => ⟨(h1 j hj hn).1, by rw [hq j hn]; exact (h1 j hj hn).2⟩, .inr ⟨a1, ?_, .inr ⟨n1, ?_⟩, a4⟩⟩ <;> rw [hq']
    · exact near_under K n1 n2 (le_of_lt a1)
    · exact n2
  · -- it is called, and the level is `H`
    have hi' := D.inner 0 hi
    have on : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c 0 j).1 := fun {j} hj => ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj⟩
    have sg := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' t).1 (on hi) mi.2 hi'.foll k1 k2
    rw [← hs] at sg
    have level : ∀ {G}, InHalf r α c b' G → G ≠ i → (plc r α c t G).2 = H → Ξ = H := fun {G} hG h1 h2 => by
      rcases good G hG h1 with h | h
      · exact h.symm.trans h2
      · linarith [rowOf_le w.1.col Ξ G, sg.2.2.1, Pl.top]
    have shallow : Ξ = H → ¬ Deep b' H (plc r α c t l') (tgt r α c t l') := fun h h' => by linarith [h'.1.1, sg.2.2.1]
    rcases S with ⟨h1, h2⟩ | ⟨f, hf, h1, h2⟩
    · obtain ⟨G, hG, G1, -⟩ := third_half D n8 tm i i
      have XH := level hG G1 (h1 G hG.1).1
      refine .inr ⟨i, mi, fun j hj hn => ⟨(h1 j hj).1, by rw [hq j hn]; exact (h1 j hj).2⟩, .inl ⟨(h1 i hi).1, by rw [hq']; exact low.trans (h1 i hi).1.le, .inl ⟨?_, sg.1, Ξ, k, ⟨k1, k2⟩, by rw [hs]⟩⟩⟩
      rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨f, hf, s, s', ⟨s0, ss, s1⟩, ex, ey⟩ | h2
      · exact absurd h2 (not_le.2 sg.1)
      · exact h2
      · rw [XH, ← D.column t hi, ex, ← sig_eq (t := t) D hf.1] at hs
        obtain ⟨e2, -, -⟩ := tm.way_decode (D.lead' t).1 (D.inner t hf.1).foll (own_at D hf) (D.inner t hi).foll (own_at D mi) s0 (ss.trans s1) k1 k2 hs
        obtain rfl : s' = s := le_antisymm (by rw [e2]; exact s1) ss
        rw [ey, ← ex]
      · exact absurd h2 (shallow XH)
    · by_cases fi : i = f
      · rw [← fi] at hf h1 h2
        refine .inr ⟨i, hf, fun j hj hn => ⟨(h1 j hj hn).1, by rw [hq j hn]; exact (h1 j hj hn).2⟩, ?_⟩
        rw [hq']
        rcases h2 with ⟨a1, -, a3⟩ | ⟨a1, -, -, a4⟩
        · exact .inl ⟨a1, low.trans (le_of_eq a1), a3⟩
        · exact .inr ⟨a1, low.trans_lt a1, .inl low, a4⟩
      · exfalso
        obtain ⟨G, hG, G1, G2⟩ := third_half D n8 tm i f
        have XH := level hG G1 (h1 G hG.1 G2).1
        rcases h2 with ⟨-, -, ⟨-, -, Ξ', k', ⟨k3, k4⟩, h2⟩ | h2⟩ | ⟨a1, a2, a3, -⟩
        · rw [hs] at h2
          exact fi (same_col D hi hf.1 (SevenMixed.sig_col (D.lead' t).1 (on hi) mi.2 hi'.foll (on hf.1) hf.2 (D.inner 0 hf.1).foll k1 k2 k3 k4 h2))
        · exact shallow XH h2
        · have ZH := K.level.2
          have a1 : (plc r α c t f).2 < H := a1
          rcases good f hf (Ne.symm fi) with h | h
          · linarith
          · rw [XH] at h
            have h4 : (plc r α c t f).2 < rowOf w.1.col Z f := by rw [h]; unfold rowOf row; linarith
            exact hQ f hf.1 ⟨h4, a3.elim (fun a3 => lt_of_le_of_lt a3 h4) fun a3 => near_low K hf.1 a3.1 a3.2 h4.le⟩

/-- **One event keeps `Tracked`**, if `l'` gets no good view. -/
theorem Tracked.next (S : Tracked r α c b' H g l l' t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (Pl : Plain r α c b l l' H t)
    (hQ : ∀ j, Fo r α c j → ¬ Beneath r α c Z t j) (ng : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') : Tracked r α c b' H g l l' (t + 1) := by
  have D := O.duo
  unfold Tracked
  by_cases hk : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hk
    obtain ⟨-, e1, -⟩ := D.look hi
    have keep : ∀ k, k ≠ i → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
      rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
      · exact h2
      · exact absurd (looks_same h'.1 hi) hk
    rw [e1]
    by_cases il' : i = l'
    · rw [il'] at hi keep
      exact (S.lead_look O ht Pl hi (ng hi)).congr fun j hj => ⟨rfl, by rw [keep j (foll_ne D hj).2]⟩
    rw [keep l' (Ne.symm il')]
    by_cases il : i = l
    · rw [il] at keep
      exact Track.congr S fun j hj => ⟨rfl, by rw [keep j (foll_ne D hj).1]⟩
    · exact S.foll_look O ht n8 K Pl hQ (foll_of D il il') hi (fun j hj => by rw [keep j hj]) rfl
  · push Not at hk
    have mv := fun k => (D.one t k).resolve_right fun h => hk k h.1
    obtain ⟨β, b0, b1, e1, e2⟩ := mv l'
    rw [e1, e2]
    refine Track.congr (p := fun j => (plc r α c (t + 1) j).2) (q := fun j => (tgt r α c t j).2) (Track.move S D.b0' b0 b1 fun j => ?_) fun j _ => ⟨rfl, by rw [(mv j).choose_spec.2.2.2]⟩
    obtain ⟨a, a0, a1, h1, -⟩ := mv j
    exact ⟨a, a0, a1, by rw [h1]; rfl⟩

/-! ## 3. While `l` is still at `(b, H)` with its old target -/

/-- **All but the old target `P` of `l` is in order**: `l` is still at `(b, H)`, and with the target `(b, H)` in place of `P` the state would be in order for `H`. -/
structure Wait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (P : ℝ × ℝ) (t : ℕ) : Prop where
  place : plc r α c t l = (b, H)
  aim : tgt r α c t l = P
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l (b, H)) H

/-- **An old target that is not used keeps the rest in order.**  One robot `k` rests at the place `C`, its target is another one; the state with `C` as its target is in order.  After one event this holds again, or nobody has looked and `k` has left. -/
theorem order_next (D : Duo r α c e b b' l l') {C : ℝ × ℝ} (pk : plc r α c t k = C) (tk : tgt r α c t k ≠ C) (tm : Team (plc r α c t) w.1.col e)
    (od : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) k C) H) :
    (plc r α c (t + 1) k = C ∧ tgt r α c (t + 1) k = tgt r α c t k ∧ Team (plc r α c (t + 1)) w.1.col e ∧ Service.InOrder w.1.col (plc r α c (t + 1)) (Function.update (tgt r α c (t + 1)) k C) H) ∨
      ((∀ i, ¬ r.Looks t i) ∧ tgt r α c (t + 1) k = tgt r α c t k ∧ ∃ a, 0 < a ∧ a ≤ 1 ∧ plc r α c (t + 1) k = partWay C (tgt r α c t k) a) := by
  by_cases hk : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hk
    obtain ⟨e0, e1, hT⟩ := D.look hi
    have il : i ≠ k := by
      rintro rfl
      exact tk (e0.trans pk)
    have keep : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
      rcases D.one t j with ⟨β, -, -, -, h2⟩ | h'
      · exact h2
      · exact absurd (looks_same h'.1 hi) hj
    refine .inl ⟨by rw [e1]; exact pk, keep k il.symm, by rw [e1]; exact tm, ?_⟩
    have := look_order tm od hT (by rw [Function.update_of_ne il]; exact e0)
    rw [e1]
    convert this using 1
    funext j
    by_cases k1 : j = k
    · subst k1; rw [Function.update_self, Function.update_of_ne il.symm, Function.update_self]
    · rw [Function.update_of_ne k1]
      by_cases k2 : j = i
      · subst k2; rw [Function.update_self]
      · rw [Function.update_of_ne k2, Function.update_of_ne k1, keep j k2]
  · push Not at hk
    have mv : ∀ j, ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) s ∧ tgt r α c (t + 1) j = tgt r α c t j := fun j =>
      (D.one t j).resolve_right fun h => hk j h.1
    choose a a0 a1 ep et using mv
    by_cases h0 : a k = 0
    · left
      obtain ⟨st, so⟩ := Service.inOrder_stop tm od (s := a) fun j => ⟨a0 j, a1 j⟩
      have pl : plc r α c (t + 1) k = C := by
        rw [ep k, h0, pk]
        exact Prod.ext (by show C.1 + 0 * (_ - C.1) = C.1; ring) (by show C.2 + 0 * (_ - C.2) = C.2; ring)
      have eX : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) k C j) (a j)) = plc r α c (t + 1) := by
        funext j
        by_cases k1 : j = k
        · subst k1; rw [Function.update_self, pk, mix_self, pl]
        · rw [Function.update_of_ne k1, ← ep j]
      rw [eX] at st so
      exact ⟨pl, et k, st, by rw [show tgt r α c (t + 1) = tgt r α c t from funext et]; exact so⟩
    · exact .inr ⟨hk, et k, a k, lt_of_le_of_ne (a0 k) (Ne.symm h0), a1 k, by rw [ep k, pk]⟩

/-- **While `l` waits, the state is `Tracked`**, if nobody is `Beneath`: all followers rest on `H`, but for one that `l'` has called to its signal. -/
theorem Wait.tracked (S : Wait r α c b H e l P t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (gH : (plc r α c t g).2 = H) (hQ : ∀ j, Fo r α c j → ¬ Beneath r α c Z t j) :
    Tracked r α c b' H g l l' t := by
  have tm := S.team
  have ll := lead_ne D
  have back : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fo r α c f := fun hf => D.inner 0 (inner_of tm hf)
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have nl : ∀ {f}, Fo r α c f → f ≠ l := fun hf => (foll_ne D hf).1
  rcases S.order.1 with ⟨Sv, -⟩ | F
  swap
  · -- in a final phase `g` would be on its row
    exfalso
    have x0 : gap w.1.col (plc r α c t) H g = 0 := by
      by_contra hn
      obtain ⟨β, q, hq, hc, -⟩ := F.back g (fo K.mg.1) hn
      exact K.apart.2 g K.mg.1 (hc.2.1.trans (lead_col D K.apart hq))
    have := rowOf_le w.1.col H g
    unfold gap at x0
    linarith
  have key : ∀ j, Fo r α c j → ((plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H) ∨
      ((tgt r α c t j).2 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ H ∧ InHalf r α c b' j ∧ plc r α c t l' = signalFor w.1.col (plc r α c t) b' H j ∧ tgt r α c t l' = plc r α c t l') := fun j hj => by
    have h := (Sv.foll j (fo hj)).2
    rw [Function.update_of_ne (nl hj)] at h
    rcases h with ⟨h1, h2 | h2⟩ | ⟨-, h2, h3, β, p, hp, ho, hs, hy⟩
    · exact .inl ⟨h2, by rw [h1]; exact h2⟩
    · have h4 : (plc r α c t j).2 < rowOf w.1.col Z j := by rw [h2]; unfold rowOf row; linarith [K.level.2]
      exact absurd ⟨h4, by rw [h1]; exact h4⟩ (hQ j hj)
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hs (no_signal_home tm D.even hp.1 S.place (fo hj) ho)
      · rw [Function.update_of_ne ll.symm] at hy
        exact .inr ⟨h2, h3, ⟨hj, by rw [← D.column t hj]; exact ho⟩, hs, hy⟩
  by_cases all : ∀ j, Fo r α c j → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H
  · obtain ⟨f, hf, ho, s, s', s0, -, -, s1', ex, ey, -, down⟩ := Sv.lead b' l' (D.lead' t)
    rw [Function.update_of_ne ll.symm] at ey
    have hf' := back hf
    rw [sig_eq D hf'] at ex ey
    refine .inl ⟨all, .inr (.inr (.inl ⟨f, ⟨hf', by rw [← D.column t hf']; exact ho⟩, s, s', ⟨s0, not_lt.1 fun h => ?_, s1'⟩, ex, ey⟩))⟩
    have h1 := down h
    have h2 := (all f hf').1
    have := rowOf_le w.1.col H f
    linarith
  · push Not at all
    obtain ⟨f, hf, h⟩ := all
    obtain ⟨h1, h2, mf, hs, hy⟩ := (key f hf).resolve_left fun k => h k.1 k.2
    have sg := (SevenRowGroups.sig_point (Ξ := H) D.n5 D.even (D.lead' t).1 (tm.onCol (fo hf)) (own_at D mf) (fo hf) (rk_pos (mem_palette w.1.col f)) (rk_le _ _)).1
    have hs' : plc r α c t l' = sig w.1.n (palette w.1.col).card b' H (plc r α c t f).1 (rk (palette w.1.col) (w.1.col f)) := hs
    rw [← hs'] at sg
    refine .inr ⟨f, mf, fun j hj jf => (key j hj).resolve_right fun k => jf (signal_one tm (D.lead' t).1 (fo hj) (own_at D k.2.2.1) (fo hf) (own_at D mf) k.2.2.2.1 hs), ?_⟩
    rcases h2.lt_or_eq with h2 | h2
    · exact .inr ⟨h2, h1.trans_lt h2, .inl h1, fun h => absurd h (not_le.2 sg)⟩
    · exact .inl ⟨h2, h1.trans h2.le, .inl ⟨by rw [hy], sg, H, _, ⟨rk_pos (mem_palette w.1.col f), rk_le _ _⟩, by rw [hs', D.column t hf]⟩⟩

/-! ## 4. The run from the false start to the first `Lift` -/

/-- **`Tracked` up to the `Lift` at `v`.**  `rows`: at `v` all followers are on their rows under `Z`.  `base`: what is known of the leaders; `ng`: no good view of `l'` once `l` is below `H`; `low`: `l` stays below `H`. -/
theorem tracked_run (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (W : Wait r α c b H e l P s) (P2 : P.2 < H) (sv : s ≤ v) (vT : v ≤ T)
    (half : ∀ j, InHalf r α c b j → (plc r α c s j).2 = H ∧ (tgt r α c s j).2 = H)
    (base : ∀ t, s ≤ t → t ≤ v → 0 ≤ offs b (plc r α c t l).1 ∧ (plc r α c t l').2 ≤ H ∧ ¬ ∃ H, HomeX (plc r α c t) H)
    (ng : ∀ t, s ≤ t → t < v → (plc r α c t l).2 < H → r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l')
    (low : ∀ t, s ≤ t → t < v → (plc r α c t l).2 < H → (plc r α c (t + 1) l).2 < H) (rows : ∀ j, Fo r α c j → (plc r α c v j).2 = rowOf w.1.col Z j) : Tracked r α c b' H g l l' v := by
  have D := O.duo
  -- the half of `l` rests
  have plain : ∀ t, s ≤ t → t ≤ v → Plain r α c b l l' H t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun h => ⟨half, (base s le_rfl h).1, (base s le_rfl h).2.1, (base s le_rfl h).2.2⟩
    | succ t ht ih =>
      intro h
      have S := ih (by omega)
      obtain ⟨q1, q2, q3⟩ := base (t + 1) (by omega) h
      refine ⟨fun j hj => ?_, q1, q2, q3⟩
      obtain ⟨h1, h2⟩ := S.half j hj
      rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        exact ⟨by show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [h1, h2]; ring, h2⟩
      · rw [e1]
        refine ⟨h1, ?_⟩
        rcases look O (by omega) K (fun j hj => (S.half j hj).1) S.lead S.calm hj.1 hl with k | ⟨-, k, -⟩ | ⟨-, -, -, k, -⟩
        · exact k.trans h1
        · rw [h1] at k; exact absurd k (leadRow_far K.apart K.mg.1)
        · exact absurd (own_unique (D.lead t).1 (D.lead' t).1 ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj.1⟩ hj.2 k.2) D.ne
  -- nobody is `Beneath`, as this would last up to `v`
  have hQ : ∀ t, s ≤ t → t ≤ v → ∀ j, Fo r α c j → ¬ Beneath r α c Z t j := by
    intro t ht tv j hj hB
    have : ∀ x, t ≤ x → x ≤ v → Beneath r α c Z x j := by
      intro x hx
      induction x, hx using Nat.le_induction with
      | base => exact fun _ => hB
      | succ x hx ih => exact fun h => beneath_next O (by omega) K (plain x (by omega) (by omega)) hj (ih (by omega))
    exact (this v tv le_rfl).1.ne (rows j hj)
  have run : ∀ t, s ≤ t → t ≤ v → Wait r α c b H e l P t ∨ (Tracked r α c b' H g l l' t ∧ (plc r α c t l).2 < H) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl W
    | succ t ht ih =>
      intro h
      have Pl := plain t ht (by omega)
      have q := hQ t ht (by omega)
      rcases ih (by omega) with S | ⟨S, y⟩
      · rcases order_next D S.place (by rw [S.aim]; exact fun h => P2.ne (congrArg Prod.snd h)) S.team S.order with ⟨h1, h2, h3, h4⟩ | ⟨h1, -, a, a0, -, h3⟩
        · exact .inl ⟨h1, h2.trans S.aim, h3, h4⟩
        · refine .inr ⟨(S.tracked D K (Pl.half g K.mg).1 q).next O (by omega) n8 K Pl q fun h => absurd h (h1 l'), ?_⟩
          rw [h3, S.aim]
          show H + a * (P.2 - H) < H
          nlinarith
      · exact .inr ⟨S.next O (by omega) n8 K Pl q (ng t ht (by omega) y), low t ht (by omega) y⟩
  rcases run v sv le_rfl with S | S
  · exact S.tracked D K ((plain v sv le_rfl).half g K.mg).1 (hQ v sv le_rfl)
  · exact S.1

/-! ## 5. From the `Lift` to the first `Regained` -/

/-- **After the `Lift`, as long as nobody was called again**: `l'` is not inside, place and target; all followers but `f` rest on `H`; the target of `f` is not above its place, or both are near the row of the colour of the leaders. -/
structure Calm (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H L : ℝ) (l' f : Fin w.1.n) (t : ℕ) : Prop where
  side : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  rest : ∀ j, Fo r α c j → j ≠ f → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H
  old : (tgt r α c t f).2 ≤ (plc r α c t f).2 ∨ (|(plc r α c t f).2 - L| ≤ 1 / 4 ∧ |(tgt r α c t f).2 - L| ≤ 1 / 4)

/-- **All but the old target of the follower `f` is in order**: `f` is on its row under `H`, with a target strictly below it. -/
structure Drops (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (f : Fin w.1.n) (t : ℕ) : Prop where
  level : (plc r α c t f).2 = rowOf w.1.col H f
  aim : (tgt r α c t f).2 < rowOf w.1.col H f
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) f (plc r α c t f)) H

/-- `f` is below its row under `H`, place and target. -/
def Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop := (plc r α c t f).2 < rowOf w.1.col H f ∧ (tgt r α c t f).2 < rowOf w.1.col H f

/-- `l` is outside, above `H` or below `H`, place and target. -/
def Away (b H : ℝ) (P Q : ℝ × ℝ) : Prop := (0 < offs b P.1 ∧ 0 < offs b Q.1) ∨ (H < P.2 ∧ H < Q.2) ∨ (P.2 < H ∧ Q.2 < H)

/-- **`l` does not come back to `(b, H)`**: `f` is below its row under `Z`, and `l` is at `(b, H)` with another target, or it is away. -/
def Spent (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H Z : ℝ) (l f : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t f).2 < rowOf w.1.col Z f ∧ ((plc r α c t l = (b, H) ∧ tgt r α c t l ≠ (b, H)) ∨ Away b H (plc r α c t l) (tgt r α c t l))

theorem aloft_look (S : Aloft r α c b b' l l' H Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (|(plc r α c t i).2 - leadRow w H g l| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - leadRow w H g l| ≤ 1 / 4) ∨
      (offs b' (plc r α c t l').1 < 0 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) := by
  have D := O.duo
  rcases look O ht K (fun j hj => (S.rest j hj).1) S.lead.1 (S.no_home D K) hi hl with h | ⟨-, h⟩ | ⟨Ξ, k, ⟨k1, k2⟩, mi, -, hs, -, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' t).1 ⟨e i, (e i).2, Settle.inner_at D.n5 (D.cells 0) hi⟩ mi.2 (Inner.foll hi) k1 k2).1
    rw [← hs] at sg
    exact .inr (.inr ⟨sg, h⟩)

theorem Sunk.next (h : Sunk r α c H f t) (S : Aloft r α c b b' l l' H Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hf : Fo r α c f) : Sunk r α c H f (t + 1) := by
  obtain ⟨h1, h2⟩ := h
  unfold Sunk
  rcases O.duo.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨SevenLastBadInside.mix_lt b0 b1 h1 h2, h2⟩
  · rw [e1]
    refine ⟨h1, ?_⟩
    rcases aloft_look S O ht K hf hl with k | ⟨k1, k2⟩ | ⟨-, k⟩
    · rw [k]; exact h1
    · exact near_low' k1 k2 h1.le
    · exact k.trans_lt h1

theorem Drops.next (S : Drops r α c H e f t) (D : Duo r α c e b b' l l') : Drops r α c H e f (t + 1) ∨ Sunk r α c H f (t + 1) := by
  have ne : tgt r α c t f ≠ plc r α c t f := fun h => by
    have := S.aim
    rw [h, S.level] at this; exact lt_irrefl _ this
  rcases order_next D rfl ne S.team S.order with ⟨h1, h2, h3, h4⟩ | ⟨-, h2, a, a0, a1, h3⟩
  · exact .inl ⟨by rw [h1]; exact S.level, by rw [h2]; exact S.aim, h3, by rw [h1]; exact h4⟩
  · refine .inr ⟨?_, by rw [h2]; exact S.aim⟩
    rw [h3]
    show (plc r α c t f).2 + a * ((tgt r α c t f).2 - (plc r α c t f).2) < _
    rw [S.level]
    nlinarith [S.aim]

/-- **`l` is blind** while a follower of another colour than `g` is below its row under `Z`, unless the state is `Regained`. -/
theorem blind_low (S : Aloft r α c b b' l l' H Z t) (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (no : ¬ Regained r α c b b' l l' H t) (hf : Fo r α c f)
    (lo : (plc r α c t f).2 < rowOf w.1.col Z f) (hl : r.Looks t l) : ¬ Snd w.1.col (plc r α c t) l := fun hS => by
  have D := O.duo
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, X, hF⟩ := S.good O K no hl hS
  obtain ⟨rfl, -⟩ := S.final D K tm z z' (D.lead t) hF
  have g1 : gap w.1.col (plc r α c t) X f < 0 := sub_neg.2 lo
  have ff := (D.inner t hf).foll
  obtain ⟨β, q, hq, hc, -, ⟨-, ho⟩ | ⟨h1, -⟩⟩ := SevenSeenInside.final_off hF (D.inner t hf) (ne_of tm ff (D.lead t)) fun h => g1.ne (by rw [← SevenSeenOver.lev_gap, h, sub_self])
  · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have mj : InHalf r α c β f := ⟨hf, by rw [← D.column t hf]; exact ho⟩
      have h1 := (S.rest f mj).1
      have h2 : rowOf w.1.col X f = H := by rw [← K.lev]; unfold rowOf; rw [K.half f mj]
      linarith
    · rw [ite_eq_right (lead_ne D).symm] at hc
      exact K.apart.2 f hf (hc.symm.trans K.apart.1.symm)
  · linarith [SevenSeenOver.lev_gap (col := w.1.col) (x := plc r α c t) (i := f) (Ξ := X)]

/-- **`Spent` lasts**, as long as the state is not `Regained` (hypothesis `no`). -/
theorem Spent.next (h : Spent r α c b H Z l f t) (S : Aloft r α c b b' l l' H Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (no : ¬ Regained r α c b b' l l' H t)
    (hf : Fo r α c f) (cf : w.1.col f ≠ w.1.col g) : Spent r α c b H Z l f (t + 1) := by
  have D := O.duo
  obtain ⟨lo, h⟩ := h
  refine ⟨?_, ?_⟩
  · have h2 := (S.down f hf).2.2 lo
    rcases D.one t f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩ <;> rw [e1]
    exacts [SevenLastBadInside.mix_lt b0 b1 lo h2, lo]
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · rw [e1, e2]
    rcases h with ⟨h1, h2⟩ | h
    · rcases b0.lt_or_eq with b0 | b0
      swap
      · left; rw [← b0, h1]
        exact ⟨Prod.ext (by show b + 0 * (_ - b) = b; ring) (by show H + 0 * (_ - H) = H; ring), h2⟩
      right
      have q := S.lead.2
      rw [h1]
      rcases q.lt_or_eq with q | q
      · refine .inl ⟨?_, q⟩
        show 0 < offs b (b + β * (_ - b))
        rw [offs_mix D.b0, offs_base D.b0, zero_add, sub_zero]; exact mul_pos b0 q
      · have hx : (tgt r α c t l).1 = b := offs_inj D.b0 (q.symm.trans (offs_base D.b0).symm)
        rcases lt_trichotomy (tgt r α c t l).2 H with k | k | k
        · refine .inr (.inr ⟨?_, k⟩)
          show H + β * (_ - H) < H
          nlinarith
        · exact absurd (Prod.ext hx k) h2
        · refine .inr (.inl ⟨?_, k⟩)
          show H < H + β * (_ - H)
          nlinarith
    · right
      rcases h with h | h | h
      · refine .inl ⟨?_, h.2⟩
        show 0 < offs b (_ + β * (_ - _))
        rw [offs_mix D.b0]; exact SevenGoodForever.lt_mix b0 b1 h.1 h.2
      · exact .inr (.inl ⟨SevenGoodForever.lt_mix b0 b1 h.1 h.2, h.2⟩)
      · exact .inr (.inr ⟨SevenLastBadInside.mix_lt b0 b1 h.1 h.2, h.2⟩)
  · right
    have hS := blind_low S O K no hf lo hl
    have hH := S.no_home D K
    obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
    rw [e1]
    rcases h with ⟨h1, h2⟩ | h | h | h
    · exact absurd (e0.trans h1) h2
    · exact .inl ⟨h.1, (lt_min (by norm_num) h.1).trans_le m1⟩
    · rcases S.lead.1.lt_or_eq with k | k
      · exact .inl ⟨k, (lt_min (by norm_num) k).trans_le m1⟩
      obtain ⟨W, ⟨-, hW⟩, h'⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 hT (by rw [← k]; norm_num) hH (O.no_wait ht) hS
      have h1 := hW f (D.inner t hf)
      have h3 := K.below hf cf
      have h4 := h.1
      have h6 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      rcases h' with h' | ⟨h', -, -⟩ | ⟨-, -, h'⟩
      · linarith
      · exact .inr (.inl ⟨h4, by rw [h']; exact h4⟩)
      · linarith
    · exact .inr (.inr ⟨h.2.trans_le' (by rw [e0]), m2.trans_lt h.1⟩)

/-- **`Calm` with the places of a service on `H`** and both leaders at its corners: `f` is on its row under `H`, and its target is not above it. -/
theorem Calm.on_row (C : Calm r α c b' H (leadRow w H g l) l' f t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (Sv : Serve w.1.col (plc r α c t) (plc r α c t) H)
    (pl : plc r α c t l = (b, H)) (pl' : plc r α c t l' = (b', H)) (hf : Fo r α c f) (lo : (plc r α c t f).2 < H) :
    (plc r α c t f).2 = rowOf w.1.col H f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col H f := by
  have ff := (D.inner t hf).foll
  have h1 : (plc r α c t f).2 = rowOf w.1.col H f := by
    rcases (Sv.foll f ff).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, q, h1, h2, h3, -⟩
    · exact absurd h lo.ne
    · exact h
    · rcases D.third h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h3 (no_signal_home tm D.even h1.1 pl ff h2)
      · exact absurd h3 (no_signal_home tm D.even h1.1 pl' ff h2)
  refine ⟨h1, ?_⟩
  rcases C.old with h | ⟨h, -⟩
  · exact h.trans h1.le
  · exact absurd (near_low' h h h1.le) (by rw [h1]; exact lt_irrefl _)

/-- **One event after the `Lift`**, before the state is `Regained`. -/
theorem Calm.next (C : Calm r α c b' H (leadRow w H g l) l' f t) (S : Aloft r α c b b' l l' H Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z)
    (no : ¬ Regained r α c b b' l l' H t) (hf : Fo r α c f) (cf : w.1.col f ≠ w.1.col g) :
    Calm r α c b' H (leadRow w H g l) l' f (t + 1) ∨ (Drops r α c H e f (t + 1) ∨ Sunk r α c H f (t + 1)) ∨ Spent r α c b H Z l f (t + 1) := by
  have D := O.duo
  have hH := S.no_home D K
  have lo : (plc r α c t f).2 < H := by linarith [(S.down f hf).1, K.below hf cf]
  by_cases hg : r.Looks t l' ∧ Snd w.1.col (plc r α c t) l' ∧ ¬ SeesFinal r α c t l'
  · -- `l'` sees the service on `H`
    right
    obtain ⟨hl, hS, nf⟩ := hg
    obtain ⟨⟨a, -, hI⟩, pl, -⟩ := S.service O K (D.lead' t) hl hS nf
    obtain ⟨z, z'⟩ := in_of_snd D hS
    have tm := SevenLastMono.team_in D z z'
    have hx' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' C.side.1).trans (offs_base D.b0').symm)
    have pl' : plc r α c t l' = (b', H) := Prod.ext hx' (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) hx').1
    obtain ⟨Sv, Od⟩ := SevenSeenService.serve_of tm (D.lead' t) hI
    obtain ⟨h1, h2⟩ := C.on_row D tm Sv pl pl' hf lo
    have e0 := (D.look hl).1
    by_cases tl : tgt r α c t l = (b, H)
    · left
      have eq : ∀ j, j ≠ f → tgt r α c t j = plc r α c t j := fun j jf => by
        by_cases j1 : j = l
        · rw [j1, tl, pl]
        by_cases j2 : j = l'
        · rw [j2, e0]
        have hj := foll_of D j1 j2
        obtain ⟨k1, k2⟩ := C.rest j hj jf
        exact Prod.ext (tgt_line D hj) (k2.trans k1.symm)
      rcases h2.lt_or_eq with h2 | h2
      · refine Drops.next ⟨h1, h2, tm, ?_⟩ D
        have ey : Function.update (tgt r α c t) f (plc r α c t f) = plc r α c t := by
          funext j
          by_cases jf : j = f
          · rw [jf, Function.update_self]
          · rw [Function.update_of_ne jf, eq j jf]
        rw [ey]
        exact ⟨.inl ⟨Sv, Od⟩, SevenSeenService.serve_notLow tm Sv⟩
      · -- all robots rest, and the start is over
        exfalso
        have ey : tgt r α c t = plc r α c t := by
          funext j
          by_cases jf : j = f
          · rw [jf]; exact Prod.ext (tgt_line D hf) (h2.trans h1.symm)
          · exact eq j jf
        have Sv' : Serve w.1.col (plc r α c t) (tgt r α c t) H := by rw [ey]; exact Sv
        have Od' : Ord w.1.col (plc r α c t) (tgt r α c t) H := by rw [ey]; exact Od
        exact O.opn t ht (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun _ _ hp => tm.lead_near hp, H, .inl ⟨Sv', Od'⟩, SevenSeenService.serve_notLow tm Sv'⟩))
    · right
      refine Spent.next ⟨?_, .inl ⟨pl, tl⟩⟩ S O ht K no hf cf
      rw [h1]; unfold rowOf row; linarith [K.level.2]
  · left
    refine ⟨?_, fun j hj jf => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := C.side
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2, e1]
        refine ⟨?_, h2⟩
        show 0 ≤ offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']; exact Settle.le_mix b0 b1 h1 h2
      · rw [e1]
        refine ⟨h1, ?_⟩
        by_cases hS : Snd w.1.col (plc r α c t) l'
        · obtain ⟨z, z'⟩ := in_of_snd D hS
          have hF : SeesFinal r α c t l' := by_contra fun nf => hg ⟨hl, hS, nf⟩
          rw [(S.final_look O ht K z z' (D.lead' t) hl hF).2.1, offs_base D.b0']
        · exact (le_min (by norm_num) h1).trans (D.bad_mono hl ⟨hH, hS⟩).1
    · obtain ⟨h1, h2⟩ := C.rest j hj jf
      rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        exact ⟨by show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [h1, h2]; ring, h2⟩
      · rw [e1]
        refine ⟨h1, ?_⟩
        rcases aloft_look S O ht K hj hl with k | ⟨k, -⟩ | ⟨k, -⟩
        · exact k.trans h1
        · rw [h1] at k; exact absurd k (leadRow_far K.apart K.mg.1)
        · exact absurd C.side.1 (not_le.2 k)
    · rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        exact C.old.imp (fun k => Settle.le_mix b0 b1 k le_rfl) fun ⟨k1, k2⟩ => ⟨near_mix k1 k2 b0 b1, k2⟩
      · rw [e1]
        rcases aloft_look S O ht K hf hl with k | k | ⟨-, k⟩
        exacts [.inl k.le, .inr k, .inl k]

/-! ## 6. The residual state -/

/-- **The residual, a condition on one state**: `Skewed`; and a follower `f` of the half of `l'` is exactly on its row under `H` with an old target strictly below this row.  With its place as the target of `f`, all is in order for `H`, with the target of `l'` as it is;
or `l'` is exactly at `(b', H)` with an old target that is not inside, and all is in order with `(b', H)` in its place. -/
structure Dropped (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  skewed : Skewed r α c b b' l l' H t
  drop : ∃ f, InHalf r α c b' f ∧ (plc r α c t f).2 = rowOf w.1.col H f ∧ (tgt r α c t f).2 < rowOf w.1.col H f ∧
    ∃ Q, (Q = tgt r α c t l' ∨ (plc r α c t l' = (b', H) ∧ Q = (b', H) ∧ 0 ≤ offs b' (tgt r α c t l').1)) ∧
      Service.InOrder w.1.col (plc r α c t) (Function.update (Function.update (tgt r α c t) f (plc r α c t f)) l' Q) H

/-- **At `Dropped` some follower of the half of `l'` has an old target strictly below its own row under `H`.**  So a state in which each such target is at least at the height of the row is not `Dropped`. -/
theorem not_dropped_of_above (h : ∀ f, InHalf r α c b' f → rowOf w.1.col H f ≤ (tgt r α c t f).2) : ¬ Dropped r α c b b' l l' H t := by
  rintro ⟨-, f, hf, -, h2, -⟩
  exact absurd h2 (not_lt.2 (h f hf))

/-- **Case (I) without case (F) is taken out**: if the targets of all followers of the half of `l'` fit the service, the state is not `Dropped`. -/
theorem not_dropped_of_fits (h : ∀ f, InHalf r α c b' f → Fits r α c b' H l' t f) : ¬ Dropped r α c b b' l l' H t := by
  rintro ⟨-, f, hf, h1, h2, -⟩
  rcases h f hf with h | ⟨h, -⟩
  · rw [h, h1] at h2; exact lt_irrefl _ h2
  · exact absurd h2 (not_lt.2 h)

/-- **What is left of case (I)**: at `Dropped` the target of `l'` is in order for `H`, or `l'` is at `(b', H)` and its target is not inside. -/
theorem Dropped.lead_target (h : Dropped r α c b b' l l' H t) (D : Duo r α c e b b' l l') :
    (∃ f, InHalf r α c b' f ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) f (plc r α c t f)) H) ∨ (plc r α c t l' = (b', H) ∧ 0 ≤ offs b' (tgt r α c t l').1) := by
  obtain ⟨-, f, hf, -, -, Q, h | ⟨h1, -, h2⟩, h3⟩ := h
  · refine .inl ⟨f, hf, ?_⟩
    rwa [h, show tgt r α c t l' = Function.update (tgt r α c t) f (plc r α c t f) l' by rw [Function.update_of_ne (foll_ne D hf.1).2.symm], Function.update_eq_self] at h3
  · exact .inr ⟨h1, h2⟩

/-- `Skewed` with the state `Calm` is `Dropped`. -/
theorem Calm.dropped (C : Calm r α c b' H (leadRow w H g l) l' f t) (Sk : Skewed r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hf : InHalf r α c b' f) (lo : (plc r α c t f).2 < H) : Dropped r α c b b' l l' H t := by
  obtain ⟨p1, p2⟩ := Sk.stale.again.place
  have z' := Sk.stale.lead
  have tm := SevenLastMono.team_in D (by rw [p1, offs_base D.b0]) z'
  have hx' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' C.side.1).trans (offs_base D.b0').symm)
  obtain ⟨a, -, hI⟩ := Sk.stale.again.view
  have pl' : plc r α c t l' = (b', H) := Prod.ext hx' (SevenLastHomeOutRest.serve_top tm (D.lead t) hI (D.lead' t) hx').1
  obtain ⟨h1, h2⟩ := C.on_row D tm Sk.stale.serve.1 p1 pl' hf.1 lo
  have eq : ∀ j, Fo r α c j → j ≠ f → tgt r α c t j = plc r α c t j := fun j hj jf => by
    obtain ⟨k1, k2⟩ := C.rest j hj jf
    exact Prod.ext (tgt_line D hj) (k2.trans k1.symm)
  have h3 : (tgt r α c t f).2 < rowOf w.1.col H f := by
    refine lt_of_le_of_ne h2 fun h => ?_
    rcases Sk.why with ⟨j, hj, -, h4⟩ | ⟨-, h4 | h4⟩
    · refine h4 (.inl ?_)
      by_cases jf : j = f
      · rw [jf]; exact Prod.ext (tgt_line D hf.1) (h.trans h1.symm)
      · exact eq j hj jf
    · exact absurd C.side.1 (not_le.2 h4)
    · exact absurd C.side.2 (not_le.2 h4)
  refine ⟨Sk, f, hf, h1, h3, (b', H), .inr ⟨pl', rfl, C.side.2⟩, ?_⟩
  have ey : Function.update (Function.update (tgt r α c t) f (plc r α c t f)) l' (b', H) = plc r α c t := by
    funext j
    by_cases j2 : j = l'
    · rw [j2, Function.update_self, pl']
    rw [Function.update_of_ne j2]
    by_cases jf : j = f
    · rw [jf, Function.update_self]
    rw [Function.update_of_ne jf]
    by_cases j1 : j = l
    · rw [j1, p1, p2]
    · exact eq j (foll_of D j1 j2) jf
  rw [ey]
  exact ⟨.inl Sk.stale.serve, SevenSeenService.serve_notLow tm Sk.stale.serve.1⟩

/-- The epochs of `aloft_or_dropped`. -/
def callEpochs (J N S : ℕ) : ℕ := riseEpochs J N S + columnEpochs J N S

/-- **From the `Lift` with only `f` off the height `H`: over in time, or some state is `Dropped`.** -/
theorem aloft_or_dropped (S : Aloft r α c b b' l l' H Z s) (C : Calm r α c b' H (leadRow w H g l) l' f s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f)
    (cf : w.1.col f ≠ w.1.col g) (out : 0 < offs b' (plc r α c s l').1 → 0 < offs b' (tgt r α c s l').1)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (callEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ Dropped r α c b b' l l' H v := by
  have D := O.duo
  unfold callEpochs riseEpochs at hE
  obtain ⟨T₂, E, E₃⟩ := epochs_add _ hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ E
  have T₂T := epochs_le E₃
  have T₁T := epochs_le E₂
  obtain ⟨v, v1, v2, R⟩ := S.ends (O.mono (T₁T.trans T₂T)) n8 K hB hN hJ E₁
  have ex : ∃ v, s ≤ v ∧ Regained r α c b b' l l' H v := ⟨v, v1, R⟩
  have vT : Nat.find ex ≤ T₁ := (Nat.find_min' ex ⟨v1, R⟩).trans v2
  obtain ⟨u1, R⟩ := Nat.find_spec ex
  have mn : ∀ τ, s ≤ τ → τ < Nat.find ex → ¬ Regained r α c b b' l l' H τ := fun τ h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = u at vT u1 R mn
  have E₂ := epochs_earlier vT E₂
  have uT : u ≤ T := by omega
  have al : ∀ t, s ≤ t → t ≤ u → Aloft r α c b b' l l' H Z t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) K (mn t ht (by omega))
  have all : ∀ t, s ≤ t → t ≤ u → (0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1) ∧
      (Calm r α c b' H (leadRow w H g l) l' f t ∨ (Drops r α c H e f t ∨ Sunk r α c H f t) ∨ Spent r α c b H Z l f t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨out, .inl C⟩
    | succ t ht ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      have St := al t ht (by omega)
      have no := mn t ht (by omega)
      refine ⟨fun h0 => ?_, ?_⟩
      · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e2]; rw [e1] at h0
          exact out_mix D.b0' b0 b1 h1 h0
        · rw [e1] at h0
          exact (lt_min (by norm_num) h0).trans_le (D.bad_mono hl ⟨St.no_home D K, fun hS => absurd h0 (not_lt.2 (in_of_snd D hS).2)⟩).1
      · rcases h2 with h2 | (h2 | h2) | h2
        · exact h2.next St O (by omega) K no hf.1 cf
        · exact .inr (.inl (h2.next D))
        · exact .inr (.inl (.inr (h2.next St O (by omega) K hf.1)))
        · exact .inr (.inr (h2.next St O (by omega) K no hf.1 cf))
  obtain ⟨h1, h2⟩ := all u u1 le_rfl
  have St := al u u1 le_rfl
  have cu := K.below hf.1 cf
  have lo : (plc r α c u f).2 < H := by linarith [(St.down f hf.1).1]
  rcases lt_or_ge 0 (offs b' (plc r α c u l').1) with z | z
  · exfalso
    have G : Gone r α c b' H l' f g u := ⟨⟨z, h1 z⟩, St.rest g K.mg, .inl ⟨lo, by linarith [(St.down f hf.1).2.1]⟩⟩
    unfold heldEpochs at E₂
    exact G.ends (O.mono T₂T) hf.1 K.mg.1 hB hN hJ (epochs_fewer E₂ (by omega))
  have Sk := stale_skewed (regained_stale R z (O.mono T₂T) hB hN hJ E₂) O n8 hB hN hJ (epochs_earlier (by omega) E₃)
  refine ⟨u, u1, uT, ?_⟩
  rcases h2 with h2 | (h2 | h2) | ⟨-, h2⟩
  · exact h2.dropped Sk D hf lo
  · refine ⟨Sk, f, hf, h2.level, h2.aim, tgt r α c u l', .inl rfl, ?_⟩
    have e1 : tgt r α c u l' = Function.update (tgt r α c u) f (plc r α c u f) l' := by rw [Function.update_of_ne (foll_ne D hf.1).2.symm]
    have := h2.order
    rwa [e1, Function.update_eq_self]
  · exfalso
    have r1 := rowOf_le w.1.col H f
    rcases (Sk.stale.serve.1.foll f (D.inner u hf.1).foll).2 with ⟨-, h | h⟩ | ⟨h, -⟩ <;> linarith [h2.1]
  · exfalso
    obtain ⟨p1, p2⟩ := R.place
    rcases h2 with ⟨-, h⟩ | h | h | h
    · exact h p2
    · rw [p1, offs_base D.b0] at h; exact lt_irrefl _ h.1
    · rw [p1] at h; exact lt_irrefl _ h.1
    · rw [p1] at h; exact lt_irrefl _ h.1

/-! ## 7. The start of the run -/

/-- `falls_served` with the state up to the false start. -/
theorem falls_first (S : Falls r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hx : (plc r α c t l).1 = (tgt r α c t l).1) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) :
    ∃ τ, t ≤ τ ∧ τ ≤ T ∧ FalseStart r α c b b' l l' H τ ∧ tgt r α c τ l' = (b', H) ∧ Served r α c b b' l l' H τ ∧ ∀ v, t ≤ v → v ≤ τ → Falls r α c b b' l l' H v := by
  have D := O.duo
  obtain ⟨-, τ₁, a1, a2, a3⟩ := S.ends O n8 hB hN hJ hx hE
  have ex : ∃ τ, t ≤ τ ∧ r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l' := ⟨τ₁, a1, a3.1⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Nat.find ex := ⟨_, rfl⟩
  obtain ⟨b1, b2, b3⟩ : t ≤ τ ∧ r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l' := hτ ▸ Nat.find_spec ex
  have ττ : τ ≤ τ₁ := hτ ▸ Nat.find_min' ex ⟨a1, a3.1⟩
  have run : ∀ v, t ≤ v → v ≤ τ → Falls r α c b b' l l' H v ∧ (SevenLastHomeOutLess.Under b H (plc r α c v l) ∨ ((plc r α c v l).1 = (plc r α c t l).1 ∧ (tgt r α c v l).1 = (plc r α c t l).1)) := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => ⟨S, .inr ⟨rfl, hx.symm⟩⟩
    | succ v hv ih =>
      intro h
      obtain ⟨S', h'⟩ := ih (by omega)
      obtain ⟨S₂, U⟩ := S'.next O (by omega) n8 fun hl hS => Nat.find_min ex (hτ ▸ (by omega : v < τ)) ⟨hv, hl, hS⟩
      refine ⟨S₂, ?_⟩
      rcases h' with h' | ⟨h3, h4⟩
      · exact .inl (U h')
      rcases D.one v l with ⟨β, -, -, e1, e2⟩ | ⟨-, e0, -, -⟩
      · refine .inr ⟨?_, by rw [e2, h4]⟩
        rw [e1]; show (plc r α c v l).1 + β * ((tgt r α c v l).1 - (plc r α c v l).1) = _
        rw [h3, h4]; ring
      · exact .inl (U (e0 ▸ S'.aim))
  obtain ⟨S', h'⟩ := run τ b1 le_rfl
  rcases h' with h' | ⟨h3, h4⟩
  · exact absurd b3 (S'.quiet D n8 h').2.2
  · obtain ⟨c1, c2, c3⟩ := SevenLastHomeOutFalse.served_of S' D n8 (h3.trans h4.symm) b2 b3
    exact ⟨τ, b1, ττ.trans a2, c1, c2, c3, fun v h1 h2 => (run v h1 h2).1⟩

/-- **Up to the false start all followers rest on `H`**, if they do at the start and the leaders are as in `Stand`. -/
theorem flat_run (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (τT : τ ≤ T) (F : ∀ v, s ≤ v → v ≤ τ → Falls r α c b b' l l' H v) (h : ∀ j, Fo r α c j → (plc r α c s j).2 = H ∧ (tgt r α c s j).2 = H) :
    ∀ t, s ≤ t → t ≤ τ → ∀ j, Fo r α c j → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H := by
  have D := O.duo
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro h' j hj
    have S := ih (by omega)
    have Ft := F t ht (by omega)
    obtain ⟨h1, h2⟩ := S j hj
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e1, e2]
      exact ⟨by show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [h1, h2]; ring, h2⟩
    · rw [e1]
      refine ⟨h1, ?_⟩
      by_cases hH : ∃ H, HomeX (plc r α c t) H
      · obtain ⟨-, -, -, k⟩ := SevenGoodForever.turn_home (b := b) D.n5 hT hH
        rw [k (D.inner t hj)]; exact h1
      · rcases look O (by omega) K (fun i hi => (S i hi.1).1) Ft.p0 hH hj hl with k | ⟨-, k, -⟩ | ⟨Ξ, k, ⟨k1, k2⟩, mi, -, hs, -, -⟩
        · exact k.trans h1
        · rw [h1] at k; exact absurd k (leadRow_far K.apart K.mg.1)
        · have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' t).1 ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj⟩ mi.2 (Inner.foll hj) k1 k2).1
          rw [← hs] at sg
          exact absurd Ft.other.1 (not_le.2 sg)

/-- **At the false start all but the old target of `l` is in order.** -/
theorem wait_of (F : FalseStart r α c b b' l l' H t) (al : tgt r α c t l' = (b', H)) (h : ∀ j, Fo r α c j → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) :
    Wait r α c b H e l (tgt r α c t l) t := by
  obtain ⟨-, -, p1, p2, -, -⟩ := F
  have tm := SevenLastMono.team_in D (t := t) (by rw [p1, offs_base D.b0]) (by rw [p2, offs_base D.b0'])
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have ey : Function.update (tgt r α c t) l (b, H) = plc r α c t := by
    funext j
    by_cases j1 : j = l
    · rw [j1, Function.update_self, p1]
    rw [Function.update_of_ne j1]
    by_cases j2 : j = l'
    · rw [j2, al, p2]
    have hj := foll_of D j1 j2
    exact Prod.ext (tgt_line D hj) ((h j hj).2.trans (h j hj).1.symm)
  refine ⟨p1, rfl, tm, ?_⟩
  rw [ey]
  have pq : ∀ {β q}, Leads (plc r α c t) β q → plc r α c t q = (β, H) := fun hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [p1, p2]
  have Sv : Serve w.1.col (plc r α c t) (plc r α c t) H := by
    refine ⟨?_, fun f hf => ⟨rfl, .inl ⟨rfl, .inl (h f (D.inner 0 (inner_of tm hf))).1⟩⟩, fun β q hq => ?_⟩
    · obtain ⟨f, f', h1, h2, h3⟩ := hu
      exact ⟨f, f', fo h1, fo h2, h3⟩
    · obtain ⟨f, hf⟩ : ∃ f, InHalf r α c β f := by
        rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨f, -, h1, h2, -⟩ := half_two D n8 hu tm q
          exact ⟨f, h1, h2⟩
        · obtain ⟨f, h1, -⟩ := third_half D n8 tm q q
          exact ⟨f, h1⟩
      exact ⟨f, fo hf.1, own_at D hf, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact pq hq, by rw [onWay_zero]; exact pq hq,
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  refine ⟨.inl ⟨Sv, fun β q hq => ?_⟩, SevenSeenService.serve_notLow tm Sv⟩
  have : OrdAt w.1.col (plc r α c t) β H (plc r α c t q) := fun f hf ho s s0 s1 hs => by
    have z := (tm.way_facts (col := w.1.col) (Ξ := H) hq.1 hf ho s0.le s1).2.2.2.2.2.1 (by rw [← hs, pq hq])
    exact absurd z s0.ne'
  exact ⟨this, this⟩

/-! ## 8. From a leader that drops to `Dropped` -/

/-- The epochs of `falsely_or_dropped`. -/
def dropAllEpochs (J N S : ℕ) : ℕ := falseEpochs J N + (keptEpochs J N S + callEpochs J N S)

/-- **`Falsely` up to `T₁`: over in time, or a false start at `τ`, `Halfway` at `x`, `Lift` at `u` and `Dropped` at `v`**, in this order and on one height; and the half of `l` is not mixed. -/
theorem falsely_or_dropped (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : Falsely r α c b b' l l' σ T₁) (hE : r.EpochsBetween (dropAllEpochs J N (SevenStartEnds.size δ w.1)) σ T) :
    ¬ Mixed r α c b ∧ ∃ H τ x u v, (σ ≤ τ ∧ τ ≤ x ∧ x ≤ u ∧ u ≤ v ∧ v ≤ T) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H x ∧ Lift r α c b b' l l' H u ∧
      Dropped r α c b b' l l' H v := by
  have D := O.duo
  obtain ⟨H, hD, hu, -⟩ := h
  unfold dropAllEpochs at hE
  refine ⟨fun hM => SevenLastHomeOutFalse.mixed_ends O n8 hM hB hN hJ hD (epochs_fewer hE (by omega)), ?_⟩
  obtain ⟨T₂, E, E₃⟩ := epochs_add _ hE
  obtain ⟨T₃, E₃, E₄⟩ := epochs_add _ E₃
  unfold falseEpochs at E
  have σT := epochs_le hE
  obtain ⟨T₄, E₁, E₂⟩ := epochs_add (1 + (J + (N + 2 + 1) + 1)) E
  have q1 := epochs_le E₂
  have q2 := epochs_le E₃
  have q3 := epochs_le E₄
  obtain ⟨hH, rest, hl, h2, h3⟩ := hD
  -- the false start at `τ`
  have o : 0 ≤ offs b' (tgt r α c σ l').1 := by
    rcases SevenLastHomeOutBack.kinds_home O σT hH with k | ⟨k1, k2⟩ | ⟨k, -⟩
    · exact k.1.1.1
    · exact k2.1.le
    · obtain ⟨β, p, hp, hne⟩ := hH.2.2
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (by rw [hl]) hne
      · exact absurd (by rw [k]) hne
  have F₀ : Falls r α c b b' l l' H σ := SevenLastHomeOutLess.falls_of D hH (fun j hj => rest j (D.inner σ hj)) (by rw [hl, h2]) (by rw [hl]; exact h3) o (.inl hu)
  obtain ⟨τ, t1, t2, t3, al, t4, Fr⟩ := falls_first F₀ (O.mono (by omega)) n8 hB hN hJ (by rw [hl, h2]) E₁
  obtain ⟨-, -, p1, p2, p3, p4⟩ := id t3
  have tm := SevenLastMono.team_in D (t := τ) (by rw [p1, offs_base D.b0]) (by rw [p2, offs_base D.b0'])
  obtain ⟨g₀, -, hg, og, tg⟩ := half_two D n8 hu tm l
  -- the first `Halfway` at `x`
  obtain ⟨x₀, x1, x2, x3⟩ := t4.ends (O.mono (by omega)) n8 hu hB hN hJ hg og tg (epochs_earlier t2 E₂)
  have ex : ∃ x, τ ≤ x ∧ Halfway r α c b b' l l' H x := ⟨x₀, x1, x3⟩
  have xT : Nat.find ex ≤ T₂ := (Nat.find_min' ex ⟨x1, x3⟩).trans x2
  obtain ⟨y1, X⟩ := Nat.find_spec ex
  have mx : ∀ t, τ ≤ t → t < Nat.find ex → ¬ Halfway r α c b b' l l' H t := fun t h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = x at xT y1 X mx
  have sv : ∀ t, τ ≤ t → t ≤ x → Served r α c b b' l l' H t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => t4
    | succ t ht ih => exact fun h => ((ih (by omega)).next O (by omega) n8 hu (mx t ht (by omega)) hg og tg).1
  -- the first `Lift` at `v`
  have E₃ := epochs_earlier xT E₃
  obtain ⟨v₀, v1, v2, v3⟩ := halfway_or_lift X (O.mono (by omega)) n8 hu hB hN hJ E₃
  have ev : ∃ v, x ≤ v ∧ Lift r α c b b' l l' H v := ⟨v₀, v1, v3⟩
  have vT : Nat.find ev ≤ T₃ := (Nat.find_min' ev ⟨v1, v3⟩).trans v2
  obtain ⟨w1, L⟩ := Nat.find_spec ev
  have mv : ∀ t, x ≤ t → t < Nat.find ev → ¬ Lift r α c b b' l l' H t := fun t h1 h2 h3 => Nat.find_min ev h2 ⟨h1, h3⟩
  generalize Nat.find ev = v at vT w1 L mv
  have tx := SevenLastMono.team_in D (t := x) (by rw [X.home, offs_base D.b0]) (by rw [X.home', offs_base D.b0'])
  obtain ⟨g, g', Cr⟩ := crew_of D n8 tx (X.one D n8)
  obtain ⟨h, mh, gh, hc⟩ : ∃ h, InHalf r α c b h ∧ g ≠ h ∧ w.1.col h = w.1.col g := by
    rcases Cr.kind with ⟨-, h, -, ⟨m, hc⟩, -, d, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨h, m, fun h' => by rw [h'] at d; exact lt_irrefl _ d, hc⟩
    · exact ⟨g', Cr.mg', h1, h2⟩
  have kp : ∀ t, x ≤ t → t ≤ v → Kept r α c b b' l l' g g' H t ∧ Past r α c b H g l t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨kept_of X.serv D hu X.home X.home' Cr, past_of X.serv D⟩
    | succ t ht ih =>
      intro h'
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨(h1.next O (by omega) Cr (mv t ht (by omega))).1, h2.next h1 O (by omega) Cr L.apart mh gh hc⟩
  obtain ⟨Kv, Pv⟩ := kp v w1 le_rfl
  obtain ⟨g₁, Z, K, A⟩ := aloft_of L Kv Pv D n8 hu Cr
  -- at the `Lift` all followers are on their rows under `Z`
  have rows : ∀ j, Fo r α c j → (plc r α c v j).2 = rowOf w.1.col Z j := by
    obtain ⟨β, p, a, Z', -, -, -, hr⟩ := L.view
    have h1 := hr g₁ K.mg.1
    have h2 := (A.rest g₁ K.mg).1
    have h3 := K.lev
    intro j hj
    have h4 := hr j hj
    unfold gap rowOf row at h1 h4
    unfold rowOf row at h3 ⊢
    linarith
  -- the run from `τ` to `v`
  have flat := flat_run O K (by omega) Fr (fun j hj => ⟨hH.1 j (D.inner σ hj), rest j (D.inner σ hj)⟩) τ t1 le_rfl
  have Tr := tracked_run O n8 K (wait_of t3 al flat D n8 hu) p4 (y1.trans w1) (by omega) (fun j hj => flat j hj.1)
    (fun t h1 h2 => by
      rcases le_total t x with h | h
      · have S := sv t h1 h
        exact ⟨S.place.1, S.other.1, S.no_home D hg (S.rest D hg og tg).1⟩
      · have S := (kp t h h2).1
        exact ⟨S.place.1, S.other.1, S.no_home D Cr⟩)
    (fun t h1 h2 y hl hS => by
      rcases lt_or_ge t x with h | h
      · exact y.ne ((sv t h1 h.le).good D n8 hu (mx t h1 h) (D.lead' t) hl hS).1
      · have S := (kp t h h2.le).1
        obtain ⟨z, z'⟩ := in_of_snd D hS
        have tt := SevenLastMono.team_in D z z'
        rcases S.good O (by omega) Cr (mv t h h2) (D.lead' t) hl hS with ⟨k, -⟩ | ⟨⟨a, ha, Z', hF⟩, -⟩
        · exact y.ne k
        · exact mv t h h2 (S.lift D Cr L.apart z tt (D.lead' t) hl ha hF))
    (fun t h1 h2 y => by
      rcases lt_or_ge t x with h | h
      · exact ((sv t h1 h.le).next O (by omega) n8 hu (mx t h1 h) hg og tg).2 y
      · exact ((kp t h h2.le).1.next O (by omega) Cr (mv t h h2)).2 y) rows
  -- one follower is off `H`
  obtain ⟨m, hm, cm⟩ := K.low
  have m1 : (plc r α c v m).2 < H := by rw [rows m hm]; linarith [K.below hm cm]
  obtain ⟨f, hf, others, h'⟩ := Tr.resolve_left fun k => m1.ne (k.1 m hm).1
  have mf : m = f := by_contra fun k => m1.ne (others m hm k).1
  subst mf
  have hv : offs b' (plc r α c v l').1 = 0 := by rw [L.home', offs_base D.b0']
  obtain ⟨-, -, k3, k4⟩ := h'.resolve_left fun k => m1.ne k.1
  obtain ⟨y, y1', y2', R⟩ := aloft_or_dropped (g := g₁) (f := m) A ⟨⟨hv.ge, k4 hv.ge⟩, others, k3⟩ O n8 K hf cm (fun k => absurd k (by rw [hv]; exact lt_irrefl _)) hB hN hJ (epochs_earlier vT E₄)
  exact ⟨H, τ, x, v, y, ⟨t1, y1, w1, y1', y2'⟩, t3, X, L, R⟩

/-! ## 9. The residual of case B -/

/-- **What is left of `OutSkewed`**: the same with `Dropped` in place of `Skewed`. -/
structure OutDropped (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  called : OutCalled r α c b b' l l' X t T
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, SevenLastHomeOutBack.Called r α c b b' l l' H σ) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      ¬ Mixed r α c b ∧ ∃ H τ x v, (u < τ ∧ τ ≤ x ∧ x ≤ v ∧ v ≤ σ) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H x ∧ Lift r α c b b' l l' H v ∧ Dropped r α c b b' l l' H σ)

/-- **`OutDropped` implies `OutSkewed`**, at the same times. -/
theorem OutDropped.outSkewed (h : OutDropped r α c b b' l l' X t T) : OutSkewed r α c b b' l l' X t T := by
  obtain ⟨h0, u, σ, hh, hu, h4 | ⟨hM, H, τ, x, v, hv, F, S, L, R⟩⟩ := h
  · exact ⟨h0, u, σ, hh, hu, .inl h4⟩
  · exact ⟨h0, u, σ, hh, hu, .inr ⟨hM, H, τ, x, v, hv, F, S, L, R.skewed⟩⟩

/-- `OutCalled` up to `T₁`, and some more epochs: over in time or `OutDropped`. -/
theorem dropped_of_called (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : OutCalled r α c b b' l l' X t T₁) (hE : r.EpochsBetween (dropAllEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : OutDropped r α c b b' l l' X t T := by
  have TT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, hu, h4 | h4⟩ := h.back
  · exact ⟨⟨h.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩
  · obtain ⟨hM, H, τ, x, v, y, ⟨v1, v2, v3, v4, v5⟩, F, S, L, R⟩ := falsely_or_dropped O n8 hB hN hJ h4 (epochs_earlier h3 hE)
    obtain ⟨H₀, a1, a2, τ₀, a3, a4, a5⟩ := h4
    exact ⟨⟨h.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inr ⟨H₀, a1, a2, τ₀, a3, a4.trans TT, a5⟩⟩, u, y, ⟨h1, by omega, v5⟩, hu, .inr ⟨hM, H, τ, x, v, ⟨by omega, v2, v3, v4⟩, F, S, L, R⟩⟩

/-- The epochs of `over_or_outDropped`. -/
def allDroppedEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + dropAllEpochs J N S

/-- **`OutLeft` at the first last step is over in time or `OutDropped`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outDropped (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (allDroppedEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutDropped r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  unfold allDroppedEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_outCalled D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (dropped_of_called ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutDropped`, or `InLess` as it is. -/
def HomeDropped (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutDropped r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeDropped` implies `HomeSkewed`**, the residual of `SevenLastHomeOutStale.lean`, at the same times. -/
theorem HomeDropped.homeSkewed (h : HomeDropped r α c b b' l l' t T) : HomeSkewed r α c b b' l l' t T :=
  let ⟨X, R, h⟩ := h
  ⟨X, R, h.imp_left OutDropped.outSkewed⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeDropped` for one of the leaders. -/
theorem over_or_homeDropped (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (allDroppedEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeDropped r α c b b' l l' t T ∨ HomeDropped r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold allDroppedEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, .inl (dropped_of_called O n8 hB hN hJ h hE₂)⟩)
  · exact .inr (.inl ⟨X, R, .inr h⟩)
  · exact .inr (.inr ⟨X, R, .inl (dropped_of_called O.symm n8 hB.symm hN hJ h hE₂)⟩)
  · exact .inr (.inr ⟨X, R, .inr h⟩)

end SevenLastHomeOutSkewed
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
