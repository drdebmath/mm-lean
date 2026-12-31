module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutBack

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Falsely`, a false start with two or more colours

Hub task 7845, after 7838 (`SevenLastHomeOutBack.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `Falsely`: the start is over in time, or the run comes to a state of one kind, `Halfway`.  `Halfway` is not shown to end, nor
shown to be impossible.

**`Falsely`**: all followers rest on `H`, the leader `l` is at `(b, H)`, the end of its home line, with an old target straight below (`Drop`), the followers have two colours or more, and `l'` comes to `(b', H)` and has a good view before `l` has left
(`FalseStart`).  So `l'` begins a service on `H` that `l` spoils by its old move.

## Results

1. **The state at the first false start** (`served_of`, `falls_served`), item (1): `l` is at `(b, H)` and its target is straight below; `l'` rests at `(b', H)`; all followers are on `H`; the target of each is `H`, but for a follower whose colour no other
   follower has, and that one is at most `1/4` off `H`.
2. **One invariant from there on** (`Served`, `Served.next`): `l` is never inside and never above `H`, and its target is below `H`; `l'` and its target are never above `H`; each follower is as in 1., or it is in the half of `l'` and was *sent* down.  Every
   event keeps it, unless the state before it is `Halfway`.
3. **`Halfway`**, a condition on one state: `Served`; both leaders are exactly on their base columns; some follower that was sent down is below `H` but at none of the heights `H - (m + 1/2)`, where the rows of the service are; and the places can be
   read as a final phase by a robot that looks.
4. **`drop_or_halfway`, `falsely_or_halfway`**, item (2) up to `Halfway`: from `Drop` with two colours or more the start is over in time, or the state is `Halfway` at some time after a false start.
5. **`mixed_ends`**: if the half of `l` is `Mixed`, then `Drop` is over in time with nothing left over.  `Mixed`: whichever robot is left out, two followers of this half have different colours.  With two colours this needs two followers of each colour in the
   half, so `n ≥ 10`; for `n = 8` it needs three colours.
6. **The residual** (`over_or_outHalf`, and `over_or_homeHalf` for case B with both leaders home): over in time, or `OutHalf`: `OutCalled`, and in it `Falsely` is replaced by a later `Halfway` with a half of `l` that is not `Mixed`.

## Why

* **Nobody in the half of `l` is called to a signal**, since a signal point is strictly inside and `l` is not.  A look with both leaders on their base columns is a look of a final phase, and it moves only a follower whose colour no other follower has
  (`Served.look_foll`).  So the half of `l` keeps at least one follower that rests on `H` for ever (`half_two`, `Served.rest`), and there is no homecoming.
* **A good view of a leader is a service on `H`** with `l` still at `(b, H)`, if nobody is halfway (`Served.good`).  After one epoch `l` is below `H` and stays there, so `l'` is blind for ever and `SevenLastHomeAlone.blind_over` ends the start.
* **No final view if nobody is halfway** (`hue_of_reads`): some follower is exactly on its row and some follower rests on `H`.  Two rows differ by an integer, and `H - (m + 1/2)` differs from `H` by an integer and a half.  So the row of the followers on `H`
  is `H` itself, nobody at `H - (m + 1/2)` is within `1/4` of its row, and all followers have one colour.
* **The gap**: a follower that was sent down and is still under way, or was stopped by the scheduler, can stand at any height between, also at one that fits a final phase with a higher level.  Then a leader on its base column may get a good view and go up.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is
`K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Serv* is `S : Served` at `t`, *None* is
`no : ¬ Halfway` at `t`.  *Anchor* is `hg`, `og`, `tg` (`g` is a follower of the half of `l`, and two other followers have different colours).  `hE` gives the number of epochs that is named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeHalf`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeHalf` for one of the two leaders; `halfEpochs` |
| **`over_or_outHalf`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutHalf`; `halfEpochs` |
| `half_of_called` | Open (no `ht`), Eight, Low, `h : OutCalled` up to `T₁`, `hE` from `T₁` | PROVED: `OutHalf`; `falseEpochs` |
| **`falsely_or_halfway`** | Open (no `ht`), Eight, Low, `h : Falsely` at `σ`, `hE` from `σ` | PROVED: the half of `l` is not `Mixed`, and `Halfway` at some `u`; `falseEpochs` |
| **`mixed_ends`** | Open (no `ht`), Eight, `hM : Mixed`, Low, `hD : Drop` at `s`, `hE` | PROVED: contradiction, so over in time; `falseEpochs` |
| **`drop_or_halfway`** | Open (no `ht`), Eight, Colours, Low, `hD : Drop` at `s`, `hE` | PROVED: a `FalseStart`, and `Halfway` after it; `falseEpochs` |
| `Halfway.one` | `h : Halfway`, Duo, Eight | PROVED, one state: but for one robot, the half of `l` has one colour |
| **`Served.ends`** | Serv, Open (no `ht`), Eight, Colours, Low, Anchor, `hE` | PROVED: `Halfway` at some `u`; `servedEpochs` |
| **`falls_served`** (item 1) | `S : Falls`, Open (no `ht`), Eight, Low, `hx` (the target of `l` is on its column), `hE` | PROVED: `FalseStart` with `Served` at some `τ`; `1 + (J + N + 4)` epochs |
| **`served_of`** (item 1) | `S : Falls`, Duo, Eight, `hx`, `hl`, `hS` (`l'` looks and has a good view) | PROVED, one state |
| **`Served.next`** | Serv, Open, Eight, Colours, None, Anchor | PROVED, one event |
| `Served.look_foll` | Serv, Open, Eight, Colours, None, `hH` (no homecoming), `hi`, `hl` (a follower looks) | PROVED, one look |
| `Served.good` | Serv, Duo, Eight, Colours, None, `hp`, `hl`, `hS` (a leader looks and has a good view) | PROVED, one look |
| `Served.no_final` | Serv, Duo, Eight, Colours, None, `z`, `z'` (no leader outside), `hp`, `hl`, `ha`, `hF` (a leader looks, with a final view) | PROVED: contradiction |
| `Served.no_home` | Serv, Duo, `hg`, `gH` (a follower on `H`) | PROVED, one state |
| `Served.rest` | Serv, Duo, Anchor | PROVED, one state |
| `hue_of_reads` | Duo, Eight, Colours, Home, Read, `S` (all followers at a `Spot`), `hg`, `gH`, `gg` (a follower on `H` and within `1/4` of its row) | PROVED, one state |
| `spot_of` | Serv, Home, Read, None, `hj` (a follower) | PROVED, one state |
| `half_two` | Duo, Eight, Colours, `tm : Team` | PROVED, one state |
| `gap_final` | Duo, `hp`, `hF` (a final view of a leader), `hj` | PROVED, one state |
| `half_no` | as stated | PROVED: numbers |
| `Sent`, `Served`, `Halfway`, `Spot`, `Mixed`, `OutHalf`, `HomeHalf`, `servedEpochs`, `falseEpochs`, `halfEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **`Halfway`**: what follows it, and whether it occurs.  Neither a state nor a run with it is given, nor a proof that there is none.  It is open for two colours too, so item (3) of the task is not closed in full: with two colours only a `Mixed` half of `l`
  is, and this needs `n ≥ 10`.
* **`Called`**, with an old target of a follower or of `l`: taken over from `SevenLastHomeOutBack.lean` as it is; it is its own task.
* That `OutHalf` is strictly smaller than `OutCalled` is not proved, only that it contains `OutCalled` as a part (`OutHalf.called`).  Whether `OutHalf` occurs at a first last step is not known, and how the cases of `OutLess` restrict it is not worked out.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeHalf` is stated for one only.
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

namespace SevenLastHomeOutFalse

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeWide (height)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Two Falls Drop FalseStart Under one_hue third_one)
open SevenLastHomeOutBack (Falsely OutCalled)

/-! ## 1. Numbers -/

/-- An integer is not within `1/4` of an integer and a half. -/
theorem half_no (A B m : ℕ) {z : ℝ} (hz : z = A - (B + m + 1 / 2)) : ¬ |z| ≤ 1 / 4 := by
  intro h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases Nat.lt_or_ge (B + m) A with k | k
  · have : (B : ℝ) + m + 1 ≤ A := by exact_mod_cast k
    linarith
  · have : (A : ℝ) ≤ B + m := by exact_mod_cast k
    linarith

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p : Fin w.1.n}
  {s t σ T T₁ N J τ : ℕ} {H B X Z β : ℝ}

/-! ## 2. The state from the false start on -/

/-- **A follower of the half of `l'` that was called down**: its target is not above its place, and its place is not above `H`, or at most `1/4` if no other follower has its colour. -/
def Sent (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (t : ℕ) (j : Fin w.1.n) : Prop :=
  Own b' (plc r α c 0 j).1 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ H + 1 / 4 ∧ (Two r α c j → (plc r α c t j).2 ≤ H)

/-- **The state from the false start on**, places and targets: `l` is not inside and not above `H`, its target is not inside and below `H`; `l'` and its target are not above `H`; each follower is `Near` (it rests on `H`,
or no other follower has its colour and it is within `1/4` of `H`), or it is in the half of `l'` and was `Sent` down. -/
structure Served (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H t j ∨ Sent r α c b' H t j
  place : 0 ≤ offs b (plc r α c t l).1 ∧ (plc r α c t l).2 ≤ H
  aim : 0 ≤ offs b (tgt r α c t l).1 ∧ (tgt r α c t l).2 < H
  other : (plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H

/-- **The residual, a condition on one state**: `Served`; both leaders are exactly on their base columns; some follower of the half of `l'` is *halfway*: it was sent down and is below `H`, not at `H - (m + 1/2)` for any `m`, so
not on a row of the service on `H`; and the places can be read as a final phase by a robot that looks (`Reads`). -/
structure Halfway (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  serv : Served r α c b b' l l' H t
  home : (plc r α c t l).1 = b
  home' : (plc r α c t l').1 = b'
  stuck : ∃ q, Fo r α c q ∧ Sent r α c b' H t q ∧ (plc r α c t q).2 < H ∧ (Two r α c q ∨ (plc r α c t q).2 < H - 1 / 4) ∧ ∀ m : ℕ, (plc r α c t q).2 ≠ H - (m + 1 / 2)
  read : ∃ Z, Reads r α c t Z

/-- Where a follower is if it is not halfway. -/
def Spot (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (j : Fin w.1.n) : Prop :=
  (plc r α c t j).2 = H ∨ (|(plc r α c t j).2 - H| ≤ 1 / 4 ∧ ¬ Two r α c j) ∨ ∃ m : ℕ, (plc r α c t j).2 = H - (m + 1 / 2)

theorem spot_of (S : Served r α c b b' l l' H t) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t Z) (no : ¬ Halfway r α c b b' l l' H t) (hj : Fo r α c j) :
    Spot r α c H t j := by
  by_contra h
  unfold Spot at h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases S.foll j hj with k | k
  · by_cases tj : Two r α c j
    · exact h1 (k.2 (.inl tj)).1
    · exact tj (h2 k.1.1)
  · refine no ⟨S, home, home', ⟨j, hj, k, ?_, ?_, h3⟩, Z, R⟩
    · by_cases tj : Two r α c j
      · exact lt_of_le_of_ne (k.2.2.2 tj) h1
      · by_contra h4
        exact tj (h2 (abs_le.2 ⟨by linarith [not_lt.1 h4], by linarith [k.2.2.1]⟩))
    · by_contra h4
      obtain ⟨h5, h6⟩ := not_or.1 h4
      exact h5 (h2 (abs_le.2 ⟨by linarith [not_lt.1 h6], by linarith [k.2.2.1]⟩))

/-- Two of three followers of one half have others of two colours beside them. -/
theorem half_two (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (tm : Team (plc r α c t) w.1.col e) (i : Fin w.1.n) :
    ∃ g, g ≠ i ∧ Fo r α c g ∧ Own b (plc r α c 0 g).1 ∧ Two r α c g := by
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  have h4 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := i)
  obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.1 (by omega : 1 < ((halfOf (plc r α c t) b).erase i).card)
  have get : ∀ {k}, k ∈ (halfOf (plc r α c t) b).erase i → k ≠ i ∧ Fo r α c k ∧ Own b (plc r α c 0 k).1 := fun {k} hk => by
    obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hk
    obtain ⟨k3, k4⟩ := mem_half.1 k2
    have k5 := SevenLooseHalt.inner_of tm k3
    exact ⟨k1, D.inner 0 k5, by rw [D.column 0 k5]; exact k4⟩
  obtain ⟨p1, p2, p3⟩ := get hp
  obtain ⟨q1, q2, q3⟩ := get hq
  by_cases tp : Two r α c p
  · exact ⟨p, p1, p2, p3, tp⟩
  by_cases tq : Two r α c q
  · exact ⟨q, q1, q2, q3, tq⟩
  exfalso
  obtain ⟨k, hk, kp, kq, -⟩ := third_one D n8 p q q
  have one : ∀ {j}, Fo r α c j → w.1.col j = w.1.col k := fun {j} hj => by
    by_contra h
    by_cases jp : j = p
    · exact tq ⟨j, k, jp ▸ pq, kq, hj, hk, h⟩
    · exact tp ⟨j, k, jp, kp, hj, hk, h⟩
  obtain ⟨f, f', hf, hf', hc⟩ := hu
  exact hc ((one hf).trans (one hf').symm)

/-- **A follower of the half of `l` with others of two colours beside it rests on `H`.** -/
theorem Served.rest (S : Served r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g) :
    (plc r α c t g).2 = H ∧ (tgt r α c t g).2 = H := by
  rcases S.foll g hg with h | h
  · exact h.2 (.inl tg)
  · have hu : OnCol w.1.n (plc r α c 0 g).1 := ⟨e g, (e g).2, Settle.inner_at D.n5 (D.cells 0) hg⟩
    exact absurd (own_unique (D.lead 0).1 (D.lead' 0).1 hu og h.1) D.ne

/-! ## 3. A final reading, if nobody is halfway -/

/-- **A final reading with nobody halfway**: the row of the colour of `g`, which rests on `H`, is `H`; and every follower within `1/4` of its row has the colour of `g`. -/
theorem hue_of_reads (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t Z)
    (S : ∀ j, Fo r α c j → Spot r α c H t j) (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (gg : |gap w.1.col (plc r α c t) Z g| ≤ 1 / 4) :
    row Z (rk (palette w.1.col) (w.1.col g)) = H ∧ ∀ j, Fo r α c j → |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4 → w.1.col j = w.1.col g := by
  have hgt := height w.1.col (plc r α c t) Z
  have close : ∀ {a b : Fin w.1.n}, |(rk (palette w.1.col) (w.1.col a) : ℝ) - rk (palette w.1.col) (w.1.col b)| < 1 → w.1.col a = w.1.col b := fun h =>
    rk_close (mem_palette w.1.col _) (mem_palette w.1.col _) h
  have g1 := hgt g
  obtain ⟨g2, g3⟩ := abs_le.1 gg
  have zero : gap w.1.col (plc r α c t) Z g = 0 := by
    have many := SevenLastHomeJoin.many_on D home home' R
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (SevenLastHomeJoin.OnRow r α c b b' l l' Z t)).card)
    obtain ⟨⟨mk, -⟩, k0⟩ := (Finset.mem_filter.1 hk).2
    have hk0 : Fo r α c k := D.inner 0 mk
    have k1 := hgt k
    rw [k0] at k1
    have same : w.1.col k = w.1.col g → (plc r α c t k).2 = H → gap w.1.col (plc r α c t) Z g = 0 := fun h h' => by
      rw [h] at k1; linarith
    rcases S k hk0 with h | ⟨h, h'⟩ | ⟨m, h⟩
    · exact same (close (abs_lt.2 ⟨by linarith, by linarith⟩)) h
    · obtain ⟨h1, h2⟩ := abs_le.1 h
      have kg : w.1.col k = w.1.col g := close (abs_lt.2 ⟨by linarith, by linarith⟩)
      by_cases e' : k = g
      · rw [← e']; exact k0
      exfalso
      have one : ∀ {q}, Fo r α c q → w.1.col q = w.1.col g := fun {q} hq => by
        by_cases qk : q = k
        · rw [qk, kg]
        · by_contra h3
          exact h' ⟨q, g, qk, fun h => e' h.symm, hq, hg, h3⟩
      obtain ⟨f, f', hf, hf', hc⟩ := hu
      exact hc ((one hf).trans (one hf').symm)
    · refine absurd ?_ (half_no (rk (palette w.1.col) (w.1.col k)) (rk (palette w.1.col) (w.1.col g)) m (z := -gap w.1.col (plc r α c t) Z g) (by linarith))
      rwa [abs_neg]
  rw [zero] at g1
  have hr : row Z (rk (palette w.1.col) (w.1.col g)) = H := by unfold row; linarith
  refine ⟨hr, fun j hj h => ?_⟩
  have j1 := hgt j
  obtain ⟨j2, j3⟩ := abs_le.1 h
  rcases S j hj with h' | ⟨h', -⟩ | ⟨m, h'⟩
  · exact close (abs_lt.2 ⟨by linarith, by linarith⟩)
  · obtain ⟨h1, h2⟩ := abs_le.1 h'
    exact close (abs_lt.2 ⟨by linarith, by linarith⟩)
  · exact absurd h (half_no (rk (palette w.1.col) (w.1.col j)) (rk (palette w.1.col) (w.1.col g)) m (by linarith))

/-- The followers in a final view of a leader are within `1/4` of their rows. -/
theorem gap_final {a : Fin w.1.m} (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) (hj : Fo r α c j) :
    |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4 := by
  have h1 := SevenSeenInside.final_near hF (D.inner t hj) fun h' => D.inner t hj β hp.1 (h' ▸ hp.2)
  rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - Z = gap w.1.col (plc r α c t) Z j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1

/-- **No leader has a final view, if nobody is halfway.** -/
theorem Served.no_final {a : Fin w.1.m} (S : Served r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (no : ¬ Halfway r α c b b' l l' H t)
    (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (ha : a ∈ palette w.1.col)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : False := by
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨g, -, hg, og, tg⟩ := half_two D n8 hu tm l
  have gH := (S.rest D hg og tg).1
  have gg := gap_final D hp hF hg
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z S.place.1).trans (offs_base D.b0).symm)
  have home' : (plc r α c t l').1 = b' := by
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have h1 := height w.1.col (plc r α c t) Z g
    have h2 := (abs_le.1 gg).2
    have h3 := S.other.1
    rcases hF.2 b' (D.lead' t).1 (plc r α c t l', if l' = p then a else w.1.col l') (Finset.mem_image.2 ⟨l', Finset.mem_univ _, rfl⟩) (D.lead' t).2 with h | h | h | ⟨-, h | h⟩
    · exact h.2.1
    · exact congrArg Prod.fst h
    · exact h.1
    · rcases h with h | ⟨q, -, -, -, ⟨s, s0, s1, -, h4⟩, -⟩
      · exact congrArg Prod.fst h
      · exfalso
        have h5 : (sigOf w.1.n (palette w.1.col) b' Z q).2 - Z = - (Real.sin (ang w.1.n (palette w.1.col).card b' q.1.1 (rk (palette w.1.col) q.2)) / 3) := by
          show Z - Real.sin (ang w.1.n (palette w.1.col).card b' q.1.1 (rk (palette w.1.col) q.2)) / 3 - Z = _
          ring
        have h4 : (plc r α c t l').2 - Z = _ := h4
        rw [h5] at h4
        have h6 := Real.sin_le_one (ang w.1.n (palette w.1.col).card b' q.1.1 (rk (palette w.1.col) q.2))
        nlinarith [mul_nonneg s0 (sub_nonneg.2 h6)]
    · exact h.2.1
  have R : Reads r α c t Z := .inr ⟨β, p, a, hp, hl, ha, hF⟩
  obtain ⟨-, hc⟩ := hue_of_reads D n8 hu home home' R (fun j hj => spot_of S home home' R no hj) hg gH gg
  obtain ⟨f, f', hf, hf', hne⟩ := hu
  exact hne ((hc f hf (gap_final D hp hF hf)).trans (hc f' hf' (gap_final D hp hF hf')).symm)

/-- **A good view of a leader, if nobody is halfway**: it is a service on `H`, `l` is still at `(b, H)`, and the new target is not above `H`. -/
theorem Served.good (S : Served r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (no : ¬ Halfway r α c b b' l l' H t)
    (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p) : (plc r α c t l).2 = H ∧ (tgt r α c (t + 1) p).2 ≤ H := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z S.place.1).trans (offs_base D.b0).symm)
  obtain ⟨g, -, hg, og, tg⟩ := half_two D n8 hu tm l
  have gH := (S.rest D hg og tg).1
  obtain ⟨q, hq, -, Ξ, hI | hF⟩ := hS
  swap
  · exact (S.no_final D n8 hu no z z' hp hl hq hF).elim
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) home).1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have hrow : rowOf w.1.col Ξ g ≤ Ξ := by unfold rowOf row; linarith
  have le : H ≤ Ξ := by rcases (Sv.foll g (D.inner t hg).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
  have := S.place.2
  have eΞ : Ξ = H := le_antisymm (by linarith) le
  refine ⟨top.trans eΞ, ?_⟩
  rw [← eΞ]
  exact (SevenLastMono.service_target tm D.even hp (D.look hl).2.2 hI fun ⟨a, ha, X, hX⟩ => S.no_final D n8 hu no z z' hp hl ha hX).2

/-- There is no homecoming. -/
theorem Served.no_home (S : Served r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  obtain rfl : H = H' := gH.symm.trans (hH.1 g (D.inner t hg))
  obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b l (D.lead t)
  obtain ⟨⟨h3, -⟩, h4⟩ := hH.2.1 b' l' (D.lead' t)
  have h5 := S.place.2
  have h6 := S.other.1
  obtain ⟨β, p, hp, hne⟩ := hH.2.2
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (offs_inj D.b0 ((le_antisymm (by linarith) h1).trans (offs_base D.b0).symm))
  · exact hne (offs_inj D.b0' ((le_antisymm (by linarith) h3).trans (offs_base D.b0').symm))

/-! ## 4. One event -/

/-- **One look of a follower, if nobody is halfway.** -/
theorem Served.look_foll (S : Served r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (no : ¬ Halfway r α c b b' l l' H t)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hi : Fo r α c i) (hl : r.Looks t i) : SevenLastHomeOutLess.Near r α c H (t + 1) i ∨ Sent r α c b' H (t + 1) i := by
  have D := O.duo
  obtain ⟨-, e1, hT⟩ := D.look hl
  have hi' := D.inner t hi
  have stay : tgt r α c (t + 1) i = plc r α c t i → SevenLastHomeOutLess.Near r α c H (t + 1) i ∨ Sent r α c b' H (t + 1) i := fun h => by
    unfold SevenLastHomeOutLess.Near Sent
    rw [e1, h]
    exact (S.foll i hi).imp (fun k => ⟨⟨k.1.1, k.1.1⟩, fun k' => ⟨(k.2 k').1, (k.2 k').1⟩⟩) fun k => ⟨k.1, le_rfl, k.2.2⟩
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, -, -, -, low⟩
  · exact stay h
  · -- both leaders are on their base columns
    have home := h b l (D.lead t)
    have home' := h b' l' (D.lead' t)
    by_cases hz : tgt r α c (t + 1) i = plc r α c t i
    · exact stay hz
    rcases SevenLastFalls.look_read tm D.even hi'.foll hT h with h | ⟨a, Z, V, γ, s, g0, g1, ez, hs, -⟩
    · exact absurd h hz
    have R : Reads r α c t Z := .inl ⟨i, a, ⟨hi', hl, hz⟩, V⟩
    obtain ⟨g, gi, hg, og, tg⟩ := half_two D n8 hu tm i
    have gH := (S.rest D hg og tg).1
    have sp := fun j hj => spot_of (j := j) S home home' R no hj
    obtain ⟨hr, hc⟩ := hue_of_reads D n8 hu home home' R sp hg gH (V.others g gi (D.inner t hg).foll).1
    have ntwo : ¬ Two r α c i := fun ⟨f, f', h1, h2, h3, h4, hne⟩ =>
      hne ((hc f h3 (V.others f h1 (D.inner t h3).foll).1).trans (hc f' h4 (V.others f' h2 (D.inner t h4).foll).1).symm)
    have own := V.own.1
    have hr' := hr
    unfold row at own hr'
    obtain ⟨o1, o2⟩ := abs_le.1 own
    have ha : a = w.1.col g := by
      have near : |(plc r α c t i).2 - H| ≤ 1 / 4 → a = w.1.col g := fun h' => by
        obtain ⟨h1, h2⟩ := abs_le.1 h'
        exact rk_close V.mem (mem_palette w.1.col g) (abs_lt.2 ⟨by linarith, by linarith⟩)
      rcases sp i hi with h' | ⟨h', -⟩ | ⟨m, h'⟩
      · exact near (by rw [h', sub_self, abs_zero]; norm_num)
      · exact near h'
      · exact absurd own (half_no (rk (palette w.1.col) a) (rk (palette w.1.col) (w.1.col g)) m (by linarith))
    rw [ha] at o1 o2
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    left
    refine ⟨⟨by rw [e1]; exact abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩, fun h' => (h'.elim (absurd · ntwo) fun h' => absurd hu h')⟩
    have e2 : (tgt r α c (t + 1) i).2 - H = ((plc r α c t i).2 - H) + γ * (s - ((plc r α c t i).2 - H)) := by rw [ez, ha, hr]; ring
    rw [e2]
    exact abs_le.2 (hull (by linarith) (by linarith) s1 s2 g0 g1)
  · -- a signal of the own leader
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd S.place.1 (not_le.2 sg)
    right
    unfold Sent
    rw [e1]
    rw [D.column t hi] at own
    rcases S.foll i hi with h | h
    · exact ⟨own, low, by linarith [(abs_le.1 h.1.1).2], fun h' => (h.2 (.inl h')).1.le⟩
    · exact ⟨own, low, h.2.2⟩

/-- **One event keeps `Served`, if nobody is halfway**; and once `l` is below `H`, it stays below. -/
theorem Served.next (S : Served r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (no : ¬ Halfway r α c b b' l l' H t)
    (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g) :
    Served r α c b b' l l' H (t + 1) ∧ ((plc r α c t l).2 < H → (plc r α c (t + 1) l).2 < H) := by
  have D := O.duo
  have hH := S.no_home D hg (S.rest D hg og tg).1
  have foll : ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H (t + 1) j ∨ Sent r α c b' H (t + 1) j := fun j hj => by
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
    · have e1' : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
      unfold SevenLastHomeOutLess.Near Sent
      rw [e2, e1']
      rcases S.foll j hj with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3, h4⟩
      · left
        refine ⟨⟨?_, h2⟩, fun h => ?_⟩
        · obtain ⟨a1, a2⟩ := abs_le.1 h1
          obtain ⟨a3, a4⟩ := abs_le.1 h2
          have := hull a1 a2 a3 a4 b0 b1
          rw [show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) - H = ((plc r α c t j).2 - H) + β * (((tgt r α c t j).2 - H) - ((plc r α c t j).2 - H)) by ring]
          exact abs_le.2 this
        · obtain ⟨h4, h5⟩ := h3 h
          rw [h4, h5]; exact ⟨by ring, rfl⟩
      · right
        have k1 := mul_nonneg b0 (sub_nonneg.2 h2)
        have k2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)
        exact ⟨h1, by linarith, by linarith, fun h => by linarith [h4 h]⟩
    · exact S.look_foll O ht n8 hu no hH hj hl
  have lead : (0 ≤ offs b (plc r α c (t + 1) l).1 ∧ (plc r α c (t + 1) l).2 ≤ H) ∧ (0 ≤ offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 < H) ∧
      ((plc r α c t l).2 < H → (plc r α c (t + 1) l).2 < H) := by
    obtain ⟨p1, p2⟩ := S.place
    obtain ⟨a1, a2⟩ := S.aim
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have k1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
      have k2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
      refine ⟨⟨?_, ?_⟩, by rw [e2]; exact ⟨a1, a2⟩, fun h => ?_⟩
      · rw [k1]; nlinarith [mul_nonneg b0 a1, mul_nonneg (sub_nonneg.2 b1) p1]
      · rw [k2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 a2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p2)]
      · rw [k2]; exact SevenLastBadInside.mix_lt b0 b1 h a2
    · rw [e0] at a2
      have ng : ¬ Snd w.1.col (plc r α c t) l := fun hS => a2.ne (S.good D n8 hu no (D.lead t) hl hS).1
      obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, ng⟩
      rw [e1]
      exact ⟨⟨p1, p2⟩, ⟨(le_min (by norm_num) p1).trans m1, m2.trans_lt a2⟩, id⟩
  have other : (plc r α c (t + 1) l').2 ≤ H ∧ (tgt r α c (t + 1) l').2 ≤ H := by
    obtain ⟨p1, p2⟩ := S.other
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have k2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
      rw [e2, k2]
      exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)], p2⟩
    · rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · exact ⟨p1, (S.good D n8 hu no (D.lead' t) hl hS).2⟩
      · exact ⟨p1, (D.bad_mono hl ⟨hH, hS⟩).2.trans p1⟩
  exact ⟨⟨foll, lead.1, lead.2.1, other⟩, lead.2.2⟩

/-! ## 5. From the false start to the end -/

/-- The epochs of `Served.ends`. -/
@[irreducible] def servedEpochs (J N : ℕ) : ℕ := 1 + (J + (N + 2 + 1) + 1)

/-- **From `Served` the start is over in time, or some follower is halfway.** -/
theorem Served.ends (S : Served r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g) (hE : r.EpochsBetween (servedEpochs J N) t T) : ∃ u, t ≤ u ∧ u ≤ T ∧ Halfway r α c b b' l l' H u := by
  have D := O.duo
  by_contra no
  push Not at no
  unfold servedEpochs at hE
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  have h2 := epochs_le hE
  have run : ∀ τ, t ≤ τ → τ ≤ T → Served r α c b b' l l' H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => ((ih (by omega)).next O (by omega) n8 hu (no τ hτ (by omega)) hg og tg).1
  obtain ⟨u, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E₁ l
  have low : ∀ τ, u ≤ τ → τ ≤ T → (plc r α c τ l).2 < H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact S.aim.2
    | succ τ hτ ih => exact fun h => ((run τ (by omega) (by omega)).next O (by omega) n8 hu (no τ (by omega) (by omega)) hg og tg).2 (ih (by omega))
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := u) O hB hN hJ hg (fun τ a1 a2 => (run τ (by omega) a2).no_home D hg ((run τ (by omega) a2).rest D hg og tg).1)
    (fun τ a1 a2 hl hS => (low τ a1 a2).ne ((run τ (by omega) a2).good D n8 hu (no τ (by omega) a2) (D.lead' τ) hl hS).1)
    (fun τ a1 a2 => (run τ (by omega) a2).rest D hg og tg) (epochs_earlier (by omega) hE)

/-- **The state at a false start**: `l'` has a good view while `l` falls from `(b, H)`.  Then `Served` holds. -/
theorem served_of (S : Falls r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hx : (plc r α c t l).1 = (tgt r α c t l).1) (hl : r.Looks t l')
    (hS : Snd w.1.col (plc r α c t) l') : FalseStart r α c b b' l l' H t ∧ tgt r α c t l' = (b', H) ∧ Served r α c b b' l l' H t := by
  obtain ⟨-, F⟩ := S.false_start D n8 hx hl hS
  obtain ⟨-, -, h1, h2, h3, h4⟩ := id F
  have h5 := (D.look hl).1.trans h2
  refine ⟨F, h5, fun j hj => .inl (S.foll j hj), ?_, ⟨by rw [h3, offs_base D.b0], h4⟩, by rw [h5, h2]; exact ⟨le_rfl, le_rfl⟩⟩
  rw [h1]; exact ⟨(offs_base D.b0).ge, le_rfl⟩

/-- **From a leader that falls on its base column to the first false start.** -/
theorem falls_served (S : Falls r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hx : (plc r α c t l).1 = (tgt r α c t l).1) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) :
    ∃ τ, t ≤ τ ∧ τ ≤ T ∧ FalseStart r α c b b' l l' H τ ∧ tgt r α c τ l' = (b', H) ∧ Served r α c b b' l l' H τ := by
  have D := O.duo
  obtain ⟨-, τ₁, a1, a2, a3⟩ := S.ends O n8 hB hN hJ hx hE
  have ex : ∃ τ, t ≤ τ ∧ r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l' := ⟨τ₁, a1, a3.1⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Nat.find ex := ⟨_, rfl⟩
  obtain ⟨b1, b2, b3⟩ : t ≤ τ ∧ r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l' := hτ ▸ Nat.find_spec ex
  have ττ : τ ≤ τ₁ := hτ ▸ Nat.find_min' ex ⟨a1, a3.1⟩
  have run : ∀ v, t ≤ v → v ≤ τ → Falls r α c b b' l l' H v ∧ (Under b H (plc r α c v l) ∨ ((plc r α c v l).1 = (plc r α c t l).1 ∧ (tgt r α c v l).1 = (plc r α c t l).1)) := by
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
  · exact ⟨τ, b1, ττ.trans a2, served_of S' D n8 (h3.trans h4.symm) b2 b3⟩

/-- The epochs of `drop_or_halfway`. -/
@[irreducible] def falseEpochs (J N : ℕ) : ℕ := (1 + (J + (N + 2 + 1) + 1)) + servedEpochs J N

/-- **`Drop` with two colours or more: over in time, or some follower is halfway** at some time after a false start. -/
theorem drop_or_halfway (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hD : Drop r α c b l H s) (hE : r.EpochsBetween (falseEpochs J N) s T) :
    ∃ τ u, (s ≤ τ ∧ τ ≤ u ∧ u ≤ T) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H u := by
  have D := O.duo
  unfold falseEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (1 + (J + (N + 2 + 1) + 1)) hE
  have sT := epochs_le hE
  have h1 := epochs_le hE₂
  obtain ⟨hH, rest, hl, h2, h3⟩ := hD
  obtain ⟨g₀, hg₀⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  have o : 0 ≤ offs b' (tgt r α c s l').1 := by
    rcases SevenLastHomeOutBack.kinds_home O sT hH with k | ⟨k1, k2⟩ | ⟨k, -⟩
    · exact k.1.1.1
    · exact k2.1.le
    · obtain ⟨β, p, hp, hne⟩ := hH.2.2
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (by rw [hl]) hne
      · exact absurd (by rw [k]) hne
  have F : Falls r α c b b' l l' H s := SevenLastHomeOutLess.falls_of D hH (fun j hj => rest j (D.inner s hj)) (by rw [hl, h2]) (by rw [hl]; exact h3) o (.inl hu)
  obtain ⟨τ, t1, t2, t3, -, t4⟩ := falls_served F ⟨D, O.frame, fun v hv => O.opn v (hv.trans h1)⟩ n8 hB hN hJ (by rw [hl, h2]) hE₁
  obtain ⟨-, -, p1, p2, -, -⟩ := id t3
  have tm := SevenLastMono.team_in D (t := τ) (by rw [p1, offs_base D.b0]) (by rw [p2, offs_base D.b0'])
  obtain ⟨g, -, hg, og, tg⟩ := half_two D n8 hu tm l
  obtain ⟨u, u1, u2, u3⟩ := t4.ends O n8 hu hB hN hJ hg og tg (epochs_earlier t2 hE₂)
  exact ⟨τ, u, ⟨t1, u1, u2⟩, t3, u3⟩

/-! ## 6. What `Halfway` says about the colours -/

/-- **Who is halfway has one colour in the half of `l`**: but for one robot, all followers of this half have the same colour. -/
theorem Halfway.one (h : Halfway r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) :
    ∃ i, ∀ f f', f ≠ i → f' ≠ i → Fo r α c f → Fo r α c f' → Own b (plc r α c 0 f).1 → Own b (plc r α c 0 f').1 → w.1.col f = w.1.col f' := by
  have near : ∀ {f}, Fo r α c f → Own b (plc r α c 0 f).1 → SevenLastHomeOutLess.Near r α c H t f := fun {f} hf of => (h.serv.foll f hf).resolve_right fun k =>
    D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf⟩ of k.1)
  have key : ∀ {Z f f'}, |gap w.1.col (plc r α c t) Z f| ≤ 1 / 4 → |gap w.1.col (plc r α c t) Z f'| ≤ 1 / 4 → Fo r α c f → Fo r α c f' → Own b (plc r α c 0 f).1 →
      Own b (plc r α c 0 f').1 → w.1.col f = w.1.col f' := fun {Z f f'} g1 g2 h1 h2 h3 h4 => by
    by_contra hc
    refine hc (one_hue g1 g2 ?_)
    rcases SevenLastHomeOutLess.one_two D n8 h1 h2 hc with k | k
    · rw [((near h1 h3).2 (.inl k)).1, abs_sub_comm]; exact (near h2 h4).1.1
    · rw [((near h2 h4).2 (.inl k)).1]; exact (near h1 h3).1.1
  obtain ⟨Z, ⟨i, a, -, V⟩ | ⟨β, p, a, hp, -, -, hF⟩⟩ := h.read
  · exact ⟨i, fun f f' f1 f2 h1 h2 => key (V.others f f1 (D.inner t h1).foll).1 (V.others f' f2 (D.inner t h2).foll).1 h1 h2⟩
  · exact ⟨l, fun f f' _ _ h1 h2 => key (gap_final D hp hF h1) (gap_final D hp hF h2) h1 h2⟩

/-- **The half of `l` is mixed**: whichever robot is left out, two of its followers have different colours. -/
def Mixed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) : Prop :=
  ∀ i, ∃ f f', f ≠ i ∧ f' ≠ i ∧ (Fo r α c f ∧ Own b (plc r α c 0 f).1) ∧ (Fo r α c f' ∧ Own b (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f'

/-- **`Drop` is over in time if the half of `l` is mixed**, whatever follows. -/
theorem mixed_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hM : Mixed r α c b) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hD : Drop r α c b l H s) (hE : r.EpochsBetween (falseEpochs J N) s T) : False := by
  obtain ⟨f, f', -, -, ⟨h1, -⟩, ⟨h2, -⟩, hc⟩ := hM l
  obtain ⟨τ, u, -, -, h⟩ := drop_or_halfway O n8 ⟨f, f', h1, h2, hc⟩ hB hN hJ hD hE
  obtain ⟨i, hi⟩ := h.one O.duo n8
  obtain ⟨f, f', a1, a2, ⟨a3, a4⟩, ⟨a5, a6⟩, hc⟩ := hM i
  exact hc (hi f f' a1 a2 a3 a5 a4 a6)

/-! ## 7. The residual -/

/-- **`Falsely` up to `T₁`: over in time, or some follower is halfway** at some `u`, and the half of `l` is not mixed. -/
theorem falsely_or_halfway (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : Falsely r α c b b' l l' σ T₁) (hE : r.EpochsBetween (falseEpochs J N) σ T) : ¬ Mixed r α c b ∧ ∃ H u, σ ≤ u ∧ u ≤ T ∧ Halfway r α c b b' l l' H u := by
  obtain ⟨H, h1, hu, -⟩ := h
  refine ⟨fun hM => mixed_ends O n8 hM hB hN hJ h1 hE, ?_⟩
  obtain ⟨τ, u, ⟨a1, a2, a3⟩, -, h⟩ := drop_or_halfway O n8 hu hB hN hJ h1 hE
  exact ⟨H, u, a1.trans a2, a3, h⟩

/-- **What is left of `OutCalled`**: `OutCalled` itself; a last signal lifts a follower at some `u`; and after it `l'` is `Called` at `σ`, its first look at a homecoming since `t`; or some follower is `Halfway` at `σ`. -/
structure OutHalf (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  called : OutCalled r α c b b' l l' X t T
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, SevenLastHomeOutBack.Called r α c b b' l l' H σ) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      ¬ Mixed r α c b ∧ ∃ H, Halfway r α c b b' l l' H σ)

/-- `OutCalled` up to `T₁`, and some more epochs: over in time or `OutHalf`. -/
theorem half_of_called (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : OutCalled r α c b b' l l' X t T₁) (hE : r.EpochsBetween (falseEpochs J N) T₁ T) : OutHalf r α c b b' l l' X t T := by
  have TT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, hu, h4 | h4⟩ := h.back
  · exact ⟨⟨h.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩
  · obtain ⟨hM, H, v, v1, v2, v3⟩ := falsely_or_halfway O n8 hB hN hJ h4 (epochs_earlier h3 hE)
    obtain ⟨H₀, a1, a2, τ, a3, a4, a5⟩ := h4
    exact ⟨⟨h.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inr ⟨H₀, a1, a2, τ, a3, a4.trans TT, a5⟩⟩, u, v, ⟨h1, h2.trans_le v1, v2⟩, hu, .inr ⟨hM, H, v3⟩⟩

/-- The epochs of `over_or_outHalf`. -/
@[irreducible] def halfEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + falseEpochs J N

/-- **`OutLeft` at the first last step: over in time or `OutHalf`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outHalf (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (halfEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutHalf r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  unfold halfEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_outCalled D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (half_of_called ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutHalf`, or `InLess` as it is. -/
def HomeHalf (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutHalf r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeHalf` for one of the leaders. -/
theorem over_or_homeHalf (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (halfEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeHalf r α c b b' l l' t T ∨ HomeHalf r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold halfEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, .inl (half_of_called O n8 hB hN hJ h hE₂)⟩)
  · exact .inr (.inl ⟨X, R, .inr h⟩)
  · exact .inr (.inr ⟨X, R, .inl (half_of_called O.symm n8 hB.symm hN hJ h hE₂)⟩)
  · exact .inr (.inr ⟨X, R, .inr h⟩)

end time
end SevenLastHomeOutFalse
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
