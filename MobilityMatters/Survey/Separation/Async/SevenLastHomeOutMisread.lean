module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutNone

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: case (c) of `OldFoll` with a foreign reading

Hub task 7881, after 7863 (`SevenLastHomeOutNone.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: for `n ≥ 10` case (c) is excluded unless the look at the first last step itself is a foreign reading of one named follower;
what is left is a condition on the state at that step.

The first last step is at `t`: both leaders are exactly on their base columns, and `l'` has its target outside.  At `σ` there is a homecoming on `H`, and `l'` looked at none between `t` and `σ`.  **Case (c)** (`CaseC`): at `σ` no follower has its target
on `H`.  In `SevenLastHomeOutNone.lean` this case needs a `Misread`: a follower gets a new target while its view also fits a colour that it does not have.  It was not said that the target comes from this reading.

## Results

1. **`misread_took`**: it does.  In every `Misread` the new target is the one of the foreign reading (`Took`), and the colour that is read is the colour of a leader; no other follower of this colour is closer to the base of this leader than the one that
   misreads.  That one is within `1/4` of the row of the colour that it reads, with its place and its target, and at least `3/4` from its own row.  The reason is **`views_one`**: one view fits one colour only.
2. **`not_three`**, whatever is read: no three followers that rest at one time all get new heights later, if they get them by last signals only.
3. **`CaseC.few`**: in case (c) at most two followers of the half of `l'` rest at `t`.  **`CaseC.few_all`**: at most two of the whole team, if `l` is never strictly inside from `t` on before `σ`.
4. **`CaseC.near`**: in case (c) the follower of the half of `l'` that is nearest to `b'` misreads **at `t` itself**, and is at most `1/3` above its row under the height of `l'` (`LowReads`); or `n = 8`, and this follower has an old target below its place
   at `t`, while the other two of its half rest (`OldNear`).  So **for `n ≥ 10` case (c) does not occur if the look at `t` is no `Misread`** (`CaseC.false_of_true`).
5. **The residual** (`over_or_outMisread`, and `over_or_homeMisread` for case B with both leaders home): over in time, or `OutMisread`: as `OutNone`, but with 1, 3 and 4 in case (c) (`NoneLeft`).  `OutMisread` is contained in `OutNone`.

## Why

* **Sides** (`Room`).  With both leaders home a follower of the half of `l'` is below the row that fits it only if the colour of this row is the one of `l'`, and above it only if it is the one of `l`; at most `1/4` in both cases.  In the other half the leaders
  change their parts.  So a follower that fits one colour under two heights `X`, `X'` gives `|X - X'| ≤ 1/4`, or `1/2` if both leaders have one colour.  A follower that fits a colour under `X` and another one under `X'` gives a difference of the two ranks up to an
  error of `1/2`, or `1/4` if both leaders have one colour.  Two ranks differ by `1` or more, so both together are impossible (`same_hue`).
* **Three followers** (`three_core`).  Let `h` be the last one of the three that is called for the first time, at `x`; before `x` the last calls of the other two are at `u < v`, first of `f`, then of `g`.  `h` rests, so it compares the readings at `u` and `v`, and `f`,
  which is still beside the row that it read, read its own colour.  Now `f` compares the readings at `u` and `x`, so `h` reads its own colour.  Then `h` compares the readings at `v` and `x`, so `g` read its own colour.  But a follower that reads its own
  colour and moves is the closest one of the colour of a leader to the base of this leader, and there are two leaders only.
* **Case (c).**  A follower that rests at `t` and is at `H` with its target elsewhere at `σ` was called in between.  In the half of `l'` this is by a last signal, because `l'` is not inside.  A half has three followers, four if `n ≥ 10`, and by `HalfKept` all but the nearest one rest
  at `t`, or the nearest one is low.  In the second case it is off its row by more than `1/4`, so it is the one that looks at `t`, with a foreign reading.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with a bound by `T` on the time in question.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low, `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Eight* is `n8 : 8 ≤ n`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t`
and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Case* is `C : CaseC` with `hT : σ ≤ T`; it contains that `l'` is home at `t`.
`hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeMisread`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeMisread` for one of the two leaders; `noneEpochs` |
| **`over_or_outMisread`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutMisread`; `noneEpochs` |
| `outMisread_of` | Open, Eight, Low, Rooted, `hE`, Home, Read, `h : OutNone` | PROVED: `OutMisread`; `outEpochs N` |
| `OutMisread.outNone` | Duo, `h : OutMisread` | PROVED: `OutNone` |
| **`CaseC.false_of_true`** | Case, Open, `n10 : 10 ≤ n`, Low, Rooted, `hE`, `home`, Read, `low` (`l'` is at `X - 3/4` or lower), `true_` (no `Misread` at `t`) | PROVED: contradiction; `outEpochs N` |
| **`CaseC.near`** | Case, Open, Eight, Low, Rooted, `hE`, `home`, Read, `low` | PROVED: `LowReads` or `OldNear`; `outEpochs N` |
| **`CaseC.few`** | Case, Open | PROVED: `FewRest`, over time |
| **`CaseC.few_all`** | Case, Open, `inn` (`l` is not strictly inside from `t` on before `σ`), `inj`, `fo` (three followers) | PROVED: one of the three does not rest at `t` |
| `CaseC.called`; `CaseC.place` | Case without `hT`, Duo; for the first one `hi` (a follower), `rest`, `only` | PROVED, over time |
| `LowReads.misread` | `h : LowReads`, Duo, Home | PROVED, one state |
| `kept_or_took` | Open, `h0` (`l'` is not inside), `hi`, `side` (the follower is in the half of `l'`, or `l` is not inside), `hl` (it looks) | PROVED, one look |
| **`not_three`** | Duo, `inj`, `fo` (three followers), `rest` (they rest at `t`), `only` (new heights by last signals only, before `σ`), `called` (each gets one) | PROVED: contradiction, over time |
| `three_core` | Duo, three different followers, `keep` (`h` keeps its height up to `x`), `tu`, `uv`, `F`, `G : Since`, `C : Took` | PROVED: contradiction |
| `first_call`; `rest_or_since` | Duo, `rest`, `only`; the first one also `called` | PROVED, over time |
| `Since.room` | `C : Since`, Duo, `hi`, `S : Sided` | PROVED |
| **`misread_took`** | Duo, `M : Misread` | PROVED, one look |
| **`views_one`** | Duo, two followers, `V`, `V' : Views` of the one at one time | PROVED, one state |
| `took_of` | Duo, `hi`, `home` (all leaders on their base columns), `hl`, `hz` (a new height) | PROVED, one look |
| `Took.leader`, `Took.close`, `Took.goal` | `C : Took`; the last two also Duo, `hi`; `Took.goal` also `S : Sided` | PROVED, one look |
| `room_own`, `room_other`, `Sided.towards`, `Sided.pair`, `sided_ex`, `tgt_col` | as stated | PROVED, one state |
| `same_hue`, `Room.way`, `Room.near`, `Room.zero` | as stated | PROVED, numbers |
| `Room`, `Took`, `Sided`, `Since`, `Only`, `CaseC`, `FewRest`, `NearOne`, `LowReads`, `OldNear`, `NoneLeft`, `OutMisread`, `HomeMisread` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  `kept_or_took` follows the proof of `SevenLastHomeOutNone.kind`; that accepted file is not changed.

**Not covered here.**

* **Case (c) with `LowReads`**: the nearest follower of the half of `l'` misreads at `t` itself.  It is neither excluded nor is a run with it given.  At most two followers of this half rest at `t` then, so at least `n/2 - 3` of them have old targets; whether a run
  reaches such a state at a first last step is not known.
* **Case (c) with `OldNear`**, `n = 8` only: neither excluded nor is a run with it given.
* **The height of the leader that is back** (item 3 of the task): from the `Back` of case (c) on nothing is proved, as in `SevenLastHomeOutFoll.lean`; the height need not be `H`, nothing is said about the other leader but that it is not outside, and nothing is shown to be over in time.
* **`Meets`**, cases (a) and (b) with a follower that rests on `H`: taken over as it is; it is its own task.
* **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; taken over as they are, each is its own task.
* **`OldLead`** (an old target of `l`, all followers at rest) and **`Falsely`** are taken over as they are.
* `OutMisread` is contained in `OutNone`; that it is strictly smaller is not proved.  Whether `OutMisread` occurs at a first last step is not known.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeMisread` is stated for one only.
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

namespace SevenLastHomeOutMisread

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (offs_base)
open SevenLooseBreak (Low Opn)
open SevenLastFalls (Views rk_close)

/-! ## 1. Two readings in numbers -/

section numbers

variable {n m : ℕ} {col : Fin n → Fin m} {p q p' q' a c c' : Fin m} {d d' β y z X X' : ℝ}

/-- **The place of a follower beside the row of the colour `a`**: at most `1/4` off, below only if `a` is the colour `p`, above only if it is the colour `q`.
For a follower of the half of `b'`, `p` is the colour of `l'` and `q` the one of `l`. -/
def Room (p q a : Fin m) (d : ℝ) : Prop := (-(1 / 4) ≤ d ∧ d ≤ 1 / 4) ∧ (d < 0 → a = p) ∧ (0 < d → a = q)

theorem Room.way (h : Room p q a d) (h' : Room p q a d') (b0 : 0 ≤ β) (b1 : β ≤ 1) : Room p q a (d + β * (d' - d)) := by
  refine ⟨⟨SevenLastSixBelow.way_ge h.1.1 h'.1.1 b0 b1, SevenLastTwoOld.way_le h.1.2 h'.1.2 b0 b1⟩, fun hn => ?_, fun hp => ?_⟩
  · by_contra ha
    exact absurd hn (not_lt.2 (SevenLastSixBelow.way_ge (not_lt.1 fun h1 => ha (h.2.1 h1)) (not_lt.1 fun h1 => ha (h'.2.1 h1)) b0 b1))
  · by_contra ha
    exact absurd hp (not_lt.2 (SevenLastTwoOld.way_le (not_lt.1 fun h1 => ha (h.2.2 h1)) (not_lt.1 fun h1 => ha (h'.2.2 h1)) b0 b1))

/-- If the leaders have two colours, two places in one `Room` are at most `1/4` apart. -/
theorem Room.near (h : Room p q a d) (h' : Room p q a d') (ne : p ≠ q) : |d - d'| ≤ 1 / 4 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h'
  rw [abs_le]
  by_cases ha : a = p
  · have e1 : d ≤ 0 := not_lt.1 fun h => ne (ha.symm.trans (h4 h))
    have e2 : d' ≤ 0 := not_lt.1 fun h => ne (ha.symm.trans (k4 h))
    constructor <;> linarith
  · have e1 : 0 ≤ d := not_lt.1 fun h => ha (h3 h)
    have e2 : 0 ≤ d' := not_lt.1 fun h => ha (k3 h)
    constructor <;> linarith

/-- Off both colours of the leaders a follower is exactly on the row. -/
theorem Room.zero (h : Room p q a d) (hp : a ≠ p) (hq : a ≠ q) : d = 0 :=
  le_antisymm (not_lt.1 fun h1 => hq (h.2.2 h1)) (not_lt.1 fun h1 => hp (h.2.1 h1))

/-- **One follower that fits one colour `a` under both `X` and `X'`, and one that fits `c` under `X` and `c'` under `X'`**: then `c = c'`.  The first gives `|X - X'| ≤ 1/4`, or `1/2` if the
leaders have one colour; the second one a difference of the ranks up to `1/2`, or `1/4`. -/
theorem same_hue (hc : c ∈ palette col) (hc' : c' ∈ palette col) (sides : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p')) (h : Room p q a (y - row X (rk (palette col) a))) (h' : Room p q a (y - row X' (rk (palette col) a)))
    (k : Room p' q' c (z - row X (rk (palette col) c))) (k' : Room p' q' c' (z - row X' (rk (palette col) c'))) : c = c' := by
  by_contra ne
  refine ne (rk_close hc hc' ?_)
  have e : (rk (palette col) c : ℝ) - rk (palette col) c' = (z - row X (rk (palette col) c)) - (z - row X' (rk (palette col) c')) - ((y - row X (rk (palette col) a)) - (y - row X' (rk (palette col) a))) := by
    unfold row; ring
  rw [e]
  by_cases pq : p = q
  · have pq' : p' = q' := sides.elim (fun h => h.1.symm.trans (pq.trans h.2)) fun h => h.2.symm.trans (pq.symm.trans h.1)
    subst pq'
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    obtain ⟨⟨h3, h4⟩, -⟩ := h'
    obtain ⟨⟨k1, k2⟩, -⟩ := id k
    obtain ⟨⟨k3, k4⟩, -⟩ := id k'
    by_cases cp : c = p'
    · have := k'.zero (fun h => ne (cp.trans h.symm)) fun h => ne (cp.trans h.symm)
      rw [abs_lt]; constructor <;> linarith
    · have := k.zero cp cp
      rw [abs_lt]; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := abs_le.1 (h.near h' pq)
    obtain ⟨⟨k1, k2⟩, -⟩ := k
    obtain ⟨⟨k3, k4⟩, -⟩ := k'
    rw [abs_lt]; constructor <;> linarith

end numbers

/-! ## 2. One call of a follower, with its target -/

section time

open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled (apart ends_of)
open SevenLastHomeOutNone (Close close_one Calm still_or_out Misread)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastOutsideOld (RestRooted)
open SevenLooseInner (LastStep)
open SevenLooseHalves (Nearest FitAt KeptAt)
open SevenSeenService (halfOf mem_half below)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i j k f g h ν : Fin w.1.n}
  {s t u v x σ T N J τ : ℕ} {H B X X' Y : ℝ} {a a' p q p' q' : Fin w.1.m}

/-- **A last signal that is obeyed, with its reading**: at `v` the follower `i` looks with all leaders exactly on their base columns and gets a target at a new height; it takes `a` for its own colour, reads `X`, and **the target is on the
way to the row of `a` under `X`**, or to `1/4` below or above this row, and this only as the closest one of the colour `a` of a leader. -/
structure Took (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (v : ℕ) (a : Fin w.1.m) (X : ℝ) : Prop where
  look : r.Looks v i
  new : (tgt r α c (v + 1) i).2 ≠ (plc r α c v i).2
  home : ∀ β p, Leads (plc r α c v) β p → (plc r α c v p).1 = β
  views : Views w.1.col (plc r α c v) i a X
  aim : ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (v + 1) i).2 = (plc r α c v i).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c v i).2) ∧
    ((s = -(1 / 4) ∧ ∃ β p, Leads (plc r α c v) β p ∧ w.1.col p = a ∧ Own β (plc r α c v i).1 ∧ SevenLastDown.Closest (plc r α c v) w.1.col a i β) ∨
      (s = 1 / 4 ∧ ∃ β p, Leads (plc r α c v) β p ∧ w.1.col p = a ∧ ¬ Own β (plc r α c v i).1 ∧ SevenLastDown.Closest (plc r α c v) w.1.col a i β) ∨ s = 0)

/-- **The sides of a follower**: `p` is the colour of the leader of its half, `q` the colour of the other leader. -/
def Sided (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (p q : Fin w.1.m) : Prop :=
  (Own b' (plc r α c 0 i).1 ∧ p = w.1.col l' ∧ q = w.1.col l) ∨ (Own b (plc r α c 0 i).1 ∧ p = w.1.col l ∧ q = w.1.col l')

theorem sided_ex (D : Duo r α c e b b' l l') (i : Fin w.1.n) : ∃ p q, Sided r α c b b' l l' i p q := by
  have h1 : b' = -b := by rcases ends_of D with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  rcases le_total 0 ((plc r α c 0 i).1 * b) with h | h
  · exact ⟨_, _, .inr ⟨h, rfl, rfl⟩⟩
  · exact ⟨_, _, .inl ⟨by (unfold Own; rw [h1]; linarith), rfl, rfl⟩⟩

theorem Sided.pair (S : Sided r α c b b' l l' i p q) (S' : Sided r α c b b' l l' j p' q') : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  rcases S with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rcases S' with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]

/-- **The side of a call**: if `i` is off a row towards the leader `f` at `β`, the colour of `f` is the one that `Room` asks for. -/
theorem Sided.towards (S : Sided r α c b b' l l' i p q) (D : Duo r α c e b b' l l') (hi : Fo r α c i) {β d : ℝ} (hf : Leads (plc r α c v) β f) (hc : w.1.col f = a)
    (ht : Towards (plc r α c v) β i d) : (d < 0 → a = p) ∧ (0 < d → a = q) := by
  have on : OnCol w.1.n (plc r α c 0 i).1 := ⟨e i, (e i).isLt, Settle.inner_at D.n5 (D.cells 0) hi⟩
  unfold Towards at ht
  rw [D.column v hi] at ht
  have uniq : ∀ {β' : ℝ}, Base w.1.n β' → Own β' (plc r α c 0 i).1 → Own β (plc r α c 0 i).1 → β = β' := fun h1 h2 h3 => own_unique hf.1 h1 on h3 h2
  rcases S with ⟨o, rfl, rfl⟩ | ⟨o, rfl, rfl⟩ <;> rcases D.third hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd (uniq (D.lead' 0).1 o h2) D.ne
  · exact ⟨fun h => absurd h (not_lt.2 h1.le), fun _ => hc.symm⟩
  · exact ⟨fun _ => hc.symm, fun h => absurd h (not_lt.2 h1.le)⟩
  · exact absurd o h2
  · exact ⟨fun _ => hc.symm, fun h => absurd h (not_lt.2 h1.le)⟩
  · exact absurd o h2
  · exact absurd (uniq (D.lead 0).1 o h2) D.ne.symm
  · exact ⟨fun h => absurd h (not_lt.2 h1.le), fun _ => hc.symm⟩

/-- The follower that reads is in the `Room` of the colour that it takes for its own. -/
theorem room_own (D : Duo r α c e b b' l l') (V : Views w.1.col (plc r α c v) i a X) (hi : Fo r α c i) (S : Sided r α c b b' l l' i p q) :
    Room p q a ((plc r α c v i).2 - row X (rk (palette w.1.col) a)) := by
  refine ⟨abs_le.1 V.own.1, fun h => ?_, fun h => ?_⟩
  · obtain ⟨β, f, hf, hc, ht, -⟩ := V.own.2 h.ne
    exact (S.towards D hi hf hc ht).1 h
  · obtain ⟨β, f, hf, hc, ht, -⟩ := V.own.2 h.ne'
    exact (S.towards D hi hf hc ht).2 h

/-- Every other follower is in the `Room` of its true colour. -/
theorem room_other (D : Duo r α c e b b' l l') (V : Views w.1.col (plc r α c v) i a X) (hj : Fo r α c j) (ji : j ≠ i) (S : Sided r α c b b' l l' j p q) :
    Room p q (w.1.col j) ((plc r α c v j).2 - row X (rk (palette w.1.col) (w.1.col j))) := by
  obtain ⟨h1, h2⟩ := V.others j ji (D.inner v hj).foll
  refine ⟨abs_le.1 h1, fun h => ?_, fun h => ?_⟩
  · obtain ⟨β, f, hf, hc, ht, -⟩ := h2 h.ne
    exact (S.towards D hj hf hc ht).1 h
  · obtain ⟨β, f, hf, hc, ht, -⟩ := h2 h.ne'
    exact (S.towards D hj hf hc ht).2 h

/-- The target of a last signal is in the `Room` too. -/
theorem Took.goal (C : Took r α c i v a X) (D : Duo r α c e b b' l l') (hi : Fo r α c i) (S : Sided r α c b b' l l' i p q) :
    Room p q a ((tgt r α c (v + 1) i).2 - row X (rk (palette w.1.col) a)) := by
  obtain ⟨β, s, b0, b1, hz, hs⟩ := C.aim
  have hR : Room p q a s := by
    rcases hs with ⟨rfl, β', f, hf, hc, ho, -⟩ | ⟨rfl, β', f, hf, hc, ho, -⟩ | rfl
    · have := S.towards (d := -(1 / 4)) D hi hf hc (.inl ⟨by norm_num, ho⟩)
      exact ⟨by norm_num, this⟩
    · have := S.towards (d := 1 / 4) D hi hf hc (.inr ⟨by norm_num, ho⟩)
      exact ⟨by norm_num, this⟩
    · exact ⟨by norm_num, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  have := (room_own D C.views hi S).way hR b0 b1
  convert this using 1
  rw [hz]; ring

/-- **The colour that is read is the colour of a leader**, and no other follower of this colour is closer to the base of this leader. -/
theorem Took.leader (C : Took r α c i v a X) : ∃ β p, Leads (plc r α c v) β p ∧ w.1.col p = a ∧ SevenLastDown.Closest (plc r α c v) w.1.col a i β := by
  obtain ⟨β, s, b0, b1, hz, hs⟩ := C.aim
  rcases hs with ⟨-, β', f, hf, hc, -, h⟩ | ⟨-, β', f, hf, hc, -, h⟩ | rfl
  · exact ⟨β', f, hf, hc, h⟩
  · exact ⟨β', f, hf, hc, h⟩
  · by_cases h : (plc r α c v i).2 - row X (rk (palette w.1.col) a) = 0
    · exact absurd (by rw [hz, sub_eq_zero.1 h]; ring) C.new
    · obtain ⟨β', f, hf, hc, -, h⟩ := C.views.own.2 h
      exact ⟨β', f, hf, hc, h⟩

/-- A follower that reads its own colour is one of the two closest followers. -/
theorem Took.close (C : Took r α c i v (w.1.col i) X) (D : Duo r α c e b b' l l') (hi : Fo r α c i) :
    (w.1.col l = w.1.col i ∧ Close r α c (w.1.col i) b i) ∨ (w.1.col l' = w.1.col i ∧ Close r α c (w.1.col i) b' i) := by
  obtain ⟨β, f, hf, hc, h⟩ := C.leader
  have cl : Close r α c (w.1.col i) β i := fun j ji hj hcj => by
    have := h j ji (D.inner v hj).foll hcj
    rwa [D.column v hi, D.column v hj] at this
  rcases D.third hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨hc, cl⟩
  · exact .inr ⟨hc, cl⟩

/-- **One view fits one colour only**: beside another follower `j`, a follower cannot fit two colours at one time, whatever heights are read. -/
theorem views_one (D : Duo r α c e b b' l l') (hi : Fo r α c i) (hj : Fo r α c j) (ji : j ≠ i) (V : Views w.1.col (plc r α c v) i a X) (V' : Views w.1.col (plc r α c v) i a' X') : a = a' := by
  obtain ⟨p, q, S⟩ := sided_ex D i
  obtain ⟨p', q', S'⟩ := sided_ex D j
  exact same_hue V.mem V'.mem (S'.pair S) (room_other D V hj ji S') (room_other D V' hj ji S') (room_own D V hi S) (room_own D V' hi S)

/-- The target of a follower is on its column. -/
theorem tgt_col (D : Duo r α c e b b' l l') (hi : Fo r α c i) (u v : ℕ) : (tgt r α c u i).1 = (plc r α c v i).1 := by
  have h1 : Settle.Cells (tgt r α c u) e := fun j => ((D.stay u).2 j).2
  exact (Settle.inner_at D.n5 h1 (Settle.same_inner D.n5 (D.cells 0) h1 hi)).trans (Settle.inner_at D.n5 (D.cells v) (D.inner v hi)).symm

/-- A follower that gets a new target with both leaders home: `Took`. -/
theorem took_of (D : Duo r α c e b b' l l') (hi : Fo r α c i) (home : ∀ β p, Leads (plc r α c v) β p → (plc r α c v p).1 = β) (hl : r.Looks v i)
    (hz : (tgt r α c (v + 1) i).2 ≠ (plc r α c v i).2) : ∃ a X, Took r α c i v a X := by
  have hin : ∀ β p, Leads (plc r α c v) β p → offs β (plc r α c v p).1 ≤ 0 := fun β p hp => by
    rw [home β p hp, offs_base (SevenRowGroups.ne_zero D.n5 D.even hp.1)]
  rcases SevenLastHomeOutNone.look_why_set (SevenLoosePending.team_le D hin) D.even (D.inner v hi).foll (D.look hl).2.2 home with h | ⟨a, X, V, β, s, b0, b1, h1, h2⟩
  · exact absurd (by rw [h]) hz
  refine ⟨a, X, hl, hz, home, V, β, s, b0, b1, h1, ?_⟩
  rcases h2 with ⟨h, ⟨β', f, hf, hc, ho, -, hcl⟩, -⟩ | ⟨⟨h, h3⟩, -⟩ | ⟨h, -⟩
  · exact .inl ⟨h, β', f, hf, hc, ho, hcl⟩
  · exact .inr (.inl ⟨h, h3⟩)
  · exact .inr (.inr h)

/-- **What a `Misread` is** (`SevenLastHomeOutNone.Misread` with its target): the follower `i` takes a colour `a` that it does not have, **and its new target is the one of this reading**; `a` is the colour of a leader, and no follower of this colour is
closer to the base of this leader; the follower is within `1/4` of the row of `a`, and `3/4` or more from its own row, under the height that it reads. -/
theorem misread_took (D : Duo r α c e b b' l l') (M : Misread r α c i v) : ∃ a X, a ≠ w.1.col i ∧ Took r α c i v a X ∧
    (∃ β p, Leads (plc r α c v) β p ∧ w.1.col p = a ∧ SevenLastDown.Closest (plc r α c v) w.1.col a i β) ∧
    |(plc r α c v i).2 - row X (rk (palette w.1.col) a)| ≤ 1 / 4 ∧ |(tgt r α c (v + 1) i).2 - row X (rk (palette w.1.col) a)| ≤ 1 / 4 ∧ 3 / 4 ≤ |gap w.1.col (plc r α c v) X i| := by
  obtain ⟨⟨hi', hl, hz⟩, home, a, X, ha, V⟩ := M
  have hi : Fo r α c i := D.inner 0 hi'
  have hz' : (tgt r α c (v + 1) i).2 ≠ (plc r α c v i).2 := fun h => hz (Prod.ext (tgt_col D hi _ _) h)
  obtain ⟨a', X', C⟩ := took_of D hi home hl hz'
  obtain ⟨j, ji, hj'⟩ := SevenPoor.other_foll (e := e) (by have := D.n5; have := D.even; rw [Nat.not_odd_iff_even] at this; obtain ⟨y, hy⟩ := this; omega) D.even (D.lead' 0).1 i
  have hj : Fo r α c j := Settle.same_inner D.n5 (D.cells 0) (D.cells 0) (SevenRowGroups.fol_iff D.n5 (D.cells 0) |>.1 hj'.1)
  obtain rfl := views_one D hi hj ji V C.views
  obtain ⟨p, q, S⟩ := sided_ex D i
  refine ⟨a, X', ha, C, C.leader, C.views.own.1, abs_le.2 (C.goal D hi S).1, ?_⟩
  by_contra h
  obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 h)
  obtain ⟨o1, o2⟩ := abs_le.1 C.views.own.1
  refine ha (rk_close C.views.mem (mem_palette w.1.col i) ?_)
  unfold gap rowOf row at h1 h2
  unfold row at o1 o2
  rw [abs_lt]; constructor <;> linarith

/-! ## 3. No three followers that rest are all called by last signals -/

/-- **From the last signal at `v` to `τ` the follower `i` is on the way to the target of this look.** -/
structure Since (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (v τ : ℕ) (a : Fin w.1.m) (X : ℝ) : Prop where
  lt : v < τ
  took : Took r α c i v a X
  way : ∀ x, v ≤ x → x ≤ τ → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c x i).2 = (plc r α c v i).2 + β * ((tgt r α c (v + 1) i).2 - (plc r α c v i).2)

/-- On this way it stays in the `Room` of the colour that it read. -/
theorem Since.room (C : Since r α c i v τ a X) (D : Duo r α c e b b' l l') (hi : Fo r α c i) (S : Sided r α c b b' l l' i p q) (h1 : v ≤ x) (h2 : x ≤ τ) :
    Room p q a ((plc r α c x i).2 - row X (rk (palette w.1.col) a)) := by
  obtain ⟨β, b0, b1, h⟩ := C.way x h1 h2
  have := (room_own D C.took.views hi S).way (C.took.goal D hi S) b0 b1
  convert this using 1
  rw [h]; ring

/-- **Only last signals** give `i` a target at a new height from `t` on, before `x`. -/
def Only (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (t x : ℕ) : Prop :=
  ∀ v, t ≤ v → v < x → r.Looks v i → (tgt r α c (v + 1) i).2 = (plc r α c v i).2 ∨ ∃ a X, Took r α c i v a X

/-- A follower that rests at `t` still rests at its height, or has had a last signal since. -/
theorem rest_or_since (D : Duo r α c e b b' l l') (rest : (tgt r α c t i).2 = (plc r α c t i).2) (only : Only r α c i t x) : ∀ τ, t ≤ τ → τ ≤ x →
    ((∀ u, t ≤ u → u ≤ τ → (plc r α c u i).2 = (plc r α c t i).2) ∧ (tgt r α c τ i).2 = (plc r α c t i).2 ∧ ∀ u, t ≤ u → u < τ → r.Looks u i → (tgt r α c (u + 1) i).2 = (plc r α c u i).2) ∨
      ∃ v a X, t ≤ v ∧ Since r α c i v τ a X ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c τ i).2 = (plc r α c v i).2 + β * ((tgt r α c (v + 1) i).2 - (plc r α c v i).2) := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => .inl ⟨fun u h1 h2 => by rw [le_antisymm h2 h1], rest, fun u h1 h2 => absurd h1 (not_le.2 h2)⟩
  | succ τ hτ ih =>
    intro a'
    have ih := ih (by omega)
    rcases D.one τ i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have p : (plc r α c (τ + 1) i).2 = (plc r α c τ i).2 + β * ((tgt r α c τ i).2 - (plc r α c τ i).2) := by rw [e1]; rfl
      rcases ih with ⟨h1, h2, h3⟩ | ⟨v, a, X, tv, C, γ, g0, g1, hz⟩
      · refine .inl ⟨fun u u1 u2 => ?_, by rw [e2]; exact h2, fun u u1 u2 hu => ?_⟩
        swap
        · obtain rfl | h : u = τ ∨ u < τ := by omega
          · rw [e2, h2, h1 u u1 le_rfl]
          · exact h3 u u1 h hu
        rcases Nat.lt_or_ge τ u with h | h
        · obtain rfl : u = τ + 1 := by omega
          rw [p, h2, h1 τ hτ le_rfl]; ring
        · exact h1 u u1 h
      · refine .inr ⟨v, a, X, tv, ⟨by have := C.lt; omega, C.took, fun u u1 u2 => ?_⟩, γ, g0, g1, by rw [e2]; exact hz⟩
        rcases Nat.lt_or_ge τ u with h | h
        · obtain rfl : u = τ + 1 := by omega
          obtain ⟨ζ, z0, z1, h3⟩ := C.way τ C.lt.le le_rfl
          refine ⟨ζ + β * (γ - ζ), SevenLastSixBelow.way_ge z0 g0 b0 b1, SevenLastTwoOld.way_le z1 g1 b0 b1, ?_⟩
          rw [p, hz, h3]; ring
        · exact C.way u u1 h
    · rcases only τ hτ (by omega) hl with h | ⟨a, X, C⟩
      · rcases ih with ⟨h1, h2, h3⟩ | ⟨v, a, X, tv, C, -⟩
        · refine .inl ⟨fun u u1 u2 => ?_, by rw [h]; exact h1 τ hτ le_rfl, fun u u1 u2 hu => ?_⟩
          swap
          · obtain rfl | h' : u = τ ∨ u < τ := by omega
            · exact h
            · exact h3 u u1 h' hu
          rcases Nat.lt_or_ge τ u with h' | h'
          · obtain rfl : u = τ + 1 := by omega
            rw [e1]; exact h1 τ hτ le_rfl
          · exact h1 u u1 h'
        · have w' : ∀ u, v ≤ u → u ≤ τ + 1 → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c u i).2 = (plc r α c v i).2 + β * ((tgt r α c (v + 1) i).2 - (plc r α c v i).2) := fun u u1 u2 => by
            rcases Nat.lt_or_ge τ u with h' | h'
            · obtain rfl : u = τ + 1 := by omega
              rw [e1]; exact C.way τ C.lt.le le_rfl
            · exact C.way u u1 h'
          refine .inr ⟨v, a, X, tv, ⟨by have := C.lt; omega, C.took, w'⟩, ?_⟩
          rw [h]; exact C.way τ C.lt.le le_rfl
      · refine .inr ⟨τ, a, X, hτ, ⟨by omega, C, fun u u1 u2 => ⟨0, le_rfl, zero_le_one, ?_⟩⟩, 1, zero_le_one, le_rfl, by ring⟩
        obtain rfl | rfl : u = τ ∨ u = τ + 1 := by omega
        · ring
        · rw [e1]; ring

/-- **The core**: `h` keeps its height from `t` to its last signal at `x`; `f` and `g` had their last signals before `x`, first `f`, then `g`.  Then all three read their own colours, but only two followers do so (`Took.close`). -/
theorem three_core (D : Duo r α c e b b' l l') (hf : Fo r α c f) (hg : Fo r α c g) (hh : Fo r α c h) (fg : f ≠ g) (fh : f ≠ h) (gh : g ≠ h) {u v : ℕ} {a₁ a₂ a₃ : Fin w.1.m} {X₁ X₂ X₃ : ℝ}
    (keep : ∀ y, t ≤ y → y ≤ x → (plc r α c y h).2 = (plc r α c t h).2) (tu : t ≤ u) (uv : u < v) (F : Since r α c f u x a₁ X₁) (G : Since r α c g v x a₂ X₂) (C : Took r α c h x a₃ X₃) : False := by
  obtain ⟨p₁, q₁, S₁⟩ := sided_ex D f
  obtain ⟨p₂, q₂, S₂⟩ := sided_ex D g
  obtain ⟨p₃, q₃, S₃⟩ := sided_ex D h
  have ux := F.lt
  have vx := G.lt
  have m : ∀ i, w.1.col i ∈ palette w.1.col := mem_palette w.1.col
  -- the readings of `h`, at one height
  have h1 := room_other D F.took.views hh fh.symm S₃
  have h2 := room_other D G.took.views hh gh.symm S₃
  have h3 := room_own D C.views hh S₃
  rw [keep u tu ux.le] at h1
  rw [keep v (by omega) vx.le] at h2
  rw [keep x (by omega) le_rfl] at h3
  -- `f` read its colour
  obtain rfl := same_hue F.took.views.mem (m f) (S₃.pair S₁) h1 h2 (F.room D hf S₁ uv.le vx.le) (room_other D G.took.views hf fg S₁)
  -- `h` reads its colour
  obtain rfl := same_hue (m h) C.views.mem (S₁.pair S₃) (F.room D hf S₁ ux.le le_rfl) (room_other D C.views hf fh S₁) h1 h3
  -- `g` read its colour
  obtain rfl := same_hue G.took.views.mem (m g) (S₃.pair S₂) h2 h3 (G.room D hg S₂ vx.le le_rfl) (room_other D C.views hg gh S₂)
  have one : ∀ {f g : Fin w.1.n} {β : ℝ} {k : Fin w.1.n}, Fo r α c f → Fo r α c g → f ≠ g → β = b ∨ β = b' → w.1.col k = w.1.col f ∧ Close r α c (w.1.col f) β f →
      w.1.col k = w.1.col g ∧ Close r α c (w.1.col g) β g → False := fun hf hg ne hβ h h' => by
    have e' := h'.1.symm.trans h.1
    exact ne (close_one D hf hg rfl e' hβ h.2 (by rw [← e']; exact h'.2))
  rcases F.took.close D hf with k1 | k1 <;> rcases G.took.close D hg with k2 | k2 <;> rcases C.close D hh with k3 | k3
  · exact one hf hg fg (.inl rfl) k1 k2
  · exact one hf hg fg (.inl rfl) k1 k2
  · exact one hf hh fh (.inl rfl) k1 k3
  · exact one hg hh gh (.inr rfl) k2 k3
  · exact one hg hh gh (.inl rfl) k2 k3
  · exact one hf hh fh (.inr rfl) k1 k3
  · exact one hf hg fg (.inr rfl) k1 k2
  · exact one hf hg fg (.inr rfl) k1 k2

/-- The first call of a follower that rests at `t`. -/
theorem first_call (D : Duo r α c e b b' l l') (rest : (tgt r α c t i).2 = (plc r α c t i).2) (only : Only r α c i t σ)
    (called : ∃ v, t ≤ v ∧ v < σ ∧ r.Looks v i ∧ (tgt r α c (v + 1) i).2 ≠ (plc r α c v i).2) :
    ∃ x a X, t ≤ x ∧ x < σ ∧ Took r α c i x a X ∧ ∀ y, t ≤ y → y ≤ x → (plc r α c y i).2 = (plc r α c t i).2 := by
  obtain ⟨x1, x2, x3, x4⟩ := Nat.find_spec called
  have min : ∀ {v}, v < Nat.find called → ¬ (t ≤ v ∧ v < σ ∧ r.Looks v i ∧ (tgt r α c (v + 1) i).2 ≠ (plc r α c v i).2) := fun h => Nat.find_min called h
  obtain ⟨a, X, C⟩ := (only _ x1 x2 x3).resolve_left x4
  refine ⟨_, a, X, x1, x2, C, ?_⟩
  rcases rest_or_since D rest only _ x1 x2.le with ⟨h, -⟩ | ⟨v, _, _, tv, C', -⟩
  · exact h
  · exact absurd ⟨tv, C'.lt.trans x2, C'.took.look, C'.took.new⟩ (min C'.lt)

/-- **No three followers that rest at `t` are all called later by last signals**, whatever colours and heights they read, and in whichever halves they are.  `Only` says that they get no new height by a signal of the service. -/
theorem not_three (D : Duo r α c e b b' l l') (F : Fin 3 → Fin w.1.n) (inj : Function.Injective F) (fo : ∀ j, Fo r α c (F j)) (rest : ∀ j, (tgt r α c t (F j)).2 = (plc r α c t (F j)).2)
    (only : ∀ j, Only r α c (F j) t σ) (called : ∀ j, ∃ v, t ≤ v ∧ v < σ ∧ r.Looks v (F j) ∧ (tgt r α c (v + 1) (F j)).2 ≠ (plc r α c v (F j)).2) : False := by
  choose x a X tx xσ C keep using fun j => first_call D (rest j) (only j) (called j)
  have xi : Function.Injective x := fun i j h => inj (SevenNoSink.looks_same (C i).look (h ▸ (C j).look))
  -- the one that is called last for the first time
  obtain ⟨j₃, -, hm⟩ := Finset.exists_max_image Finset.univ x ⟨0, Finset.mem_univ _⟩
  have lt : ∀ j, j ≠ j₃ → x j < x j₃ := fun j hj => lt_of_le_of_ne (hm j (Finset.mem_univ _)) fun h => hj (xi h)
  obtain ⟨j₁, j₂, n1, n2, n3⟩ : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ :=
    (by decide : ∀ j₃ : Fin 3, ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃) j₃
  have since : ∀ j, j ≠ j₃ → ∃ v a X, t ≤ v ∧ Since r α c (F j) v (x j₃) a X := fun j hj => by
    have h1 := lt j hj
    rcases rest_or_since D (rest j) (fun v v1 v2 => only j v v1 (v2.trans (xσ j₃))) (x j₃) (tx j₃) le_rfl with ⟨-, -, h⟩ | ⟨v, a, X, tv, S, -⟩
    · exact absurd (h (x j) (tx j) h1 (C j).look) (C j).new
    · exact ⟨v, a, X, tv, S⟩
  obtain ⟨u, a₁, X₁, tu, S₁⟩ := since j₁ n2
  obtain ⟨v, a₂, X₂, tv, S₂⟩ := since j₂ n3
  rcases Nat.lt_trichotomy u v with h | h | h
  · exact three_core D (fo j₁) (fo j₂) (fo j₃) (inj.ne n1) (inj.ne n2) (inj.ne n3) (keep j₃) tu h S₁ S₂ (C j₃)
  · subst h
    exact inj.ne n1 (SevenNoSink.looks_same S₁.took.look S₂.took.look)
  · exact three_core D (fo j₂) (fo j₁) (fo j₃) (inj.ne n1.symm) (inj.ne n3) (inj.ne n2) (keep j₃) tv h S₂ S₁ (C j₃)

/-! ## 4. Case (c) of `OldFoll`: what it asks of the state at the first last step -/

/-- **One look of a follower while `l'` is not inside**, and the follower is in the half of `l'` or `l` is not inside either: it keeps its height, or it obeys a last signal. -/
theorem kept_or_took (O : Opn r α c e b b' l l' T) (ht : v ≤ T) (h0 : 0 ≤ offs b' (plc r α c v l').1) (hi : Fo r α c i) (side : Own b' (plc r α c 0 i).1 ∨ 0 ≤ offs b (plc r α c v l).1) (hl : r.Looks v i) :
    (tgt r α c (v + 1) i).2 = (plc r α c v i).2 ∨ ∃ a X, Took r α c i v a X := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner v hi
  rcases lt_or_ge 0 (offs b (plc r α c v l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead v) z])
  rcases lt_or_ge 0 (offs b' (plc r α c v l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' v) z'])
  by_cases h2 : (tgt r α c (v + 1) i).2 = (plc r α c v i).2
  · exact .inl h2
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c v l').1 = b' := SevenReturns.offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  have hH : ¬ ∃ H, HomeX (plc r α c v) H := by
    rintro ⟨H, hH⟩
    obtain ⟨β, p, hp, hne⟩ := hH.2.2
    have h1 := (hH.2.1 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (SevenReturns.offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
    · exact hne hb'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | home | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, -⟩
  · exact .inl (by rw [h])
  · exact .inr (took_of D hi home hl h2)
  exfalso
  have off : (plc r α c v p).1 ≠ β := fun h => SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) hoβ hi'.foll k1 k2 ((congrArg Prod.fst hs).symm.trans h)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases side with ho | ho
    · exact D.ne (own_unique hp.1 (D.lead' v).1 (tm.onCol hi'.foll) hoβ (by rw [D.column v hi]; exact ho))
    · exact off (SevenReturns.offs_inj D.b0 ((le_antisymm z ho).trans (offs_base D.b0).symm))
  · exact off hb'

/-- At `σ` there is a homecoming on `H`, `l'` left its base column at `t` and looked at no homecoming before `σ`, and **no follower has its target on `H`**: case (c) of `OldFoll`. -/
structure CaseC (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t σ : ℕ) : Prop where
  le : t ≤ σ
  home : (plc r α c t l').1 = b'
  out : 0 < offs b' (tgt r α c t l').1
  calm : Calm r α c l' t σ
  back : HomeX (plc r α c σ) H
  none : ∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H

/-- `l'` is not inside from `t` to `σ`. -/
theorem CaseC.place (C : CaseC r α c b' l' H t σ) (D : Duo r α c e b b' l l') (h1 : t ≤ v) (h2 : v ≤ σ) : 0 ≤ offs b' (plc r α c v l').1 := by
  rcases still_or_out D C.home C.out C.calm v h1 h2 with h | h
  · rw [h, C.home, offs_base D.b0']
  · exact h.le

/-- In case (c) a follower that rests at `t` gets a target at a new height before `σ`. -/
theorem CaseC.called (C : CaseC r α c b' l' H t σ) (D : Duo r α c e b b' l l') (hi : Fo r α c i) (rest : (tgt r α c t i).2 = (plc r α c t i).2) (only : Only r α c i t σ) :
    ∃ v, t ≤ v ∧ v < σ ∧ r.Looks v i ∧ (tgt r α c (v + 1) i).2 ≠ (plc r α c v i).2 := by
  rcases rest_or_since D rest only σ C.le le_rfl with ⟨h1, h2, -⟩ | ⟨v, _, _, tv, S, -⟩
  · exact absurd ((h2.trans (h1 σ C.le le_rfl).symm).trans (C.back.1 i (D.inner σ hi))) (C.none i hi)
  · exact ⟨v, tv, S.lt, S.took.look, S.took.new⟩

/-- **At most two followers of the half of `b'` rest** at `t` (heights). -/
def FewRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (t : ℕ) : Prop :=
  ∀ F : Fin 3 → Fin w.1.n, Function.Injective F → (∀ j, Fo r α c (F j) ∧ Own b' (plc r α c 0 (F j)).1) → ∃ j, (tgt r α c t (F j)).2 ≠ (plc r α c t (F j)).2

/-- **In case (c) at most two followers of the half of `l'` rest at the first last step**, whatever is read. -/
theorem CaseC.few (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) : FewRest r α c b' t := by
  have D := O.duo
  intro F inj fo
  by_contra rest
  push Not at rest
  have only : ∀ j, Only r α c (F j) t σ := fun j v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) (fo j).1 (.inl (fo j).2) hl
  exact not_three D F inj (fun j => (fo j).1) rest only fun j => C.called D (fo j).1 (rest j) (only j)

/-- **In case (c), if `l` is never strictly inside from `t` on before `σ`, at most two followers of the whole team rest at `t`.** -/
theorem CaseC.few_all (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (inn : ∀ v, t ≤ v → v < σ → 0 ≤ offs b (plc r α c v l).1)
    (F : Fin 3 → Fin w.1.n) (inj : Function.Injective F) (fo : ∀ j, Fo r α c (F j)) : ∃ j, (tgt r α c t (F j)).2 ≠ (plc r α c t (F j)).2 := by
  have D := O.duo
  by_contra rest
  push Not at rest
  have only : ∀ j, Only r α c (F j) t σ := fun j v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) (fo j) (.inr (inn v h1 h2)) hl
  exact not_three D F inj fo rest only fun j => C.called D (fo j) (rest j) (only j)

/-- `ν` is the follower of the half of `b'` that is nearest to `b'`. -/
def NearOne (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (ν : Fin w.1.n) (t : ℕ) : Prop :=
  ν ∈ halfOf (plc r α c t) b' ∧ ∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → SevenSeenService.far (plc r α c t) b' ν < SevenSeenService.far (plc r α c t) b' g

/-- **The nearest follower of the half of `l'` misreads at `t` itself**: it takes a colour that it does not have, with the target of this reading, and it is low, at most `1/3` above its row under the height of `l'`. -/
def LowReads (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ ν a X, NearOne r α c b' ν t ∧ (plc r α c t ν).2 ≤ rowOf w.1.col (plc r α c t l').2 ν + 1 / 3 ∧ a ≠ w.1.col ν ∧ Took r α c ν t a X

/-- **Eight robots, and the nearest follower of the half of `l'` has an old target below its place at `t`**; the other two of this half rest. -/
def OldNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (t : ℕ) : Prop :=
  w.1.n = 8 ∧ ∃ ν, NearOne r α c b' ν t ∧ (tgt r α c t ν).2 < (plc r α c t ν).2 ∧ ∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → tgt r α c t g = plc r α c t g

/-- **Case (c) of `OldFoll` at the first last step `t`**: the nearest follower of the half of `l'` misreads at `t` itself and is low (`LowReads`); or `n = 8` and it has an old target at `t` (`OldNear`). -/
theorem CaseC.near (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4) :
    LowReads r α c b' l' t ∨ OldNear r α c b' t := by
  have D := O.duo
  have few := C.few O hT
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have fo : ∀ {g}, g ∈ halfOf (plc r α c t) b' → Fo r α c g ∧ Own b' (plc r α c 0 g).1 := fun {g} hg => by
    have h1 := SevenLooseHalt.inner_of tm (mem_half.1 hg).1
    exact ⟨D.inner 0 h1, by rw [D.column 0 h1]; exact (mem_half.1 hg).2⟩
  -- three of them that rest
  have three : ∀ A : Finset (Fin w.1.n), A ⊆ halfOf (plc r α c t) b' → 2 < A.card → (∀ g ∈ A, (tgt r α c t g).2 = (plc r α c t g).2) → False := fun A hA hc rest => by
    obtain ⟨F, hF, hF'⟩ : ∃ F : Fin 3 → Fin w.1.n, Function.Injective F ∧ ∀ j, F j ∈ A := by
      obtain ⟨B, hBA, hB3⟩ := Finset.exists_subset_card_eq (show 3 ≤ A.card from hc)
      exact ⟨fun j => (B.orderIsoOfFin hB3 j : Fin w.1.n), fun i j h => (B.orderIsoOfFin hB3).injective (Subtype.ext h), fun j => hBA (B.orderIsoOfFin hB3 j).2⟩
    obtain ⟨j, hj⟩ := few F hF fun j => fo (hA (hF' j))
    exact hj (rest _ (hF' j))
  obtain ⟨ν, a, V, h⟩ := SevenLastHomeOutNone.halfKept_at O (by omega) hB hN K st first hE
  have nu : NearOne r α c b' ν t := ⟨V.mem, V.min⟩
  rcases h with ⟨-, h⟩ | h
  · right
    have h8 : w.1.n = 8 := by
      by_contra h8
      have ev := D.even
      rw [Nat.not_odd_iff_even] at ev
      obtain ⟨y, hy⟩ := ev
      have h4 := SevenLastHomeInRest.half_four tm D.even (by omega) (D.lead' t).1
      exact three _ (Finset.erase_subset ν _) (by rw [Finset.card_erase_of_mem V.mem]; omega) fun g hg => by rw [h g (Finset.mem_erase.1 hg).2 (Finset.mem_erase.1 hg).1]
    refine ⟨h8, ν, nu, lt_of_le_of_ne ?_ fun hν => ?_, h⟩
    · exact (SevenLastHomeJoin.at_step O (by omega) hB hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))).1 ν (D.inner t (fo V.mem).1)
    · refine three _ (Finset.Subset.refl _) (SevenLateSignals.half_three tm D.even n8 (D.lead' t).1) fun g hg => ?_
      by_cases hg' : g = ν
      · rw [hg']; exact hν
      · rw [h g hg hg']
  · left
    have h1 : (plc r α c t ν).2 + below w.1.col ν ≤ (plc r α c t l').2 + 1 / 3 := h.1
    have h2 : ¬ |gap w.1.col (plc r α c t) X ν| ≤ 1 / 4 := fun h2 => by
      have := (abs_le.1 h2).1
      unfold gap rowOf row at this
      unfold below at h1
      linarith
    have hν := D.inner t (fo V.mem).1
    rcases SevenLastHomeStrip.near_of_reads D home C.home R with h3 | ⟨i, a, hc, hV, ha, -, h3⟩
    · exact absurd (h3 ν hν) h2
    obtain rfl : ν = i := by_contra fun h => h2 (h3 ν h hν)
    obtain ⟨a', X', ha', M, -⟩ := misread_took D ⟨hc, SevenLastHomeStrip.homes D home C.home, a, X, ha, hV⟩
    refine ⟨ν, a', X', nu, ?_, ha', M⟩
    unfold rowOf row
    unfold below at h1
    linarith

/-- `LowReads` is a `Misread` at `t`. -/
theorem LowReads.misread (h : LowReads r α c b' l' t) (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') : ∃ i, Misread r α c i t := by
  obtain ⟨ν, a, X, ⟨hν, -⟩, -, ha, C⟩ := h
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  exact ⟨ν, ⟨SevenLooseHalt.inner_of tm (mem_half.1 hν).1, C.look, fun h => C.new (by rw [h])⟩, C.home, a, X, ha, C.views⟩

/-- **Ten robots or more: case (c) does not occur unless the look at the first last step itself is foreign.** -/
theorem CaseC.false_of_true (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4)
    (true_ : ∀ i, ¬ Misread r α c i t) : False := by
  rcases C.near O hT (by omega) hB hN K st first hE home R low with h | h
  · obtain ⟨i, h⟩ := h.misread O.duo home C.home
    exact true_ i h
  · have := h.1
    omega

/-! ## 5. The residual -/

open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutFoll (FollLeft)
open SevenLastHomeOutNone (OutNone HomeNone noneEpochs over_or_outNone over_or_homeNone)

/-- **What is left of case (c)**, for the first last step `t` and the homecoming at `σ`.
* `reads`: from `t` on, before `σ`, a follower takes a colour that it does not have, and gets the target of this reading;
* `few`: at most two followers of the half of `l'` rest at `t`; `few_all`: at most two of the team, if `l` is never strictly inside from `t` on before `σ`;
* `near`: the nearest follower of the half of `l'` misreads at `t` itself and is low; or `n = 8` and it has an old target at `t`. -/
structure NoneLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t σ : ℕ) : Prop where
  reads : ∃ v i a X, (t ≤ v ∧ v < σ) ∧ Fo r α c i ∧ a ≠ w.1.col i ∧ Took r α c i v a X
  few : FewRest r α c b' t
  few_all : (∀ v, t ≤ v → v < σ → 0 ≤ offs b (plc r α c v l).1) → ∀ F : Fin 3 → Fin w.1.n, Function.Injective F → (∀ j, Fo r α c (F j)) → ∃ j, (tgt r α c t (F j)).2 ≠ (plc r α c t (F j)).2
  near : LowReads r α c b' l' t ∨ OldNear r α c b' t

/-- **What is left of `OutNone`**: as `OutNone`, but if no follower has its target on `H` at the homecoming at `σ`, then `NoneLeft`. -/
structure OutMisread (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, (FollLeft r α c b b' l l' H σ T ∧ ((∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H) → NoneLeft r α c b b' l l' t σ)) ∨ SevenLastHomeOutCalled.OldLead r α c b b' l l' H σ T) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      SevenLastHomeOutBack.Falsely r α c b b' l l' σ T)

/-- **`OutMisread` is contained in `OutNone`.** -/
theorem OutMisread.outNone (h : OutMisread r α c b b' l l' X t T) (D : Duo r α c e b b' l l') : OutNone r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  refine ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun ⟨F, h5⟩ => ⟨F, fun none => ?_⟩) id⟩, h4⟩) id⟩
  obtain ⟨v, i, a, X, ⟨tv, vσ⟩, hi, ha, C⟩ := (h5 none).reads
  exact ⟨v, i, tv, vσ, ⟨D.inner v hi, C.look, fun h => C.new (by rw [h])⟩, C.home, a, X, ha, C.views⟩

/-- `OutNone` in an open run is `OutMisread`. -/
theorem outMisread_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutNone r α c b b' l l' X t T) : OutMisread r α c b b' l l' X t T := by
  have D := O.duo
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3⟩, h4, h5.imp (fun ⟨⟨H, h5⟩, calm, h6⟩ => ⟨⟨H, h5.imp (fun ⟨F, M⟩ => ⟨F, fun none => ?_⟩) id⟩, calm, h6⟩) id⟩
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  have C : CaseC r α c b' l' H t σ := ⟨by omega, home', L.out, calm, F.old.1.home, none⟩
  obtain ⟨v, i, tv, vσ, M⟩ := M none
  obtain ⟨a, X', ha, M', -⟩ := misread_took D M
  exact ⟨⟨v, i, a, X', ⟨tv, vσ⟩, D.inner 0 M.1.1, ha, M'⟩, C.few O h3, C.few_all O h3, C.near O h3 n8 hB hN K st first hE home R L.low⟩

/-- **`OutLeft` at the first last step: over in time or `OutMisread`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outMisread (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutMisread r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (over_or_outNone D n8 hF hB hN hJ K st first hE home home' R h).imp id
    (outMisread_of O n8 hB hN K st first (epochs_fewer hE (by unfold noneEpochs; omega)) home home' R)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutMisread`, or `InLess` as it is. -/
def HomeMisread (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutMisread r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeMisread` for one of the leaders. -/
theorem over_or_homeMisread (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeMisread r α c b b' l l' t T ∨ HomeMisread r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hE' : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  have K' : RestRooted r α c b' b l' l s := by
    obtain ⟨s₀, h1, h2, h3⟩ := K
    exact ⟨s₀, h1, h2.symm, h3⟩
  rcases over_or_homeNone D n8 hF hB hN hJ K st first St home home' off hE with h | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, h.imp (outMisread_of O n8 hB hN K st first hE' home home' R) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (outMisread_of O.symm n8 hB.symm hN K' st first hE' home' home R) id⟩)

end time
end SevenLastHomeOutMisread
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
