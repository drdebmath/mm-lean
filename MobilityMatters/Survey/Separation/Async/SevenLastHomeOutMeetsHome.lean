module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeetsTen

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: for `n ≥ 12` the half of `l'` holds the height of the homecoming, and for `n = 10` one state is left

Hub task 8080, after 8062 (`SevenLastHomeOutMeetsTen.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**, to item (3) of the task: `HalfHolds` is proved for `n = 12`, and for `n = 10` it is proved or the state at the homecoming is `NearMeetsHomeMixed`; it is not known whether that
state occurs.  Items (1), (2) and (4), the good view of `l'` at its end, `l'` going down below its line, and `n = 8`, are **open**, and nothing new is proved about them.

The first last step is at `t`: both leaders are exactly on their base columns, a height is read, and `l'` has its target outside, on its height (`OutLeft`).  At `σ` there is a homecoming on `H`, and `l'` looked at none between `t` and `σ` (`NearMeetsCome`).  `HalfHolds` at `σ`: three
followers of the half of `l'` are by `H`, one or two of them at rest there, in a pattern of colours and places that stays as long as `l'` is not inside.  For `n ≥ 10` all followers of this half but one rest at `t` (`nearMeetsTen_rest`).

## Results

1. **`nearMeetsHome_read`**: let `f` and `h` be followers of the half of `l'`, `f` on `H` when `h` gets its last call, and `h` on `H` at `σ`.  Then `h` read the colour of `f`, and `H` is **exactly** the row of this colour under the height that `h` read.  So the target of `h` is within
   `1/4` of `H` (`nearMeetsHome_by`).
2. **`nearMeetsHome_two`**, any even `n`: if two followers of this half stay on `H` from `t` to `σ`, and a third one rests at `t`, the half holds `H` at `σ`.
3. **`nearMeetsHome_twelve`**: so for `n ≥ 12` the half of `l'` holds `H` at `σ` (8024 has this for `n ≥ 14`; 8044 has two resting followers for `n = 12`).
4. **`nearMeetsHome_ten`**: for `n ≥ 10` it holds `H` at `σ`, or **`NearMeetsHomeMixed`**, a condition on the state at `σ`: the half does not hold `H`; `f` rests on `H`; `h` has the colour of `f`, which is a leader's, is the closest follower of this colour to the base of this leader, and is by `H`,
   not at rest there; `k` has another colour and is by `H`.
5. **The residual** (`nearMeetsHome_over_or_out`, and `nearMeetsHome_over_or_home` for case B with both leaders home): over in time, or `NearMeetsHomeOut`: as `NearMeetsTenOut`, with 3 and 4; and whenever the half of `l'` holds `H` at `σ`, so for all `n ≥ 12`, `Meets` at `τ` comes with
   `NearMeetsEnd`, and with `NearMeetsLeftLook` if `l'` is at its end.  It is contained in `NearMeetsTenOut`, and `NearMeetsHomeHome` in `NearMeetsTenHome`.  The numbers of epochs are the ones of 8024.

## Why

* **One reading.**  `l'` is not inside from `t` to `σ`, so its half is called by last signals only.  On its way after such a call `h` is at most `1/4` off the row of the colour that it reads, and `f` at most `1/4` off the row of its own colour, under the same height.  Both are on `H`, so the two
  ranks are equal.  In this view a follower is off its row only towards a base, below for its own base and above for the other one, and only as the closest one of its colour to it.  If `H` were off the row, `f` and `h` would both be closest to one base.
* **Two that stay, `f` and `g`.**  If `h` is called, `f` and `g` have one colour.  If `h` has another one, `f`, `g`, `h` hold `H`.  If it has the same, it is the closest one of the three to `b'` or to `b`, so the middle one is `f` or `g`, and rests.
* **`n = 12`.**  Four followers of the half rest at `t`.  Of any three of them one is never called (`not_three`), so two are not.
* **`n = 10`.**  Three rest at `t`.  If two of them are called, the last call of `h` before the one of `k`, both read the colour of `f` under one height.  In the view of `k` the follower `h` fits its true colour, and it is on its way to the row that it read; so `h` read its own colour.  If `k` did too, one of them is
  closest to `b` and the other one to `b'`, with `f` between them.  Otherwise `k` misread, and `NearMeetsHomeMixed` is left.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low and `hJ` (a lower bound for `J`); *Frame* is `hF : IsFrame` at the start.  *Eight*, *Ten*, *Twelve* are `8 ≤ n`, `10 ≤ n`, `12 ≤ n`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Late* is `hE` with `outEpochs N` epochs between `t` and `T`.  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.
*Come* is `C : NearMeetsCome`, *Until* is `hT : σ ≤ T`; Come contains that `l'` is home at `t`.  *Rest* is `h : NearMeetsLookRest` at `t` (all of the half of `l'` but one rest).  *Stays* is `NearMeetsHomeStays` (on `H` from `t` to `σ`, and at rest there at `σ`), *Called* is `NearMeetsHomeCalled`.
A *member* is a follower of the half of `l'`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearMeetsHome_over_or_home`** | Duo, Eight, Frame, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` (`nearMeetsLeftAll` epochs) | PROVED: over in time, or `NearMeetsHomeHome` for one of the two leaders |
| **`nearMeetsHome_over_or_out`** | Duo, Eight, Frame, Bounds, Rooted, `hE` (`nearMeetsLeftAll` epochs), Home, Read, `h : OutLeft` | PROVED: over in time, or `NearMeetsHomeOut` |
| `nearMeetsHome_out_of` | Open, Eight, Bounds, Rooted, Late, Home, Read, `h : NearBothOut` up to `T₁`, `hE'` (`nearMeetsLeftEpochs` from `T₁` on) | PROVED: `NearMeetsHomeOut` |
| `nearMeetsHome_foll` | Come, Open, Eight, Bounds, Rooted, Late, `home`, Read, `L : OutLeft`, `hσ` (`σ ≤ T₁`), `F : FollLeft` up to `T₁`, `hE'` as before | PROVED: `NearMeetsHomeFoll` |
| `NearMeetsHomeOut.nearMeetsTenOut`; `NearMeetsHomeHome.nearMeetsTenHome` | the residual `h` | PROVED: the one of 8062 |
| **`nearMeetsHome_ten`** | Come, Open, Until, Ten, `home`, Rest | PROVED: `HalfHolds` for the half of `l'` at `σ`, or `NearMeetsHomeMixed` at `σ` |
| **`nearMeetsHome_twelve`** | Come, Open, Until, Twelve, `home`, Rest | PROVED: `HalfHolds` for the half of `l'` at `σ` |
| **`nearMeetsHome_two`** | Come, Open, Until, `hf`, `hg`, `hh`, `fg`, `fh`, `gh` (three different members), `F`, `G` (Stays, for `f` and `g`), `rest` (`h` rests at `t`) | PROVED: `HalfHolds` at `σ` |
| **`nearMeetsHome_one`** | Come, Duo, `hf`, `hh`, `hk`, `fh`, `fk`, `hk'` (three different members), `F` (Stays, for `f`), `S₁`, `S₂` (Called, for `h` and `k`) | PROVED: `HalfHolds`, or `NearMeetsHomeMixed`, at `σ` |
| **`nearMeetsHome_read`** | Duo, `hf`, `of`, `hh`, `oh`, `fh` (two different members), `S : Since` (the last call of `h`, at `v`), `fH` (`f` is on `H` at `v`), `hH` (`h` is on `H` at `σ`) | PROVED |
| `nearMeetsHome_by` | Duo, two different members as before, `F` (Stays, for `f`), `S` (Called, for `h`), `hH` | PROVED: `h` is by `H` at `σ` |
| `nearMeetsHome_few` | Come, Open, Until, `F`, `inj`, `fo` (three members), `rest` (they rest at `t`) | PROVED: Stays for one of them |
| `nearMeetsHome_kind` | Come, Open, Until, `hf`, `of` (a member), `rest` (it rests at `t`) | PROVED: Stays, or Called |
| `nearMeetsHome_pick` | Come, Open, Until, `hA`, `hr` (a set of three members at rest at `t`) | PROVED: Stays for one of them |
| `nearMeetsHome_rest` | Come, Duo, `home`, Rest, `hn` (`2 m + 4 ≤ n`) | PROVED: `m` members rest at `t` |
| `nearMeetsHome_mid` | `hk`, `hg`, `hf` (three members), `ck`, `cf` (one colour), `d1`, `d2` (`g` is between the others), `gH` (`g` rests on `H`), `kH`, `fH` (the others are by `H`) | PROVED: `HalfHolds`, one state |
| `nearMeetsHome_close` | Duo, `hf`, `hh`, `fh` (two followers), `ce` (one colour) | PROVED, places |
| `nearMeetsHome_hue`; `nearMeetsHome_sign` | as stated | PROVED, numbers |
| `NearMeetsHomeStays`, `NearMeetsHomeCalled`, `NearMeetsHomeMixed`, `NearMeetsHomeFoll`, `NearMeetsHomeOut`, `NearMeetsHomeHome` | | DEFINED |

All of this is proof; no simulation, no search and no other computation was run.  `nearMeetsHome_foll`, `nearMeetsHome_out_of` and the two theorems on the residual have the steps of the ones of 8024.  The accepted files are not changed.

**Not covered.**

* **Item (1), the good view of `l'` at its end** (`NearMeetsLeftLook`), and a homecoming on `H` there: not shown to be over in time, and no admitted run is given.  Nothing new here, but that this look is now known to come for `n = 12` too, and for `n = 10` if the half holds `H`.
* **Item (2), `l'` below its line, going down**: after that look, or on its way straight down at `τ` (three colours or more, the leaders `Apart`).  Nothing new here.
* **Item (3), `n = 10`**: `NearMeetsHomeMixed` at `σ`.  Neither excluded nor reached by a run that is given here; `NearMeetsEnd` and the look of `l'` at its end are not known from it.
* **Item (4), `n = 8`**: nothing new.  `corner_of_low` asks for ten robots, a low misreading of `ν` (`LowReads`) stays as it is in 8024, and `HalfHolds` is not known.
* In all of these the other leader `l` may be inside, or above `H`, and followers of both halves may have old targets.
* The later reductions of `HalfAway`, `StuckOld`, `Reunion` and the false starts are not joined.  **`Ended`**, **`OldLead`** and **`Falsely`** (the half of `l` with one colour) are taken over as they are.
* **Strictness**: the residuals are contained in the old ones; that they are strictly smaller is not proved.  What was taken out, a half of `l'` that does not hold `H` at `σ` for `n ≥ 12`, and for `n = 10` outside `NearMeetsHomeMixed`, does not occur in an open run.  Whether
  `NearMeetsHomeOut` occurs at a first last step is not known.
* `NearMeetsHomeMixed` is a condition on the state at `σ` (it names the columns, which do not change); `NearMeetsHomeOut` as a whole is not a condition on one state, as `NearMeetsLeftState` also names later states.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `NearMeetsHomeHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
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

namespace SevenLastHomeOutMeetsHome

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views rk_close)
open SevenLastOutsideOld (RestRooted)
open SevenSeenService (halfOf mem_half)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutNone (Close noneEpochs)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutMisread (Only Took Since Room rest_or_since not_three kept_or_took room_own room_other)
open SevenLastHomeOutNearBoth (NearBothOut nearBoth_over_or_out)
open SevenLastHomeOutBack (Falsely)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (HalfHolds Ended AtEnd FollLeft)
open SevenLastHomeOutMeets
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutNearMeets
open SevenLastHomeOutNearMeetsLeft
open SevenLastHomeOutMeetsLook
open SevenLastHomeOutMeetsTen

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g h k : Fin w.1.n}
  {s t v σ T T₁ N J : ℕ} {H B X : ℝ} {a : Fin w.1.m}

/-! ## 1. A follower that is called after `t` reads the colour of the ones that stay on `H` -/

/-- **`f` rests on `H` from `t` to `σ`**: it gets no new height. -/
def NearMeetsHomeStays (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t σ : ℕ) (f : Fin w.1.n) : Prop :=
  At r α c H σ f ∧ ∀ u, t ≤ u → u ≤ σ → (plc r α c u f).2 = H

/-- **`f` was called by a last signal between `t` and `σ`**, last at `v`, where it took `a` for its colour and read `X`; at `σ` its target is on the way of this call. -/
structure NearMeetsHomeCalled (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t σ : ℕ) (f : Fin w.1.n) (v : ℕ) (a : Fin w.1.m) (X : ℝ) : Prop where
  late : t ≤ v
  since : Since r α c f v σ a X
  aim : ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c σ f).2 = (plc r α c v f).2 + β * ((tgt r α c (v + 1) f).2 - (plc r α c v f).2)

/-- A follower of the half of `l'` that rests at the first last step stays on `H`, or it was called by a last signal. -/
theorem nearMeetsHome_kind (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (hf : Fo r α c f) (of : Own b' (plc r α c 0 f).1)
    (rest : (tgt r α c t f).2 = (plc r α c t f).2) : NearMeetsHomeStays r α c H t σ f ∨ ∃ v a X, NearMeetsHomeCalled r α c t σ f v a X := by
  have D := O.duo
  have only : Only r α c f t σ := fun v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) hf (.inl of) hl
  rcases rest_or_since D rest only σ C.le le_rfl with ⟨h1, h2, -⟩ | ⟨v, a, X, tv, S, h⟩
  · have h3 := C.back.1 f (D.inner σ hf)
    have h4 := (h1 σ C.le le_rfl).symm.trans h3
    exact .inl ⟨⟨h3, h2.trans h4⟩, fun u u1 u2 => (h1 u u1 u2).trans h4⟩
  · exact .inr ⟨v, a, X, tv, S, h⟩

/-- **Of three followers of the half of `l'` that rest at `t` one stays on `H` from `t` to `σ`.**  (`nearMeets_few` says that it rests there at `σ`.) -/
theorem nearMeetsHome_few (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (F : Fin 3 → Fin w.1.n) (inj : Function.Injective F)
    (fo : ∀ j, Fo r α c (F j) ∧ Own b' (plc r α c 0 (F j)).1) (rest : ∀ j, (tgt r α c t (F j)).2 = (plc r α c t (F j)).2) : ∃ j, NearMeetsHomeStays r α c H t σ (F j) := by
  have D := O.duo
  by_contra no
  push Not at no
  refine not_three (σ := σ) D F inj (fun j => (fo j).1) rest (fun j v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) (fo j).1 (.inl (fo j).2) hl) fun j => ?_
  obtain ⟨v, _, _, S⟩ := (nearMeetsHome_kind C O hT (fo j).1 (fo j).2 (rest j)).resolve_left (no j)
  exact ⟨v, S.late, S.since.lt, S.since.took.look, S.since.took.new⟩

/-- Two ranks whose rows under one height are at most `1/2` apart are the ranks of one colour. -/
theorem nearMeetsHome_hue {a a' : Fin w.1.m} {X y : ℝ} (ha : a ∈ palette w.1.col) (ha' : a' ∈ palette w.1.col) (h1 : |y - row X (rk (palette w.1.col) a)| ≤ 1 / 4)
    (h2 : |y - row X (rk (palette w.1.col) a')| ≤ 1 / 4) : a = a' := by
  obtain ⟨p1, p2⟩ := abs_le.1 h1
  obtain ⟨q1, q2⟩ := abs_le.1 h2
  refine rk_close ha ha' ?_
  unfold row at p1 p2 q1 q2
  rw [abs_lt]; constructor <;> linarith

/-- A condition on the sign of a number that two numbers satisfy is satisfied between them. -/
theorem nearMeetsHome_sign {P Q : Prop} {x y β : ℝ} (hx : (x < 0 → P) ∧ (0 < x → Q)) (hy : (y < 0 → P) ∧ (0 < y → Q)) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    (x + β * (y - x) < 0 → P) ∧ (0 < x + β * (y - x) → Q) := by
  constructor <;> intro h
  · by_contra n
    have h1 := not_lt.1 fun h => n (hx.1 h)
    have h2 := not_lt.1 fun h => n (hy.1 h)
    nlinarith [mul_nonneg b0 h2, mul_nonneg (sub_nonneg.2 b1) h1]
  · by_contra n
    have h1 := not_lt.1 fun h => n (hx.2 h)
    have h2 := not_lt.1 fun h => n (hy.2 h)
    nlinarith [mul_nonneg b0 (neg_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 h1)]

/-- **A follower `h` that is called while `f` rests on `H`, both of one half, and that is on `H` at `σ`, read the colour of `f`, and `H` is exactly the row of this colour under the height that it read.** -/
theorem nearMeetsHome_read (D : Duo r α c e b b' l l') (hf : Fo r α c f) (of : Own b' (plc r α c 0 f).1) (hh : Fo r α c h) (oh : Own b' (plc r α c 0 h).1) (fh : f ≠ h)
    (S : Since r α c h v σ a X) (fH : (plc r α c v f).2 = H) (hH : (plc r α c σ h).2 = H) : a = w.1.col f ∧ H = row X (rk (palette w.1.col) a) := by
  have V := S.took.views
  have R1 := S.room D hh (.inl ⟨oh, rfl, rfl⟩) S.lt.le le_rfl
  have R2 := room_other D V hf fh (.inl ⟨of, rfl, rfl⟩)
  rw [hH] at R1
  rw [fH] at R2
  obtain rfl := nearMeetsHome_hue V.mem (mem_palette w.1.col f) (abs_le.2 R1.1) (abs_le.2 R2.1)
  refine ⟨rfl, ?_⟩
  have on : ∀ {i}, Fo r α c i → OnCol w.1.n (plc r α c 0 i).1 := fun {i} hi => ⟨e i, (e i).isLt, Settle.inner_at D.n5 (D.cells 0) hi⟩
  -- `h` is off the row only towards a base to which it is nearer than `f`
  have near : ∀ {β p}, Leads (plc r α c v) β p → |(plc r α c v h).1 - β| ≤ |(plc r α c v f).1 - β| → |(plc r α c v f).1 - β| ≤ |(plc r α c v h).1 - β| → False := fun {β p} hp h1 h2 => by
    rw [D.column v hh, D.column v hf] at h1 h2
    exact apart D hf hh fh ((D.third hp).imp (fun h => h.1) fun h => h.1) (le_antisymm h2 h1)
  have hown := V.own.2
  have sg0 : ((plc r α c v h).2 - row X (rk (palette w.1.col) (w.1.col f)) < 0 → ∃ β p, Leads (plc r α c v) β p ∧ Own β (plc r α c 0 h).1 ∧ |(plc r α c v h).1 - β| ≤ |(plc r α c v f).1 - β|) ∧
      (0 < (plc r α c v h).2 - row X (rk (palette w.1.col) (w.1.col f)) → ∃ β p, Leads (plc r α c v) β p ∧ ¬ Own β (plc r α c 0 h).1 ∧ |(plc r α c v h).1 - β| ≤ |(plc r α c v f).1 - β|) := by
    constructor <;> intro hd
    · obtain ⟨β, p, hp, -, ht, cl⟩ := hown hd.ne
      unfold Towards at ht
      rw [D.column v hh] at ht
      exact ⟨β, p, hp, (ht.resolve_right fun h => by linarith [h.1]).2, cl f fh (D.inner v hf).foll rfl⟩
    · obtain ⟨β, p, hp, -, ht, cl⟩ := hown hd.ne'
      unfold Towards at ht
      rw [D.column v hh] at ht
      exact ⟨β, p, hp, (ht.resolve_left fun h => by linarith [h.1]).2, cl f fh (D.inner v hf).foll rfl⟩
  obtain ⟨β₁, s₁, b0, b1, hz, hs⟩ := S.took.aim
  have sg1 : (s₁ < 0 → ∃ β p, Leads (plc r α c v) β p ∧ Own β (plc r α c 0 h).1 ∧ |(plc r α c v h).1 - β| ≤ |(plc r α c v f).1 - β|) ∧
      (0 < s₁ → ∃ β p, Leads (plc r α c v) β p ∧ ¬ Own β (plc r α c 0 h).1 ∧ |(plc r α c v h).1 - β| ≤ |(plc r α c v f).1 - β|) := by
    rcases hs with ⟨rfl, β, p, hp, -, ho, cl⟩ | ⟨rfl, β, p, hp, -, ho, cl⟩ | rfl
    · rw [D.column v hh] at ho
      exact ⟨fun _ => ⟨β, p, hp, ho, cl f fh (D.inner v hf).foll rfl⟩, fun h => by norm_num at h⟩
    · rw [D.column v hh] at ho
      exact ⟨fun h => by norm_num at h, fun _ => ⟨β, p, hp, ho, cl f fh (D.inner v hf).foll rfl⟩⟩
    · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  have sg2 := nearMeetsHome_sign sg0 sg1 b0 b1
  obtain ⟨β₂, c0, c1, hw⟩ := S.way σ S.lt.le le_rfl
  have sg3 := nearMeetsHome_sign sg0 sg2 c0 c1
  have eq : (plc r α c v h).2 - row X (rk (palette w.1.col) (w.1.col f)) + β₂ * ((plc r α c v h).2 - row X (rk (palette w.1.col) (w.1.col f)) +
      β₁ * (s₁ - ((plc r α c v h).2 - row X (rk (palette w.1.col) (w.1.col f)))) - ((plc r α c v h).2 - row X (rk (palette w.1.col) (w.1.col f)))) =
      H - row X (rk (palette w.1.col) (w.1.col f)) := by
    rw [hH, hz] at hw
    rw [hw]; ring
  rw [eq] at sg3
  -- and `f` only towards a base to which it is nearer than `h`
  have gp : gap w.1.col (plc r α c v) X f = H - row X (rk (palette w.1.col) (w.1.col f)) := by unfold gap rowOf; rw [fH]
  by_contra hne
  have hne' : H - row X (rk (palette w.1.col) (w.1.col f)) ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨β, p, hp, -, ht, -, cl⟩ := (V.others f fh (D.inner v hf).foll).2 (by rw [gp]; exact hne')
  have cl := cl rfl
  rw [gp] at ht
  unfold Towards at ht
  rw [D.column v hf] at ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨β', p', hp', h3, h4⟩ := sg3.1 h1
    obtain rfl : β = b' := own_unique hp.1 (D.lead' 0).1 (on hf) h2 of
    obtain rfl : β' = β := own_unique hp'.1 (D.lead' 0).1 (on hh) h3 oh
    exact near hp h4 cl
  · obtain ⟨β', p', hp', h3, h4⟩ := sg3.2 h1
    have e1 : β = b := ((D.third hp).resolve_right fun h => h2 (h.1 ▸ of)).1
    have e2 : β' = b := ((D.third hp').resolve_right fun h => h3 (h.1 ▸ oh)).1
    subst e1; subst e2
    exact near hp h4 cl

/-- So it is within `1/4` of `H` at `σ`, place and target. -/
theorem nearMeetsHome_by (D : Duo r α c e b b' l l') (hf : Fo r α c f) (of : Own b' (plc r α c 0 f).1) (hh : Fo r α c h) (oh : Own b' (plc r α c 0 h).1) (fh : f ≠ h)
    (F : NearMeetsHomeStays r α c H t σ f) (S : NearMeetsHomeCalled r α c t σ h v a X) (hH : (plc r α c σ h).2 = H) : By r α c H σ h := by
  have e1 := (nearMeetsHome_read D hf of hh oh fh S.since (F.2 v S.late S.since.lt.le) hH).2
  obtain ⟨β, b0, b1, hz⟩ := S.aim
  have sd : SevenLastHomeOutMisread.Sided r α c b b' l l' h (w.1.col l') (w.1.col l) := .inl ⟨oh, rfl, rfl⟩
  have R := ((room_own D S.since.took.views hh sd).way (S.since.took.goal D hh sd) b0 b1).1
  refine ⟨by rw [hH]; norm_num, ?_⟩
  rw [hz, abs_le]
  constructor <;> linarith [R.1, R.2]

/-! ## 2. Which halves hold `H` -/

/-- Three followers of one half and one colour, the middle one at rest on `H`, the others by it: this half holds `H`. -/
theorem nearMeetsHome_mid (hk : Fo r α c k ∧ Own b' (plc r α c 0 k).1) (hg : Fo r α c g ∧ Own b' (plc r α c 0 g).1) (hf : Fo r α c f ∧ Own b' (plc r α c 0 f).1) (ck : w.1.col k = w.1.col g)
    (cf : w.1.col f = w.1.col g) (d1 : |(plc r α c 0 k).1 - b'| < |(plc r α c 0 g).1 - b'|) (d2 : |(plc r α c 0 g).1 - b'| < |(plc r α c 0 f).1 - b'|) (gH : At r α c H t g) (kH : By r α c H t k)
    (fH : By r α c H t f) : HalfHolds r α c b' H t :=
  ⟨g, k, f, ⟨⟨hg.1, hk.1, hf.1⟩, ⟨hg.2, hk.2, hf.2⟩, ⟨fun h => by subst h; exact lt_irrefl _ d1, fun h => by subst h; exact lt_irrefl _ d2, fun h => by subst h; exact lt_irrefl _ (d1.trans d2)⟩,
    .inr ⟨⟨ck, cf⟩, d1, d2⟩⟩, gH, kH, fH, fun h => absurd cf h⟩

/-- The closest follower of its colour is strictly nearer than another one of this colour: to `b'`, or to `b`, and then it is the farther one from `b'`. -/
theorem nearMeetsHome_close (D : Duo r α c e b b' l l') (hf : Fo r α c f) (hh : Fo r α c h) (fh : f ≠ h) (ce : w.1.col f = w.1.col h) :
    (Close r α c (w.1.col h) b' h → |(plc r α c 0 h).1 - b'| < |(plc r α c 0 f).1 - b'|) ∧ (Close r α c (w.1.col h) b h → |(plc r α c 0 f).1 - b'| < |(plc r α c 0 h).1 - b'|) := by
  refine ⟨fun cl => lt_of_le_of_ne (cl f fh hf ce) (apart D hh hf fh.symm (.inr rfl)), fun cl => ?_⟩
  refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) (apart D hf hh fh (.inr rfl))
  exact absurd (farther D hh hf h') (not_lt.2 (cl f fh hf ce))

/-- **Two followers of the half of `l'` stay on `H` from `t` to `σ`, and a third one rests at `t`: this half holds `H` at `σ`.** -/
theorem nearMeetsHome_two (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (hf : Fo r α c f ∧ Own b' (plc r α c 0 f).1) (hg : Fo r α c g ∧ Own b' (plc r α c 0 g).1)
    (hh : Fo r α c h ∧ Own b' (plc r α c 0 h).1) (fg : f ≠ g) (fh : f ≠ h) (gh : g ≠ h) (F : NearMeetsHomeStays r α c H t σ f) (G : NearMeetsHomeStays r α c H t σ g)
    (rest : (tgt r α c t h).2 = (plc r α c t h).2) : HalfHolds r α c b' H σ := by
  have D := O.duo
  rcases nearMeetsHome_kind C O hT hh.1 hh.2 rest with S | ⟨v, a, X, S⟩
  · exact nearMeets_trio D ⟨hf.1, hg.1, hh.1⟩ ⟨hf.2, hg.2, hh.2⟩ ⟨fg, fh, gh⟩ ⟨F.1, G.1, S.1⟩
  have hH := C.back.1 h (D.inner σ hh.1)
  have a1 := (nearMeetsHome_read D hf.1 hf.2 hh.1 hh.2 fh S.since (F.2 v S.late S.since.lt.le) hH).1
  have a2 := (nearMeetsHome_read D hg.1 hg.2 hh.1 hh.2 gh S.since (G.2 v S.late S.since.lt.le) hH).1
  have cc : w.1.col f = w.1.col g := a1.symm.trans a2
  have hb := nearMeetsHome_by D hf.1 hf.2 hh.1 hh.2 fh F S hH
  by_cases ch : w.1.col h = w.1.col f
  swap
  · exact ⟨f, g, h, ⟨⟨hf.1, hg.1, hh.1⟩, ⟨hf.2, hg.2, hh.2⟩, ⟨fg, fh.symm, gh.symm⟩, .inl ⟨ch, cc ▸ ch⟩⟩, F.1, G.1.by, hb, fun _ => G.1⟩
  -- all three have one colour: `h` is the closest one to `b'` or to `b`
  have T := S.since.took
  rw [a1, ← ch] at T
  wlog d : |(plc r α c 0 f).1 - b'| < |(plc r α c 0 g).1 - b'| generalizing f g with sym
  · exact sym hg hf fg.symm gh fh G F a2 a1 cc.symm (ch.trans cc) (lt_of_le_of_ne (not_lt.1 d) (apart D hg.1 hf.1 fg.symm (.inr rfl)))
  rcases T.close D hh.1 with ⟨-, cl⟩ | ⟨-, cl⟩
  · exact nearMeetsHome_mid hf hg hh cc (ch.trans cc) d ((nearMeetsHome_close D hg.1 hh.1 gh (cc.symm.trans ch.symm)).2 cl) G.1 F.1.by hb
  · exact nearMeetsHome_mid hh hf hg ch cc.symm ((nearMeetsHome_close D hf.1 hh.1 fh ch.symm).1 cl) d F.1 hb G.1.by

/-- **The state at the homecoming that is left**, a condition on one state: the half of `b'` does not hold `H`, though three of its followers are by it.  Only `f` is known to rest there.  `h` has the colour of `f`, which is the colour of a leader, it is
the closest follower of this colour to a base, and it does not rest on `H`; `k` has another colour. -/
def NearMeetsHomeMixed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (σ : ℕ) : Prop :=
  ¬ HalfHolds r α c b' H σ ∧ ∃ f h k, ((Fo r α c f ∧ Own b' (plc r α c 0 f).1) ∧ (Fo r α c h ∧ Own b' (plc r α c 0 h).1) ∧ Fo r α c k ∧ Own b' (plc r α c 0 k).1) ∧
    (At r α c H σ f ∧ (By r α c H σ h ∧ ¬ At r α c H σ h) ∧ By r α c H σ k) ∧ (w.1.col h = w.1.col f ∧ w.1.col k ≠ w.1.col f) ∧ f ≠ h ∧
    ((w.1.col l = w.1.col f ∧ Close r α c (w.1.col f) b h) ∨ (w.1.col l' = w.1.col f ∧ Close r α c (w.1.col f) b' h))

/-- **One follower `f` stays on `H`, and two others that rest at `t` are called**: the half holds `H` at `σ`, or `NearMeetsHomeMixed`. -/
theorem nearMeetsHome_one (C : NearMeetsCome r α c b' l' H t σ) (D : Duo r α c e b b' l l') (hf : Fo r α c f ∧ Own b' (plc r α c 0 f).1) (hh : Fo r α c h ∧ Own b' (plc r α c 0 h).1)
    (hk : Fo r α c k ∧ Own b' (plc r α c 0 k).1) (fh : f ≠ h) (fk : f ≠ k) (hk' : h ≠ k) (F : NearMeetsHomeStays r α c H t σ f) {v₁ v₂ : ℕ} {a₁ a₂ : Fin w.1.m} {X₁ X₂ : ℝ}
    (S₁ : NearMeetsHomeCalled r α c t σ h v₁ a₁ X₁) (S₂ : NearMeetsHomeCalled r α c t σ k v₂ a₂ X₂) : HalfHolds r α c b' H σ ∨ NearMeetsHomeMixed r α c b b' l l' H σ := by
  wlog lt : v₁ < v₂ generalizing h k v₁ v₂ a₁ a₂ X₁ X₂ with sym
  · have ne : v₁ ≠ v₂ := fun h' => by subst h'; exact hk' (SevenNoSink.looks_same S₁.since.took.look S₂.since.took.look)
    exact sym hk hh fk fh hk'.symm S₂ S₁ (by omega)
  have H1 := C.back.1 h (D.inner σ hh.1)
  have H2 := C.back.1 k (D.inner σ hk.1)
  obtain ⟨rfl, e1⟩ := nearMeetsHome_read D hf.1 hf.2 hh.1 hh.2 fh S₁.since (F.2 v₁ S₁.late S₁.since.lt.le) H1
  obtain ⟨rfl, e2⟩ := nearMeetsHome_read D hf.1 hf.2 hk.1 hk.2 fk S₂.since (F.2 v₂ S₂.late S₂.since.lt.le) H2
  have eX : X₁ = X₂ := by unfold row at e1 e2; linarith
  subst eX
  -- the first of the two read its own colour
  have R1 := S₁.since.room D hh.1 (.inl ⟨hh.2, rfl, rfl⟩) lt.le S₂.since.lt.le
  have R2 := room_other D S₂.since.took.views hh.1 hk' (.inl ⟨hh.2, rfl, rfl⟩)
  have ch : w.1.col f = w.1.col h := nearMeetsHome_hue (mem_palette w.1.col f) (mem_palette w.1.col h) (abs_le.2 R1.1) (abs_le.2 R2.1)
  have T1 := S₁.since.took
  rw [ch] at T1
  have c1 := T1.close D hh.1
  have b1 := nearMeetsHome_by D hf.1 hf.2 hh.1 hh.2 fh F S₁ H1
  have b2 := nearMeetsHome_by D hf.1 hf.2 hk.1 hk.2 fk F S₂ H2
  by_cases ck : w.1.col k = w.1.col f
  · -- both read their own colour, so one is closest to `b`, the other one to `b'`
    left
    have T2 := S₂.since.took
    rw [← ck] at T2
    have hc := ch.symm.trans ck.symm
    rcases c1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;> rcases T2.close D hk.1 with ⟨-, c2⟩ | ⟨-, c2⟩
    · exact absurd ((nearMeetsHome_close D hk.1 hh.1 hk'.symm hc.symm).2 c1) ((nearMeetsHome_close D hh.1 hk.1 hk' hc).2 c2).asymm
    · exact nearMeetsHome_mid hk hf hh ck ch.symm ((nearMeetsHome_close D hf.1 hk.1 fk ck.symm).1 c2) ((nearMeetsHome_close D hf.1 hh.1 fh ch).2 c1) F.1 b2 b1
    · exact nearMeetsHome_mid hh hf hk ch.symm ck ((nearMeetsHome_close D hf.1 hh.1 fh ch).1 c1) ((nearMeetsHome_close D hf.1 hk.1 fk ck.symm).2 c2) F.1 b1 b2
    · exact absurd ((nearMeetsHome_close D hk.1 hh.1 hk'.symm hc.symm).1 c1) ((nearMeetsHome_close D hh.1 hk.1 hk' hc).1 c2).asymm
  by_cases hold : HalfHolds r α c b' H σ
  · exact .inl hold
  refine .inr ⟨hold, f, h, k, ⟨hf, hh, hk⟩, ⟨F.1, ⟨b1, fun h1 => hold ?_⟩, b2⟩, ⟨ch.symm, ck⟩, fh, by rw [ch]; exact c1⟩
  exact ⟨f, h, k, ⟨⟨hf.1, hh.1, hk.1⟩, ⟨hf.2, hh.2, hk.2⟩, ⟨fh, fk.symm, hk'.symm⟩, .inl ⟨ck, ch ▸ ck⟩⟩, F.1, b1, b2, fun _ => h1⟩

/-- The followers of the half of `l'` beside one of them rest at `t`; `m` of them for `n ≥ 2 m + 4`. -/
theorem nearMeetsHome_rest (C : NearMeetsCome r α c b' l' H t σ) (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (h : NearMeetsLookRest r α c b' t) {m : ℕ} (hn : 2 * m + 4 ≤ w.1.n) :
    ∃ A : Finset (Fin w.1.n), A.card = m ∧ ∀ f ∈ A, (Fo r α c f ∧ Own b' (plc r α c 0 f).1) ∧ (tgt r α c t f).2 = (plc r α c t f).2 := by
  obtain ⟨ν, hν, rest⟩ := h
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have four : m ≤ ((halfOf (plc r α c t) b').erase ν).card := by
    have := nearMeets_half tm D.even (k := m + 1) (by omega) (D.lead' t).1
    rw [Finset.card_erase_of_mem hν]; omega
  obtain ⟨A, hA, hm⟩ := Finset.exists_subset_card_eq four
  refine ⟨A, hm, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 (hA hf)
  have inn := SevenLooseHalt.inner_of tm (mem_half.1 h2).1
  exact ⟨⟨D.inner 0 inn, by rw [D.column 0 inn]; exact (mem_half.1 h2).2⟩, by rw [rest f h2 h1]⟩

/-- One of three stays, as a set. -/
theorem nearMeetsHome_pick (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) {A : Finset (Fin w.1.n)} (hA : A.card = 3)
    (hr : ∀ f ∈ A, (Fo r α c f ∧ Own b' (plc r α c 0 f).1) ∧ (tgt r α c t f).2 = (plc r α c t f).2) : ∃ f ∈ A, NearMeetsHomeStays r α c H t σ f := by
  obtain ⟨j, hj⟩ := nearMeetsHome_few C O hT (fun j => (A.orderIsoOfFin hA j : Fin w.1.n)) (fun i j h => (A.orderIsoOfFin hA).injective (Subtype.ext h))
    (fun j => (hr _ (A.orderIsoOfFin hA j).2).1) fun j => (hr _ (A.orderIsoOfFin hA j).2).2
  exact ⟨_, (A.orderIsoOfFin hA j).2, hj⟩

/-- **Twelve robots or more: the half of `l'` holds `H` at the homecoming**, if all of it but one rest at `t`. -/
theorem nearMeetsHome_twelve (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n12 : 12 ≤ w.1.n) (home : (plc r α c t l).1 = b) (h : NearMeetsLookRest r α c b' t) :
    HalfHolds r α c b' H σ := by
  obtain ⟨A, hA, hr⟩ := nearMeetsHome_rest C O.duo home h (m := 4) (by omega)
  obtain ⟨A₁, s1, k1⟩ := Finset.exists_subset_card_eq (show 3 ≤ A.card by omega)
  obtain ⟨f, f1, F⟩ := nearMeetsHome_pick C O hT k1 fun f hf => hr f (s1 hf)
  have k2 : (A.erase f).card = 3 := by rw [Finset.card_erase_of_mem (s1 f1)]; omega
  obtain ⟨g, g1, G⟩ := nearMeetsHome_pick C O hT k2 fun g hg => hr g (Finset.mem_of_mem_erase hg)
  obtain ⟨h, h1⟩ := Finset.card_pos.1 (show 0 < ((A.erase f).erase g).card by rw [Finset.card_erase_of_mem g1]; omega)
  obtain ⟨hg, h1⟩ := Finset.mem_erase.1 h1
  obtain ⟨hf, h1⟩ := Finset.mem_erase.1 h1
  obtain ⟨gf, g1⟩ := Finset.mem_erase.1 g1
  exact nearMeetsHome_two C O hT (hr f (s1 f1)).1 (hr g g1).1 (hr h h1).1 gf.symm hf.symm hg.symm F G (hr h h1).2

/-- **Ten robots or more: the half of `l'` holds `H` at the homecoming, or `NearMeetsHomeMixed` there**, if all of it but one rest at `t`. -/
theorem nearMeetsHome_ten (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (home : (plc r α c t l).1 = b) (h : NearMeetsLookRest r α c b' t) :
    HalfHolds r α c b' H σ ∨ NearMeetsHomeMixed r α c b b' l l' H σ := by
  obtain ⟨A, hA, hr⟩ := nearMeetsHome_rest C O.duo home h (m := 3) (by omega)
  obtain ⟨f, f1, F⟩ := nearMeetsHome_pick C O hT hA hr
  obtain ⟨h, k, hk, e⟩ := Finset.card_eq_two.1 (show (A.erase f).card = 2 by rw [Finset.card_erase_of_mem f1]; omega)
  obtain ⟨hf, h1⟩ := Finset.mem_erase.1 (show h ∈ A.erase f by rw [e]; simp)
  obtain ⟨kf, k1⟩ := Finset.mem_erase.1 (show k ∈ A.erase f by rw [e]; simp)
  rcases nearMeetsHome_kind C O hT (hr h h1).1.1 (hr h h1).1.2 (hr h h1).2 with S | ⟨_, _, _, S⟩
  · exact .inl (nearMeetsHome_two C O hT (hr f f1).1 (hr h h1).1 (hr k k1).1 hf.symm kf.symm hk F S (hr k k1).2)
  rcases nearMeetsHome_kind C O hT (hr k k1).1.1 (hr k k1).1.2 (hr k k1).2 with S' | ⟨_, _, _, S'⟩
  · exact .inl (nearMeetsHome_two C O hT (hr f f1).1 (hr k k1).1 (hr h h1).1 kf.symm hf.symm hk.symm F S' (hr h h1).2)
  · exact nearMeetsHome_one C O.duo (hr f f1).1 (hr h h1).1 (hr k k1).1 hf.symm kf.symm hk F S S'

/-! ## 3. The residual of case B -/

/-- **What is left of `OldFoll` at the homecoming at `σ`**: as `NearMeetsTenFoll`; for `n ≥ 12` the half of `l'` holds `H` at `σ`, for `n = 10` it does or `NearMeetsHomeMixed` holds there; and if this half holds `H` at `σ`, for any `n`, then `Meets` at `τ` comes
with `NearMeetsEnd`, and with `NearMeetsLeftLook` at the next look of `l'` if `l'` is at its end. -/
structure NearMeetsHomeFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t σ T : ℕ) : Prop where
  left : NearMeetsTenFoll r α c b b' l l' H t σ T
  ten : 10 ≤ w.1.n → HalfHolds r α c b' H σ ∨ NearMeetsHomeMixed r α c b b' l l' H σ
  twelve : 12 ≤ w.1.n → HalfHolds r α c b' H σ
  why : Ended r α c b b' l l' σ T ∨ ∃ τ ≤ T, NearMeetsLeftState r α c b b' l l' H σ τ T ∧
    (HalfHolds r α c b' H σ → NearMeetsEnd r α c b b' l l' H τ ∧ (AtEnd r α c b' l' H τ → ∃ u ≤ T, NearMeetsLeftLook r α c b' l l' H τ u))

/-- **`FollLeft` after the first last step**: over in time, or `NearMeetsHomeFoll`. -/
theorem nearMeetsHome_foll (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) (hσ : σ ≤ T₁) (F : FollLeft r α c b b' l l' H σ T₁)
    (hE' : r.EpochsBetween (nearMeetsLeftEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsHomeFoll r α c b b' l l' H t σ T := by
  have hT := epochs_le hE'
  have sT := hσ.trans hT
  have F' := nearMeetsLeft_foll C O n8 hB hN hJ K st first hE home R L hσ F hE'
  have rest := fun n10 : 10 ≤ w.1.n => nearMeetsTen_rest C O sT n10 hB hN K st first hE home R L
  refine ⟨⟨F', fun n10 => ⟨rest n10, nearMeetsTen_one_on C O sT n10 home (rest n10)⟩, fun n12 => nearMeetsLook_two_on C O sT n12 home (rest (by omega))⟩,
    fun n10 => nearMeetsHome_ten C O sT n10 home (rest n10), fun n12 => nearMeetsHome_twelve C O sT n12 home (rest (by omega)), ?_⟩
  rcases F.why with h | ⟨τ, a1, ⟨-, M⟩ | ⟨h, -⟩⟩
  · exact .inl (h.mono le_rfl hT)
  swap
  · obtain ⟨g, hg, gH⟩ := F'.some
    exact absurd gH (h g hg)
  right
  have hE' := epochs_earlier a1 hE'
  unfold nearMeetsLeftEpochs nearMeetsEpochs at hE'
  have E0 := epochs_fewer hE' (Nat.le_add_left _ _)
  have hE' := epochs_fewer hE' (Nat.le_add_right _ _)
  have E1 := epochs_fewer hE' (Nat.le_add_right _ _)
  have E2 := epochs_fewer hE' ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  have E3 := epochs_fewer hE' ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  have E4 := epochs_fewer hE' ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  have key : HalfHolds r α c b' H σ → NearMeetsEnd r α c b b' l l' H τ ∧ (AtEnd r α c b' l' H τ → ∃ u ≤ T, NearMeetsLeftLook r α c b' l l' H τ u) := fun S =>
    have G := nearMeets_end O n8 hB hN hJ F.old.1 S M E2
    ⟨G, fun h => nearMeetsLeft_looks O n8 hB hN hJ G.hold h E0⟩
  exact ⟨τ, a1.trans hT, ⟨meets_left O n8 hB hN hJ C.back M E1, ⟨SevenLastHomeOutHalf.sunkHalf_of O n8 hB hN hJ E3, SevenLastHomeOutHalf.sunkHalf_of O.symm n8 hB.symm hN hJ E3⟩,
    ⟨SevenLastHomeOutHalfServed.halfStep_of O n8 hB hN hJ E4, SevenLastHomeOutHalfServed.halfStep_of O.symm n8 hB.symm hN hJ E4⟩, fun n14 => key (F'.hold n14)⟩, key⟩

/-- **What is left of `NearMeetsTenOut`**: with `NearMeetsHomeFoll` for the old targets of followers; `OldLead` and `Falsely` as they are. -/
structure NearMeetsHomeOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, NearMeetsHomeFoll r α c b b' l l' H t σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ TwoIn r α c b)

/-- **`NearMeetsHomeOut` is contained in `NearMeetsTenOut`.** -/
theorem NearMeetsHomeOut.nearMeetsTenOut (h : NearMeetsHomeOut r α c b b' l l' X t T) : NearMeetsTenOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.left) id⟩, h4⟩) id⟩

/-- `NearBothOut` up to `T₁`, and `nearMeetsLeftEpochs` more: over in time, or `NearMeetsHomeOut`. -/
theorem nearMeetsHome_out_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : NearBothOut r α c b b' l l' X t T₁)
    (hE' : r.EpochsBetween (nearMeetsLeftEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsHomeOut r α c b b' l l' X t T := by
  have hT := epochs_le hE'
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans hT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, calm, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp (fun h => nearMeetsHome_foll ⟨by omega, home', L.out, calm, h.1.old.1.home⟩ O n8 hB hN hJ K st first hE home R L h3 h.1 hE')
      fun h => SevenLastHomeOutFoll.oldLead_mono h hT⟩, calm, h6⟩
  · refine .inr ⟨⟨H, h5, h6, τ, h7, h8.trans hT, h9⟩, fun h2 => drop_split O n8 hB hN hJ h2 h5 (epochs_earlier h3 (epochs_fewer hE' ?_))⟩
    unfold nearMeetsLeftEpochs nearMeetsEpochs nearMeetsEndEpochs; omega

/-- **`OutLeft` at the first last step: over in time or `NearMeetsHomeOut`**, any even `n ≥ 8`, any colours. -/
theorem nearMeetsHome_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsHomeOut r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold nearMeetsLeftAll at hE
  have hE₀ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases nearBoth_over_or_out D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (nearMeetsHome_out_of O n8 hB hN hJ K st first hE₀ home home' R h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearMeetsHomeOut`, or `InLess` as it is. -/
def NearMeetsHomeHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearMeetsHomeOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearMeetsHomeHome` is contained in `NearMeetsTenHome`.** -/
theorem NearMeetsHomeHome.nearMeetsTenHome (h : NearMeetsHomeHome r α c b b' l l' t T) : NearMeetsTenHome r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp NearMeetsHomeOut.nearMeetsTenOut id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearMeetsHomeHome` for one of the leaders. -/
theorem nearMeetsHome_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsHomeHome r α c b b' l l' t T ∨ NearMeetsHomeHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold nearMeetsLeftAll at hE
  have hE₀ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutNearBoth.nearBoth_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => nearMeetsHome_out_of O n8 hB hN hJ K st first hE₀ home home' R h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => nearMeetsHome_out_of O.symm n8 hB.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE₀ home' home R h hE₂) id⟩)

end SevenLastHomeOutMeetsHome

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
