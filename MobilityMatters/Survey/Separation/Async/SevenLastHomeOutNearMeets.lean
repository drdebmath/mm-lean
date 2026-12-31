module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutNearBoth
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfServed

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the leader that is back is on the height of the homecoming, and what is left of `Meets`

Hub task 8006, after 7980 (`SevenLastHomeOutNearBoth.lean`), with the reductions of 7862 (`SevenLastHomeOutMeets.lean`), 7890 (`SevenLastHomeOutHalf.lean`) and 7906 (`SevenLastHomeOutHalfServed.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of
Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: items (2) and (3) of the
task are proved; item (1), `Meets`, is reduced to a smaller residual and is **not** closed.

The first last step is at `t`: both leaders are exactly on their base columns, a height `X` is read, and `l'` has its target outside, on its height `h' ≤ X - 3/4` (`OutLeft`).  At `σ` there is a homecoming on `H`, and `l'` looked at none between `t` and `σ`
(`NearMeetsCome`).  *Case (a)*: `l` is at its end `(b, H)`; *case (b)*: `l` goes in along its home line; *case (c)*: no follower has its target on `H`.  `Back` at `τ`: the first time after `σ` that no leader is outside.  `Meets`: `Back`, beside a follower that rests on `H`,
while another follower is off `H` or has its old target off `H`.  All results are for runs that are not over up to `T`; "over in time" is the other case.

## Results

1. **Item (2)**, `nearMeets_height`, even `n ≥ 8`, any colours: the leader that is back at `τ` rests exactly at `(b', H)` or `(b, H)`, on the height `H` of the homecoming at `σ`, in cases (a) and (b) alike.  So `Back` without a follower on `H` is no part of the residual any more.
2. **Item (3)**, `nearMeets_no_oldNear`: after `OldNear` or `OutOldNear` there is no case (c), on any height at any time up to `T`.
3. **Item (1), which followers rest on `H`**: of three followers of the half of `l'` that rest at `t` one rests on `H` at `σ`, whatever is read between (`nearMeets_few`).  So for `n ≥ 14` this half holds `H` at `σ`, or `Corner` holds at `t`, which needs three colours (`nearMeets_holds`).
4. **Item (1), the state at `τ`** (`nearMeets_end`), if the half of `l'` holds `H` at `σ`: `NearMeetsEnd`.  This half still holds `H`; and `l'` rests at `(b', H)`; or `l'` goes straight down from there, `l` rests at `(b, H)`, the half of `l'` does not hold `H` with two colours,
   the leaders share a colour that no follower has, and the followers have two colours or more.  With two colours in all and `n ≥ 14` only the first is left (`NearMeetsState.two`).
5. **The residual** (`nearMeets_over_or_out`, and `nearMeets_over_or_home` for case B with both leaders home): over in time, or `NearMeetsOut`: as `NearBothOut`, but `FollLeft` is now `NearMeetsFoll`: `Ended`, or `NearMeetsState` at some `τ`; and in `Falsely` all followers of the
   half of `l` have one colour.  `NearMeetsOut` is contained in `NearBothOut` and in `OutMeets`, and `NearMeetsHome` in `NearBothHome`.

## Why

* **The height.**  By `nearBoth_never` some follower has its target on `H` at `σ`.  It is on `H` there, so it rests, and `Back` says that the leader that is back is on the height of every follower that rested at `σ`.
* **Three followers.**  `l'` is not inside from `t` to `σ`, so its half gets new heights by last signals only (`kept_or_took`), and no three followers that rest at one time all get one (`not_three`).  One that gets none is still at rest at `σ`, and all followers are on `H` then.
* **The half of `l'`.**  All its followers but the nearest one rest at `t`, or this one misreads there and is low (`nearMeets_kept`); the second gives `Corner` for `n ≥ 10` (`corner_of_low`, which asks nothing of the targets at `σ`).  For `n ≥ 14` five followers or more rest, so three of them rest on `H`.
* **The way of `l'`** (`nearMeets_run`).  At `σ` it looks at a homecoming and goes in along its home line.  While a leader is outside its later looks are bad ones: it goes on along the line, or its target is `Past` the line and the start is over (`trio_ends`), or it goes straight down from its end.
* **Straight down** (`nearMeets_end`): `low_ends` excludes a half with two colours, `low_apart` gives the common colour of the leaders, and `pair_ends` excludes that all followers have one colour, as neither leader is inside.

## Status

PROVED: proved here in full, from the accepted files.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`, *Fourteen* is `n14 : 14 ≤ n`.  *Low* is `hB : Low` (at the start no
leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low and `hJ` (a lower bound for `J`); *Frame* is `hF : IsFrame` at the start.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both
leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Left* is `L : OutLeft` at `t`.  *Come* is `C : NearMeetsCome` (it contains that `l'` is home at `t`), *Until* is `hT : σ ≤ T`.  *Called* is `C : Called` at `σ`.  *Late* is `hE` with `outEpochs N` epochs between `t` and `T`.
Other numbers of epochs are in the last column.  In an open run "over in time" is a contradiction, so it does not appear in the conclusions with Open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearMeets_over_or_home`** | Duo, Eight, Frame, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `NearMeetsHome` for one of the two leaders; `nearMeetsAll` from `t` on |
| **`nearMeets_over_or_out`** | Duo, Eight, Frame, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `NearMeetsOut`; `nearMeetsAll` from `t` on |
| `nearMeets_out_of` | Open, Eight, Bounds, Rooted, Late, Home, Read, `h : NearBothOut` up to `T₁`, `hE'` from `T₁` on | PROVED: `NearMeetsOut`; `nearMeetsEpochs` |
| `NearMeetsOut.nearBothOut`; `NearMeetsOut.outMeets`; `NearMeetsHome.nearBothHome`; `NearMeetsFoll.follMeets` | `h`, the smaller residual | PROVED: `NearBothOut`; `OutMeets`; `NearBothHome`; `FollMeets` |
| **`nearMeets_foll`** | Come, Open, Eight, Bounds, Rooted, Late, `home`, Read, Left, `hσ : σ ≤ T₁`, `F : FollLeft` up to `T₁`, `hE'` from `T₁` on | PROVED: `NearMeetsFoll`; `nearMeetsEpochs` |
| `NearMeetsState.two` | `h : NearMeetsState`, Duo, Fourteen, `h2` (two colours) | PROVED: `l'` rests at `(b', H)`, and its half holds `H` |
| **`nearMeets_end`** | Open, Eight, Bounds, Called, `S : HalfHolds` for the half of `l'` at `σ`, `M : Meets`, `hE` from `τ` on | PROVED: `NearMeetsEnd` at `τ`; `nearMeetsEndEpochs` |
| `NearMeetsEnd.two` | `h : NearMeetsEnd`, `h2` (two colours) | PROVED: `l'` rests at `(b', H)` |
| **`nearMeets_run`** | Open, Bounds, Called, `S : HalfHolds` as before, `hx` (a leader is outside at all times from `σ` on before `τ`), `hE` from `τ` on | PROVED, over time; `1 + goneEpochs` |
| `nearMeets_sinks_mix` | `hb` (`b ≠ 0`), `h : Sinks`, `b0`, `b1` (`0 ≤ β ≤ 1`) | PROVED, numbers |
| **`nearMeets_holds`** | Come, Open, Until, Fourteen, Low, Rooted, Late, `home`, Read, Left | PROVED: `Corner` at `t`, or the half of `l'` holds `H` at `σ` |
| `nearMeets_kept` | Open, Eight, Low, Rooted, Late, Home, Read, `low` (`l'` is at `X - 3/4` or lower) | PROVED: `LowReads`, or all of the half of `l'` but one rest at `t` |
| `nearMeets_trio` | Duo, `fo`, `own`, `ne` (three different followers of the half of `b'`), `h` (they rest on `H`) | PROVED: `HalfHolds`, one state |
| **`nearMeets_few`** | Come, Open, Until, `F`, `inj`, `fo` (three followers of the half of `l'`), `rest` (they rest at `t`) | PROVED: one of them rests on `H` at `σ` |
| **`nearMeets_height`** | Come, Open, Until, Eight, Low, Rooted, Late, `home`, Read, Left, `S : Back` from `σ` to `τ` | PROVED: a leader rests at its end on `H` |
| **`nearMeets_no_oldNear`** | Open, Eight, Low, Rooted, Late, `home`, Read, Left, Until | PROVED: not case (c) together with `OldNear` or `OutOldNear` |
| `nearMeets_some` | Come, Open, Until, Eight, Low, Rooted, Late, `home`, Read, Left | PROVED: some follower has its target on `H` at `σ` |
| `NearMeetsCome.place` | Come, Duo, `h1`, `h2` (`t ≤ v ≤ σ`) | PROVED: `l'` is not inside at `v` |
| `nearMeets_half` | `h : Team`, `ho` (`n` even), `hn : 2 k + 2 ≤ n`, `hb` (a base) | PROVED: a half has `k` followers or more |
| `NearMeetsCome`, `NearMeetsEnd`, `NearMeetsState`, `NearMeetsFoll`, `NearMeetsOut`, `NearMeetsHome`, `nearMeetsEndEpochs`, `nearMeetsEpochs`, `nearMeetsAll` | | DEFINED |

All of this is proof; no simulation, no search and no other computation was run for this file.  `nearMeets_half` has the proof of `DupHalfFour.half_four_of` for any `k`, and `nearMeets_kept` a step of the proof of `CaseC.near`.  The accepted files are not changed.

**Not covered here.**

* **`Meets` is not closed**, for any `n`, and no run with it is given.  What is left of it at `τ` is `NearMeetsState`:
  * *`n ≥ 14`, `l'` at rest at its end, its half holds `H` with two colours*: `HalfAway` within one epoch, or `HalfStuck` later (`HalfStep`): a leader reads a service on `H` while an old target is pending.  Nothing is proved from there on.
  * *`n ≥ 14`, `l'` at rest at its end, its half holds `H` with one colour only*: nothing more than `MeetsLeft` says.
  * *`n ≥ 14`, `l'` on its way straight down*: three colours or more, and the leaders `Apart`; `SunkHalf` gives a `Dip` and a `Reunion` later, and nothing is proved from these.
  * *`n ≥ 14`, `Corner` at `t`*, three colours or more: only `MeetsLeft`, `SunkHalf` and `HalfStep`.
  * *`n = 8, 10, 12`*: only `MeetsLeft`, `SunkHalf`, `HalfStep` and `nearMeets_few`.
  * In all of these the other leader `l` may be inside, or above `H`, and followers of both halves may have old targets.
* The later reductions of `HalfAway` and `StuckOld` (7923, 7932, 7940) and of `Reunion` (7905, 7922, 7939, 7979) are not joined here.
* **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; taken over as they are.  `SevenLastHomeOutStaleStart.lean` (7990) closes the false starts that come from these states; it is not joined, as the import closure would be above the limit.
* **`OldLead`** (an old target of `l`, all followers at rest) is taken over as it is; **`Falsely`** too, but that the half of `l` has one colour, as in 7862.
* **Strictness**: the residuals are contained in the old ones; that they are strictly smaller is not proved.  The states that were taken out are over in time or do not occur in an open run.  Whether `NearMeetsOut` occurs at a first last step is not known.
* `NearMeetsState` is not a condition on the state at `τ` alone: `MeetsLeft`, `SunkHalf` and `HalfStep` also name later states.  `NearMeetsEnd` is one.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `NearMeetsHome` is stated for one only.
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

namespace SevenLastHomeOutNearMeets

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenSeenService (halfOf mem_half)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutNone (Calm still_or_out noneEpochs)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutMisread (CaseC Only kept_or_took rest_or_since not_three OldNear LowReads NearOne Took misread_took)
open SevenLastHomeOutLowReads (Corner corner_of_low)
open SevenLastHomeOutOldNear (OutOldNear)
open SevenLastHomeOutNearBoth (NearBothOut NearBothHome nearBoth_never nearBoth_over_or_out)
open SevenLastHomeOutBack (Past Falsely goneEpochs look_home)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (HalfHolds Out Ended AtEnd Back Meets FollLeft trio_ends look_tame_one)
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (Apart)
open SevenLastHomeOutHalf (low_apart lowEpochs steepMoves halfEpochs SunkHalf sunkHalf_of apart_symm)
open SevenLastHomeOutHalfServed (HalfStep halfStep_of servedStepEpochs two_not_apart)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)

/-! ## 1. The size of a half -/

/-- A half has `k` followers if `2 k + 2 ≤ n`, for even `n`. -/
theorem nearMeets_half {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} (h : Team x col e) (ho : ¬ Odd n) {k : ℕ} (hn : 2 * k + 2 ≤ n) (hb : Base n b) :
    k ≤ (halfOf x b).card := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hr : 2 * (k : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have key : ∃ g : Fin k → ℕ, Function.Injective g ∧ ∀ j, g j < n ∧ ¬ Base n ((g j : ℝ) - half n) ∧ Own b ((g j : ℝ) - half n) := by
    rcases (base_even ho).1 hb with rfl | rfl
    · refine ⟨fun j => n - (k + 1) + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = n - (k + 1) + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : n ≤ y + (k + 1) := by omega
      have a2 : y + 2 ≤ n := by omega
      have a1 : (n : ℝ) ≤ y + (k + 1) := by exact_mod_cast a1
      have a2 : (y : ℝ) + 2 ≤ n := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg (by linarith) (by linarith)
    · refine ⟨fun j => 1 + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = 1 + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : 1 ≤ y := by omega
      have a2 : y ≤ k := by omega
      have a1 : (1 : ℝ) ≤ y := by exact_mod_cast a1
      have a2 : (y : ℝ) ≤ k := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  obtain ⟨g, hg, hi⟩ := key
  choose f hf ef using fun j => h.foll_at (hi j).1 (hi j).2.1
  have inj : Function.Injective f := fun j j' h1 => hg (by
    have := (ef j).symm.trans ((congrArg (fun y => (x y).1) h1).trans (ef j'))
    exact_mod_cast (by linarith : (g j : ℝ) = g j'))
  have := Finset.card_le_card (show Finset.univ.image f ⊆ halfOf x b from fun y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact mem_half.2 ⟨hf j, by rw [ef j]; exact (hi j).2.2⟩)
  rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at this

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i g k q f f₁ f₂ f₃ : Fin w.1.n}
  {s t v x σ τ T T₁ N J : ℕ} {H B X : ℝ}

/-! ## 2. The homecoming after the first last step -/

/-- **The homecoming on `H` at `σ` after the first last step `t`**, whatever targets the followers have: `l'` is home at `t` with its target outside, and it looked at no homecoming before `σ`.  (`CaseC` without its field `none`.) -/
structure NearMeetsCome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t σ : ℕ) : Prop where
  le : t ≤ σ
  home : (plc r α c t l').1 = b'
  out : 0 < offs b' (tgt r α c t l').1
  calm : Calm r α c l' t σ
  back : HomeX (plc r α c σ) H

/-- `l'` is not inside from `t` to `σ`. -/
theorem NearMeetsCome.place (C : NearMeetsCome r α c b' l' H t σ) (D : Duo r α c e b b' l l') (h1 : t ≤ v) (h2 : v ≤ σ) : 0 ≤ offs b' (plc r α c v l').1 := by
  rcases still_or_out D C.home C.out C.calm v h1 h2 with h | h
  · rw [h, C.home, offs_base D.b0']
  · exact h.le

/-- **Some follower has its target on `H` at the homecoming**: case (c) does not occur (`nearBoth_never`). -/
theorem nearMeets_some (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) :
    ∃ g, Fo r α c g ∧ (tgt r α c σ g).2 = H := by
  by_contra none
  exact nearBoth_never ⟨C.le, C.home, C.out, C.calm, C.back, fun f hf h => none ⟨f, hf, h⟩⟩ O hT n8 hB hN K st first hE home R L

/-- **After `OldNear` or `OutOldNear` at the first last step there is no case (c)**, on any height at any time up to `T`. -/
theorem nearMeets_no_oldNear (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) (hT : σ ≤ T) :
    ¬ (CaseC r α c b' l' H t σ ∧ (OldNear r α c b' t ∨ OutOldNear r α c b b' l l' X t σ)) :=
  fun h => nearBoth_never h.1 O hT n8 hB hN K st first hE home R L

/-- **The height of the leader that is back is `H`**, in cases (a) and (b) alike: at `Back` one leader rests exactly at `(b', H)` or `(b, H)`, where `H` is the height of the homecoming at `σ`. -/
theorem nearMeets_height (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) (S : Back r α c b b' l l' σ τ) :
    AtEnd r α c b' l' H τ ∨ AtEnd r α c b l H τ := by
  obtain ⟨g, hg, gH⟩ := nearMeets_some C O hT n8 hB hN K st first hE home R L
  have g0 := C.back.1 g (O.duo.inner σ hg)
  obtain ⟨H', h1, h2⟩ := S.home
  obtain rfl : H = H' := g0.symm.trans (h2 g hg (gH.trans g0.symm))
  exact h1

/-! ## 3. Which followers rest on `H` at the homecoming -/

/-- **Of three followers of the half of `l'` that rest at `t`, one rests on `H` at the homecoming**, whatever is read between. -/
theorem nearMeets_few (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (F : Fin 3 → Fin w.1.n) (inj : Function.Injective F)
    (fo : ∀ j, Fo r α c (F j) ∧ Own b' (plc r α c 0 (F j)).1) (rest : ∀ j, (tgt r α c t (F j)).2 = (plc r α c t (F j)).2) : ∃ j, At r α c H σ (F j) := by
  have D := O.duo
  by_contra no
  push Not at no
  have only : ∀ j, Only r α c (F j) t σ := fun j v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) (fo j).1 (.inl (fo j).2) hl
  refine not_three D F inj (fun j => (fo j).1) rest only fun j => ?_
  rcases rest_or_since D (rest j) (only j) σ C.le le_rfl with ⟨h1, h2, -⟩ | ⟨v, _, _, tv, S, -⟩
  · have h3 := C.back.1 (F j) (D.inner σ (fo j).1)
    exact absurd ⟨h3, h2.trans ((h1 σ C.le le_rfl).symm.trans h3)⟩ (no j)
  · exact ⟨v, tv, S.lt, S.took.look, S.took.new⟩

/-- **Three followers of one half that rest on `H` hold it.** -/
theorem nearMeets_trio (D : Duo r α c e b b' l l') (fo : Fo r α c f₁ ∧ Fo r α c f₂ ∧ Fo r α c f₃) (own : Own b' (plc r α c 0 f₁).1 ∧ Own b' (plc r α c 0 f₂).1 ∧ Own b' (plc r α c 0 f₃).1)
    (ne : f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃) (h : At r α c H t f₁ ∧ At r α c H t f₂ ∧ At r α c H t f₃) : HalfHolds r α c b' H t := by
  obtain ⟨a1, a2, a3⟩ := fo
  obtain ⟨o1, o2, o3⟩ := own
  obtain ⟨n1, n2, n3⟩ := ne
  obtain ⟨h1, h2, h3⟩ := h
  have mk : ∀ {g k q}, Fo r α c g → Fo r α c k → Fo r α c q → Own b' (plc r α c 0 g).1 → Own b' (plc r α c 0 k).1 → Own b' (plc r α c 0 q).1 → g ≠ k → q ≠ g → q ≠ k →
      At r α c H t g → At r α c H t k → At r α c H t q → ((w.1.col q ≠ w.1.col g ∧ w.1.col q ≠ w.1.col k) ∨
        ((w.1.col k = w.1.col g ∧ w.1.col q = w.1.col g) ∧ |(plc r α c 0 k).1 - b'| < |(plc r α c 0 g).1 - b'| ∧ |(plc r α c 0 g).1 - b'| < |(plc r α c 0 q).1 - b'|)) → HalfHolds r α c b' H t :=
    fun f1 f2 f3 p1 p2 p3 m1 m2 m3 i1 i2 i3 kind => ⟨_, _, _, ⟨⟨f1, f2, f3⟩, ⟨p1, p2, p3⟩, ⟨m1, m2, m3⟩, kind⟩, i1, i2.by, i3.by, fun _ => i2⟩
  by_cases c12 : w.1.col f₁ = w.1.col f₂
  · by_cases c13 : w.1.col f₁ = w.1.col f₃
    · have c23 := c12.symm.trans c13
      rcases lt_or_gt_of_ne (apart D a1 a2 n1 (.inr rfl)) with d12 | d12 <;> rcases lt_or_gt_of_ne (apart D a1 a3 n2 (.inr rfl)) with d13 | d13 <;>
        rcases lt_or_gt_of_ne (apart D a2 a3 n3 (.inr rfl)) with d23 | d23
      · exact mk a2 a1 a3 o2 o1 o3 n1.symm n3.symm n2.symm h2 h1 h3 (.inr ⟨⟨c12, c23.symm⟩, d12, d23⟩)
      · exact mk a3 a1 a2 o3 o1 o2 n2.symm n3 n1.symm h3 h1 h2 (.inr ⟨⟨c13, c23⟩, d13, d23⟩)
      · exact absurd (d12.trans d23) (not_lt.2 d13.le)
      · exact mk a1 a3 a2 o1 o3 o2 n2 n1.symm n3 h1 h3 h2 (.inr ⟨⟨c13.symm, c12.symm⟩, d13, d12⟩)
      · exact mk a1 a2 a3 o1 o2 o3 n1 n2.symm n3.symm h1 h2 h3 (.inr ⟨⟨c12.symm, c13.symm⟩, d12, d13⟩)
      · exact absurd (d23.trans d12) (not_lt.2 d13.le)
      · exact mk a3 a2 a1 o3 o2 o1 n3.symm n2 n1 h3 h2 h1 (.inr ⟨⟨c23, c13⟩, d23, d13⟩)
      · exact mk a2 a3 a1 o2 o3 o1 n3 n1 n2 h2 h3 h1 (.inr ⟨⟨c23.symm, c12⟩, d23, d12⟩)
    · exact mk a1 a2 a3 o1 o2 o3 n1 n2.symm n3.symm h1 h2 h3 (.inl ⟨fun h => c13 h.symm, fun h => c13 (c12.trans h.symm)⟩)
  · by_cases c13 : w.1.col f₁ = w.1.col f₃
    · exact mk a1 a3 a2 o1 o3 o2 n2 n1.symm n3 h1 h3 h2 (.inl ⟨fun h => c12 h.symm, fun h => c12 (c13.trans h.symm)⟩)
    · exact mk a2 a3 a1 o2 o3 o1 n3 n1 n2 h2 h3 h1 (.inl ⟨c12, c13⟩)

/-- **All followers of the half of `l'` but the nearest one rest at the first last step, or this one misreads there and is low.** -/
theorem nearMeets_kept (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4) :
    LowReads r α c b' l' t ∨ ∃ ν ∈ halfOf (plc r α c t) b', ∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → tgt r α c t g = plc r α c t g := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨ν, a, V, h⟩ := SevenLastHomeOutNone.halfKept_at O (by omega) hB hN K st first hE
  rcases h with ⟨-, h⟩ | h
  · exact .inr ⟨ν, V.mem, h⟩
  left
  have h1 : (plc r α c t ν).2 + SevenSeenService.below w.1.col ν ≤ (plc r α c t l').2 + 1 / 3 := h.1
  have h2 : ¬ |gap w.1.col (plc r α c t) X ν| ≤ 1 / 4 := fun h2 => by
    have := (abs_le.1 h2).1
    unfold gap rowOf row at this
    unfold SevenSeenService.below at h1
    linarith
  have hν := SevenLooseHalt.inner_of tm (mem_half.1 V.mem).1
  rcases SevenLastHomeStrip.near_of_reads D home home' R with h3 | ⟨i, a, hc, hV, ha, -, h3⟩
  · exact absurd (h3 ν hν) h2
  obtain rfl : ν = i := by_contra fun h => h2 (h3 ν h hν)
  obtain ⟨a', X', ha', M, -⟩ := misread_took D ⟨hc, SevenLastHomeStrip.homes D home home', a, X, ha, hV⟩
  refine ⟨ν, a', X', ⟨V.mem, V.min⟩, ?_, ha', M⟩
  unfold rowOf row
  unfold SevenSeenService.below at h1
  linarith

/-- **Fourteen robots or more: the half of `l'` holds `H` at the homecoming**, or `Corner` at the first last step (which needs three colours). -/
theorem nearMeets_holds (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n14 : 14 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) :
    (∃ ν X, Corner r α c b' l l' ν X t) ∨ HalfHolds r α c b' H σ := by
  have D := O.duo
  rcases nearMeets_kept O (by omega) hB hN K st first hE home C.home R L.low with h | ⟨ν, hν, rest⟩
  · exact .inl (corner_of_low O C.le hT (by omega) hB hN K st first hE home C.home C.out L.level C.calm C.back h)
  right
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have fo : ∀ {g}, g ∈ halfOf (plc r α c t) b' → Fo r α c g ∧ Own b' (plc r α c 0 g).1 := fun {g} hg => by
    have h1 := SevenLooseHalt.inner_of tm (mem_half.1 hg).1
    exact ⟨D.inner 0 h1, by rw [D.column 0 h1]; exact (mem_half.1 hg).2⟩
  have five : 5 ≤ ((halfOf (plc r α c t) b').erase ν).card := by
    have := nearMeets_half tm D.even (k := 6) (by omega) (D.lead' t).1
    rw [Finset.card_erase_of_mem hν]; omega
  -- at most two of them do not rest on `H`
  have two : (((halfOf (plc r α c t) b').erase ν).filter fun g => ¬ At r α c H σ g).card ≤ 2 := by
    by_contra h
    obtain ⟨A, hA, hA3⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from not_le.1 h)
    have mem : ∀ j : Fin 3, _ := fun j => Finset.mem_filter.1 (hA (A.orderIsoOfFin hA3 j).2)
    obtain ⟨j, hj⟩ := nearMeets_few C O hT (fun j => (A.orderIsoOfFin hA3 j : Fin w.1.n)) (fun i j h => (A.orderIsoOfFin hA3).injective (Subtype.ext h))
      (fun j => fo (Finset.mem_erase.1 (mem j).1).2) fun j => by rw [rest _ (Finset.mem_erase.1 (mem j).1).2 (Finset.mem_erase.1 (mem j).1).1]
    exact (mem j).2 hj
  have sum := Finset.card_filter_add_card_filter_not (s := (halfOf (plc r α c t) b').erase ν) (fun g => At r α c H σ g)
  obtain ⟨f₁, m1, f₂, m2, f₃, m3, n1, n2, n3⟩ := Finset.two_lt_card.1 (show 2 < (((halfOf (plc r α c t) b').erase ν).filter fun g => At r α c H σ g).card by omega)
  obtain ⟨m1, h1⟩ := Finset.mem_filter.1 m1
  obtain ⟨m2, h2⟩ := Finset.mem_filter.1 m2
  obtain ⟨m3, h3⟩ := Finset.mem_filter.1 m3
  have g1 := fo (Finset.mem_erase.1 m1).2
  have g2 := fo (Finset.mem_erase.1 m2).2
  have g3 := fo (Finset.mem_erase.1 m3).2
  exact nearMeets_trio D ⟨g1.1, g2.1, g3.1⟩ ⟨g1.2, g2.2, g3.2⟩ ⟨n1, n2, n3⟩ ⟨h1, h2, h3⟩

/-! ## 4. The way of `l'` back beside a half that holds `H` -/

/-- A way straight down below `H` stays one. -/
theorem nearMeets_sinks_mix {b H β : ℝ} {p z : ℝ × ℝ} (hb : b ≠ 0) (h : Sinks b H p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Sinks b H (partWay p z β) z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  refine ⟨⟨by rw [e1, h1, h2]; ring, h2⟩, ?_, h4⟩
  show p.2 + β * (z.2 - p.2) ≤ H
  nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3), mul_nonneg b0 (sub_nonneg.2 h4.le)]

/-- **From the homecoming on, as long as a leader is outside**: the half of `l'` still holds `H`, and `l'` goes in along its home line or straight down from its end. -/
theorem nearMeets_run (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : SevenLastHomeOutBack.Called r α c b b' l l' H σ) (S : HalfHolds r α c b' H σ) (hx : ∀ x, σ ≤ x → x < τ → Out r α c b b' l l' x)
    (hE : r.EpochsBetween (1 + goneEpochs J N) τ T) : ∀ x, σ + 1 ≤ x → x ≤ τ →
      HalfHolds r α c b' H x ∧ (Along b' H (plc r α c x l') (tgt r α c x l') ∨ Sinks b' H (plc r α c x l') (tgt r α c x l')) := by
  have D := O.duo
  have τT := epochs_le hE
  obtain ⟨g, k, q, W, F⟩ := S
  have key : ∀ x, σ + 1 ≤ x → x ≤ τ → Holds r α c H g k q x ∧ (Along b' H (plc r α c x l') (tgt r α c x l') ∨ Sinks b' H (plc r α c x l') (tgt r α c x l')) := by
    intro x h
    induction x, h using Nat.le_induction with
    | base =>
      intro h
      obtain ⟨h1, h2⟩ := look_home D C.look C.home
      refine ⟨F.next W O (by omega) C.out.le, .inl ?_⟩
      rw [(D.look C.look).2.1]
      exact ⟨C.home.2.1 b' l' (D.lead' σ), h1, h2⟩
    | succ x h ih =>
      intro h'
      obtain ⟨i1, i2⟩ := ih (by omega)
      have ben : Beneath b' H (plc r α c x l') := by
        rcases i2 with i2 | ⟨⟨a1, -⟩, a2, -⟩
        · exact .of_line i2.1
        · refine ⟨a1.ge, ?_⟩
          rw [a1, min_eq_right (by norm_num)]; linarith
      have i1' := i1.next W O (by omega) ben.1
      refine ⟨i1', ?_⟩
      rcases D.one x l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        exact i2.imp (fun h => h.mix D.b0' b0 b1) fun h => nearMeets_sinks_mix D.b0' h b0 b1
      · have T1 := look_tame_one O (by omega) hl W.foll.1 i1.1.1 (hx x (by omega) (by omega))
        rcases T1.cases D.b0' ben with h1 | h1 | h1
        · rw [e1]; exact .inl h1
        · exact (trio_ends O hB hN hJ W i1' (by rw [e1]; exact ben) h1 (epochs_earlier h' hE)).elim
        · rw [e1]; exact .inr h1
  exact fun x h1 h2 => ⟨⟨g, k, q, W, (key x h1 h2).1⟩, (key x h1 h2).2⟩

/-- **What `Meets` is beside a half of `l'` that holds `H`**, a condition on the state at `τ`: this half still holds `H`; and `l'` rests at its end `(b', H)`; or `l'` goes straight down from its end, and then `l` rests at its end `(b, H)`, the
half of `l'` does not hold `H` with two colours, the leaders share a colour that no follower has, and the followers have two colours or more. -/
structure NearMeetsEnd (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ : ℕ) : Prop where
  hold : HalfHolds r α c b' H τ
  lead : AtEnd r α c b' l' H τ ∨ ((AtEnd r α c b l H τ ∧ Sinks b' H (plc r α c τ l') (tgt r α c τ l')) ∧ ¬ Split r α c b' H τ ∧ Apart r α c l l' ∧ Hues r α c)

/-- With two colours `l'` rests at its end. -/
theorem NearMeetsEnd.two (h : NearMeetsEnd r α c b b' l l' H τ) (h2 : (palette w.1.col).card = 2) : AtEnd r α c b' l' H τ :=
  h.lead.resolve_right fun ⟨_, _, A, hu⟩ => two_not_apart h2 hu A

/-- The epochs of `nearMeets_end`. -/
def nearMeetsEndEpochs (n κ : ℕ) (ρ : ℝ) (J N S : ℕ) : ℕ := (1 + goneEpochs J N) + ((goneEpochs J N + lowEpochs J N S (steepMoves n κ ρ)) + (1 + SevenLastAloneAfter.darkEpochs J N))

/-- **`Meets` after a homecoming at which the half of `l'` holds `H`**: over in time, or `NearMeetsEnd`. -/
theorem nearMeets_end (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : SevenLastHomeOutBack.Called r α c b b' l l' H σ) (S : HalfHolds r α c b' H σ) (M : Meets r α c b b' l l' H σ τ)
    (hE : r.EpochsBetween (nearMeetsEndEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) τ T) : NearMeetsEnd r α c b b' l l' H τ := by
  have D := O.duo
  unfold nearMeetsEndEpochs at hE
  have E1 : r.EpochsBetween (1 + goneEpochs J N) τ T := epochs_fewer hE (Nat.le_add_right _ _)
  have E2 : r.EpochsBetween (goneEpochs J N + lowEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) τ T := epochs_fewer hE (by omega)
  have E3 : r.EpochsBetween (1 + SevenLastAloneAfter.darkEpochs J N) τ T := epochs_fewer hE (by omega)
  obtain ⟨S', way⟩ := nearMeets_run O hB hN hJ C S M.back.before E1 τ M.back.soon.1 le_rfl
  refine ⟨S', ?_⟩
  rcases M.ends with ⟨h, -⟩ | ⟨h, -⟩
  · exact .inl h
  rcases way with ⟨a1, a2, a3⟩ | way
  · left
    have k1 := le_antisymm M.back.not_out.2 a1.1.1
    have k2 := le_antisymm (a3.trans M.back.not_out.2) a2.1.1
    exact ⟨Prod.ext (offs_inj D.b0' (k1.trans (offs_base D.b0').symm)) (by rw [a1.2, k1]; ring), Prod.ext (offs_inj D.b0' (k2.trans (offs_base D.b0').symm)) (by rw [a2.2, k2]; ring)⟩
  right
  obtain ⟨⟨o1, o2⟩, y1, y2⟩ := way
  have ben : Beneath b' H (plc r α c τ l') := ⟨o1.ge, by rw [o1, min_eq_right (by norm_num)]; linarith⟩
  have low : Below b' H (tgt r α c τ l') := ⟨o2.ge, .inl (by rw [o2, min_eq_right (by norm_num)]; linarith)⟩
  refine ⟨⟨h, ⟨o1, o2⟩, y1, y2⟩, fun S2 => low_ends O hB hN hJ S2 ben low (epochs_fewer E1 (Nat.le_add_left _ _)), apart_symm (low_apart O.symm n8 hB.symm hN hJ S' ben low E2), ?_⟩
  by_contra h1
  obtain ⟨f, hf, -, off⟩ := M.old
  have hne : (tgt r α c τ f).2 ≠ H := fun h => off ⟨by
    obtain ⟨⟨β, -, -, h1⟩, h2 | h2⟩ := M.back.foll f hf
    · rw [h1, C.home.1 f (D.inner σ hf), ← h2, h]; ring
    · exact h2.symm.trans h, h⟩
  have z : offs b (b, H).1 = 0 := offs_base D.b0
  exact pair_ends O n8 hB hN hJ h1 (pair_of D h1 S') hf hne (by rw [h.1, h.2]; exact ⟨z.ge, z.ge⟩) ⟨o1.ge, o2.ge⟩ E3

/-! ## 5. The residual of case B -/

/-- **What is left of `Meets` at `τ`**, after the first last step `t` and the homecoming at `σ`: `MeetsLeft`; what follows a leader below its line or at its end beside its half (`SunkHalf`, `HalfStep`), for both leaders; and for fourteen robots or more
`NearMeetsEnd`, or `Corner` at `t`. -/
structure NearMeetsState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t σ τ T : ℕ) : Prop where
  meets : MeetsLeft r α c b b' l l' H σ τ T
  sunk : SunkHalf r α c b b' l l' τ T ∧ SunkHalf r α c b' b l' l τ T
  half : HalfStep r α c b b' l l' τ T ∧ HalfStep r α c b' b l' l τ T
  wide : 14 ≤ w.1.n → (∃ ν X, Corner r α c b' l l' ν X t) ∨ NearMeetsEnd r α c b b' l l' H τ

/-- **Two colours, fourteen robots or more**: `l'` rests at its end `(b', H)`, and its half holds `H`. -/
theorem NearMeetsState.two (h : NearMeetsState r α c b b' l l' H t σ τ T) (D : Duo r α c e b b' l l') (n14 : 14 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) :
    AtEnd r α c b' l' H τ ∧ HalfHolds r α c b' H τ := by
  rcases h.wide n14 with ⟨ν, X, C⟩ | h
  · have := C.three D (by omega)
    omega
  · exact ⟨h.two h2, h.hold⟩

/-- **What is left of `OldFoll` at the homecoming at `σ`**, after the first last step `t`: as `FollLeft`, but some follower rests on `H`; of three followers of the half of `l'` that rest at `t` one rests on `H`; and `Ended`, or `NearMeetsState` at some `τ`.
There is no case `Back` without a follower on `H`. -/
structure NearMeetsFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t σ T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H σ
  aim : Past b H (tgt r α c σ l) → ¬ HalfHolds r α c b H σ
  some : ∃ g, Fo r α c g ∧ (tgt r α c σ g).2 = H
  few : ∀ F : Fin 3 → Fin w.1.n, Function.Injective F → (∀ j, Fo r α c (F j) ∧ Own b' (plc r α c 0 (F j)).1) → (∀ j, (tgt r α c t (F j)).2 = (plc r α c t (F j)).2) → ∃ j, At r α c H σ (F j)
  why : Ended r α c b b' l l' σ T ∨ ∃ τ ≤ T, NearMeetsState r α c b b' l l' H t σ τ T

/-- **`NearMeetsFoll` is contained in `FollMeets`.** -/
theorem NearMeetsFoll.follMeets (h : NearMeetsFoll r α c b b' l l' H t σ T) : FollMeets r α c b b' l l' H σ T :=
  ⟨h.old, h.aim, h.why.imp id fun ⟨τ, h1, h2⟩ => ⟨τ, h1, .inl ⟨h.some, h2.meets⟩⟩⟩

/-- The epochs of `nearMeets_foll`. -/
def nearMeetsEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ :=
  meetEpochs n κ ρ B J N S + (nearMeetsEndEpochs n κ ρ J N S + (halfEpochs J N S (steepMoves n κ ρ) + servedStepEpochs n κ ρ B J N S))

/-- **`FollLeft` after the first last step**: over in time, or `NearMeetsFoll`. -/
theorem nearMeets_foll (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) (hσ : σ ≤ T₁) (F : FollLeft r α c b b' l l' H σ T₁)
    (hE' : r.EpochsBetween (nearMeetsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsFoll r α c b b' l l' H t σ T := by
  have hT := epochs_le hE'
  have sT := hσ.trans hT
  obtain ⟨g, hg, gH⟩ := nearMeets_some C O sT n8 hB hN K st first hE home R L
  refine ⟨F.old, F.aim, ⟨g, hg, gH⟩, nearMeets_few C O sT, ?_⟩
  rcases F.why with h | ⟨τ, a1, ⟨-, M⟩ | ⟨h, -⟩⟩
  · exact .inl (h.mono le_rfl hT)
  swap
  · exact absurd gH (h g hg)
  right
  have hE' := epochs_earlier a1 hE'
  unfold nearMeetsEpochs at hE'
  have E1 := epochs_fewer hE' (Nat.le_add_right _ _)
  have E2 := epochs_fewer hE' ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  have E3 := epochs_fewer hE' ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  have E4 := epochs_fewer hE' ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  exact ⟨τ, a1.trans hT, meets_left O n8 hB hN hJ C.back M E1, ⟨sunkHalf_of O n8 hB hN hJ E3, sunkHalf_of O.symm n8 hB.symm hN hJ E3⟩,
    ⟨halfStep_of O n8 hB hN hJ E4, halfStep_of O.symm n8 hB.symm hN hJ E4⟩, fun n14 => (nearMeets_holds C O sT n14 hB hN K st first hE home R L).imp id
      fun S => nearMeets_end O n8 hB hN hJ F.old.1 S M E2⟩

/-- **What is left of `NearBothOut`**: with `NearMeetsFoll` for the old targets of followers; `OldLead` as it is; and in `Falsely` all followers of the half of `l` have one colour. -/
structure NearMeetsOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, NearMeetsFoll r α c b b' l l' H t σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ TwoIn r α c b)

/-- **`NearMeetsOut` is contained in `NearBothOut`.** -/
theorem NearMeetsOut.nearBothOut (h : NearMeetsOut r α c b b' l l' X t T) : NearBothOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => ⟨h.follMeets.follLeft, h.some⟩) id⟩, h4⟩) fun h => h.1⟩

/-- **`NearMeetsOut` is contained in `OutMeets`** (7862). -/
theorem NearMeetsOut.outMeets (h : NearMeetsOut r α c b b' l l' X t T) : OutMeets r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.follMeets) id⟩, h4⟩) id⟩

/-- `NearBothOut` up to `T₁`, and `nearMeetsEpochs` more: over in time, or `NearMeetsOut`. -/
theorem nearMeets_out_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : NearBothOut r α c b b' l l' X t T₁)
    (hE' : r.EpochsBetween (nearMeetsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsOut r α c b b' l l' X t T := by
  have hT := epochs_le hE'
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans hT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, calm, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp (fun h => nearMeets_foll ⟨by omega, home', L.out, calm, h.1.old.1.home⟩ O n8 hB hN hJ K st first hE home R L h3 h.1 hE')
      fun h => SevenLastHomeOutFoll.oldLead_mono h hT⟩, calm, h6⟩
  · refine .inr ⟨⟨H, h5, h6, τ, h7, h8.trans hT, h9⟩, fun h2 => drop_split O n8 hB hN hJ h2 h5 (epochs_earlier h3 (epochs_fewer hE' ?_))⟩
    unfold nearMeetsEpochs nearMeetsEndEpochs; omega

/-- The epochs of `nearMeets_over_or_out`. -/
def nearMeetsAll (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := noneEpochs n κ ρ B J N S + nearMeetsEpochs n κ ρ B J N S

/-- **`OutLeft` at the first last step: over in time or `NearMeetsOut`**, any even `n ≥ 8`, any colours. -/
theorem nearMeets_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (nearMeetsAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsOut r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold nearMeetsAll at hE
  have hE₀ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases nearBoth_over_or_out D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (nearMeets_out_of O n8 hB hN hJ K st first hE₀ home home' R h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearMeetsOut`, or `InLess` as it is. -/
def NearMeetsHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearMeetsOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearMeetsHome` is contained in `NearBothHome`.** -/
theorem NearMeetsHome.nearBothHome (h : NearMeetsHome r α c b b' l l' t T) : NearBothHome r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp NearMeetsOut.nearBothOut id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearMeetsHome` for one of the leaders. -/
theorem nearMeets_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (nearMeetsAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsHome r α c b b' l l' t T ∨ NearMeetsHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold nearMeetsAll at hE
  have hE₀ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutNearBoth.nearBoth_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => nearMeets_out_of O n8 hB hN hJ K st first hE₀ home home' R h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => nearMeets_out_of O.symm n8 hB.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE₀ home' home R h hE₂) id⟩)

end time

end SevenLastHomeOutNearMeets

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
