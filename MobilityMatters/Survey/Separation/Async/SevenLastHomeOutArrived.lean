module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCalled

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the state `Arrived`

Hub task 7852, after 7844 (`SevenLastHomeOutCalled.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of the alternatives of the field `why` of `Arrived`, all those with `l` on its base column are closed, up to a false start and one new
condition on one state, `Rising`; the alternative with `l` strictly inside is left as it is (`Inside`).

In **`Arrived`** all followers rest on `H`, `l'` rests exactly at its end `(b', H)`, and `l` is not outside.  A leader is *outside* if it is off its base column on the side away from the followers, *inside* if it is off on the other side.  An *old
target* is one from a look before the present state.  A **homecoming** (`HomeX`) on `H` is a state with all followers on `H` and each leader on its *home line*, from its end to `2/5` outside with the slope `1/4`, not both at their ends.  `Past` the home
line is outside and below it, or more than `2/5` outside and at most `1/10` above `H`.  A *false start* (`FalseStart`): all robots are exactly on `H`, both leaders at their ends, one begins a service, and the other one has an old target straight below.

## Results

1. **`one_ends`**, one colour among the followers: if they all rest on `H` and no leader is inside with its place or its target, the start is over in time, *whatever else the places and targets of the leaders are*.  So `Arrived` with one colour is over
   in time unless `l` is strictly inside.
2. **`hue_ends`**, two colours or more: both leaders are on their base columns, `l'` at rest at its end, and the target of `l` is on its column, at any height, or outside (then
   `l` is not exactly at the height `H`; in `Arrived` it is above).  Then the start is over in time, or there is a false start, or **`Rising`**: `l'`
   begins a service while `l`, exactly at its end, has an old target straight *above*.
3. **`arrived_ends`**: from `Arrived` the start is over in time, or there is a false start, or `Rising`, or the state is `Inside`: `Arrived` with the place or the target of `l` strictly inside.
4. **`rest_or_inside`**: `rest_ends` of `SevenLastHomeOutCalled.lean` with `Rising` and `Inside` in place of `Arrived`.
5. **The residual** (`over_or_homeLast`, for case B with both leaders home): over in time, or `OutLast`, which has `Left` (a false start, `Rising` or `Inside`) where `OutOld` has a false start or `Arrived`.  `OutLast` is contained in `OutCalled`.

## Why

* **One colour.**  The followers rest for ever and no leader goes inside (`Flat.on`).  A leader that leaves its base column goes out level, and only from more than `3/4` above `H`, or from far below (`breaks_look`).  In the first case it is `Clear`: it is
  never on its home line again (`clear_next`), since at `2/5` it goes down only to the other leader at `2/5`, and that one is as high.  So there is no homecoming any more, it is outside for ever after one epoch, and
  `SevenLastHomeAlone.blind_over` ends the start (`clear_ends`).  In the second case its target is `Past`, and `Flat.out_ends` ends it.  So once both leaders have looked they are never both on their base columns (`quiet_ends`), and no view is good.  One
  epoch later there is no homecoming either: at one, each leader goes home, or is `Past`, or is at its end with a target straight below (`kinds_home`; a target straight above needs a good view), and each combination is over in time.
* **Two colours or more.**  Wait for the next look of `l'`, at most one epoch.  Until then the followers form a `Band`: all rest on `H` except perhaps one, the only one of its colour and the closest to a base, up to `1/4` off.  A homecoming before this
  look ends the start (`gone_ends`, or `band_ends` with the bounds of `SevenLastHeld.begins_of_onRow` and `SevenLastStart.begins_ends`).  A good view is possible only if all robots are exactly level (`snd_level`): then `l` has its target below (a false
  start), or at its place (over in time), or above (`Rising`).  Without a good view `l'` goes straight down, and `SevenLastHomeOutLess.Falls.ends` ends the start or gives a false start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Low* is `hB : Low`
(at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (both leaders exactly on their base columns at `t`, any time).  *Eight* is `n8 : 8 ≤ n`.  *One colour* is `h1 : ¬ Hues`, *Two colours* is `hu : Hues` (two followers have different colours).  *Flat* is `S : Flat` (all followers are on `H` with their
targets, no leader is inside, place and target).  *Band* is `S : Band`.  *Rest* is `F : AllAt` (all followers on `H` with their targets).  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeLast`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeLast` for one of the two leaders; `lastEpochs` |
| `outLast_of` | Open (no `ht`), Eight, Low, `h : OutCalled` up to `σ`, `hE` from `σ` on | PROVED: `OutLast`; `restEpochs` |
| `OutLast.outCalled`, `Inside.arrived` | `h : OutLast`; `h : Inside` | PROVED: `OutCalled`; `Arrived` |
| **`rest_or_inside`** | Open (no `ht`), Eight, Low, `hH : HomeX` at `s`, `rest` (all targets of followers are on `H`), `out` (`l'` is outside), `hE` | PROVED: `Left`; `restEpochs` |
| **`arrived_ends`** | Open (no `ht`), Eight, Low, `h : Arrived`, `hE` | PROVED: `SomeFalse`, or `Rising` at some `τ`, or `Inside` at `s`; `arrivedEpochs` |
| **`hue_ends`** | Open (no `ht`), Eight, Two colours, Low, Rest, `home'` (`l'` rests at its end), `home` (`l` is on its base column), `o` (its target is not inside), `ne` (if the target is outside, the place is not at the height `H`), `hE` | PROVED: `SomeFalse`, or `Rising` at some `τ`; `hueEpochs` |
| **`one_ends`** | Flat, Open (no `ht`), Eight, One colour, Low, `hE` | PROVED: contradiction, so over in time; `oneEpochs` |
| `clear_ends` | Flat, Open (no `ht`), Eight, One colour, Low, `h : Clear` for `l'`, `h'` (`l` is `Onto` or `Clear`), `hE` | PROVED: contradiction; `clearEpochs` |
| `clear_next` | Flat, Open, `h : Clear` for `l'`, `h'` (`l` is `Onto` or `Clear`) | PROVED, one event |
| `onto_next` | Flat at `t` and `t + 1` (`S`, `S'`), Open, `h : Onto` for `l'`, `h' : Clear` for `l` | PROVED, one event |
| `fresh_col` | Open (no `ht`), `F` (Flat from `s` to `T`), `hl` (`l'` looks at `σ`), `s ≤ σ < τ ≤ T`, `h0` (`l'` is on its base column at `τ`) | PROVED, over time |
| `band_ends` | Band, Open (no `ht`), Eight, Two colours, Low, Home, `places` (all followers on `H`), `P`, `P'` (both leaders on their home lines), `k`, `k'` (both `Homeward`), `hE` | PROVED: contradiction; `loneEpochs` |
| `lines_ends` | Open (no `ht`), Eight, Low, Home, `places`, `P`, `P'`, `L : Lone`, `hg` (the target of `g` is off `H`), `k`, `k'`, `hE` | PROVED: contradiction; `loneEpochs` |
| `snd_level` | Band, Duo, Eight, Two colours, `o`, `o'` (no leader inside), `h'` (`l'` is at the height `H`), `hp`, `hS` (a leader has a good view) | PROVED, one state |
| `Band.next` | Band, Open, Eight, Two colours, `o`, `o'` (no leader inside) | PROVED, one event |
| `Band.lone` | Band, Duo, Eight, Two colours, `hg`, `ne` (a follower with its target off `H`) | PROVED, one state |
| `look_base` | Duo, Eight, Two colours, `F` (all followers `Near`), Home at `t`, `hg`, `hL` (a follower looks), `gH` (it is on `H`), `ne` (its new target is not) | PROVED, one look |
| `band_of` | Rest | PROVED, one state |
| `breaks_look`; `breaks_at` | a bad look of a leader (`hl`, `hb`, `hT`, `hH`, `hWt`, `hS`), `hW`, `hlo` (`W` is the least height of a follower), `5 ≤ n`; Open, `hl`, `hH`, `hS` | PROVED, one look |
| `good_in` | Open, `hl` (`l'` looks), `hH` (no homecoming), `hS` (a good view) | PROVED, one look |
| `no_home` | Duo, `hg`, `gH` (a follower on `H`), `h` (`l'` is off its home line) | PROVED, one state |
| `past_low`, `Clear.pos`, `Clear.off_line`, `Clear.high`, `Clear.mix`, `Onto.mix` | as stated | PROVED: numbers |
| `Breaks`, `Clear`, `Onto`, `Band`, `Rising`, `Inside`, `Left`, `OutLast`, `HomeLast`, `clearEpochs`, `oneEpochs`, `hueEpochs`, `arrivedEpochs`, `restEpochs`, `lastEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `breaks_look` has the case split of `SevenCalledBack.rule_break`, which does not keep the height for the move
out to `1/2` nor the place of the other leader; `lines_ends` has the proof of `SevenLastHomeOutBack.lone_ends`, which asks for a homecoming.

**Not covered here.**

* **`Inside`**: `Arrived` with the place or the target of `l` strictly inside, any colours.  Nothing is proved from it on; neither a run with it is given, nor a proof that there is none.
* **`Rising`**: `l'` begins a service while `l`, exactly at `(b, H)`, has an old target straight above; two colours or more; perhaps one follower has a `Lone` old target.  Nothing is proved from it on; neither a run with it is given, nor a proof that there
  is none.
* **A false start** (`SomeFalse`), of either leader, and `Falsely`, taken over from `SevenLastHomeOutBack.lean`.  Nothing is proved from it on.  They are their own task.
* **`OldFoll`, an old target of a follower**, all three subcases, taken over from `SevenLastHomeOutCalled.lean` as it is.  It is its own task.
* Whether `OutLast` occurs at a first last step.  That it is strictly smaller than `OutCalled` or `OutOld` is not proved, only that it is contained in `OutCalled`.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeLast` is stated for one only.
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

namespace SevenLastHomeOutArrived

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj offs_half offs_out)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OnRow OutLeft)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastFalls (Views rk_close)
open SevenLastHeld (NextToBase)
open SevenLastHomeOutLess (Fo Hues Falls FalseStart third_one one_hue look_near rests_one last_look)
open SevenLastHomeOutBack (Past Homeward Flat Falsely gone_ends goneEpochs dropEpochs loneEpochs look_home kinds_home edge_of_line)
open SevenLastHomeOutCalled (AllAt Along SomeFalse Arrived OldFoll quiet_ends along_base homeEpochs)

/-! ## 1. A bad look of a leader, with all its conditions -/

section units

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {b ρ W : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- **The destination `(o₁, h₁)` of a leader `i` in a break**, from the place `(o, h)`, all distances outside: `W` is the least height of a follower and `L` is `2 κ + 2` below it.  Stay at `2/5`, or go down there to the other
leader at `2/5`; out to `1/2` from `2/5`; level to `2/5` from far below; out to `1/2` from less than `2/5`, more than `3/4` above `W`; else straight down to `L`. -/
def Breaks (x : Fin n → ℝ × ℝ) (b L W o h o₁ h₁ : ℝ) : Prop :=
  ((o = 2 / 5 ∧ o₁ = o) ∧ (h₁ = h ∨ ∃ β q, Leads x β q ∧ β ≠ b ∧ offs β (x q).1 = 2 / 5 ∧ (x q).2 = h₁ ∧ h₁ ≤ h)) ∨
  (o = 2 / 5 ∧ o₁ = 1 / 2 ∧ h₁ = h) ∨ (h ≤ L ∧ o₁ = 2 / 5 ∧ h₁ = h) ∨ ((o < 2 / 5 ∧ W + 3 / 4 < h) ∧ o₁ = 1 / 2 ∧ h₁ = h) ∨
  ((o ≠ 2 / 5 ∧ ¬ (o < 2 / 5 ∧ W + 3 / 4 < h)) ∧ L < h ∧ o₁ = o ∧ h₁ = L)

/-- **One bad look of a leader**; `SevenCalledBack.rule_break` keeps less of the conditions. -/
theorem breaks_look (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z)
    (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i) (hW : ∃ g, Inner n (x g).1 ∧ (x g).2 = W)
    (hlo : ∀ g, Inner n (x g).1 → W ≤ (x g).2) :
    ∃ o₁ h₁ β, 0 ≤ β ∧ β ≤ 1 ∧ Breaks x b (W - 2 * (palette col).card - 2) W (offs b (x i).1) (x i).2 o₁ h₁ ∧
      offs b z.1 = offs b (x i).1 + β * (o₁ - offs b (x i).1) ∧ z.2 = (x i).2 + β * (h₁ - (x i).2) ∧ (β = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x i) z) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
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
  have hwW : w + (x i).2 = W := by
    refine le_antisymm ?_ ?_
    · obtain ⟨g, hg, rfl⟩ := hW
      have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
      have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
      change w ≤ (x g).2 - (x i).2 at this
      linarith
    · obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
      obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
      have h3 := hlo j h2
      have h4 : (x j).2 - (x i).2 = w := hqw
      linarith
  have e1 : offs b' z.1 = offs b' (x i).1 + β * (offs b' t.1 - offs b' (x i).1) := by
    rw [hz]; unfold partWay; simp only; exact offs_mix hb _ _ _
  refine ⟨offs b' t.1, t.2 + (x i).2, β, b0, b1, ?_, e1, by rw [hz]; rfl, hd⟩
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := offs_half hb
  rcases hB with ⟨h, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, h3, h4⟩, rfl⟩ | ⟨-, ⟨h5, rfl⟩ | ⟨h5, rfl⟩⟩⟩ |
    ⟨h, ⟨h5, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨h6, rfl⟩⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ l).1 hlQ
    refine .inl ⟨⟨h, rfl⟩, .inr ⟨b'', j, ⟨hb'', hw''⟩, hne, ho, ?_, ?_⟩⟩
    · show (x j).2 = (x j).2 - (x i).2 + (x i).2; ring
    · have h3 : (x j).2 - (x i).2 < 0 := h3
      show (x j).2 - (x i).2 + (x i).2 ≤ _; linarith
  · exact .inl ⟨⟨h, rfl⟩, .inl (zero_add _)⟩
  · exact .inr (.inl ⟨h, half, zero_add _⟩)
  · exact .inr (.inr (.inl ⟨by linarith, offs_out hb _, zero_add _⟩))
  · exact .inr (.inr (.inr (.inl ⟨⟨h6.1, by linarith [h6.2]⟩, half, zero_add _⟩)))
  · refine .inr (.inr (.inr (.inr ⟨⟨h, fun k => h6 ⟨k.1, by linarith [k.2]⟩⟩, by linarith [not_le.1 h5], rfl, ?_⟩)))
    show w - 2 * _ - 2 + (x i).2 = _
    linarith

end units

section numbers

variable {b H β : ℝ} {p z : ℝ × ℝ}

/-- **Clear of the home line**, place `p` and target `z`: level more than `3/4` above `H` and going outside; or more than `2/5` outside; or at `2/5` and more than `3/4` above `H`. -/
def Clear (b H : ℝ) (p z : ℝ × ℝ) : Prop :=
  ((0 ≤ offs b p.1 ∧ 0 < offs b z.1) ∧ z.2 = p.2 ∧ H + 3 / 4 < p.2) ∨ (2 / 5 < offs b p.1 ∧ 2 / 5 < offs b z.1) ∨
    ((offs b p.1 = 2 / 5 ∧ offs b z.1 = 2 / 5) ∧ H + 3 / 4 < p.2 ∧ H + 3 / 4 < z.2)

/-- Place and target are on the base column. -/
def Onto (b : ℝ) (p z : ℝ × ℝ) : Prop := offs b p.1 = 0 ∧ offs b z.1 = 0

theorem Clear.pos (h : Clear b H p z) : 0 ≤ offs b p.1 ∧ 0 < offs b z.1 := by
  rcases h with ⟨h, -⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, -⟩
  · exact h
  · constructor <;> linarith
  · rw [h1, h2]; norm_num

theorem Clear.off_line (h : Clear b H p z) : ¬ SevenMixed.Line b H p := by
  rintro ⟨⟨h1, h2⟩, h3⟩
  rcases h with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> linarith

theorem Clear.high (h : Clear b H p z) (h0 : offs b p.1 = 2 / 5) : H + 3 / 4 < p.2 := by
  rcases h with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
  · exact h
  · linarith
  · exact h

theorem Clear.mix (hb : b ≠ 0) (h : Clear b H p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Clear b H (partWay p z β) z := by
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  have c1 := sub_nonneg.2 b1
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
  · have e3 : (partWay p z β).2 = p.2 := by rw [e2, h3]; ring
    exact .inl ⟨⟨by rw [e1]; nlinarith [mul_nonneg b0 h2.le, mul_nonneg c1 h1], h2⟩, h3.trans e3.symm, e3 ▸ h4⟩
  · refine .inr (.inl ⟨?_, h2⟩)
    have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_neg h1) (neg_lt_neg h2)
    rw [e1]; linarith
  · refine .inr (.inr ⟨⟨by rw [e1, h1, h2]; ring, h2⟩, ?_, h4⟩)
    have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_neg h3) (neg_lt_neg h4)
    rw [e2]; linarith

theorem Onto.mix (hb : b ≠ 0) (h : Onto b p z) : Onto b (partWay p z β) z :=
  ⟨by show offs b (_ + β * (_ - _)) = 0; rw [offs_mix hb, h.1, h.2]; ring, h.2⟩

end numbers

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k f p : Fin w.1.n}
  {s t σ T N J τ : ℕ} {H B X : ℝ}

/-- `breaks_look` for the leader `l'` of an open run. -/
theorem breaks_at (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') :
    ∃ W, (∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = W) ∧ (∀ g, Inner w.1.n (plc r α c t g).1 → W ≤ (plc r α c t g).2) ∧ ∃ o₁ h₁ β, 0 ≤ β ∧ β ≤ 1 ∧
      Breaks (plc r α c t) b' (W - 2 * (palette w.1.col).card - 2) W (offs b' (plc r α c t l').1) (plc r α c t l').2 o₁ h₁ ∧
      offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (o₁ - offs b' (plc r α c t l').1) ∧
      (tgt r α c (t + 1) l').2 = (plc r α c t l').2 + β * (h₁ - (plc r α c t l').2) ∧ (β = 1 ∨ (δ / α) ^ 2 ≤ Service.sqDist (plc r α c t l') (tgt r α c (t + 1) l')) := by
  obtain ⟨g₁, h₁⟩ := SevenSpan.inner_ex O.duo.n5 (O.duo.cells t)
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Inner w.1.n (plc r α c t f).1) (fun f => (plc r α c t f).2)
    ⟨g₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩⟩
  have h2 := (Finset.mem_filter.1 hg₀).2
  have h3 : ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g₀).2 ≤ (plc r α c t g).2 := fun g hg => hmin g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)
  exact ⟨_, ⟨g₀, h2, rfl⟩, h3, breaks_look O.duo.n5 (O.duo.lead' t) O.duo.b0' (O.duo.look hl).2.2 hH (O.no_wait ht) hS ⟨g₀, h2, rfl⟩ h3⟩

/-- **A good look of a leader** has its target not outside. -/
theorem good_in (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : Snd w.1.col (plc r α c t) l') :
    offs b' (tgt r α c (t + 1) l').1 ≤ 0 := by
  have D := O.duo
  obtain ⟨-, -, Q, σ, β, z, k1, k2, k3, k4, k5, k6, -⟩ := D.look hl
  rcases SevenSeen.good_look D.n5 (D.cells t) (D.lead' t) ⟨Q, σ, β, z, k1, k2, k3, k4, k5, k6⟩ (.inr (.inr hS)) with ⟨H, h, -⟩ | ⟨h, -⟩ | ⟨-, a2⟩
  · exact absurd ⟨H, h⟩ hH
  · exact absurd h (O.no_wait ht)
  · exact not_lt.1 fun h => a2 (SevenStretch.outside_of_offs D.b0' h)

/-! ## 2. One colour: whatever the leaders do -/

/-- With a follower on `H`, a leader off its home line for `H` excludes a homecoming. -/
theorem no_home (D : Duo r α c e b b' l l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (h : ¬ SevenMixed.Line b' H (plc r α c t l')) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  obtain rfl : H' = H := (hH.1 g (D.inner t hg)).symm.trans gH
  exact h (hH.2.1 b' l' (D.lead' t))

/-- Outside and below `H` is `Past`. -/
theorem past_low {b : ℝ} {z : ℝ × ℝ} (h : 0 < offs b z.1) (h' : z.2 < H) : Past b H z := by
  have := lt_min (by norm_num : (0 : ℝ) < 2 / 5) h
  exact ⟨h, .inl (by linarith)⟩

/-- **A leader `Clear` stays `Clear`**, or gets a target `Past` its home line, as long as the other one is on its base column or `Clear`. -/
theorem clear_next (S : Flat r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : Clear b' H (plc r α c t l') (tgt r α c t l'))
    (h' : Onto b (plc r α c t l) (tgt r α c t l) ∨ Clear b H (plc r α c t l) (tgt r α c t l)) :
    Clear b' H (plc r α c (t + 1) l') (tgt r α c (t + 1) l') ∨ Past b' H (tgt r α c (t + 1) l') := by
  have D := O.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · rw [e1, e2]; exact .inl (h.mix D.b0' b0 b1)
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  have pos := h.pos.2
  rw [e0] at h pos
  have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) pos D.b0' l'
  obtain ⟨W, ⟨g₁, i1, rfl⟩, -, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O ht hl (no_home D hg (S.foll g hg).1 h.off_line) hS
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rw [(S.foll g₁ (D.inner 0 i1)).1] at hA
  rw [e1]
  have c1 := sub_nonneg.2 b1
  rcases hA with ⟨⟨k1, k2⟩, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨⟨k1, k2⟩, k3, k4⟩ | ⟨⟨k1, k2⟩, k3, k4, k5⟩
  · left; right; right
    have hh := h.high k1
    have up : H + 3 / 4 < h₁ := by
      rcases k3 with k3 | ⟨β', q, a1, a2, a3, a4, -⟩
      · rw [k3]; exact hh
      · rcases D.third a1 with ⟨rfl, rfl⟩ | ⟨a5, -⟩
        · rcases h' with h' | h'
          · rw [h'.1] at a3; norm_num at a3
          · rw [← a4]; exact h'.high a3
        · exact absurd a5 a2
    refine ⟨⟨k1, by rw [q1, k2, k1]; ring⟩, hh, ?_⟩
    have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_neg hh) (neg_lt_neg up)
    rw [q2]; linarith
  · left; left
    exact ⟨⟨pos.le, by rw [q1, k2, k1]; linarith⟩, by rw [q2, k3]; ring, h.high k1⟩
  · right
    refine past_low ?_ (by rw [q2, k3]; linarith)
    rw [q1, k2]
    have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 pos) (by norm_num : -(2 / 5 : ℝ) < 0)
    linarith
  · left; left
    refine ⟨⟨pos.le, ?_⟩, by rw [q2, k4]; ring, k2⟩
    rw [q1, k3]; nlinarith
  · left; right; left
    have far : 2 / 5 < offs b' (plc r α c t l').1 := by
      by_contra h0
      have h0 := lt_of_le_of_ne (not_lt.1 h0) k1
      rcases h with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
      · exact k2 ⟨h0, h⟩
      · linarith
      · linarith
    exact ⟨far, by rw [q1, k4]; linarith⟩

/-- **A leader on its base column beside a `Clear` one** stays on it, or is `Clear`, or gets a target `Past` its home line. -/
theorem onto_next (S : Flat r α c b b' l l' H t) (S' : Flat r α c b b' l l' H (t + 1)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : Onto b' (plc r α c t l') (tgt r α c t l'))
    (h' : Clear b H (plc r α c t l) (tgt r α c t l)) :
    (Onto b' (plc r α c (t + 1) l') (tgt r α c (t + 1) l') ∨ Clear b' H (plc r α c (t + 1) l') (tgt r α c (t + 1) l')) ∨ Past b' H (tgt r α c (t + 1) l') := by
  have D := O.duo
  have z1 := S'.side'.2
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · rw [e1, e2]; exact .inl (.inl (h.mix D.b0'))
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  have hH := no_home D.symm hg (S.foll g hg).1 h'.off_line
  have on := fun h0 : offs b' (tgt r α c (t + 1) l').1 = 0 => (show Onto b' (plc r α c (t + 1) l') (tgt r α c (t + 1) l') from ⟨by rw [e1]; exact h.1, h0⟩)
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · exact .inl (.inl (on (le_antisymm (good_in O ht hl hH hS) z1)))
  obtain ⟨W, ⟨g₁, i1, rfl⟩, -, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O ht hl hH hS
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rw [(S.foll g₁ (D.inner 0 i1)).1, h.1] at hA
  rw [h.1] at q1
  rcases z1.eq_or_lt with z1 | z1
  · exact .inl (.inl (on z1.symm))
  rcases hA with ⟨⟨k1, -⟩, -⟩ | ⟨k1, -⟩ | ⟨k1, k2, k3⟩ | ⟨⟨k1, k2⟩, k3, k4⟩ | ⟨-, k3, k4, k5⟩
  · norm_num at k1
  · norm_num at k1
  · exact .inr (past_low z1 (by rw [q2, k3]; linarith))
  · refine .inl (.inr (.inl ⟨⟨by rw [e1, h.1], z1⟩, ?_, by rw [e1]; exact k2⟩))
    rw [e1, q2, k4]; ring
  · rw [q1, k4] at z1; simp at z1

/-- The epochs of `clear_ends`. -/
def clearEpochs (J N : ℕ) : ℕ := goneEpochs J N + (1 + goneEpochs J N)

/-- **One colour, a leader `Clear` of its home line** while the other one is on its base column or `Clear`: over in time. -/
theorem clear_ends (S : Flat r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Clear b' H (plc r α c s l') (tgt r α c s l'))
    (h' : Onto b (plc r α c s l) (tgt r α c s l) ∨ Clear b H (plc r α c s l) (tgt r α c s l)) (hE : r.EpochsBetween (clearEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (goneEpochs J N) hE
  have T1T := epochs_le hE₂
  have F := S.on O n8 h1
  have run : ∀ τ, s ≤ τ → τ ≤ T₁ → Clear b' H (plc r α c τ l') (tgt r α c τ l') ∧ (Onto b (plc r α c τ l) (tgt r α c τ l) ∨ Clear b H (plc r α c τ l) (tgt r α c τ l)) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨h, h'⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨i1, i2⟩ := ih (by omega)
      have F₀ := F τ hτ (by omega)
      have F₁ := F (τ + 1) (by omega) (by omega)
      have E' := epochs_earlier a hE₂
      constructor
      · exact (clear_next F₀ O (by omega) i1 i2).resolve_right fun k => F₁.out_ends O n8 h1 hB hN hJ k E'
      · have no : ¬ Past b H (tgt r α c (τ + 1) l) := fun k => F₁.symm.out_ends O.symm n8 h1 hB.symm hN hJ k E'
        rcases i2 with i2 | i2
        · exact (onto_next F₀.symm F₁.symm O.symm (by omega) i2 i1).resolve_right no
        · exact .inr ((clear_next F₀.symm O.symm (by omega) i2 (.inr i1)).resolve_right no)
  unfold goneEpochs at hE₁
  obtain ⟨u, ⟨u', E, hu⟩, hE₁⟩ := epochs_add 1 hE₁
  have hu : u' ≤ u := hu
  have uT := epochs_le hE₁
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  have out : ∀ τ, v ≤ τ → τ ≤ T₁ → 0 < offs b' (plc r α c τ l').1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact h.pos.2
    | succ τ hτ ih =>
      intro a
      have i := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 i) (neg_lt_zero.2 (run τ (by omega) (by omega)).1.pos.2)
        linarith
      · rw [e1]; exact i
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) (T := T₁) ⟨D, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩ hB hN hJ hg
    (fun τ a1 a2 => no_home D hg ((F τ (by omega) (by omega)).foll g hg).1 (run τ (by omega) a2).1.off_line)
    (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (out τ a1 a2) D.b0' l') (fun τ a1 a2 => (F τ (by omega) (by omega)).foll g hg) (epochs_earlier (by omega) hE₁)

/-- **A leader on its base column that has looked since `s`**: its target is on this column too, or it is `Clear`, or its target is `Past` the home line. -/
theorem fresh_col (O : Opn r α c e b b' l l' T) (F : ∀ τ, s ≤ τ → τ ≤ T → Flat r α c b b' l l' H τ) (hl : r.Looks σ l') (sσ : s ≤ σ) (στ : σ < τ) (τT : τ ≤ T)
    (h0 : offs b' (plc r α c τ l').1 = 0) :
    (Onto b' (plc r α c τ l') (tgt r α c τ l') ∨ Clear b' H (plc r α c τ l') (tgt r α c τ l')) ∨ Past b' H (tgt r α c τ l') := by
  have D := O.duo
  obtain ⟨v, γ, v1, v2, vl, g0, g1, e1, e2⟩ := last_look D hl τ στ
  have F₀ := F v (by omega) (by omega)
  rcases (F τ (by omega) τT).side'.2.eq_or_lt with z | z
  · exact .inl (.inl ⟨h0, z.symm⟩)
  have o := h0
  rw [e2] at o
  have o : offs b' (plc r α c v l').1 + γ * (offs b' (tgt r α c (v + 1) l').1 - offs b' (plc r α c v l').1) = 0 := by rw [← offs_mix D.b0']; exact o
  have x0 := F₀.side'.1
  rw [e1] at z
  have a1 := mul_nonneg (sub_nonneg.2 g1) x0
  have a2 := mul_nonneg g0 z.le
  have γ0 : γ = 0 := (mul_eq_zero.1 (by linarith : γ * offs b' (tgt r α c (v + 1) l').1 = 0)).resolve_right z.ne'
  have pv : plc r α c τ l' = plc r α c v l' := by rw [e2, γ0, SevenRowGroups.part_zero]
  rw [pv] at h0
  have hH : ¬ ∃ H, HomeX (plc r α c v) H := fun ⟨H', h⟩ => absurd ((look_home D vl h).2.trans h0.le) (not_le.2 z)
  have hS : ¬ Snd w.1.col (plc r α c v) l' := fun h => absurd (good_in O (by omega) vl hH h) (not_le.2 z)
  obtain ⟨W, ⟨g₁, i1, rfl⟩, -, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O (by omega) vl hH hS
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rw [(F₀.foll g₁ (D.inner 0 i1)).1, h0] at hA
  rw [h0] at q1
  rw [e1, pv]
  rcases hA with ⟨⟨k1, -⟩, -⟩ | ⟨k1, -⟩ | ⟨k1, k2, k3⟩ | ⟨⟨k1, k2⟩, k3, k4⟩ | ⟨-, k3, k4, k5⟩
  · norm_num at k1
  · norm_num at k1
  · exact .inr (past_low z (by rw [q2, k3]; linarith))
  · exact .inl (.inr (.inl ⟨⟨h0.ge, z⟩, by rw [q2, k4]; ring, k2⟩))
  · rw [q1, k4] at z; simp at z

/-- The epochs of `one_ends`. -/
def oneEpochs (J N : ℕ) : ℕ := 1 + (1 + ((J + (N + 2 + 1) + 1) + (dropEpochs J N + clearEpochs J N)))

/-- **One colour: over in time, whatever the leaders do**: all followers rest on `H`, and no leader is inside with its place or its target.  Nothing else is asked of places and targets of the leaders. -/
theorem one_ends (S : Flat r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (oneEpochs J N) s T) : False := by
  have D := O.duo
  have F := S.on O n8 h1
  unfold oneEpochs at hE
  obtain ⟨u₁, ⟨u₁', E₁, hu₁⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₂, ⟨u₂', E₂, hu₂⟩, hE⟩ := epochs_add 1 hE
  have hu₁ : u₁' ≤ u₁ := hu₁
  have hu₂ : u₂' ≤ u₂ := hu₂
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (J + (N + 2 + 1) + 1) hE
  have a1 := epochs_le hE₁
  have T1T := epochs_le hE₂
  obtain ⟨v, v1, v2, vl, -⟩ := SevenLooseCut.next_look D E₁ l
  obtain ⟨v', v1', v2', vl', -⟩ := SevenLooseCut.next_look D E₁ l'
  obtain ⟨x, x1, x2, xl, -⟩ := SevenLooseCut.next_look D E₂ l
  obtain ⟨x', x1', x2', xl', -⟩ := SevenLooseCut.next_look D E₂ l'
  have ED : ∀ {τ}, τ ≤ T₁ → r.EpochsBetween (dropEpochs J N) τ T := fun h => epochs_fewer (epochs_earlier h hE₂) (by omega)
  have EC : ∀ {τ}, τ ≤ T₁ → r.EpochsBetween (clearEpochs J N) τ T := fun h => epochs_fewer (epochs_earlier h hE₂) (by omega)
  have EP : ∀ {τ}, τ ≤ T₁ → r.EpochsBetween (1 + goneEpochs J N) τ T := fun h => epochs_fewer (EC h) (by unfold clearEpochs; omega)
  have at0 : ∀ {β u : ℝ}, β ≠ 0 → offs β u = 0 → u = β := fun hβ h => offs_inj hβ (h.trans (offs_base hβ).symm)
  have np' : ∀ τ, s ≤ τ → τ ≤ T₁ → ¬ Past b' H (tgt r α c τ l') := fun τ h2 h3 k => (F τ h2 (by omega)).out_ends O n8 h1 hB hN hJ k (EP h3)
  have np : ∀ τ, s ≤ τ → τ ≤ T₁ → ¬ Past b H (tgt r α c τ l) := fun τ h2 h3 k => (F τ h2 (by omega)).symm.out_ends O.symm n8 h1 hB.symm hN hJ k (EP h3)
  -- from `u₁` on never both leaders are on their base columns
  have never : ∀ τ, u₁ ≤ τ → τ ≤ T₁ → ¬ (offs b (plc r α c τ l).1 = 0 ∧ offs b' (plc r α c τ l').1 = 0) := by
    rintro τ h2 h3 ⟨o, o'⟩
    have Fτ := F τ (by omega) (by omega)
    have k := (fresh_col O.symm (fun τ a b => (F τ a b).symm) vl v1 (by omega) (by omega) o).resolve_right (np τ (by omega) h3)
    have k' := (fresh_col O F vl' v1' (by omega) (by omega) o').resolve_right (np' τ (by omega) h3)
    rcases k' with k' | k'
    · rcases k with k | k
      · exact quiet_ends O n8 h1 hB hN hJ Fτ.foll (at0 D.b0 k.1) (at0 D.b0 k.2) (at0 D.b0' k'.1) (at0 D.b0' k'.2) (ED h3)
      · exact clear_ends Fτ.symm O.symm n8 h1 hB.symm hN hJ k (.inl k') (EC h3)
    · exact clear_ends Fτ O n8 h1 hB hN hJ k' k (EC h3)
  have blind : ∀ τ, u₁ ≤ τ → τ ≤ T₁ → ∀ p, ¬ Snd w.1.col (plc r α c τ) p := fun τ h2 h3 p hS => by
    obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
    have Fτ := F τ (by omega) (by omega)
    exact never τ h2 h3 ⟨le_antisymm z Fτ.side.1, le_antisymm z' Fτ.side'.1⟩
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  refine SevenLastHomeAlone.blind_over (g := g) (y := H) (v := u₂) (T := T₁) ⟨D, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩ hB hN hJ hg (fun τ h2 h3 => ?_)
    (fun τ h2 h3 _ => blind τ (by have := E₂.1; omega) h3 l') (fun τ h2 h3 => (F τ (by have := E₂.1; have := E₁.1; omega) (by omega)).foll g hg) hE₁
  -- there is no homecoming from `u₂` on
  rintro ⟨H', hH⟩
  have b1 := E₁.1
  have b2 := E₂.1
  have Fτ := F τ (by omega) (by omega)
  obtain rfl : H' = H := (hH.1 g (D.inner τ hg)).symm.trans (Fτ.foll g hg).1
  have P := hH.2.1 b l (D.lead τ)
  have P' := hH.2.1 b' l' (D.lead' τ)
  have rest : ∀ f, Inner w.1.n (plc r α c τ f).1 → (tgt r α c τ f).2 = H' := fun f hf => (Fτ.foll f (D.inner 0 hf)).2
  -- a leader at its end does not go up
  have low : ∀ {e : Fin w.1.n ≃ Fin w.1.n} {b b' : ℝ} {l l' : Fin w.1.n} {x : ℕ}, Opn r α c e b b' l l' T → (∀ τ, s ≤ τ → τ ≤ T → Flat r α c b b' l l' H' τ) → u₁ ≤ x → x < τ → r.Looks x l' →
      (∀ τ, u₁ ≤ τ → τ ≤ T₁ → ∀ p, ¬ Snd w.1.col (plc r α c τ) p) → plc r α c τ l' = (b', H') → (tgt r α c τ l').2 ≤ H' := by
    intro e b b' l l' x O F x1 x2 xl blind hp
    have D := O.duo
    obtain ⟨v, γ, v1, v2, vl, g0, g1, e1, e2⟩ := last_look D xl τ x2
    by_cases h : ∃ H, HomeX (plc r α c v) H
    · obtain ⟨H'', h⟩ := h
      obtain rfl : H'' = H' := (h.1 g (D.inner v hg)).symm.trans ((F v (by omega) (by omega)).foll g hg).1
      obtain ⟨m1, m2⟩ := look_home D vl h
      have m3 := h.2.1 b' l' (D.lead' v)
      have o : offs b' (plc r α c v l').1 + γ * (offs b' (tgt r α c (v + 1) l').1 - offs b' (plc r α c v l').1) = 0 := by
        rw [← offs_mix D.b0']; rw [e2] at hp
        have := congrArg (fun q : ℝ × ℝ => offs b' q.1) hp
        exact this.trans (offs_base D.b0')
      have o2 : (tgt r α c (v + 1) l').2 = H'' + offs b' (tgt r α c (v + 1) l').1 / 4 := m1.2
      have : offs b' (tgt r α c (v + 1) l').1 ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 m2)]
      rw [e1, o2]; linarith
    · have m := (D.bad_mono vl ⟨h, blind v (by omega) (by omega) l'⟩).2
      have o : (plc r α c v l').2 + γ * ((tgt r α c (v + 1) l').2 - (plc r α c v l').2) = H' := by
        rw [e2] at hp; exact congrArg Prod.snd hp
      rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 m)]
  have lo := low O.symm (fun τ a b => (F τ a b).symm) (by omega) (by omega) xl blind
  have lo' := low O F (by omega) (by omega) xl' blind
  -- a leader is `Homeward`, or at its end with its target straight below
  have kd : Homeward r α c b l H' τ ∨ plc r α c τ l = (b, H') ∧ offs b (tgt r α c τ l).1 = 0 ∧ (tgt r α c τ l).2 < H' := by
    rcases kinds_home O.symm (by omega) hH with k | ⟨-, k⟩ | ⟨k1, k2⟩
    · exact .inl k
    · exact absurd k (np τ (by omega) h3)
    · rcases Fτ.side.2.eq_or_lt with z | z
      · rcases (lo k1).lt_or_eq with y | y
        · exact .inr ⟨k1, z.symm, y⟩
        · refine .inl ?_
          have e' : tgt r α c τ l = (b, H') := Prod.ext (at0 D.b0 z.symm) y
          unfold Homeward; rw [e', k1]; exact ⟨SevenMixed.Line.base b H', le_rfl⟩
      · exact absurd (k2 z) (np τ (by omega) h3)
  have kd' : Homeward r α c b' l' H' τ ∨ plc r α c τ l' = (b', H') ∧ offs b' (tgt r α c τ l').1 = 0 ∧ (tgt r α c τ l').2 < H' := by
    rcases kinds_home O (by omega) hH with k | ⟨-, k⟩ | ⟨k1, k2⟩
    · exact .inl k
    · exact absurd k (np' τ (by omega) h3)
    · rcases Fτ.side'.2.eq_or_lt with z | z
      · rcases (lo' k1).lt_or_eq with y | y
        · exact .inr ⟨k1, z.symm, y⟩
        · refine .inl ?_
          have e' : tgt r α c τ l' = (b', H') := Prod.ext (at0 D.b0' z.symm) y
          unfold Homeward; rw [e', k1]; exact ⟨SevenMixed.Line.base b' H', le_rfl⟩
      · exact absurd (k2 z) (np' τ (by omega) h3)
  rcases kd with k | ⟨k1, k2, k3⟩ <;> rcases kd' with k' | ⟨k1', k2', k3'⟩
  · exact O.opn τ (by omega) (SevenLastHomeOutLess.homing D hH rest k k')
  · exact Fτ.symm.drop_ends O.symm n8 h1 hB.symm hN hJ P k (by rw [k1']; exact offs_base D.b0') k2' (by rw [k1']) k3' (ED h3)
  · exact Fτ.drop_ends O n8 h1 hB hN hJ P' k' (by rw [k1]; exact offs_base D.b0) k2 (by rw [k1]) k3 (ED h3)
  · exact never τ (by omega) h3 ⟨by rw [k1]; exact offs_base D.b0, by rw [k1']; exact offs_base D.b0'⟩

/-! ## 3. Two colours or more: the followers -/

/-- **All followers are `Near` `H`**, and one that is off `H`, or has its target off `H`, is the closest one to a base. -/
structure Band (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) : Prop where
  near : ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H t j
  base : ∀ j, Fo r α c j → (plc r α c t j).2 ≠ H ∨ (tgt r α c t j).2 ≠ H → NextToBase (plc r α c 0) j

theorem band_of (F : AllAt r α c H t) : Band r α c H t :=
  ⟨fun j hj => ⟨(F j hj).by, fun _ => F j hj⟩, fun j hj h => (h.elim (fun h => h (F j hj).1) fun h => h (F j hj).2).elim⟩

/-- **One old target**: in a `Band` with two colours a follower with its target off `H` is `Lone`. -/
theorem Band.lone (S : Band r α c H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hg : Fo r α c g) (ne : (tgt r α c t g).2 ≠ H) : SevenLastHomeOutBack.Lone r α c H t g := by
  have no : ¬ SevenLastHomeOutLess.Two r α c g := fun h => ne ((S.near g hg).2 (.inl h)).2
  have hue : ∀ {f f'}, f ≠ g → f' ≠ g → Fo r α c f → Fo r α c f' → w.1.col f = w.1.col f' := fun {f f'} h1 h2 h3 h4 => by
    by_contra hc
    exact no ⟨f, f', h1, h2, h3, h4, hc⟩
  obtain ⟨k, hk, kg, -⟩ := third_one D n8 g g g
  have ka : w.1.col k ≠ w.1.col g := fun h => by
    obtain ⟨f, f', hf, hf', hc⟩ := hu
    have all : ∀ q, Fo r α c q → w.1.col q = w.1.col g := fun q hq => by
      by_cases qg : q = g
      · rw [qg]
      · exact (hue qg kg hq hk).trans h
    exact hc ((all f hf).trans (all f' hf').symm)
  refine ⟨hg, fun i ig hi => ?_, (S.near g hg).1.2, S.base g hg (.inr ne), w.1.col k, ka, fun i ig hi => hue ig kg hi hk⟩
  obtain ⟨q, hq, qi, qg, -⟩ := third_one D n8 i g g
  exact ((S.near i hi).2 (.inl ⟨g, q, ig.symm, qi, hg, hq, fun h => ka ((hue kg qg hk hq).trans h.symm)⟩)).2

/-- **A follower on `H` that gets a target off `H`** is the closest one to a base, if both leaders are on their base columns. -/
theorem look_base (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (F : ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H t j) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (hg : Fo r α c g) (hL : r.Looks t g) (gH : (plc r α c t g).2 = H) (ne : (tgt r α c (t + 1) g).2 ≠ H) : NextToBase (plc r α c 0) g := by
  obtain ⟨-, -, hT⟩ := D.look hL
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have hg' := D.inner t hg
  have hz : tgt r α c (t + 1) g ≠ plc r α c t g := fun h => ne (by rw [h]; exact gH)
  rcases SevenLastFalls.look_read tm D.even hg'.foll hT (fun β p hp => by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) with h | ⟨a, Z, V, β, s, b0, b1, ez, hs, hc⟩
  · exact absurd h hz
  have hue : ∀ {f f'}, f ≠ g → f' ≠ g → Fo r α c f → Fo r α c f' → w.1.col f = w.1.col f' := fun {f f'} h1 h2 h3 h4 => by
    by_contra hc
    exact hc (one_hue (V.others f h1 (D.inner t h3).foll).1 (V.others f' h2 (D.inner t h4).foll).1 (SevenLastHomeOutLess.Near.close D n8 F h3 h4 hc))
  have many := SevenLastHomeJoin.many_on D home home' (.inl ⟨g, a, ⟨hg', hL, hz⟩, V⟩)
  obtain ⟨k, hk, kg⟩ : ∃ k ∈ Finset.univ.filter (OnRow r α c b b' l l' Z t), k ≠ g := Finset.exists_mem_ne (by omega) g
  obtain ⟨⟨mk, -⟩, k0⟩ := (Finset.mem_filter.1 hk).2
  have hk0 : Fo r α c k := D.inner 0 mk
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  obtain ⟨f1, f2⟩ := abs_le.1 (F k hk0).1.1
  have ha : a = w.1.col k := by
    unfold gap rowOf at k0
    unfold row at k0 o1 o2
    exact rk_close V.mem (mem_palette w.1.col k) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have kH : (plc r α c t k).2 = H := by
    refine ((F k hk0).2 (.inl ?_)).1
    have ka : w.1.col k ≠ w.1.col g := fun h => by
      obtain ⟨f, f', hf, hf', hc⟩ := hu
      have all : ∀ q, Fo r α c q → w.1.col q = w.1.col g := fun q hq => by
        by_cases qg : q = g
        · rw [qg]
        · exact (hue qg kg hq hk0).trans h
      exact hc ((all f hf).trans (all f' hf').symm)
    obtain ⟨q, hq, qk, qg, -⟩ := third_one D n8 k g g
    exact ⟨g, q, kg.symm, qk, hg, hq, fun h => ka ((hue kg qg hk0 hq).trans h.symm)⟩
  have hr : row Z (rk (palette w.1.col) a) = H := by unfold gap rowOf at k0; rw [ha]; linarith
  have s0 : s ≠ 0 := fun h => ne (by rw [ez, hr, gH, h]; ring)
  obtain ⟨β', p, hp, -, close⟩ := hc s0
  refine ⟨β', hp.1, fun q qg hq => ?_⟩
  have := close q qg (D.inner t hq).foll ((hue qg kg hq hk0).trans ha.symm)
  rwa [D.column t hg, D.column t hq] at this

/-- **One event: the band lasts** while no leader is inside. -/
theorem Band.next (S : Band r α c H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (o : 0 ≤ offs b (plc r α c t l).1) (o' : 0 ≤ offs b' (plc r α c t l').1) :
    Band r α c H (t + 1) := by
  have D := O.duo
  have key : ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H (t + 1) j ∧ ((plc r α c (t + 1) j).2 ≠ H ∨ (tgt r α c (t + 1) j).2 ≠ H → NextToBase (plc r α c 0) j) := by
    intro j hj
    have F := S.near j hj
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · have e3 : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
      obtain ⟨⟨h1, h2⟩, h3⟩ := F
      obtain ⟨a1, a2⟩ := abs_le.1 h1
      obtain ⟨a3, a4⟩ := abs_le.1 h2
      unfold SevenLastHomeOutLess.Near
      rw [e2, e3]
      refine ⟨⟨⟨?_, h2⟩, fun h => ?_⟩, fun h => S.base j hj ?_⟩
      · rw [show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) - H = ((plc r α c t j).2 - H) + β * (((tgt r α c t j).2 - H) - ((plc r α c t j).2 - H)) by ring]
        exact abs_le.2 (hull a1 a2 a3 a4 b0 b1)
      · obtain ⟨h4, h5⟩ := h3 h
        exact ⟨by rw [h4, h5]; ring, h5⟩
      · by_contra k
        push Not at k
        exact h.elim (fun h => h (by rw [k.1, k.2]; ring)) fun h => h k.2
    · have stay : tgt r α c (t + 1) j = plc r α c t j → SevenLastHomeOutLess.Near r α c H (t + 1) j ∧ ((plc r α c (t + 1) j).2 ≠ H ∨ (tgt r α c (t + 1) j).2 ≠ H → NextToBase (plc r α c 0) j) := fun h => by
        unfold SevenLastHomeOutLess.Near
        rw [h, e1]
        exact ⟨⟨⟨F.1.1, F.1.1⟩, fun h => ⟨(F.2 h).1, (F.2 h).1⟩⟩, fun h => S.base j hj (.inl (h.elim id id))⟩
      rcases o.eq_or_lt with z | z
      swap
      · exact stay (SevenLastInsideOld.out_still O ht (D.inner t hj) hT (D.lead t) z)
      rcases o'.eq_or_lt with z' | z'
      swap
      · exact stay (SevenLastInsideOld.out_still O ht (D.inner t hj) hT (D.lead' t) z')
      have home : (plc r α c t l).1 = b := offs_inj D.b0 (z.symm.trans (offs_base D.b0).symm)
      have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (z'.symm.trans (offs_base D.b0').symm)
      obtain ⟨h1, h2⟩ := look_near D n8 hu S.near home home' hj hl
      unfold SevenLastHomeOutLess.Near
      rw [e1]
      refine ⟨⟨⟨F.1.1, h1⟩, fun h => ⟨(F.2 h).1, h2 (h.resolve_right fun k => k hu)⟩⟩, fun h => ?_⟩
      by_cases hp : (plc r α c t j).2 = H
      · exact look_base D n8 hu S.near home home' hj hl hp (h.resolve_left fun h => h hp)
      · exact S.base j hj (.inl hp)
  exact ⟨fun j hj => (key j hj).1, fun j hj => (key j hj).2⟩

/-! ## 4. Two colours or more: the row and the leaders at rest -/

/-- **All followers on `H`, one old target `Lone`, both leaders on their home lines and `Homeward`**: over in time.  This is `SevenLastHomeOutBack.lone_ends` also for both leaders at their ends, where it is no homecoming. -/
theorem lines_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (places : ∀ i, Fo r α c i → (plc r α c s i).2 = H)
    (P : SevenMixed.Line b H (plc r α c s l)) (P' : SevenMixed.Line b' H (plc r α c s l')) (L : SevenLastHomeOutBack.Lone r α c H s g) (hg : (tgt r α c s g).2 ≠ H) (k : Homeward r α c b l H s) (k' : Homeward r α c b' l' H s)
    (hE : r.EpochsBetween (loneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  unfold loneEpochs at hE
  obtain ⟨hg0, rest, near, close, a, ne, one⟩ := L
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have col : ∀ {i}, Fo r α c i → (plc r α c t i).1 = (plc r α c 0 i).1 := fun hi => D.column t hi
  have hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p := by
    intro p hp
    obtain ⟨j, j1, j2⟩ := w.2.2.2 p
    rcases SevenLastLeft.foll_or_lead D 0 j with hj | hj
    · exact ⟨j, hj, j2⟩
    obtain ⟨q, q1, q2⟩ := w.2.2.2 g
    have hq : q = l ∨ q = l' := (SevenLastLeft.foll_or_lead D 0 q).resolve_left fun h => ne ((one q q1 h).symm.trans q2)
    refine ⟨g, hg0, q2.symm.trans ?_⟩
    have : q = p ∨ q = j := by
      rcases hp with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hq with rfl | rfl <;> first
        | exact .inl rfl
        | exact .inr rfl
        | exact absurd rfl j1
    rcases this with rfl | rfl
    · rfl
    · exact j2
  obtain ⟨i, hi, ig, -⟩ := third_one D n8 g g g
  have K : SevenLastHeld.Base8 r α c e b b' l l' g a B N J (plc r α c t) T :=
    ⟨O, n8, hB, hN, by linarith, hP, tm, D.cells t, hg0, one i ig hi ▸ mem_palette w.1.col i, ne, one⟩
  have S : SevenLastHeld.OnRow r α c b b' l l' g H s := by
    refine ⟨fun i ig hi => ?_, by rw [places g hg0, sub_self, abs_zero]; norm_num, near, P, k.1, k.2, P', k'.1, k'.2⟩
    have h1 := places i (D.inner 0 hi)
    have hc' : Settle.Cells (tgt r α c s) e := fun j => ((D.stay s).2 j).2
    refine ⟨h1, Prod.ext ?_ ((rest i ig (D.inner 0 hi)).trans h1.symm)⟩
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells s) hc' hi), Settle.inner_at D.n5 (D.cells s) hi]
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1T := epochs_le hE₂
  have K₁ : SevenLastHeld.Base8 r α c e b b' l l' g a B N J (plc r α c t) T₁ :=
    ⟨⟨D, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩, n8, hB, hN, by linarith, hP, tm, D.cells t, hg0, K.mem, ne, one⟩
  obtain ⟨τ, -, h2, h3, -⟩ := SevenLastHeld.begins_of_onRow K₁ S hg hE₁
  refine SevenLastStart.begins_ends K ?_ h3 (epochs_earlier h2 hE₂)
  obtain ⟨β, hβ, hc⟩ := close
  exact ⟨β, hβ, fun k kg hk => by rw [col hg0, col (D.inner 0 hk)]; exact hc k kg (D.inner 0 hk)⟩

/-- **All followers on `H` in a `Band`, both leaders on their home lines and `Homeward`**: over in time. -/
theorem band_ends (S : Band r α c H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (places : ∀ i, Fo r α c i → (plc r α c s i).2 = H)
    (P : SevenMixed.Line b H (plc r α c s l)) (P' : SevenMixed.Line b' H (plc r α c s l')) (k : Homeward r α c b l H s) (k' : Homeward r α c b' l' H s)
    (hE : r.EpochsBetween (loneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  by_cases h : ∃ g, Fo r α c g ∧ (tgt r α c s g).2 ≠ H
  · obtain ⟨g, hg, ne⟩ := h
    exact lines_ends O n8 hB hN hJ home home' places P P' (S.lone D n8 hu hg ne) ne k k' hE
  push Not at h
  exact O.opn s (epochs_le hE) (SevenLastManyEightAligned.over_of_homeward (Ξ := H) D (fun f hf => places f (D.inner 0 hf)) (fun f hf => h f (D.inner 0 hf)) P P'
    ⟨⟨k.1.1.1, k.2⟩, k.1.2⟩ ⟨⟨k'.1.1.1, k'.2⟩, k'.1.2⟩)

/-- **A good view of a leader beside a `Band` with two colours**, `l'` at the height `H`: all robots are exactly on `H`, and both leaders at their ends. -/
theorem snd_level (S : Band r α c H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (o : 0 ≤ offs b (plc r α c t l).1) (o' : 0 ≤ offs b' (plc r α c t l').1)
    (h' : (plc r α c t l').2 = H) {β : ℝ} (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    (∀ f, Fo r α c f → (plc r α c t f).2 = H) ∧ plc r α c t l = (b, H) ∧ plc r α c t l' = (b', H) := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have hb : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z o).trans (offs_base D.b0).symm)
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' o').trans (offs_base D.b0').symm)
  obtain ⟨q, hqK, -, Ξ, hI | hF⟩ := id hS
  swap
  · obtain ⟨f, f', hf, hf', hc⟩ := hu
    have ne : ∀ {j}, Fo r α c j → j ≠ p := fun hj h' => D.inner t hj β hp.1 (h' ▸ hp.2)
    have gp : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Ξ j| ≤ 1 / 4 := fun {j} hj => by
      have h1 := SevenSeenInside.final_near hF (D.inner t hj) (ne hj)
      rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - Ξ = gap w.1.col (plc r α c t) Ξ j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1
    exact absurd (one_hue (gp hf) (gp hf') (SevenLastHomeOutLess.Near.close D n8 S.near hf hf' hc)) hc
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) hb).1
  have top' := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) hb').1
  obtain rfl : H = Ξ := h'.symm.trans top'
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  refine ⟨fun f hf => ?_, Prod.ext hb top, Prod.ext hb' top'⟩
  have hf' := D.inner t hf
  have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  have rows : rowOf w.1.col H f ≤ H - 3 / 2 := by unfold rowOf row; linarith
  have low := (abs_le.1 (S.near f hf).1.1).1
  rcases (Sv.foll f hf'.foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, ρ, q, hq, ho, h, -⟩
  · exact h
  · linarith
  · have hh : (plc r α c t q).1 = ρ := by rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    exact absurd ((congrArg Prod.fst h).symm.trans hh) (SevenMixed.sig_off hq.1 (tm.onCol hf'.foll) ho hf'.foll (rk_pos (mem_palette _ f)) (rk_le _ _))

/-! ## 5. Two colours or more: the next look of `l'` -/

/-- **A false start upwards**, a condition on the state at `t` only: all robots are exactly on `H`, both leaders at their ends, `l'` looks and has a good view; but `l` still has an old target straight *above*.  The followers have two
colours or more, and all of them rest, except perhaps one whose old target is `Lone`. -/
structure Rising (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  look : r.Looks t l' ∧ Snd w.1.col (plc r α c t) l'
  hues : Hues r α c
  foll : ∀ f, Fo r α c f → (plc r α c t f).2 = H ∧ ((tgt r α c t f).2 = H ∨ SevenLastHomeOutBack.Lone r α c H t f)
  ends : plc r α c t l = (b, H) ∧ plc r α c t l' = (b', H)
  up : (tgt r α c t l).1 = b ∧ H < (tgt r α c t l).2

/-- The epochs of `hue_ends`. -/
def hueEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := 1 + (goneEpochs J N + loneEpochs n κ ρ B J N S)

/-- **Two colours or more, `l'` rests at its end, `l` is not inside**: over in time, or a false start, or `Rising`.  All followers rest on `H`, both leaders are on their base columns at `s`, and the target of `l` is not inside; if it
is outside, `l` is not exactly at the height `H`. -/
theorem hue_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (home' : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (home : (plc r α c s l).1 = b)
    (o : 0 ≤ offs b (tgt r α c s l).1) (ne : 0 < offs b (tgt r α c s l).1 → (plc r α c s l).2 ≠ H)
    (hE : r.EpochsBetween (hueEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Rising r α c b b' l l' H τ := by
  have D := O.duo
  have hb' : (plc r α c s l').1 = b' := by rw [home'.1]
  unfold hueEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  by_contra no
  push Not at no
  obtain ⟨no1, no2⟩ := no
  obtain ⟨g, hg, tg⟩ := rests_one D n8 (r := r)
  have EG : ∀ {τ}, τ ≤ u → r.EpochsBetween (goneEpochs J N) τ T := fun h => epochs_fewer (epochs_earlier h hE) (Nat.le_add_right _ _)
  have EL : ∀ {τ}, τ ≤ u → r.EpochsBetween (loneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) τ T := fun h =>
    epochs_fewer (epochs_earlier h hE) (Nat.le_add_left _ _)
  have line' := SevenMixed.Line.base b' H
  -- what holds until `l'` looks
  let I : ℕ → Prop := fun τ => Band r α c H τ ∧ (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∧ (0 ≤ offs b (plc r α c τ l).1 ∧ 0 ≤ offs b (tgt r α c τ l).1) ∧
    (offs b (plc r α c τ l).1 = 0 → 0 < offs b (tgt r α c τ l).1 → (plc r α c τ l).2 ≠ H)
  have hw' : ∀ {τ}, I τ → Homeward r α c b' l' H τ := fun h => by unfold Homeward; rw [h.2.1.1, h.2.1.2]; exact ⟨line', le_rfl⟩
  -- no homecoming
  have calm : ∀ {τ}, s ≤ τ → τ ≤ u → I τ → ¬ ∃ H, HomeX (plc r α c τ) H := by
    rintro τ h1 h2 h ⟨H', hH⟩
    have gH := (h.1.near g hg).2 tg
    obtain rfl : H' = H := (hH.1 g (D.inner τ hg)).symm.trans gH.1
    have P := hH.2.1 b l (D.lead τ)
    have P' := hH.2.1 b' l' (D.lead' τ)
    rcases kinds_home O.symm (by omega) hH with k | ⟨k1, k2⟩ | ⟨k, -⟩
    · exact band_ends h.1 O n8 hu hB hN hJ home hb' (fun i hi => hH.1 i (D.inner τ hi)) P P' k (hw' h) (EL h2)
    · exact gone_ends O.symm hB.symm hN hJ (edge_of_line P k1) k2 hg gH (EG h2)
    · obtain ⟨β, p, hp, hne⟩ := hH.2.2
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (by rw [k])
      · exact hne (by rw [h.2.1.1])
  -- both leaders at rest at their ends
  have both : ∀ {τ}, τ ≤ u → I τ → (∀ f, Fo r α c f → (plc r α c τ f).2 = H) → plc r α c τ l = (b, H) → tgt r α c τ l = (b, H) → False := fun {τ} h2 h pf k1 k2 =>
    band_ends h.1 O n8 hu hB hN hJ home hb' pf (by rw [k1]; exact SevenMixed.Line.base b H) (by rw [h.2.1.1]; exact line')
      (by unfold Homeward; rw [k1, k2]; exact ⟨SevenMixed.Line.base b H, le_rfl⟩) (hw' h) (EL h2)
  -- no good look of a leader
  have blind' : ∀ {τ}, s ≤ τ → τ ≤ u → I τ → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l' := fun {τ} h1 h2 h hl hS => by
    obtain ⟨pf, k1, k2⟩ := snd_level h.1 D n8 hu h.2.2.1.1 (by rw [h.2.1.1]; exact (offs_base D.b0').ge) (by rw [h.2.1.1]) (D.lead' τ) hS
    rcases h.2.2.1.2.eq_or_lt with z | z
    · have zb : (tgt r α c τ l).1 = b := offs_inj D.b0 (z.symm.trans (offs_base D.b0).symm)
      rcases lt_trichotomy (tgt r α c τ l).2 H with y | y | y
      · exact no1 ⟨τ, h1, by omega, .inl ⟨⟨hl, hS⟩, fun f hf => pf f (D.inner 0 hf), k1, k2, zb, y⟩⟩
      · exact both h2 h pf k1 (Prod.ext zb y)
      · refine no2 τ h1 (by omega) ⟨⟨hl, hS⟩, hu, fun f hf => ⟨pf f hf, ?_⟩, ⟨k1, k2⟩, zb, y⟩
        by_cases hz : (tgt r α c τ f).2 = H
        · exact .inl hz
        · exact .inr (h.1.lone D n8 hu hf hz)
    · exact h.2.2.2 (by rw [k1]; exact offs_base D.b0) z (by rw [k1])
  have blind : ∀ {τ}, s ≤ τ → τ ≤ u → I τ → r.Looks τ l → ¬ Snd w.1.col (plc r α c τ) l := fun {τ} h1 h2 h hl hS => by
    obtain ⟨pf, k1, -⟩ := snd_level h.1 D n8 hu h.2.2.1.1 (by rw [h.2.1.1]; exact (offs_base D.b0').ge) (by rw [h.2.1.1]) (D.lead τ) hS
    exact both h2 h pf k1 ((D.look hl).1.trans k1)
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have lows : ∀ {τ W}, I τ → (∃ g, Inner w.1.n (plc r α c τ g).1 ∧ (plc r α c τ g).2 = W) → H - 1 / 4 ≤ W := by
    rintro τ W h ⟨q, hq, rfl⟩
    linarith [(abs_le.1 (h.1.near q (D.inner 0 hq)).1.1).1]
  -- `l'` does not look
  have quiet : ∀ {τ}, s ≤ τ → τ < u → I τ → ¬ r.Looks τ l' := fun {τ} h1 h2 h hl => by
    obtain ⟨W, hW, hWg, o₁, h₁, β, b0, b1, hA, q1, q2, q3⟩ := breaks_at O (by omega) hl (calm h1 h2.le h) (blind' h1 h2.le h hl)
    have W1 := lows h hW
    have W2 : W ≤ H := (hWg g (D.inner τ hg)).trans_eq ((h.1.near g hg).2 tg).1
    obtain ⟨-, e1, -⟩ := D.look hl
    have p0 : offs b' (plc r α c τ l').1 = 0 := by rw [h.2.1.1]; exact offs_base D.b0'
    have p1 : (plc r α c τ l').2 = H := by rw [h.2.1.1]
    rw [p0, p1] at hA
    rw [p0] at q1
    rw [p1] at q2
    have down : offs b' (tgt r α c (τ + 1) l').1 = 0 ∧ (tgt r α c (τ + 1) l').2 < H := by
      rcases hA with ⟨⟨k1, -⟩, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨⟨-, k1⟩, -⟩ | ⟨-, k3, k4, k5⟩
      · norm_num at k1
      · norm_num at k1
      · linarith
      · linarith
      · have z0 : offs b' (tgt r α c (τ + 1) l').1 = 0 := by rw [q1, k4]; ring
        refine ⟨z0, ?_⟩
        have βp : 0 < β := by
          rcases b0.eq_or_lt with h0 | h0
          · exfalso
            rcases q3 with q3 | q3
            · rw [← h0] at q3; norm_num at q3
            · have eq : tgt r α c (τ + 1) l' = plc r α c τ l' := Prod.ext (offs_inj D.b0' (z0.trans p0.symm)) (by rw [q2, ← h0, p1]; ring)
              rw [eq] at q3
              have : Service.sqDist (plc r α c τ l') (plc r α c τ l') = 0 := by unfold Service.sqDist; ring
              rw [this] at q3
              exact absurd (pow_pos D.step_pos 2) (not_lt.2 q3)
          · exact h0
        rw [q2, k5]
        nlinarith
    have o' : 0 ≤ offs b (plc r α c (τ + 1) l).1 ∧ 0 ≤ offs b (tgt r α c (τ + 1) l).1 := by
      rcases D.one τ l with ⟨β, c0, c1, e2, e3⟩ | ⟨hl', -, -, -⟩
      · rw [e2, e3]
        refine ⟨?_, h.2.2.1.2⟩
        show 0 ≤ offs b (_ + β * (_ - _))
        rw [offs_mix D.b0]
        nlinarith [mul_nonneg c0 h.2.2.1.2, mul_nonneg (sub_nonneg.2 c1) h.2.2.1.1]
      · rw [e1]
        exact ⟨h.2.2.1.1, (le_min (by norm_num) h.2.2.1.1).trans (D.symm.bad_mono hl' ⟨calm h1 h2.le h, blind h1 h2.le h hl'⟩).1⟩
    have Fa : Falls r α c b' b l' l H (τ + 1) := by
      refine ⟨(h.1.next O (by omega) n8 hu h.2.2.1.1 p0.ge).near, by rw [e1]; exact p0.ge, by rw [e1, p0, p1]; norm_num, ⟨down.1.ge, ?_⟩, o', .inl hu⟩
      rw [down.1]; norm_num; exact down.2
    obtain ⟨-, x, x1, x2, x3⟩ := Fa.ends O.symm n8 hB.symm hN hJ (by rw [e1]; exact offs_inj D.b0' (p0.trans down.1.symm)) (EG (by omega))
    exact no1 ⟨x, by omega, x2, .inr x3⟩
  have run : ∀ τ, s ≤ τ → τ ≤ u → I τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨band_of F, home', ⟨by rw [home]; exact (offs_base D.b0).ge, o⟩, fun _ => ne⟩
    | succ τ hτ ih =>
      intro a
      have h := ih (by omega)
      have p0 : offs b' (plc r α c τ l').1 = 0 := by rw [h.2.1.1]; exact offs_base D.b0'
      refine ⟨h.1.next O (by omega) n8 hu h.2.2.1.1 p0.ge, ?_, ?_⟩
      · rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
        · rw [e1, e2, h.2.1.1, h.2.1.2]
          exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
        · exact absurd hl (quiet hτ (by omega) h)
      · obtain ⟨-, -, ⟨o1, o2⟩, o3⟩ := id h
        rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · have m : offs b (plc r α c (τ + 1) l).1 = offs b (plc r α c τ l).1 + β * (offs b (tgt r α c τ l).1 - offs b (plc r α c τ l).1) := by
            rw [e1]; exact offs_mix D.b0 _ _ _
          have a1 := mul_nonneg b0 o2
          have a2 := mul_nonneg (sub_nonneg.2 b1) o1
          rw [e2]
          refine ⟨⟨by rw [m]; linarith, o2⟩, fun k1 k2 => ?_⟩
          rw [m] at k1
          have β0 : β = 0 := (mul_eq_zero.1 (by linarith : β * offs b (tgt r α c τ l).1 = 0)).resolve_right k2.ne'
          rw [β0] at k1
          rw [e1, β0, SevenRowGroups.part_zero]
          exact o3 (by linarith) k2
        · have hH := calm hτ (by omega) h
          have hS := blind hτ (by omega) h hl
          rw [e1]
          refine ⟨⟨o1, (le_min (by norm_num) o1).trans (D.symm.bad_mono hl ⟨hH, hS⟩).1⟩, fun k1 k2 => ?_⟩
          obtain ⟨W, hW, hWg, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O.symm (by omega) hl hH hS
          have W1 := lows h hW
          have W2 : W ≤ H := (hWg g (D.inner τ hg)).trans_eq ((h.1.near g hg).2 tg).1
          rw [k1] at hA q1
          rcases hA with ⟨⟨k3, -⟩, -⟩ | ⟨k3, -⟩ | ⟨k3, -⟩ | ⟨⟨-, k3⟩, -⟩ | ⟨-, k3, k4, k5⟩
          · norm_num at k3
          · norm_num at k3
          · intro k; linarith
          · intro k; linarith
          · rw [q1, k4] at k2; simp at k2
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E l'
  exact quiet v1 (by omega) (run v v1 (by omega)) vl

/-! ## 6. What is left of `Arrived` -/

/-- **`Arrived` with `l` strictly inside**, place or target, a condition on the state at `t` only: all followers rest on `H`, and `l'` rests exactly at its end. -/
structure Inside (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  foll : AllAt r α c H t
  home : plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)
  not_out : offs b (plc r α c t l).1 ≤ 0
  inside : offs b (plc r α c t l).1 < 0 ∨ offs b (tgt r α c t l).1 < 0

theorem Inside.arrived (h : Inside r α c b b' l l' H t) : Arrived r α c b b' l l' H t := ⟨h.foll, h.home, h.not_out, .inl h.inside⟩

/-- The epochs of `arrived_ends`. -/
def arrivedEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := oneEpochs J N + hueEpochs n κ ρ B J N S

/-- **From `Arrived`: over in time, or a false start, or `Rising`, or `l` is strictly inside.** -/
theorem arrived_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Arrived r α c b b' l l' H s)
    (hE : r.EpochsBetween (arrivedEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    (SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Rising r α c b b' l l' H τ) ∨ Inside r α c b b' l l' H s := by
  have D := O.duo
  unfold arrivedEpochs at hE
  by_cases hi : offs b (plc r α c s l).1 < 0 ∨ offs b (tgt r α c s l).1 < 0
  · exact .inr ⟨h.foll, h.home, h.not_out, hi⟩
  left
  have hw := h.why.resolve_left hi
  push Not at hi
  by_cases hu : Hues r α c
  · refine hue_ends O n8 hu hB hN hJ h.foll h.home hw.1 hi.2 (fun k => ?_) (epochs_fewer hE (Nat.le_add_left _ _))
    rcases hw.2 with ⟨k1, -⟩ | ⟨-, k1, -⟩
    · exact k1.ne'
    · rw [k1, offs_base D.b0] at k; exact absurd k (lt_irrefl _)
  · have z : offs b' b' = 0 := offs_base D.b0'
    exact (one_ends ⟨h.foll, hi, by rw [h.home.1, h.home.2]; exact ⟨z.ge, z.ge⟩⟩ O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_right _ _))).elim

/-- The epochs of `rest_or_inside`. -/
def restEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := homeEpochs J N + arrivedEpochs n κ ρ B J N S

/-- **What is left after a homecoming with all followers at rest**: between `s` and `T` a false start, or `Rising`, or `Inside`. -/
def Left (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Inside r α c b b' l l' H τ)

/-- **`rest_ends` with a smaller residual**: any homecoming on `H` with all followers at rest and `l'` outside, any old target of `l`. -/
theorem rest_or_inside (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = H) (out : 0 < offs b' (plc r α c s l').1)
    (hE : r.EpochsBetween (restEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : Left r α c b b' l l' H s T := by
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (homeEpochs J N) hE
  have T1T := epochs_le hE₂
  rcases SevenLastHomeOutCalled.rest_ends (T := T₁) ⟨O.duo, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩ n8 hB hN hJ hH rest out hE₁ with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3⟩
  · exact .inl ⟨τ, h1, h2.trans T1T, h3⟩
  rcases arrived_ends O n8 hB hN hJ h3 (epochs_earlier h2 hE₂) with (⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3⟩) | h
  · exact .inl ⟨x, h1.trans x1, x2, x3⟩
  · exact .inr ⟨x, h1.trans x1, x2, .inl x3⟩
  · exact .inr ⟨τ, h1, h2.trans T1T, .inr h⟩

/-! ## 7. The residual of case B -/

/-- **`OutOld` with the smaller residual**: an old target of a follower, or an old target of `l` with all followers at rest, and then `Left`; or `Falsely`. -/
structure OutLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ Left r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutLast` is contained in `OutCalled`.** -/
theorem OutLast.outCalled (h : OutLast r α c b b' l l' X t T) : SevenLastHomeOutBack.OutCalled r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  refine ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, ?_⟩, h4⟩) id⟩
  rcases h3 with h3 | h3 <;> exact h3.1

/-- `OutCalled` up to `σ`, and `restEpochs` more: over in time, or `OutLast`. -/
theorem outLast_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutBack.OutCalled r α c b b' l l' X t σ)
    (hE : r.EpochsBetween (restEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) : OutLast r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · refine .inl ⟨⟨H, ?_⟩, h6⟩
    rcases h5.why with k | ⟨k, -⟩
    · exact .inl ⟨h5, k⟩
    · exact .inr ⟨h5, fun j hj => ⟨h5.home.1 j (O.duo.inner ρ hj), k j hj⟩, rest_or_inside O n8 hB hN hJ h5.home k h5.out (epochs_earlier h3 hE)⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- The epochs of `over_or_homeLast`. -/
def lastEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + restEpochs n κ ρ B J N S

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutLast`, or `InLess` as it is. -/
def HomeLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutLast r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeLast` for one of the leaders. -/
theorem over_or_homeLast (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (lastEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeLast r α c b b' l l' t T ∨ HomeLast r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold lastEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outLast_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outLast_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutArrived
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
