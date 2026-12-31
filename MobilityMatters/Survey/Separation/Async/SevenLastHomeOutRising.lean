module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutArrived
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFalse

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the state `Rising`

Hub task 7861, after 7852 (`SevenLastHomeOutArrived.lean`) and with the tools of 7845 (`SevenLastHomeOutFalse.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without
memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: from `Rising` the start is over in time, or the run comes to one of two states,
`Stalled` or `Spoiled`.  Neither is shown to end, nor shown to be impossible.

**`Rising`**: all robots are exactly on `H`, both leaders at their ends `(b, H)` and `(b', H)`; `l'` looks and has a good view, so it begins a service on `H`; but `l` has an old target straight *above*.  The followers have two colours or more; all have their
targets on `H`, but perhaps one, which is `Lone` (the only one of its colour, its target at most `1/4` off `H`).

## Results

1. **`rising_ends`**, items (1) and (2) of the task together: from `Rising`, with or without a `Lone` old target, the start is over in time, or some later state is `Stalled` or `Spoiled`.
2. **`Stalled`**, a condition on one state: `Halfway` of `SevenLastHomeOutFalse.lean` without its conditions on the height and the target of `l`.  Both leaders are exactly on their base columns, some follower of the half of `l'` was *sent* down and is below
   `H` at none of the heights `H - (m + 1/2)`, and the places can be read as a final phase by a robot that looks.
3. **`Spoiled`**, a condition on one state: `l` is at rest exactly at `(b, H)`, looks and has a good view; the places are those of a service on `H`, but the pending targets do not fit it.  The old target of `l` is gone.  Who is pending (`Spoiled.who`): `l'`, or
   a follower that was sent down, or a follower that is alone with its colour and within `1/4` of `H`.
4. **`rising_mixed`**: if the half of `l` is `Mixed` (whichever robot is left out, two of its followers have different colours), only `Spoiled` is left.
5. **`hue_or_stalled`**, item (3) of the task up to these two states: `hue_ends` with `Stalled` or `Spoiled` in place of `Rising`.
6. **The residual** (`over_or_homeRests`, for case B with both leaders home): `over_or_homeLast` with `Stalled` or `Spoiled` in place of `Rising`.

## Why

* **The followers and `l'`** (`Kept`, `Kept.next`).  `l` is never strictly inside (`Way.side`), so nobody in its half is called to a signal, and at least one follower there rests on `H` for ever (`Kept.rest`).  Followers of the other half only go down, but for
  one alone with its colour.  `l'` and its target are never above `H`.  Every event keeps this, unless the state before it is `Stalled`.
* **A good view of a leader** is then a service on `H`, and it needs `l` exactly at `(b, H)` (`Kept.good`).  A final view needs a follower between `H` and the rows, so the state is `Stalled` (`Kept.no_final`).
* **The ways of `l`** (`Way`, `Way.next`): up on its column; down on one vertical line from above the home line (the line from `(b, H)` to `2/5` outside with the slope `1/4`); out, level; or home along the home line.  Off `(b, H)` it has no good view, so its
  looks are breaks or homecomings, and they keep these kinds.  A way ends (`Done`) with its place not above `H` and its target below `H`, which is `Served` and ends by `SevenLastHomeOutFalse.Served.ends`; or outside with a target `Past`
  the home line, which ends by `gone_ends`; or at rest exactly at `(b, H)`.  There `l` stays until it looks, within one epoch: a bad look sends it down or out (`leave_ends`), a good one is `Over` if the pending targets fit, and `Spoiled` if not.
* **If no way of `l` ends**, `l` is off `(b, H)` after its first look.  The service has sent `l'` below `H`, or some follower is on its row and so more than `1/4` below `H` (`serve_first`).  After two epochs one of the two is so for ever, so there is no
  homecoming (`Kept.home_at`), and no leader has a good view.  `SevenLastHomeAlone.blind_over` ends the start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is
`K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Keep* is `K : Kept` at `t`, *None* is `no : ¬ Stalled` at `t`, *Side* is `o` (`l` is
not strictly inside).  *Anchor* is `hg`, `og`, `tg` (`g` is a follower of the half of `l`, and two other followers have different colours).  `hE` gives the number of epochs that is named in the last column.  `Rests` is a false start, or `Inside`, or `Stalled`,
or `Spoiled`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRests`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeRests` for one of the two leaders; `homeRestsEpochs` |
| `outRests_of` | Open (no `ht`), Eight, Low, `h : OutLast` up to `T₁`, `hE` from `T₁` | PROVED: `OutRests`; `risingEpochs` |
| `rests_of_left` | Open (no `ht`), Eight, Low, `h : Left` up to `T₁`, `hE` from `T₁` | PROVED: `Rests`; `risingEpochs` |
| **`hue_or_stalled`** (item 3) | Open (no `ht`), Eight, Colours, Low, `F : AllAt` (all followers on `H` with their targets), `home'` (`l'` rests at its end), `home` (`l` is on its base column), `o` (its target is not inside), `ne` (if the target is outside, the place is not at the height `H`), `hE` | PROVED: `SomeFalse`, or `Stalled` or `Spoiled` at some `τ`; `hueLessEpochs` |
| **`rising_mixed`** | Open (no `ht`), Eight, `hM : Mixed`, Low, `h : Rising` at `s`, `hE` | PROVED: `Spoiled` at some `u`; `risingEpochs` |
| **`rising_ends`** (items 1, 2) | Open (no `ht`), Eight, Low, `h : Rising` at `s`, `hE` | PROVED: `Stalled` or `Spoiled` at some `u`; `risingEpochs` |
| `kept_of_rising` | `h : Rising`, Duo | PROVED, one state |
| `Kept.look_low` | Keep, Duo, Eight, Colours, None, Side, Anchor, `hl` (`l'` looks), `h` (it is below `H`) | PROVED, one look |
| `Kept.sunk` | Keep, Duo, `h : Sunk` | PROVED, one event |
| **`Done.ends`** | `h : Done` at `t`, Keep, Open (no `ht`), Eight, Colours, Low, Anchor, `hE` | PROVED: `Stalled` or `Spoiled` at some `u`; `doneEpochs` |
| `leave_ends` | Keep, Open (no `ht`), Eight, Colours, Low, `no` (never `Stalled` from `t` to `T`), Anchor, `h1` (`l` is at `(b, H)`), `h2 : Past` (its target), `hE` | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `Way.next` | `h : Way`, Keep, Open, Eight, Colours, None, Anchor | PROVED, one event |
| `Way.look` | `h : Way`, Keep, Open, Eight, Colours, None, Anchor, `hl` (`l` looks) | PROVED, one look |
| `Kept.next` | Keep, Open, Eight, Colours, None, Side, Anchor | PROVED, one event |
| `Kept.look_foll` | Keep, Open, Eight, Colours, None, Side, `hi`, `hl` (a follower looks) | PROVED, one look |
| `Kept.good` | Keep, Duo, Eight, Colours, None, Side, `hp`, `hl`, `hS` (a leader looks and has a good view) | PROVED, one look |
| `Kept.no_final` | Keep, Duo, Eight, Colours, None, Side, `z`, `z'` (no leader outside), `hp`, `hl`, `ha`, `hF` (a leader looks, with a final view) | PROVED: contradiction |
| `Kept.home_at` | Keep, Duo, `hg`, `gH` (a follower on `H`), `h` (a homecoming) | PROVED, one state |
| `Kept.rest` | Keep, Duo, Anchor | PROVED, one state |
| `Kept.spot` | Keep, Home, `R : Reads`, None, `hj` (a follower) | PROVED, one state |
| `Stalled.not_mixed`, `Stalled.one` | `h : Stalled`, Duo, Eight | PROVED, one state: but for one robot, the half of `l` has one colour |
| `Spoiled.who` | `h : Spoiled`, Duo | PROVED, one state |
| `Spoiled.pending` | `h : Spoiled` | PROVED, one state |
| `stalled_of_halfway` | `h : Halfway` | PROVED: `Stalled` |
| `serve_first` | `h : Team`, `hodd` (`n` is even), `hl` (a leader), `S`, `Od` (the places are those of a service on `H`), `hT` (its look), `ρ0`, `hg` (a follower off its row), `top` (the leader is not above `H`) | PROVED, one look |
| `home_stay` | `hi` (a follower), `hT` (its look), `hH` (a homecoming) | PROVED, one look |
| `Way.mix`, `Way.away`, `Way.side`, `Away.ne`, `at_end`, `min_nonneg` | as stated | PROVED: numbers |
| `Way`, `Done`, `Away`, `Kept`, `Stalled`, `Spoiled`, `Sunk`, `Rests`, `OutRests`, `HomeRests`, `doneEpochs`, `risingEpochs`, `hueLessEpochs`, `homeRestsEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `Kept` is `Served` of `SevenLastHomeOutFalse.lean` without the conditions on `l`; so the lemmas on `Kept` and
`Stalled.one` repeat proofs from there in a more general form, as that file is accepted and was not changed.  `home_stay` is also in `SevenOddService.lean` (odd teams), which is not imported.

**Not covered here.**

* **`Stalled`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  It contains `Halfway` (`stalled_of_halfway`), which is open too.  For two colours and `n = 8` the half of `l` is
  never `Mixed`, so `rising_mixed` does not help there.
* **`Spoiled`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  So items (1), (2) and (3) of the task are closed only up to `Stalled` and `Spoiled`.
* That these two states are rarer than `Rising` is not proved; they are other conditions, on a later state.
* **`Inside`**: `Arrived` with the place or the target of `l` strictly inside, taken over from `SevenLastHomeOutArrived.lean` as it is; it is its own task.
* **A false start** (`SomeFalse`), of either leader, and `Falsely`, taken over as they are; they are their own task.
* **`OldFoll`**, an old target of a follower, taken over as it is; it is its own task.
* Whether `OutRests` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeRests` is stated for one only.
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

namespace SevenLastHomeOutRising

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (rk_close)
open SevenLastHomeWide (height)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Reads)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Two)
open SevenLastHomeOutBack (Past Edge Falsely gone_ends goneEpochs look_home look_out)
open SevenLastHomeOutFalse (Sent Served Halfway Spot half_two half_no hue_of_reads gap_final servedEpochs)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutArrived (Rising Inside Left hueEpochs lastEpochs breaks_at)

/-! ## 1. Looks -/

section units

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ H : ℝ} {i g : Fin n} {z : ℝ × ℝ}

/-- A follower that looks at a homecoming stays. -/
theorem home_stay (hi : Inner n (x i).1) (hT : Turn col x i ρ z) (hH : HomeX x H) : z = x i := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H', -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨hno, -⟩
  · rw [hz, ht]; exact SevenSpan.way_self (x i) β
  · exact absurd hi hu'
  · exact absurd ⟨H - (x i).2, (SevenOver.homeAt_iff hA).2 (by rwa [sub_add_cancel])⟩ hno

/-- **A leader that looks in a service on `H` with work left**: its new target is below `H`, or some follower is on its row. -/
theorem serve_first (h : Team x col e) (hodd : ¬ Odd n) (hl : Leads x b i) (S : Serve col x x H) (Od : Ord col x x H) (hT : Turn col x i ρ z) (ρ0 : 0 < ρ)
    (hg : Service.OffRow col x H g) (top : (x i).2 ≤ H) : z.2 < H ∨ ∃ q, Foll n (x q).1 ∧ (x q).2 = rowOf col H q := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hTl := Service.team_shift h (x i).2
  have hv0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hC : Service.InOrder col x x H := ⟨.inl ⟨S, Od⟩, SevenSeenService.serve_notLow h S⟩
  have hs6 := (look_six hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs
  have hs3 := (Service.look_same hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs6
  have hu : Service.UnitDest col x i (t.1, t.2 + (x i).2) := ⟨Q, σ, t, hσ, hQ, hs3, rfl⟩
  have sg : ∀ {f}, Foll n (x f).1 → Own b (x f).1 → (signalFor col x b H f).2 < H := fun {f} hf hw =>
    (SevenRowGroups.sig_point (Ξ := H) h.n5 hodd hl.1 (h.onCol hf) hw hf (rk_pos (mem_palette col f)) (rk_le _ _)).2.1
  rcases Service.serve_dest_lead h S ⟨g, hg⟩ hl hu with ⟨e1, ⟨f, hf, ho, -, -, hx⟩ | hno⟩ | ⟨f, hf, ho, s, s0, s1, ex, ⟨e1, -, -⟩ | ⟨-, -, e2⟩⟩
  · left
    have : z = x i := by rw [hz, e1]; exact mix_self _ _
    rw [this, hx]; exact sg hf ho
  · right
    obtain ⟨f, hf, ho, -⟩ := h.served_ne hl.1 i
    refine ⟨f, hf, ?_⟩
    by_contra hc
    exact hno f ⟨hf, hc⟩ ho
  · left
    have h1 := sg hf ho
    have ez : z.2 = (x i).2 + β * ((signalFor col x b H f).2 - (x i).2) := by rw [hz, e1]; rfl
    have βp : 0 < β := by
      rcases b0.eq_or_lt with h0 | h0
      · exfalso
        rcases hd with h2 | h2
        · rw [← h0] at h2; norm_num at h2
        · have e3 : z = x i := by rw [hz, ← h0]; exact SevenRowGroups.part_zero
          rw [e3] at h2
          have : Service.sqDist (x i) (x i) = 0 := by unfold Service.sqDist; ring
          rw [this] at h2
          exact absurd (pow_pos ρ0 2) (not_lt.2 h2)
      · exact h0
    rw [ez]
    nlinarith [mul_pos βp (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 top)]
  · exact .inr ⟨f, hf, e2⟩

end units

/-! ## 2. The ways of the leader `l`, numbers only -/

section ways

variable {b H β : ℝ} {p z : ℝ × ℝ}

/-- **The way of `l` after a false start upwards**, from the place `p` to the target `z`, never strictly inside.  *Up*: on the base column, from `H` or higher to above `H`.  *Down*: on one vertical line, from above the home line.
*Out*: level and outwards, above `H`.  *Home*: along the home line, not yet at its end. -/
def Way (b H : ℝ) (p z : ℝ × ℝ) : Prop :=
  ((offs b p.1 = 0 ∧ offs b z.1 = 0) ∧ H ≤ p.2 ∧ H < z.2) ∨
  ((0 ≤ offs b p.1 ∧ offs b z.1 = offs b p.1) ∧ z.2 ≤ p.2 ∧ H + min (2 / 5) (offs b p.1) / 4 < p.2) ∨
  ((0 ≤ offs b p.1 ∧ offs b p.1 ≤ offs b z.1 ∧ 0 < offs b z.1) ∧ z.2 = p.2 ∧ H < p.2) ∨
  ((SevenMixed.Line b H p ∧ SevenMixed.Line b H z) ∧ offs b z.1 ≤ offs b p.1 ∧ 0 < offs b p.1)

/-- **How such a way ends**: on the base column at `H` or lower with a target below `H`; or outside, on or below the home line, with a target `Past` it; or at rest exactly at `(b, H)`. -/
def Done (b H : ℝ) (p z : ℝ × ℝ) : Prop :=
  ((0 ≤ offs b p.1 ∧ p.2 ≤ H) ∧ 0 ≤ offs b z.1 ∧ z.2 < H) ∨ (Edge b H p ∧ Past b H z) ∨ (p = (b, H) ∧ z = (b, H))

theorem min_nonneg (h : 0 ≤ offs b p.1) : 0 ≤ min (2 / 5) (offs b p.1) := le_min (by norm_num) h

theorem Way.side (h : Way b H p z) : 0 ≤ offs b p.1 := by
  rcases h with h | h | h | h
  · exact h.1.1.ge
  · exact h.1.1
  · exact h.1.1
  · exact h.2.2.le

/-- Off the point `(b, H)`, above it or outside. -/
def Away (b H : ℝ) (p : ℝ × ℝ) : Prop := H < p.2 ∨ 0 < offs b p.1

theorem Away.ne (hb : b ≠ 0) (h : Away b H p) : p ≠ (b, H) := by
  rintro rfl
  rcases h with h | h
  · exact lt_irrefl _ h
  · rw [offs_base hb] at h; exact lt_irrefl _ h

theorem at_end (hb : b ≠ 0) (h0 : offs b p.1 = 0) (h : p.2 = H) : p = (b, H) := Prod.ext (offs_inj hb (h0.trans (offs_base hb).symm)) h

/-- One part of the way. -/
theorem Way.mix (hb : b ≠ 0) (h : Way b H p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Way b H (partWay p z β) z ∨ Done b H (partWay p z β) z := by
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  have c1 := sub_nonneg.2 b1
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2, h3⟩, h4, h5⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
  · refine .inl (.inl ⟨⟨by rw [e1, h1, h2]; ring, h2⟩, ?_, h4⟩)
    rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h4.le), mul_nonneg c1 (sub_nonneg.2 h3)]
  · have o : offs b (partWay p z β).1 = offs b p.1 := by rw [e1, h2]; ring
    have lo : z.2 ≤ (partWay p z β).2 := by rw [e2]; nlinarith [mul_nonneg c1 (sub_nonneg.2 h3)]
    by_cases k : H + min (2 / 5) (offs b p.1) / 4 < (partWay p z β).2
    · exact .inl (.inr (.inl ⟨⟨by rw [o]; exact h1, by rw [o]; exact h2⟩, lo, by rw [o]; exact k⟩))
    have k := not_lt.1 k
    rcases h1.eq_or_lt with z0 | z0
    · rw [← z0, min_eq_right (by norm_num)] at k
      have k : (partWay p z β).2 ≤ H := by linarith
      rcases lt_or_ge z.2 H with k' | k'
      · exact .inr (.inl ⟨⟨by rw [o]; exact h1, k⟩, by rw [h2]; exact h1, k'⟩)
      · exact .inr (.inr (.inr ⟨at_end hb (o.trans z0.symm) (by linarith), at_end hb (h2.trans z0.symm) (by linarith)⟩))
    have E : Edge b H (partWay p z β) := ⟨by rw [o]; exact z0, by rw [o]; exact k⟩
    rcases (lo.trans k).lt_or_eq with k' | k'
    · exact .inr (.inr (.inl ⟨E, by rw [h2]; exact z0, .inl (by rw [h2]; exact k')⟩))
    rcases lt_or_ge (2 / 5) (offs b p.1) with q | q
    · exact .inr (.inr (.inl ⟨E, by rw [h2]; exact z0, .inr ⟨by rw [h2]; exact q, by rw [k', min_eq_left q.le]; linarith⟩⟩))
    · rw [min_eq_right q] at k k'
      exact .inl (.inr (.inr (.inr ⟨⟨⟨⟨by rw [o]; exact h1, by rw [o]; exact q⟩, by rw [o]; linarith⟩, ⟨by rw [h2]; exact h1, by rw [h2]; exact q⟩, by rw [h2]; exact k'⟩,
        by rw [o]; exact h2.le, by rw [o]; exact z0⟩)))
  · have y : (partWay p z β).2 = p.2 := by rw [e2, h4]; ring
    refine .inl (.inr (.inr (.inl ⟨⟨?_, ?_, h3⟩, by rw [y]; exact h4, by rw [y]; exact h5⟩)))
    · rw [e1]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h2)]
    · rw [e1]; nlinarith [mul_nonneg c1 (sub_nonneg.2 h2)]
  · have L := h1.mix hb h2 b0 b1
    have o : offs b z.1 ≤ offs b (partWay p z β).1 := by rw [e1]; nlinarith [mul_nonneg c1 (sub_nonneg.2 h3)]
    rcases L.1.1.eq_or_lt with z0 | z0
    · have z1 : offs b z.1 = 0 := le_antisymm (o.trans_eq z0.symm) h2.1.1
      exact .inr (.inr (.inr ⟨at_end hb z0.symm (by rw [L.2, ← z0]; ring), at_end hb z1 (by rw [h2.2, z1]; ring)⟩))
    · exact .inl (.inr (.inr (.inr ⟨⟨L, h2⟩, o, z0⟩)))

/-- Off `(b, H)` the way does not come to this point before its end. -/
theorem Way.away (h : Way b H p z) (a : Away b H p) (b0 : 0 ≤ β) (b1 : β ≤ 1) (h' : Way b H (partWay p z β) z) : Away b H (partWay p z β) := by
  have hm : ∀ {q : ℝ × ℝ}, 0 ≤ offs b q.1 → H + min (2 / 5) (offs b q.1) / 4 < q.2 → H < q.2 := fun h1 h2 => by linarith [min_nonneg h1]
  rcases h' with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, -⟩, -, h4⟩ | ⟨-, -, h5⟩ | ⟨-, -, h4⟩
  · left
    have key : H < p.2 := by
      rcases a with a | a
      · exact a
      exfalso
      rcases h with ⟨⟨k, -⟩, -⟩ | ⟨⟨-, k⟩, -⟩ | ⟨⟨-, -, k⟩, -⟩ | ⟨⟨-, k⟩, -⟩
      · linarith
      · linarith
      · linarith
      · have := k.2; rw [h2] at this; linarith
    have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_neg key) (neg_lt_neg h4)
    show H < p.2 + β * (z.2 - p.2)
    linarith
  · exact .inl (hm h1 h4)
  · exact .inl h5
  · exact .inr h4

end ways

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B X Z β : ℝ}

/-! ## 3. The followers and the leader `l'` -/

/-- **The followers and `l'` from the false start on**: each follower rests on `H`, or is alone with its colour and within `1/4` of `H`, or is in the half of `l'` and was sent down; `l'` and its target are not above `H`.  This is `Served` without its conditions on `l`. -/
def Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  (∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H t j ∨ Sent r α c b' H t j) ∧ (plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H

/-- **First residual, a condition on one state**: `Halfway` without the conditions on the height and the target of `l`.  Both leaders are exactly on their base columns; some follower of the half of `l'` was sent down and is below `H`,
at none of the heights `H - (m + 1/2)`; and the places can be read as a final phase by a robot that looks. -/
structure Stalled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  kept : Kept r α c b' l' H t
  home : (plc r α c t l).1 = b
  home' : (plc r α c t l').1 = b'
  stuck : ∃ q, Fo r α c q ∧ Sent r α c b' H t q ∧ (plc r α c t q).2 < H ∧ (Two r α c q ∨ (plc r α c t q).2 < H - 1 / 4) ∧ ∀ m : ℕ, (plc r α c t q).2 ≠ H - (m + 1 / 2)
  read : ∃ Z, Reads r α c t Z

/-- **Second residual, a condition on one state**: `l` rests exactly at `(b, H)`, looks, and has a good view; the places are those of a service on `H`; but the pending targets do not fit this service.  As `l` rests, the old target is one of another robot. -/
structure Spoiled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  kept : Kept r α c b' l' H t
  look : r.Looks t l ∧ Snd w.1.col (plc r α c t) l
  rest : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)
  serv : Service.InOrder w.1.col (plc r α c t) (plc r α c t) H
  old : ¬ Service.InOrder w.1.col (plc r α c t) (tgt r α c t) H

/-- In `Spoiled` another robot than `l` has a pending target. -/
theorem Spoiled.pending (h : Spoiled r α c b b' l l' H t) : ∃ j, j ≠ l ∧ tgt r α c t j ≠ plc r α c t j := by
  by_contra hc
  push Not at hc
  have : tgt r α c t = plc r α c t := funext fun j => by
    by_cases jl : j = l
    · rw [jl, h.rest.1, h.rest.2]
    · exact hc j jl
  exact h.old (this ▸ h.serv)

/-- **Who is pending in `Spoiled`**: `l'`, or a follower sent down, or a follower alone with its colour and within `1/4` of `H`. -/
theorem Spoiled.who (h : Spoiled r α c b b' l l' H t) (D : Duo r α c e b b' l l') :
    ∃ j, tgt r α c t j ≠ plc r α c t j ∧ (j = l' ∨ (Fo r α c j ∧ (Sent r α c b' H t j ∨ (SevenLastHomeOutLess.Near r α c H t j ∧ ¬ Two r α c j)))) := by
  obtain ⟨j, jl, hj⟩ := h.pending
  refine ⟨j, hj, ?_⟩
  by_cases hf : Fo r α c j
  · right
    refine ⟨hf, ?_⟩
    rcases h.kept.1 j hf with k | k
    · refine .inr ⟨k, fun tj => hj ?_⟩
      obtain ⟨k1, k2⟩ := k.2 (.inl tj)
      exact Prod.ext (SevenLastInsideOld.tgt_fst D (D.inner t hf)) (k2.trans k1.symm)
    · exact .inl k
  · left
    by_contra jl'
    refine hf fun β hβ hw => ?_
    rcases D.third ⟨hβ, hw⟩ with ⟨-, k⟩ | ⟨-, k⟩
    exacts [jl k, jl' k]

/-- `Halfway` is `Stalled`. -/
theorem stalled_of_halfway (h : Halfway r α c b b' l l' H t) : Stalled r α c b b' l l' H t := ⟨⟨h.serv.foll, h.serv.other⟩, h.home, h.home', h.stuck, h.read⟩

/-- **`Stalled` leaves one colour in the half of `l`**, but for one robot.  The proof is that of `Halfway.one`, which uses only the condition on the followers. -/
theorem Stalled.one (h : Stalled r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) :
    ∃ i, ∀ f f', f ≠ i → f' ≠ i → Fo r α c f → Fo r α c f' → Own b (plc r α c 0 f).1 → Own b (plc r α c 0 f').1 → w.1.col f = w.1.col f' := by
  have near : ∀ {f}, Fo r α c f → Own b (plc r α c 0 f).1 → SevenLastHomeOutLess.Near r α c H t f := fun {f} hf of => (h.kept.1 f hf).resolve_right fun k =>
    D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf⟩ of k.1)
  have key : ∀ {Z f f'}, |gap w.1.col (plc r α c t) Z f| ≤ 1 / 4 → |gap w.1.col (plc r α c t) Z f'| ≤ 1 / 4 → Fo r α c f → Fo r α c f' → Own b (plc r α c 0 f).1 →
      Own b (plc r α c 0 f').1 → w.1.col f = w.1.col f' := fun {Z f f'} g1 g2 h1 h2 h3 h4 => by
    by_contra hc
    refine hc (SevenLastHomeOutLess.one_hue g1 g2 ?_)
    rcases SevenLastHomeOutLess.one_two D n8 h1 h2 hc with k | k
    · rw [((near h1 h3).2 (.inl k)).1, abs_sub_comm]; exact (near h2 h4).1.1
    · rw [((near h2 h4).2 (.inl k)).1]; exact (near h1 h3).1.1
  obtain ⟨Z, ⟨i, a, -, V⟩ | ⟨β, p, a, hp, -, -, hF⟩⟩ := h.read
  · exact ⟨i, fun f f' f1 f2 h1 h2 => key (V.others f f1 (D.inner t h1).foll).1 (V.others f' f2 (D.inner t h2).foll).1 h1 h2⟩
  · exact ⟨l, fun f f' _ _ h1 h2 => key (gap_final D hp hF h1) (gap_final D hp hF h2) h1 h2⟩

/-- With a `Mixed` half of `l` there is no `Stalled`. -/
theorem Stalled.not_mixed (h : Stalled r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ SevenLastHomeOutFalse.Mixed r α c b := fun hM => by
  obtain ⟨i, hi⟩ := h.one D n8
  obtain ⟨f, f', a1, a2, ⟨a3, a4⟩, ⟨a5, a6⟩, hc⟩ := hM i
  exact hc (hi f f' a1 a2 a3 a5 a4 a6)

theorem Kept.spot (K : Kept r α c b' l' H t) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t Z) (no : ¬ Stalled r α c b b' l l' H t) (hj : Fo r α c j) :
    Spot r α c H t j := by
  by_contra h
  unfold Spot at h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases K.1 j hj with k | k
  · by_cases tj : Two r α c j
    · exact h1 (k.2 (.inl tj)).1
    · exact tj (h2 k.1.1)
  · refine no ⟨K, home, home', ⟨j, hj, k, ?_, ?_, h3⟩, Z, R⟩
    · by_cases tj : Two r α c j
      · exact lt_of_le_of_ne (k.2.2.2 tj) h1
      · by_contra h4
        exact tj (h2 (abs_le.2 ⟨by linarith [not_lt.1 h4], by linarith [k.2.2.1]⟩))
    · by_contra h4
      obtain ⟨h5, h6⟩ := not_or.1 h4
      exact h5 (h2 (abs_le.2 ⟨by linarith [not_lt.1 h6], by linarith [k.2.2.1]⟩))

/-- A follower of the half of `l` with others of two colours beside it rests on `H`. -/
theorem Kept.rest (K : Kept r α c b' l' H t) (D : Duo r α c e b b' l l') (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g) :
    (plc r α c t g).2 = H ∧ (tgt r α c t g).2 = H := by
  rcases K.1 g hg with h | h
  · exact h.2 (.inl tg)
  · have hu : OnCol w.1.n (plc r α c 0 g).1 := ⟨e g, (e g).2, Settle.inner_at D.n5 (D.cells 0) hg⟩
    exact absurd (own_unique (D.lead 0).1 (D.lead' 0).1 hu og h.1) D.ne

/-- **No leader has a final view** beside `Kept`, unless the state is `Stalled`. -/
theorem Kept.no_final {a : Fin w.1.m} (K : Kept r α c b' l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (no : ¬ Stalled r α c b b' l l' H t) (o : 0 ≤ offs b (plc r α c t l).1)
    (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (ha : a ∈ palette w.1.col)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : False := by
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨g, -, hg, og, tg⟩ := half_two D n8 hu tm l
  have gH := (K.rest D hg og tg).1
  have gg := gap_final D hp hF hg
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z o).trans (offs_base D.b0).symm)
  have home' : (plc r α c t l').1 = b' := by
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have h1 := height w.1.col (plc r α c t) Z g
    have h2 := (abs_le.1 gg).2
    have h3 := K.2.1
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
  obtain ⟨-, hc⟩ := hue_of_reads D n8 hu home home' R (fun j hj => K.spot home home' R no hj) hg gH gg
  obtain ⟨f, f', hf, hf', hne⟩ := hu
  exact hne ((hc f hf (gap_final D hp hF hf)).trans (hc f' hf' (gap_final D hp hF hf')).symm)

/-- **A good view of a leader beside `Kept`**: it is a service on `H`, and `l` is exactly at `(b, H)`; the new target is not above `H`, and it is below `H` or some follower is far below `H`. -/
theorem Kept.good (K : Kept r α c b' l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (no : ¬ Stalled r α c b b' l l' H t) (o : 0 ≤ offs b (plc r α c t l).1)
    (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p) :
    plc r α c t l = (b, H) ∧ Service.InOrder w.1.col (plc r α c t) (plc r α c t) H ∧ (tgt r α c (t + 1) p).2 ≤ H ∧
      ((tgt r α c (t + 1) p).2 < H ∨ ∃ q, Fo r α c q ∧ (plc r α c t q).2 < H - 1 / 4) := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z o).trans (offs_base D.b0).symm)
  obtain ⟨g, -, hg, og, tg⟩ := half_two D n8 hu tm l
  have gH := (K.rest D hg og tg).1
  have hgf := (D.inner t hg).foll
  obtain ⟨q, hq, -, Ξ, hI | hF⟩ := hS
  swap
  · exact (K.no_final D n8 hu no o z z' hp hl hq hF).elim
  have nof : ¬ ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := fun ⟨a, ha, X, hX⟩ => K.no_final D n8 hu no o z z' hp hl ha hX
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) home).1
  obtain ⟨Sv, Od⟩ := SevenSeenService.serve_of tm hp hI
  have rk1 : ∀ j, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := fun j => by exact_mod_cast rk_pos (mem_palette w.1.col j)
  have rows : ∀ j, rowOf w.1.col Ξ j ≤ Ξ - 3 / 2 := fun j => by have := rk1 j; unfold rowOf row; linarith
  -- `l'` is at most `1/3` below the level
  have lo : Ξ - 1 / 3 ≤ (plc r α c t l').2 := by
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := Sv.lead b' l' (D.lead' t)
    have h1 := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' t).1 (tm.onCol hf) ho hf (rk_pos (mem_palette w.1.col f)) (rk_le _ _)).2.2.1
    have h2 : (plc r α c t l').2 = Ξ + s * ((signalFor w.1.col (plc r α c t) b' Ξ f).2 - Ξ) := congrArg Prod.snd ex
    have h1 : Ξ - 1 / 3 ≤ (signalFor w.1.col (plc r α c t) b' Ξ f).2 := h1
    rw [h2]
    nlinarith [mul_nonneg s0 (sub_nonneg.2 h1)]
  have eΞ : Ξ = H := by
    have h3 := K.2.1
    rcases (Sv.foll g hgf).2 with ⟨-, h1 | h1⟩ | ⟨-, -, -, ρ, q, hq, hoq, h, -⟩
    · exact h1.symm.trans gH
    · have := rows g; linarith
    · exfalso
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact SevenMixed.sig_off hq.1 (tm.onCol hgf) hoq hgf (rk_pos (mem_palette _ g)) (rk_le _ _) ((congrArg Prod.fst h).symm.trans home)
      · rw [D.column 0 (D.inner t hg)] at og
        exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hgf) og hoq)
  subst eΞ
  have le := SevenLastMono.service_target tm D.even hp (D.look hl).2.2 hI nof
  refine ⟨Prod.ext home top, ⟨.inl ⟨Sv, Od⟩, SevenSeenService.serve_notLow tm Sv⟩, le.2, ?_⟩
  refine (serve_first tm D.even hp Sv Od (D.look hl).2.2 D.step_pos (g := g) ⟨hgf, ?_⟩ le.1).imp id fun ⟨q, hq, e'⟩ => ⟨q, D.inner 0 (SevenLooseHalt.inner_of tm hq), ?_⟩
  · have := rows g; rw [gH]; intro h; linarith
  · have := rows q; rw [e']; linarith

/-- **A homecoming beside `Kept`** is one on `H`, all followers are on `H`, `l'` is exactly at `(b', H)`, and `l` is outside on its home line. -/
theorem Kept.home_at (K : Kept r α c b' l' H t) (D : Duo r α c e b b' l l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (h : HomeX (plc r α c t) X) :
    X = H ∧ (∀ j, Fo r α c j → (plc r α c t j).2 = H) ∧ plc r α c t l' = (b', H) ∧ SevenMixed.Line b H (plc r α c t l) ∧ 0 < offs b (plc r α c t l).1 := by
  obtain rfl : H = X := gH.symm.trans (h.1 g (D.inner t hg))
  have L := h.2.1 b l (D.lead t)
  have L' := h.2.1 b' l' (D.lead' t)
  have h' := K.2.1
  have z' : offs b' (plc r α c t l').1 = 0 := le_antisymm (by linarith [L'.2]) L'.1.1
  have a' : plc r α c t l' = (b', H) := at_end D.b0' z' (by rw [L'.2, z']; ring)
  refine ⟨rfl, fun j hj => h.1 j (D.inner t hj), a', L, L.1.1.lt_of_ne fun z => ?_⟩
  obtain ⟨β, p, hp, hne⟩ := h.2.2
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (offs_inj D.b0 (z.symm.trans (offs_base D.b0).symm))
  · exact hne (by rw [a'])

/-- **One look of a follower beside `Kept`**, unless the state is `Stalled`. -/
theorem Kept.look_foll (K : Kept r α c b' l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (no : ¬ Stalled r α c b b' l l' H t)
    (o : 0 ≤ offs b (plc r α c t l).1) (hi : Fo r α c i) (hl : r.Looks t i) : SevenLastHomeOutLess.Near r α c H (t + 1) i ∨ Sent r α c b' H (t + 1) i := by
  have D := O.duo
  obtain ⟨-, e1, hT⟩ := D.look hl
  have hi' := D.inner t hi
  have stay : tgt r α c (t + 1) i = plc r α c t i → SevenLastHomeOutLess.Near r α c H (t + 1) i ∨ Sent r α c b' H (t + 1) i := fun h => by
    unfold SevenLastHomeOutLess.Near Sent
    rw [e1, h]
    exact (K.1 i hi).imp (fun k => ⟨⟨k.1.1, k.1.1⟩, fun k' => ⟨(k.2 k').1, (k.2 k').1⟩⟩) fun k => ⟨k.1, le_rfl, k.2.2⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact stay (home_stay hi' hT hH.choose_spec)
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, -, -, -, low⟩
  · exact stay h
  · have home := h b l (D.lead t)
    have home' := h b' l' (D.lead' t)
    by_cases hz : tgt r α c (t + 1) i = plc r α c t i
    · exact stay hz
    rcases SevenLastFalls.look_read tm D.even hi'.foll hT h with h | ⟨a, Z, V, γ, s, g0, g1, ez, hs, -⟩
    · exact absurd h hz
    have R : Reads r α c t Z := .inl ⟨i, a, ⟨hi', hl, hz⟩, V⟩
    obtain ⟨g, gi, hg, og, tg⟩ := half_two D n8 hu tm i
    have gH := (K.rest D hg og tg).1
    have sp := fun j hj => K.spot (j := j) home home' R no hj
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
  · have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd o (not_le.2 sg)
    right
    unfold Sent
    rw [e1]
    rw [D.column t hi] at own
    rcases K.1 i hi with h | h
    · exact ⟨own, low, by linarith [(abs_le.1 h.1.1).2], fun h' => (h.2 (.inl h')).1.le⟩
    · exact ⟨own, low, h.2.2⟩

/-- **One event keeps `Kept`** while `l` is not strictly inside, unless the state is `Stalled`. -/
theorem Kept.next (K : Kept r α c b' l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (no : ¬ Stalled r α c b b' l l' H t)
    (o : 0 ≤ offs b (plc r α c t l).1) (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g) : Kept r α c b' l' H (t + 1) := by
  have D := O.duo
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
    · have e1' : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
      unfold SevenLastHomeOutLess.Near Sent
      rw [e2, e1']
      rcases K.1 j hj with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3, h4⟩
      · left
        refine ⟨⟨?_, h2⟩, fun h => ?_⟩
        · obtain ⟨a1, a2⟩ := abs_le.1 h1
          obtain ⟨a3, a4⟩ := abs_le.1 h2
          rw [show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) - H = ((plc r α c t j).2 - H) + β * (((tgt r α c t j).2 - H) - ((plc r α c t j).2 - H)) by ring]
          exact abs_le.2 (hull a1 a2 a3 a4 b0 b1)
        · obtain ⟨h4, h5⟩ := h3 h
          rw [h4, h5]; exact ⟨by ring, rfl⟩
      · right
        have k1 := mul_nonneg b0 (sub_nonneg.2 h2)
        have k2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)
        exact ⟨h1, by linarith, by linarith, fun h => by linarith [h4 h]⟩
    · exact K.look_foll O ht n8 hu no o hj hl
  · obtain ⟨-, p1, p2⟩ := id K
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have k2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
      rw [e2, k2]
      exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)], p2⟩
    · rw [e1]
      refine ⟨p1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · exact (K.good D n8 hu no o (D.lead' t) hl hS).2.2.1
      by_cases hH : ∃ H, HomeX (plc r α c t) H
      · obtain ⟨X, hX⟩ := hH
        obtain ⟨rfl, -, h1, -⟩ := K.home_at D hg (K.rest D hg og tg).1 hX
        obtain ⟨L, h2⟩ := look_home D hl hX
        rw [h1, offs_base D.b0'] at h2
        rw [L.2]; linarith
      · exact (D.bad_mono hl ⟨hH, hS⟩).2.trans p1

/-! ## 4. One event for the leader `l` -/

/-- **A look of `l` on its way**: a new way of the same kinds, or the way is `Done`. -/
theorem Way.look (h : Way b H (plc r α c t l) (tgt r α c t l)) (K : Kept r α c b' l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (no : ¬ Stalled r α c b b' l l' H t) (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g) (hl : r.Looks t l) :
    Way b H (plc r α c t l) (tgt r α c (t + 1) l) ∨ Done b H (plc r α c t l) (tgt r α c (t + 1) l) := by
  have D := O.duo
  have gH := (K.rest D hg og tg).1
  have o := h.side
  have mn := min_nonneg o
  obtain ⟨e0, -, -⟩ := D.look hl
  rw [e0] at h
  have good : Snd w.1.col (plc r α c t) l → plc r α c t l = (b, H) := fun hS => (K.good D n8 hu no o (D.lead t) hl hS).1
  by_cases ab : H + min (2 / 5) (offs b (plc r α c t l).1) / 4 < (plc r α c t l).2
  · -- from above the home line
    have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨X, hX⟩ => by
      obtain ⟨-, -, -, L, -⟩ := K.home_at D hg gH hX
      rw [min_eq_right L.1.2, L.2] at ab; exact lt_irrefl _ ab
    have hS : ¬ Snd w.1.col (plc r α c t) l := fun hS => by
      have := good hS
      rw [this] at ab mn; linarith
    obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O.symm ht hl hH hS
    have WH : W ≤ H := (hW g (D.inner t hg)).trans_eq gH
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have c1 := sub_nonneg.2 b1
    left
    have down : o₁ = offs b (plc r α c t l).1 → h₁ ≤ (plc r α c t l).2 → Way b H (plc r α c t l) (tgt r α c (t + 1) l) := fun k1 k2 =>
      .inr (.inl ⟨⟨o, by rw [q1, k1]; ring⟩, by rw [q2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 k2)], ab⟩)
    have level : offs b (plc r α c t l).1 ≤ o₁ → h₁ = (plc r α c t l).2 → Way b H (plc r α c t l) (tgt r α c (t + 1) l) := fun k1 k2 => by
      have k3 := mul_nonneg b0 (sub_nonneg.2 k1)
      have k4 : (tgt r α c (t + 1) l).2 = (plc r α c t l).2 := by rw [q2, k2]; ring
      have k5 : offs b (plc r α c t l).1 ≤ offs b (tgt r α c (t + 1) l).1 := by rw [q1]; linarith
      rcases (o.trans k5).eq_or_lt with k6 | k6
      · exact .inr (.inl ⟨⟨o, by linarith⟩, k4.le, ab⟩)
      · exact .inr (.inr (.inl ⟨⟨o, k5, k6⟩, k4, by linarith⟩))
    rcases hA with ⟨⟨-, k1⟩, k2⟩ | ⟨k1, k2, k3⟩ | ⟨k1, -⟩ | ⟨⟨k1, -⟩, k2, k3⟩ | ⟨-, k1, k2, k3⟩
    · refine down k1 ?_
      rcases k2 with k2 | ⟨β, q, -, -, -, -, k2⟩
      · exact k2.le
      · exact k2
    · exact level (by rw [k1, k2]; norm_num) k3
    · linarith
    · exact level (by rw [k2]; linarith) k3
    · exact down k2 (by rw [k3]; exact k1.le)
  -- outside, on the home line or below
  have ab := not_lt.1 ab
  have o1 : 0 < offs b (plc r α c t l).1 := by
    rcases h with ⟨⟨h1, -⟩, -, h3⟩ | ⟨-, -, h3⟩ | ⟨⟨-, -, h3⟩, -⟩ | ⟨-, -, h3⟩
    · rw [h1, min_eq_right (by norm_num)] at ab; linarith
    · linarith
    · exact h3
    · exact h3
  have E : Edge b H (plc r α c t l) := ⟨o1, ab⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨X, hX⟩ := hH
    obtain ⟨rfl, -, -, L, -⟩ := K.home_at D hg gH hX
    obtain ⟨L', h2⟩ := look_home D.symm hl hX
    exact .inl (.inr (.inr (.inr ⟨⟨L, L'⟩, h2, o1⟩)))
  have hS : ¬ Snd w.1.col (plc r α c t) l := fun hS => by
    rw [good hS, offs_base D.b0] at o1; exact lt_irrefl _ o1
  rcases look_out O.symm ht hl hH hS hg gH o ab with k | ⟨-, -, k⟩
  · exact .inr (.inr (.inl ⟨E, k⟩))
  rw [k o1]
  rcases ab.lt_or_eq with q | q
  · exact .inr (.inr (.inl ⟨E, o1, .inl q⟩))
  rcases lt_or_ge (2 / 5) (offs b (plc r α c t l).1) with q' | q'
  · exact .inr (.inr (.inl ⟨E, o1, .inr ⟨q', by rw [q, min_eq_left q'.le]; linarith⟩⟩))
  · rw [min_eq_right q'] at q
    exact .inl (.inr (.inr (.inr ⟨⟨⟨⟨o, q'⟩, q⟩, ⟨o, q'⟩, q⟩, le_rfl, o1⟩)))

/-- **One event for `l`.** -/
theorem Way.next (h : Way b H (plc r α c t l) (tgt r α c t l)) (K : Kept r α c b' l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (no : ¬ Stalled r α c b b' l l' H t) (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g) :
    (Way b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∧ (Away b H (plc r α c t l) → Away b H (plc r α c (t + 1) l))) ∨ Done b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) := by
  have D := O.duo
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    exact (h.mix D.b0 b0 b1).imp (fun k => ⟨k, fun a => h.away a b0 b1 k⟩) id
  · rw [e1]
    exact (h.look K O ht n8 hu no hg og tg hl).imp (fun k => ⟨k, id⟩) id

/-! ## 5. How the ways end -/

/-- `l` at `(b, H)` with a target `Past` its home line ends the start. -/
theorem leave_ends (K : Kept r α c b' l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (no : ∀ u, t ≤ u → u ≤ T → ¬ Stalled r α c b b' l l' H u) (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g)
    (h1 : plc r α c t l = (b, H)) (h2 : Past b H (tgt r α c t l)) (hE : r.EpochsBetween (1 + goneEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have gone : ∀ {τ}, τ ≤ u → Kept r α c b' l' H τ → 0 < offs b (plc r α c τ l).1 → (plc r α c τ l).2 ≤ H + min (2 / 5) (offs b (plc r α c τ l).1) / 4 → Past b H (tgt r α c τ l) → False :=
    fun h K a1 a2 a3 => gone_ends O.symm hB.symm hN hJ ⟨a1, a2⟩ a3 hg (K.rest D hg og tg) (epochs_earlier h hE)
  have run : ∀ τ, t ≤ τ → τ ≤ u → Kept r α c b' l' H τ ∧ plc r α c τ l = (b, H) ∧ tgt r α c τ l = tgt r α c t l := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨K, h1, rfl⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨K₁, p1, p2⟩ := ih (by omega)
      have K₂ := K₁.next O (by omega) n8 hu (no τ hτ (by omega)) (by rw [p1, offs_base D.b0]) hg og tg
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
      · have hz := e2.trans p2
        refine ⟨K₂, ?_, hz⟩
        have k1 : offs b (plc r α c (τ + 1) l).1 = β * offs b (tgt r α c t l).1 := by
          rw [e1, p1, p2]; show offs b (b + β * (_ - b)) = _; rw [offs_mix D.b0, offs_base D.b0]; ring
        rcases b0.eq_or_lt with b0 | b0
        · rw [e1, ← b0, SevenRowGroups.part_zero, p1]
        exfalso
        have k2 := mul_pos b0 h2.1
        have h3 := h2.edge.2
        refine gone a K₂ (by rw [k1]; exact k2) ?_ (by rw [hz]; exact h2)
        have k4 : (plc r α c (τ + 1) l).2 = H + β * ((tgt r α c t l).2 - H) := by rw [e1, p1, p2]; rfl
        rw [k4, k1]
        have m0 : β * min (2 / 5) (offs b (tgt r α c t l).1) ≤ min (2 / 5) (β * offs b (tgt r α c t l).1) := by
          refine le_min ?_ (mul_le_mul_of_nonneg_left (min_le_right _ _) b0.le)
          nlinarith [min_le_left (2 / 5 : ℝ) (offs b (tgt r α c t l).1), min_nonneg h2.1.le]
        nlinarith [mul_le_mul_of_nonneg_left h3 b0.le]
      · exfalso
        rw [p2, p1] at e0
        have := h2.1
        rw [e0, offs_base D.b0] at this; exact lt_irrefl _ this
  obtain ⟨v, v1, v2, vl, -⟩ := SevenLooseCut.next_look D E l
  obtain ⟨-, p1, p2⟩ := run v v1 (by omega)
  have e0 := (D.look vl).1
  rw [p2, p1] at e0
  have := h2.1
  rw [e0, offs_base D.b0] at this; exact lt_irrefl _ this

/-- The epochs of `Done.ends`. -/
@[irreducible] def doneEpochs (J N : ℕ) : ℕ := 1 + (servedEpochs J N + (1 + goneEpochs J N))

/-- **A way that is `Done`: over in time, or `Stalled`, or `Spoiled`.** -/
theorem Done.ends (h : Done b H (plc r α c t l) (tgt r α c t l)) (K : Kept r α c b' l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g) (hE : r.EpochsBetween (doneEpochs J N) t T) :
    ∃ u, t ≤ u ∧ u ≤ T ∧ (Stalled r α c b b' l l' H u ∨ Spoiled r α c b b' l l' H u) := by
  have D := O.duo
  by_contra no
  push Not at no
  have no1 := fun u h1 h2 => (no u h1 h2).1
  have no2 := fun u h1 h2 => (no u h1 h2).2
  unfold doneEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have tu := (epochs_le (a := 1) (r := r) (s := t) (T := u) ⟨u', E, hu'⟩)
  have low : ∀ {τ}, t ≤ τ → τ ≤ u → Kept r α c b' l' H τ → (0 ≤ offs b (plc r α c τ l).1 ∧ (plc r α c τ l).2 ≤ H) → (0 ≤ offs b (tgt r α c τ l).1 ∧ (tgt r α c τ l).2 < H) → False :=
    fun h1 h2 K p a => by
      obtain ⟨v, v1, v2, v3⟩ := Served.ends ⟨K.1, p, a, K.2⟩ O n8 hu hB hN hJ hg og tg (epochs_fewer (epochs_earlier h2 hE) (Nat.le_add_right _ _))
      exact no1 v (h1.trans v1) v2 (stalled_of_halfway v3)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact low le_rfl tu K h1 h2
  · exact gone_ends O.symm hB.symm hN hJ h1 h2 hg (K.rest D hg og tg) (epochs_fewer (epochs_earlier tu hE) (by unfold goneEpochs; omega))
  -- `l` rests at `(b, H)` until it looks
  have z : offs b b = 0 := offs_base D.b0
  have quiet : ∀ {τ}, t ≤ τ → τ < u → Kept r α c b' l' H τ → plc r α c τ l = (b, H) → tgt r α c τ l = (b, H) → ¬ r.Looks τ l := by
    intro τ a1 a2 K p1 p2 hl
    have gH := (K.rest D hg og tg).1
    have o : 0 ≤ offs b (plc r α c τ l).1 := by rw [p1, z]
    have hS : ¬ Snd w.1.col (plc r α c τ) l := fun hS => by
      obtain ⟨-, C, -, -⟩ := K.good D n8 hu (no1 τ a1 (by omega)) o (D.lead τ) hl hS
      by_cases hC : Service.InOrder w.1.col (plc r α c τ) (tgt r α c τ) H
      · obtain ⟨z1, z2⟩ := SevenLastHomeOld.in_of_snd D hS
        have tm := SevenLastMono.team_in D z1 z2
        exact O.opn τ (by omega) (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay τ).framed, fun β p hp => tm.lead_near hp, H, hC⟩))
      · exact no2 τ a1 (by omega) ⟨K, ⟨hl, hS⟩, ⟨p1, p2⟩, C, hC⟩
    have hH : ¬ ∃ H, HomeX (plc r α c τ) H := fun ⟨X, hX⟩ => by
      have := (K.home_at D hg gH hX).2.2.2.2
      rw [p1, z] at this; exact lt_irrefl _ this
    obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, q1, q2, q3⟩ := breaks_at O.symm (by omega) hl hH hS
    have WH : W ≤ H := (hW g (D.inner τ hg)).trans_eq gH
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have K' := K.next O (by omega) n8 hu (no1 τ a1 (by omega)) o hg og tg
    have p1' : plc r α c (τ + 1) l = (b, H) := by rw [(D.look hl).2.1, p1]
    have βp : tgt r α c (τ + 1) l ≠ (b, H) → 0 < β := fun h => b0.lt_of_ne fun h0 => h (at_end D.b0 (by rw [q1, p1, ← h0]; simp only; rw [z]; ring) (by rw [q2, p1, ← h0]; ring))
    have ne : tgt r α c (τ + 1) l ≠ (b, H) := fun h => by
      rcases q3 with q3 | q3
      · rw [h, p1, q3] at q1 q2
        simp only at q1 q2
        rw [z] at q1
        rw [p1] at hA
        simp only at hA
        rw [z] at hA
        rcases hA with ⟨⟨k, -⟩, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, k, -⟩ | ⟨-, k, -, k'⟩
        · norm_num at k
        · norm_num at k
        · linarith
        · rw [k] at q1; norm_num at q1
        · linarith
      · rw [h, p1] at q3
        have : Service.sqDist (b, H) (b, H) = 0 := by unfold Service.sqDist; ring
        rw [this] at q3
        exact absurd (pow_pos D.step_pos 2) (not_lt.2 q3)
    have βp := βp ne
    rw [p1] at hA q1 q2
    simp only at hA q1 q2
    rw [z] at hA q1
    rcases hA with ⟨⟨k, -⟩, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, k, k'⟩ | ⟨-, k, k1, k2⟩
    · norm_num at k
    · norm_num at k
    · linarith
    · refine leave_ends K' O n8 hu hB hN hJ (fun u h1 h2 => no1 u (by omega) h2) hg og tg p1' ?_ (epochs_fewer (epochs_earlier (by omega) hE) (Nat.le_add_left _ _))
      have a : 0 < offs b (tgt r α c (τ + 1) l).1 := by rw [q1, k]; linarith
      refine ⟨a, .inl ?_⟩
      rw [q2, k']
      have := lt_min (by norm_num : (0 : ℝ) < 2 / 5) a
      linarith
    · refine low (by omega) (by omega) K' (by rw [p1', z]; exact ⟨le_rfl, le_rfl⟩) ⟨by rw [q1, k1]; simp, ?_⟩
      rw [q2, k2]
      nlinarith
  have run : ∀ τ, t ≤ τ → τ ≤ u → Kept r α c b' l' H τ ∧ plc r α c τ l = (b, H) ∧ tgt r α c τ l = (b, H) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨K, h1, h2⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨K₁, p1, p2⟩ := ih (by omega)
      refine ⟨K₁.next O (by omega) n8 hu (no1 τ hτ (by omega)) (by rw [p1, z]) hg og tg, ?_⟩
      rcases D.one τ l with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
      · rw [e1, e2, p1, p2]
        exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
      · exact absurd hl (quiet hτ (by omega) K₁ p1 p2)
  obtain ⟨v, v1, v2, vl, -⟩ := SevenLooseCut.next_look D E l
  obtain ⟨K₁, p1, p2⟩ := run v v1 (by omega)
  exact quiet v1 (by omega) K₁ p1 p2 vl

/-! ## 6. From `Rising` to the end -/

/-- Some follower is more than `1/4` below `H`. -/
def Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) : Prop := ∃ q, Fo r α c q ∧ (plc r α c t q).2 < H - 1 / 4

theorem Kept.sunk (K : Kept r α c b' l' H t) (D : Duo r α c e b b' l l') (h : Sunk r α c H t) : Sunk r α c H (t + 1) := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, ?_⟩
  rcases K.1 q hq with k | ⟨-, k, -⟩
  · linarith [(abs_le.1 k.1.1).1]
  rcases D.one t q with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
  · have e2 : (plc r α c (t + 1) q).2 = (plc r α c t q).2 + β * ((tgt r α c t q).2 - (plc r α c t q).2) := by rw [e1]; rfl
    rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 k)]
  · rw [e1]; exact h

/-- **A look of `l'` from below `H`** has its target below `H`, or some follower is far below. -/
theorem Kept.look_low (K : Kept r α c b' l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (no : ¬ Stalled r α c b b' l l' H t) (o : 0 ≤ offs b (plc r α c t l).1)
    (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g) (hl : r.Looks t l') (h : (plc r α c t l').2 < H) : Sunk r α c H (t + 1) ∨ (tgt r α c (t + 1) l').2 < H := by
  have e1 := (D.look hl).2.1
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · rcases (K.good D n8 hu no o (D.lead' t) hl hS).2.2.2 with k | ⟨q, hq, k⟩
    · exact .inr k
    · exact .inl ⟨q, hq, by rw [e1]; exact k⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨X, hX⟩ := hH
    rw [(K.home_at D hg (K.rest D hg og tg).1 hX).2.2.1] at h
    exact absurd h (lt_irrefl _)
  · exact .inr ((D.bad_mono hl ⟨hH, hS⟩).2.trans_lt h)

/-- The epochs of `rising_ends`. -/
@[irreducible] def risingEpochs (J N : ℕ) : ℕ := 1 + (1 + ((J + (N + 2 + 1) + 1) + doneEpochs J N))

theorem kept_of_rising (h : Rising r α c b b' l l' H t) (D : Duo r α c e b b' l l') : Kept r α c b' l' H t := by
  refine ⟨fun j hj => .inl ?_, by rw [h.ends.2], by rw [(D.look h.look.1).1, h.ends.2]⟩
  obtain ⟨p, k⟩ := h.foll j hj
  unfold SevenLastHomeOutLess.Near
  rcases k with k | ⟨-, -, k, -, a, -, one⟩
  · rw [p, k, sub_self, abs_zero]
    exact ⟨⟨by norm_num, by norm_num⟩, fun _ => ⟨rfl, rfl⟩⟩
  · refine ⟨⟨by rw [p, sub_self, abs_zero]; norm_num, k⟩, fun h' => ?_⟩
    rcases h' with ⟨f, f', h1, h2, h3, h4, hc⟩ | h'
    · exact absurd ((one f h1 h3).trans (one f' h2 h4).symm) hc
    · exact absurd h.hues h'

/-- **From `Rising`: over in time, or `Stalled`, or `Spoiled`**, whether all followers rest or one has a `Lone` old target. -/
theorem rising_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s) (hE : r.EpochsBetween (risingEpochs J N) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ (Stalled r α c b b' l l' H u ∨ Spoiled r α c b b' l l' H u) := by
  have D := O.duo
  have hu := h.hues
  by_contra no
  push Not at no
  have no1 := fun u h1 h2 => (no u h1 h2).1
  unfold risingEpochs at hE
  obtain ⟨u₁, ⟨u₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₂, ⟨u₂', E₂, h2⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨T₁, hb, hd⟩ := epochs_add (J + (N + 2 + 1) + 1) hE
  have h1 : u₁' ≤ u₁ := h1
  have h2 : u₂' ≤ u₂ := h2
  have h3 := epochs_le hb
  have h4 := epochs_le hd
  obtain ⟨p, p'⟩ := h.ends
  have z : offs b b = 0 := offs_base D.b0
  have tm := SevenLastMono.team_in D (t := s) (by rw [p, z]) (by rw [p', offs_base D.b0'])
  obtain ⟨g, -, hg, og, tg⟩ := half_two D n8 hu tm l
  have K₀ := kept_of_rising h D
  have step : ∀ {τ}, s ≤ τ → τ + 1 ≤ T₁ → Kept r α c b' l' H τ → Way b H (plc r α c τ l) (tgt r α c τ l) →
      (Kept r α c b' l' H (τ + 1) ∧ Way b H (plc r α c (τ + 1) l) (tgt r α c (τ + 1) l)) ∧ (Away b H (plc r α c τ l) → Away b H (plc r α c (τ + 1) l)) := fun {τ} a1 a2 K W => by
    have K' := K.next O (by omega) n8 hu (no1 τ a1 (by omega)) W.side hg og tg
    rcases W.next K O (by omega) n8 hu (no1 τ a1 (by omega)) hg og tg with ⟨k1, k2⟩ | k
    · exact ⟨⟨K', k1⟩, k2⟩
    · exfalso
      obtain ⟨u, v1, v2, v3⟩ := k.ends K' O n8 hu hB hN hJ hg og tg (epochs_earlier a2 hd)
      rcases v3 with v3 | v3
      · exact (no u (by omega) v2).1 v3
      · exact (no u (by omega) v2).2 v3
  have run : ∀ τ, s ≤ τ → τ ≤ T₁ → Kept r α c b' l' H τ ∧ Way b H (plc r α c τ l) (tgt r α c τ l) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨K₀, .inl ⟨⟨by rw [p, z], by rw [h.up.1, z]⟩, by rw [p], h.up.2⟩⟩
    | succ τ hτ ih => exact fun a => (step hτ a (ih (by omega)).1 (ih (by omega)).2).1
  -- `l` has left `(b, H)`
  obtain ⟨v₁, a1, a2, -, a3, -⟩ := SevenLooseCut.next_look D E₁ l
  have away : ∀ τ, v₁ ≤ τ → τ ≤ T₁ → Away b H (plc r α c τ l) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; left; rw [a3]; exact h.up.2
    | succ τ hτ ih =>
      intro a
      obtain ⟨K, W⟩ := run τ (by omega) (by omega)
      exact (step (by omega) a K W).2 (ih (by omega))
  -- the target of `l'` is below `H`
  have aim : ∀ τ, s + 1 ≤ τ → τ ≤ T₁ → Sunk r α c H τ ∨ (tgt r α c τ l').2 < H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _
      rcases (K₀.good D n8 hu (no1 s le_rfl (by omega)) (by rw [p, z]) (D.lead' s) h.look.1 h.look.2).2.2.2 with k | ⟨q, hq, k⟩
      · exact .inr k
      · exact .inl ⟨q, hq, by rw [(D.look h.look.1).2.1]; exact k⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨K, W⟩ := run τ (by omega) (by omega)
      rcases ih (by omega) with k | k
      · exact .inl (K.sunk D k)
      rcases D.one τ l' with ⟨β, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
      · exact .inr (by rw [e2]; exact k)
      · exact K.look_low D n8 hu (no1 τ (by omega) (by omega)) W.side hg og tg hl (e0 ▸ k)
  -- so is its place after its next look
  obtain ⟨v₂, c1, c2, c3, -⟩ := SevenLooseCut.next_look D E₂ l'
  have low : ∀ τ, v₂ ≤ τ → τ ≤ T₁ → Sunk r α c H τ ∨ ((plc r α c τ l').2 < H ∧ (tgt r α c τ l').2 < H) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro a
      refine (aim v₂ (by omega) a).imp id fun k => ⟨?_, k⟩
      rw [← (D.look c3).1]; exact k
    | succ τ hτ ih =>
      intro a
      obtain ⟨K, W⟩ := run τ (by omega) (by omega)
      rcases ih (by omega) with k | ⟨k, k'⟩
      · exact .inl (K.sunk D k)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · refine .inr ⟨?_, by rw [e2]; exact k'⟩
        rw [e1]; exact SevenLastBadInside.mix_lt b0 b1 k k'
      · exact (K.look_low D n8 hu (no1 τ (by omega) (by omega)) W.side hg og tg hl k).imp id fun k2 => ⟨by rw [e1]; exact k, k2⟩
  refine SevenLastHomeAlone.blind_over (g := g) (y := H) (v := u₂) (T := T₁) ⟨D, O.frame, fun v hv => O.opn v (hv.trans h4)⟩ hB hN hJ hg (fun τ d1 d2 => ?_) (fun τ d1 d2 hl hS => ?_)
    (fun τ d1 d2 => (run τ (by omega) d2).1.rest D hg og tg) hb
  · rintro ⟨X, hX⟩
    have K := (run τ (by omega) d2).1
    obtain ⟨-, k1, k2, -⟩ := K.home_at D hg (K.rest D hg og tg).1 hX
    rcases low τ (by omega) d2 with ⟨q, hq, k⟩ | ⟨k, -⟩
    · rw [k1 q hq] at k; linarith
    · rw [k2] at k; exact lt_irrefl _ k
  · obtain ⟨K, W⟩ := run τ (by omega) d2
    exact (away τ (by omega) d2).ne D.b0 (K.good D n8 hu (no1 τ (by omega) (by omega)) W.side (D.lead' τ) hl hS).1

/-- **From `Rising` with a `Mixed` half of `l`**: over in time, or `Spoiled`. -/
theorem rising_mixed (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hM : SevenLastHomeOutFalse.Mixed r α c b) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (risingEpochs J N) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ Spoiled r α c b b' l l' H u := by
  obtain ⟨u, h1, h2, h3⟩ := rising_ends O n8 hB hN hJ h hE
  exact ⟨u, h1, h2, h3.resolve_left fun h => h.not_mixed O.duo n8 hM⟩

/-! ## 7. The residuals without `Rising` -/

/-- **What is left after a homecoming with all followers at rest**: between `s` and `T` a false start, or `Inside`, or `Stalled`, or `Spoiled`.  `Rising` is gone. -/
def Rests (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Inside r α c b b' l l' H τ ∨ Stalled r α c b b' l l' H τ ∨ Spoiled r α c b b' l l' H τ)

/-- The epochs of `hue_or_stalled`. -/
def hueLessEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := hueEpochs n κ ρ B J N S + risingEpochs J N

/-- **`hue_ends` without `Rising`** (item 3): two colours or more, `l'` rests at its end, `l` is not inside: over in time, or a false start, or `Stalled`, or `Spoiled`. -/
theorem hue_or_stalled (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (home' : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (home : (plc r α c s l).1 = b)
    (o : 0 ≤ offs b (tgt r α c s l).1) (ne : 0 < offs b (tgt r α c s l).1 → (plc r α c s l).2 ≠ H)
    (hE : r.EpochsBetween (hueLessEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Stalled r α c b b' l l' H τ ∨ Spoiled r α c b b' l l' H τ) := by
  unfold hueLessEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h1 := epochs_le hE₂
  rcases SevenLastHomeOutArrived.hue_ends (T := T₁) ⟨O.duo, O.frame, fun v hv => O.opn v (hv.trans h1)⟩ n8 hu hB hN hJ F home' home o ne hE₁ with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩
  · exact .inl ⟨τ, a1, a2.trans h1, a3⟩
  · obtain ⟨u, v1, v2, v3⟩ := rising_ends O n8 hB hN hJ a3 (epochs_earlier a2 hE₂)
    exact .inr ⟨u, a1.trans v1, v2, v3⟩

/-- `Left` up to `T₁`, and `risingEpochs` more: `Rests`. -/
theorem rests_of_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Left r α c b b' l l' H s T₁) (hE : r.EpochsBetween (risingEpochs J N) T₁ T) : Rests r α c b b' l l' H s T := by
  have h1 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3 | a3⟩
  · exact .inl ⟨τ, a1, a2.trans h1, a3⟩
  · obtain ⟨u, v1, v2, v3⟩ := rising_ends O n8 hB hN hJ a3 (epochs_earlier a2 hE)
    exact .inr ⟨u, a1.trans v1, v2, .inr v3⟩
  · exact .inr ⟨τ, a1, a2.trans h1, .inl a3⟩

/-- **`OutLast` with `Rests` in place of `Left`.** -/
structure OutRests (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ Rests r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- `OutLast` up to `T₁`, and `risingEpochs` more: over in time, or `OutRests`. -/
theorem outRests_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutArrived.OutLast r α c b b' l l' X t T₁) (hE : r.EpochsBetween (risingEpochs J N) T₁ T) :
    OutRests r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, rests_of_left O n8 hB hN hJ a3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩

/-- The epochs of `over_or_homeRests`. -/
def homeRestsEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := lastEpochs n κ ρ B J N S + risingEpochs J N

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutRests`, or `InLess` as it is. -/
def HomeRests (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRests r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeRests` for one of the leaders.  This is `over_or_homeLast` without `Rising`. -/
theorem over_or_homeRests (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (homeRestsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeRests r α c b b' l l' t T ∨ HomeRests r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeRestsEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutArrived.over_or_homeLast D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outRests_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outRests_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutRising
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
