module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInRest

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `InLess`, made smaller

Hub task 7818, after 7816 (`SevenLastHomeInRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: a smaller residual `InCrest` for `InLess`, which is not shown to end, nor shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is off its base column, here strictly inside.  `X` is the height that the robot reads which looks at
`t` (`Reads`).  A follower is *free* (`Free`) if it is the closest one of the colour of no leader, and *sturdy* (`Sturdy`) if its place and its target are within `1/4` of its row under `X`.  `Crest`: `l'` is at `X - 1/4` or higher, and exactly one
follower of its half is above its row under the height of `l'`.  `Flat`: the whole half of `l'` rests at the height of `l'` and has one colour.

## Results

1. **`Flat` with `TooHigh`** (`over_of_deep`, `over_or_flat`), even `n ≥ 8`, any colours: over in time, if no foreign colour is read, there are no far old targets, and the half of `l` has two colours.  For `n ≥ 10` the last one holds by
   `InLess.mixed`.  So `TooHigh` is no reason any more with `Flat`.
2. **`Flat` with far old targets** (`over_of_sheer`, `over_or_flat`): over in time, if no foreign colour is read, `Lean` fails, and `Sheer` holds: two free followers on their rows have targets less than `1/4` below, and some follower has its
   target more than `1/4` further below its row than the deeper one of the two.  This is a part of the case only.
3. **Two criteria that ask for the state at `t` only**: `over_of_falls` (a follower whose target is more than `1/4 + d` below its row) and `over_of_away` (no follower has the colour of a leader, `l'` strictly inside or not, at `X - 1` or lower).
4. **Together** (`over_or_inCrest`, `over_or_homeCrest`), even `n ≥ 8`, at the first last step after a rest: over in time, or `InCrest` in place of `InLess`.  With `Flat` and no foreign colour, for `n ≥ 10`, only far old targets with `Lean` or without
   `Sheer` are left.

## Why

* **`Flat` is low** (`flat_low`).  A follower of the half of `l'` is within `1/4` of its row, so at `X - 5/4` or lower, and `l'` is at its height.
* **Item 1.**  With a follower of the colour of `l`, `SevenLastHomeStrip.over_of_under` applies as it is, and does not ask how high `l'` is over the lowest row.  Without one, `l'` has no good view while it is strictly inside and low.  If it stays inside,
  `SevenLastHomeAlone.blind_over` ends the start.  If not, `l'` and its target are at some time on the base column or outside, and `SevenLastHomeAlone.over_of_quiet` ends the start at any height of `l'`.
* **Item 2.**  While `l'` is strictly inside and low no follower gets a new target (`Dip.still`), and `l'` has no good view.  A good view of a leader needs each follower at most `1/4 + d` below its row under `X` (`Dip.view`).  So once the far follower
  has arrived no leader has a good view.  When it looks it stays, or it takes a foreign colour (`Dip.stray`), and then the state is `Astray` and `SevenLastHomeInRest.over_of_astray` ends the start.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds* are `hF : IsFrame`, `hH : Low` (at the start
no leader is more than `H` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns
at `t`).  *Read* is `R : Reads r α c t X`.  *Sink* is `sink` (no target of a follower is above its place at `t`).  *Long(E)* is `hE` with `E` epochs from `t` to `T`.  *Alone* is `K : SevenLastHomeAlone.Lone`: no follower has the colour of a leader
(`alone`), `d < 1/4` (`small`), two followers `g ≠ g'` (`gg`, `mem`), two colours in the half of `l` at all times (`mix`), `M` at most `1/2` above each row (`roof`).

`Falls` at `t`, in full: `d < 1/4` (`small`); `g ≠ g'` (`gg`), free, places and targets at most `d` below their rows and not above (`pair`); the followers of `G` have places and targets in the window `Win` (`win`); two of `G` have different colours (`hue`);
all places and targets of followers at `X - 1/2` or lower (`ceil`); place and target of `l` not strictly inside (`Held`), and the same for `l'`, or `l'` and its target at `X - 5/6` or lower (`Sunk`) and beside each robot two colours in `G` (`side`).
`Away` at `t`, in full: all places and targets of followers within `1/4` of their rows (`near`); those of `g`, `g'` at most `d` below and not above (`pair`); `l` `Held` (`side`); `l'` and its target at `X - 1` or lower (`low`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeCrest`** (item 4) | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long(`crestEpochs`) | PROVED: over in time, or `HomeCrest` for one of the two leaders |
| **`over_or_inCrest`** (item 4) | Duo, `8 ≤ n`, Bounds, Rooted, Long(`crestEpochs`), Home, Read, `h : InLess` | PROVED: over in time, or `InCrest` |
| **`over_or_flat`** (items 1, 2) | Duo, `8 ≤ n`, Bounds, Home, Read, Sink, `h : InLess`, `own` (not `Foreign`), `F : Flat`, Long(`flatEpochs`) | PROVED: over in time, or one of the two cases of `Flat` in `InCrest` |
| **`over_of_deep`** (item 1) | Duo, `8 ≤ n`, Bounds, Home, Read, Sink, `own` (not `Foreign`), `far` (not `FarAims`), `mix` (two colours in the half of `l`), `aim` (the target of `l` is not strictly inside), `deep` (`l'` and its target at `X - 1` or lower), Long(`flatEpochs`) | PROVED, over time |
| **`over_of_sheer`** (item 2) | Duo, Bounds, Home, Sink, `ceil` (each follower at `X - 1/2` or lower), `h : Sheer`, `rich` (not `Lean`), `aim` (the target of `l` is not strictly inside), `aim'` (that of `l'` is not either, or `l'` is `Sunk`), Long(`fallEpochs`) | PROVED, over time |
| **`over_of_falls`** (item 3) | Duo, Bounds, `S : Falls` at `t`, `hi` (`i` is a follower), `far` (its target is more than `1/4 + d` below its row), Long(`fallEpochs`) | PROVED, over time |
| **`over_of_away`** (item 3) | Duo, `8 ≤ n`, Bounds, Alone, `S : Away` at `t`, Long(`awayEpochs`) | PROVED, over time |
| `flat_low` | Duo, `8 ≤ n`, Home, `near` (all followers within `1/4` of their rows), `F : Flat` | PROVED, one state |
| `HomeCrest.less` | `h : HomeCrest` | PROVED: `HomeLess` holds |
| `lead_step` | Duo, `hH` (no homecoming), `good` (a good look finds `l'` on its base column and leaves it there) | PROVED, one event |
| `Falls.next` | `S : Falls`, Open, `t ≤ T` | PROVED, one event |
| `Falls.turn`, `Falls.rest` | `S : Falls`, Open, `t ≤ T`, `hj` (a follower; for `rest` `g` or `g'`), `hT` (its look) | PROVED, one look |
| `Falls.low_next` | `S : Falls`, Open, `t ≤ T`, `hi` (a follower), `h1`, `h2` (its place and its target more than `1/4 + d` below its row) | PROVED, one event |
| `Falls.calm`, `Falls.dip` | `S : Falls`; for `dip` also Duo, `z`, `z'` (no leader outside) | PROVED, one state |
| `Away.next` | `S : Away`, Open, Alone, `t ≤ T`, `ins` (`l'` is strictly inside when it looks) | PROVED, one event |
| `Away.foll` | `S : Away`, Open, Alone, `t ≤ T`, `hi` (a follower), `hT` (its look) | PROVED, one look |
| `Away.calm`, `Away.spot` | `S : Away`, Alone; for `spot` also Duo, `z`, `z'` (no leader outside) | PROVED, one state |
| `Dip.view` | `C : Dip`, `hp` (a leader), `hS` (it has a good view) | PROVED, one view |
| `Dip.look` | `C : Dip`, `hp` (a leader), `hT` (its look), `hW` (no `WaitX`), `hS` (a good view) | PROVED, one look |
| `Dip.still` | `C : Dip`, `6 ≤ n`, `hW` (no `WaitX`), `hj`, `hT` (a follower and its look), `off` (`l'` off its base column) | PROVED, one look |
| `Dip.on_row` | `C : Dip`, `hi` (a follower), `gi` (it is not `g` or `g'`), `V` (what it reads) | PROVED, one view |
| `Dip.stray` | `C : Dip`, `hi` (a follower), `far` (it is more than `1/4 + d` below its row), `V` (what it reads) | PROVED, one view |
| `Dip.calm`, `Dip.room`, `Dip.no`, `Dip.home_no` | `C : Dip`; for `room` `h'` (`l'` home); for `no` `hf` (a free robot), `hp` (a leader); for `home_no` `hp`, `h` (a leader, at home), `hk`, `ho` (a follower on its side) | PROVED, one state |
| `Dip`, `Falls`, `Away`, `Sheer`, `InCrest`, `HomeCrest`, `fallEpochs`, `awayEpochs`, `flatEpochs`, `crestEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `Dip.on_row`, `Dip.still` and `Dip.view` follow `Fog.on_row`, `Fog.still` and `Fog.blind` of
`SevenLastHomeInRest.lean` closely; they are proved again, as `Dip` does not ask that the other followers are near their rows.

**Not covered here.**

* **What follows `InCrest`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InLess`:
  * *a foreign colour is read* (`Foreign`), and `Kept`.  Nothing new is shown here;
  * *no foreign colour, `Crest`*, with one of: far old targets (`FarAims`); one colour in the half of `l`; `HighAim` for `l`; `TooHigh`.  No part of these four is shown to be over, nor to be impossible: `l'` is at `X - 1/4` or higher, and its views from
    strictly inside can be good ones;
  * *no foreign colour, `Flat`, far old targets*, and `Lean` holds or `Sheer` fails;
  * *no foreign colour, `Flat`, no far old targets, `n = 8`, one colour in the half of `l`*.
* No run or state with `InCrest`, `Falls` or `Away` is given, and `InCrest` is not shown to be strictly smaller than `InLess`.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeCrest` as it is.
* **A leader off its base column at `t`**, but for `over_of_falls` and `over_of_away`, which ask for the state only; case C; **`n = 6`** in the statements at the first last step; odd teams; case A2.1.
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

namespace SevenLastHomeInLess

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenOver (lev_gap)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn Rel)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeWide (Mixed height same)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Free Reads)
open SevenLastHomeJoin (OnRow Foreign FarAims HighAim)
open SevenLastHomeAlone (Spot aloneEpochs)
open SevenLastHomeRest (Win Room no_home Sturdy Lean OutRest Crest Flat TooHigh restEpochs)
open SevenLastHomeInRest (Beside Band Held Sunk Astray strayEpochs clash signal_once ForeignIn Kept InLess HomeLess)

/-! ## 1. One view, `l'` at home or low -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ X Z Ξ d : ℝ} {l l' f g g' i j k p q : Fin n} {a : Fin m} {G : Fin n → Prop} {z : ℝ × ℝ}

/-- **The places**, no leader outside.  Two free followers `g`, `g'` at most `d < 1/4` below their rows under `X` and not above; followers `G` in the window, two of them of different colours; no follower higher than `X - 1/2`; `l` on its base column; `l'` on its
base column, or at `X - 5/6` or lower, and then two colours in `G` beside each robot.  Nothing else is asked of the other followers. -/
structure Dip (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g g' : Fin n) (G : Fin n → Prop) (X d : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')
  inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1
  small : d < 1 / 4
  gg : g ≠ g'
  free : ∀ k, k = g ∨ k = g' → Free x col b b' l l' k ∧ -d ≤ gap col x X k ∧ gap col x X k ≤ 0
  win : ∀ k, G k → Inner n (x k).1 ∧ Win col x X d k
  hue : ∃ u u', G u ∧ G u' ∧ col u ≠ col u'
  ceil : ∀ k, Inner n (x k).1 → (x k).2 ≤ X - 1 / 2
  home : (x l).1 = b
  side : (x l').1 = b' ∨ ((x l').2 ≤ X - 5 / 6 ∧ Beside col G)

namespace Dip

theorem calm (C : Dip x col e b b' l l' g g' G X d) : ¬ ∃ H, HomeX x H := by
  obtain ⟨u, u', hu, hu', hc⟩ := C.hue
  exact no_home C.small (C.win u hu).1 (C.win u' hu').1 hc (C.win u hu).2 (C.win u' hu').2

/-- With both leaders on their base columns the places are those of `Room`. -/
theorem room (C : Dip x col e b b' l l' g g' G X d) (h' : (x l').1 = b') : Room x col e b b' l l' g g' X d :=
  ⟨C.tm, C.even, C.lead, C.lead', C.two, C.inn, C.home, h', C.small, C.gg, C.free⟩

theorem no (C : Dip x col e b b' l l' g g' G X d) (hf : Free x col b b' l l' f) (hp : Leads x β p) : ¬ SevenLastHomeWide.Nearest x col β p f := by
  rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hf.2.1, hf.2.2]

/-- A leader on its base column calls nobody. -/
theorem home_no (C : Dip x col e b b' l l' g g' G X d) (hp : Leads x β p) (h : (x p).1 = β) (hk : Foll n (x f).1) (ho : Own β (x f).1) : x p ≠ signalFor col x β Ξ f := fun e' =>
  SevenMixed.sig_off hp.1 (C.tm.onCol hk) ho hk (rk_pos (mem_palette col f)) (rk_le _ _) ((congrArg Prod.fst e').symm.trans h)

/-- **While `l'` is strictly inside, and low, no follower gets a new target**: the signal would be one of `l'`, its reading `1/2` or more below `X`, and two followers of different colours would be at it. -/
theorem still (C : Dip x col e b b' l l' g g' G X d) (n6 : 6 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hj : Inner n (x j).1) (hT : Turn col x j ρ z) (off : (x l').1 ≠ b') : z = x j := by
  by_contra hz
  obtain ⟨low, hB⟩ := C.side.resolve_left off
  obtain ⟨β, q, Ξ, k, R, -, -⟩ := SevenLateSignals.gate_both C.tm n6 C.even hW C.calm hj.foll hT hz ⟨b', l', C.lead', off⟩
  have hq : (x q).1 ≠ β := fun h => SevenMixed.sig_off R.lead.1 (C.tm.onCol hj.foll) R.own hj.foll R.k1 R.k2 ((congrArg Prod.fst R.point).symm.trans h)
  obtain ⟨rfl, rfl⟩ := (C.two β q R.lead).resolve_left fun ⟨h1, h2⟩ => hq (by rw [h1, h2]; exact C.home)
  obtain ⟨σ, A, D, -, -, hD, hN, -, F⟩ := sig_form R.lead.1 (C.tm.onCol hj.foll) R.own hj.foll R.k1 R.k2
  have p2 : (x q).2 = Ξ - D := by have := R.point; rw [F Ξ] at this; exact congrArg Prod.snd this
  have hD' : D ≤ 1 / 3 := by nlinarith [sq_nonneg A]
  obtain ⟨v, v', vj, vj', hv, hv', hc⟩ := hB j
  have spot : ∀ k, k ≠ j → G k → (x k).2 = Ξ ∨ (x k).2 = rowOf col Ξ k := fun k h1 h2 =>
    (R.other k (C.win k h2).1.foll h1).resolve_right fun ⟨_, _, ρ, p, hp, ho, hne, h⟩ => by
      obtain ⟨rfl, rfl⟩ := (C.two ρ p hp).resolve_right fun h => hne h.1
      exact C.home_no hp C.home (C.win k h2).1.foll ho h
  exact clash C.small hc (C.win v hv).2 (C.win v' hv').2 (by linarith) (spot v vj hv) (spot v' vj' hv')

/-- **A good view of a leader**: `l'` is on its base column too, the view is one of a final phase with some follower on its row, and no follower is more than `1/4 + d` below its row under `X`. -/
theorem view (C : Dip x col e b b' l l' g g' G X d) (hp : Leads x β p) (hS : Snd col x p) :
    (x l').1 = b' ∧ (∃ c ∈ palette col, ∃ Z, InFinal n (palette col) (seenBy col x p c) Z ∧ ∃ f, Foll n (x f).1 ∧ gap col x Z f = 0) ∧ ∀ k, Inner n (x k).1 → -(1 / 4) - d ≤ gap col x X k := by
  have sm := C.small
  obtain ⟨c, hcK, -, Ξ, hI | hF⟩ := hS
  · obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm hp hI
    -- two followers of different colours that nobody calls
    obtain ⟨v, v', hv, hv', hc, hk⟩ : ∃ v v', G v ∧ G v' ∧ col v ≠ col v' ∧ ∀ k, k = v ∨ k = v' → ∀ β p, Leads x β p → Own β (x k).1 → x p ≠ signalFor col x β Ξ k := by
      have fol : ∀ {k}, G k → Foll n (x k).1 := fun hk => (C.win _ hk).1.foll
      rcases C.side with h' | ⟨-, hB⟩
      · obtain ⟨u, u', hu, hu', hc⟩ := C.hue
        refine ⟨u, u', hu, hu', hc, fun k hk β p hp ho => ?_⟩
        have hk : Foll n (x k).1 := by rcases hk with rfl | rfl <;> exact fol ‹_›
        rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [C.home_no hp C.home hk ho, C.home_no hp h' hk ho]
      · obtain ⟨f', hf'⟩ := signal_once (col := col) C.tm C.lead'.1 (x l') Ξ
        obtain ⟨u, u', k1, k2, hu, hu', hc⟩ := hB f'
        refine ⟨u, u', hu, hu', hc, fun k hk β p hp ho => ?_⟩
        have hk' : k ≠ f' := by rcases hk with rfl | rfl <;> assumption
        have hk : Foll n (x k).1 := by rcases hk with rfl | rfl <;> exact fol ‹_›
        rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [C.home_no hp C.home hk ho, fun h => hk' (hf' k hk ho h)]
    have spot : ∀ k, k = v ∨ k = v' → G k → (x k).2 = Ξ ∨ (x k).2 = rowOf col Ξ k := fun k h1 h2 => by
      rcases (S.foll k (C.win k h2).1.foll).2 with ⟨-, h⟩ | ⟨-, -, -, ρ, q, hq, ho, h, -⟩
      · exact h
      · exact absurd h (hk k h1 ρ q hq ho)
    have hv1 := spot v (.inl rfl) hv
    have hv2 := spot v' (.inr rfl) hv'
    have range : X - 1 / 2 < Ξ := not_le.1 fun h => clash C.small hc (C.win v hv).2 (C.win v' hv').2 h hv1 hv2
    have h' : (x l').1 = b' := by
      by_contra off
      obtain ⟨low, -⟩ := C.side.resolve_left off
      obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead b' l' C.lead'
      have h2 := (C.tm.way_facts (col := col) (Ξ := Ξ) C.lead'.1 hf ho s0 s1).2.2.2.1
      rw [← ex] at h2
      linarith
    have homes : ∀ ρ q, Leads x ρ q → (x q).1 = ρ := fun ρ q hq => by
      rcases C.two ρ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [C.home, h']
    have right : ∀ k, Inner n (x k).1 → gap col x Ξ k = 0 := fun k hk => by
      rcases (S.foll k hk.foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, ρ, q, hq, ho, h, -⟩
      · linarith [C.ceil k hk]
      · exact sub_eq_zero.2 h
      · exact absurd h (C.home_no hq (homes ρ q hq) hk.foll ho)
    refine ⟨h', ⟨c, hcK, Ξ, ⟨fun q hq hf => ?_, fun ρ hρ q hq hw => ?_⟩, v, (C.win v hv).1.foll, right v (C.win v hv).1⟩, fun k hk => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have h0 : off (palette col) Ξ (x j, if j = p then c else col j) = 0 := by
        rw [ite_eq_right (ne_of C.tm hf hp)]; exact right j (inner_of C.tm hf)
      show |off (palette col) Ξ (x j, if j = p then c else col j)| ≤ 1 / 4 ∧ (off (palette col) Ξ (x j, if j = p then c else col j) ≠ 0 → _)
      rw [h0]
      exact ⟨by norm_num, fun h => absurd rfl h⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead ρ j ⟨hρ, hw⟩
      exact .inr (.inl (ex.trans (Service.onWay_col C.tm hρ hf ho s0 s1 (by rw [← ex]; exact homes ρ j ⟨hρ, hw⟩))))
    · have h1 := right v (C.win v hv).1
      have h2 := right k hk
      rw [SevenLastHomeFew.gap_shift (X := X)] at h1 h2
      linarith [(C.win v hv).2.1]
  · have call : ∀ f, Free x col b b' l l' f → gap col x Ξ f ≠ 0 → c = col f ∧ ∀ k, Inner n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β| := fun f hf h0 => by
      have hl := lev_gap (col := col) (x := x) (i := f) (Ξ := Ξ)
      obtain ⟨β', q, hq, hcq, hcl, -⟩ := SevenSeenInside.final_off hF hf.1 (ne_of C.tm hf.1.foll hp) fun h' => h0 (by linarith)
      by_cases hqp : q = p
      · subst hqp
        rw [ite_eq_left rfl] at hcq
        obtain rfl := C.tm.lead_base hq hp
        exact ⟨hcq, fun k hk hc => hcl k (ne_of C.tm hk.foll hp) hk hc⟩
      · rw [ite_eq_right hqp] at hcq
        exact absurd ⟨hcq.symm, fun k hk hc => hcl k (ne_of C.tm hk.foll hp) hk (hc.trans hcq)⟩ (C.no hf hq)
    obtain ⟨f, hf, h0⟩ : ∃ f, (f = g ∨ f = g') ∧ gap col x Ξ f = 0 := by
      have hg := (C.free g (.inl rfl)).1
      have hg' := (C.free g' (.inr rfl)).1
      by_contra hn
      push Not at hn
      obtain ⟨c1, k1⟩ := call g hg (hn g (.inl rfl))
      obtain ⟨c2, k2⟩ := call g' hg' (hn g' (.inr rfl))
      exact C.gg (C.tm.foll_inj hg.1.foll hg'.1.foll (dist_one C.even hp.1 (C.tm.onCol hg.1.foll) (C.tm.onCol hg'.1.foll) (le_antisymm (k1 g' hg'.1 (c2.symm.trans c1)) (k2 g hg.1 (c1.symm.trans c2)))))
    obtain ⟨mf, g1, g2⟩ := C.free f hf
    have h1 := h0
    rw [SevenLastHomeFew.gap_shift (X := X)] at h1
    refine ⟨?_, ⟨c, hcK, Ξ, hF, f, mf.1.foll, h0⟩, fun k hk => ?_⟩
    · by_contra off
      obtain ⟨low, -⟩ := C.side.resolve_left off
      have m' : (x l', if l' = p then c else col l') ∈ seenBy col x p c := Finset.mem_image_of_mem _ (Finset.mem_univ l')
      rcases hF.2 b' C.lead'.1 _ m' C.lead'.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
      · exact off h
      · exact off (congrArg Prod.fst h)
      · exact off h
      · have h : Ξ - 1 / 3 ≤ (x l').2 := SevenLastMono.service_high h
        linarith
      · exact off h
    · have h := SevenSeenInside.final_near hF hk (ne_of C.tm hk.foll hp)
      rw [lev_gap, SevenLastHomeFew.gap_shift (X := X)] at h
      linarith [(abs_le.1 h).1]

/-- **A *Look* of a leader with a good view leaves it on its base column.** -/
theorem look (C : Dip x col e b b' l l' g g' G X d) (hp : Leads x β p) (hT : Turn col x p ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x p) : z.1 = β := by
  obtain ⟨h', ⟨c, hc, Z, hF, hf⟩, -⟩ := C.view hp hS
  have hx : (x p).1 = β := by
    rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.home, h']
  obtain ⟨zt, γ, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even hp hT C.calm hW C.inn hc hF hf
  have h1 : zt.1 = β := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  rw [ez]; unfold partWay; simp only [h1, hx]; ring

/-- **In the view of a follower beside `g` and `g'` one of these two is on its row**, as in `SevenLastHomeInRest.Fog.on_row`, whatever the height of the follower that looks. -/
theorem on_row (C : Dip x col e b b' l l' g g' G X d) (hi : Inner n (x i).1) (gi : ∀ k, k = g ∨ k = g' → k ≠ i) (V : Views col x i a Z) : ∃ f, (f = g ∨ f = g') ∧ gap col x Z f = 0 := by
  by_contra hn
  push Not at hn
  have off : ∀ f, f = g ∨ f = g' → ∃ β p, Leads x β p ∧ (∀ k, k ≠ i → Inner n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) ∧ col i = col f ∧ |(x i).1 - β| < |(x f).1 - β| := fun f hf => by
    obtain ⟨β, p, hp, hc, -, H, -⟩ := (V.others f (gi f hf) (C.free f hf).1.1.foll).2 (hn f hf)
    have h : ¬ (col i = col f → |(x f).1 - β| ≤ |(x i).1 - β|) := fun hle => C.no (C.free f hf).1 hp ⟨hc.symm, fun k hk hkc => by
      by_cases hki : k = i
      · rw [hki]; exact hle (by rw [← hki, hkc, hc])
      · exact H k hki hk.foll (hkc.trans hc)⟩
    push Not at h
    exact ⟨β, p, hp, fun k hk h1 h2 => H k hk h1.foll h2, h.1, h.2⟩
  obtain ⟨β₁, p₁, hp₁, H₁, c₁, k₁⟩ := off g (.inl rfl)
  obtain ⟨β₂, p₂, hp₂, H₂, c₂, k₂⟩ := off g' (.inr rfl)
  have mg := (C.free g (.inl rfl)).1.1
  have mg' := (C.free g' (.inr rfl)).1.1
  have cc : col g' = col g := c₂.symm.trans c₁
  have h1 := H₁ g' (gi g' (.inr rfl)) mg' cc
  have h2 := H₂ g (gi g (.inl rfl)) mg cc.symm
  by_cases hβ : β₁ = β₂
  · subst hβ
    exact C.gg (C.tm.foll_inj mg.foll mg'.foll (dist_one C.even hp₁.1 (C.tm.onCol mg.foll) (C.tm.onCol mg'.foll) (le_antisymm h1 h2)))
  · have bb := SevenLastHomeWide.bases C.even hp₁.1 hp₂.1 hβ
    have sum : ∀ k, Inner n (x k).1 → |(x k).1 - β₁| + |(x k).1 - β₂| = 2 * half n := fun k hk => by
      obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs (C.tm.onCol hk.foll))
      rcases (base_even C.even).1 hp₂.1 with h | h
      · have h' : β₁ = -half n := by linarith
        rw [h, h', abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
      · have h' : β₁ = half n := by linarith
        rw [h, h', abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    linarith [sum i hi, sum g mg]

/-- **A follower more than `1/4 + d` below its row takes a foreign colour**, if it reads one: it is in the band of this colour. -/
theorem stray (C : Dip x col e b b' l l' g g' G X d) (hi : Inner n (x i).1) (far : gap col x X i < -(1 / 4) - d) (V : Views col x i a Z) : a ≠ col i ∧ Band col X d a (x i).2 := by
  have sm := C.small
  obtain ⟨f, hf, h0⟩ := C.on_row hi (fun k hk h => by subst h; linarith [(C.free k hk).2.1]) V
  obtain ⟨-, g1, g2⟩ := C.free f hf
  rw [SevenLastHomeFew.gap_shift (X := X)] at h0
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have r := height col x X i
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rw [h] at o1; unfold row at o1; linarith
  · unfold row at o1 ⊢; linarith
  · unfold row at o2 ⊢; linarith

end Dip

end static

/-! ## 2. A follower far below its row -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i j : Fin w.1.n} {a : Fin w.1.m} {G : Fin w.1.n → Prop} {s t T N J : ℕ} {H X d : ℝ}

/-- **The state**, places and targets.  Two free followers `g`, `g'` at most `d < 1/4` below their rows under `X` and not above (`pair`); a set `G` of followers in the window (`win`), two of them of different colours (`hue`); no follower
higher than `X - 1/2` (`ceil`); `l` `Held`; `l'` `Held`, or `Sunk`, and then two colours in `G` beside each robot (`side`).  Nothing else is asked of the other followers, however low they or their targets are. -/
structure Falls (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (G : Fin w.1.n → Prop) (X d : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  gg : g ≠ g'
  hue : ∃ u u', G u ∧ G u' ∧ w.1.col u ≠ w.1.col u'
  pair : ∀ k, k = g ∨ k = g' → Free (plc r α c t) w.1.col b b' l l' k ∧ (-d ≤ gap w.1.col (plc r α c t) X k ∧ gap w.1.col (plc r α c t) X k ≤ 0) ∧
    (-d ≤ gap w.1.col (tgt r α c t) X k ∧ gap w.1.col (tgt r α c t) X k ≤ 0)
  win : ∀ k, G k → Inner w.1.n (plc r α c t k).1 ∧ Win w.1.col (plc r α c t) X d k ∧ Win w.1.col (tgt r α c t) X d k
  ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 / 2 ∧ (tgt r α c t k).2 ≤ X - 1 / 2
  side : Held r α c b l t ∧ (Held r α c b' l' t ∨ (Sunk r α c X l' t ∧ Beside w.1.col G))

/-- **One event for a leader**: `Held` lasts, and `Sunk` lasts or becomes `Held`, if there is no homecoming and a good look finds the leader on its base column and leaves it there. -/
theorem lead_step (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (good : r.Looks t l' → Snd w.1.col (plc r α c t) l' → (plc r α c t l').1 = b' ∧ (tgt r α c (t + 1) l').1 = b') :
    (Held r α c b' l' t → Held r α c b' l' (t + 1)) ∧ (Sunk r α c X l' t → Held r α c b' l' (t + 1) ∨ Sunk r α c X l' (t + 1)) := by
  unfold Held Sunk
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => .inr ⟨?_, h2⟩⟩
    · show 0 ≤ offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 h2, mul_nonneg (sub_nonneg.2 b1) h1]
    · show _ + β * (_ - _) ≤ _
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
  · by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨h1, h2⟩ := good hl hS
      have h3 : 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by rw [e1, h1, h2, offs_base D.b0']; exact ⟨le_rfl, le_rfl⟩
      exact ⟨fun _ => h3, fun _ => .inl h3⟩
    · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
      rw [e1]
      exact ⟨fun ⟨h1, _⟩ => ⟨h1, (le_min (by norm_num) h1).trans m1⟩, fun ⟨h1, _⟩ => .inr ⟨h1, m2.trans h1⟩⟩

namespace Falls

theorem calm (S : Falls r α c b b' l l' g g' G X d t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  obtain ⟨u, u', hu, hu', hc⟩ := S.hue
  exact no_home S.small (S.win u hu).1 (S.win u' hu').1 hc (S.win u hu).2.1 (S.win u' hu').2.1

/-- While no leader is outside the places are those of `Dip`. -/
theorem dip (S : Falls r α c b b' l l' g g' G X d t) (D : Duo r α c e b b' l l') (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    Dip (plc r α c t) w.1.col e b b' l l' g g' G X d := by
  refine ⟨SevenLastMono.team_in D z z', D.even, D.lead t, D.lead' t, fun β p hp => D.third hp, fun β p hp => ?_, S.small, S.gg, fun k hk => ⟨(S.pair k hk).1, (S.pair k hk).2.1⟩,
    fun k hk => ⟨(S.win k hk).1, (S.win k hk).2.1⟩, S.hue, fun k hk => (S.ceil k hk).1, offs_inj D.b0 ((le_antisymm z S.side.1.1).trans (offs_base D.b0).symm), ?_⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']
  · exact S.side.2.imp (fun h => offs_inj D.b0' ((le_antisymm z' h.1).trans (offs_base D.b0').symm)) fun h => ⟨h.1.1, h.2⟩

/-- A follower that looks stays, or both leaders are on their base columns. -/
theorem turn (S : Falls r α c b b' l l' g g' G X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hj : Inner w.1.n (plc r α c t j).1) (hT : Turn w.1.col (plc r α c t) j (δ / α) (tgt r α c (t + 1) j)) :
    tgt r α c (t + 1) j = plc r α c t j ∨ ((plc r α c t l').1 = b' ∧ Dip (plc r α c t) w.1.col e b b' l l' g g' G X d) := by
  have D := O.duo
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead' t) z')
  have C := S.dip D z z'
  have n6 : 6 ≤ w.1.n := by
    have h5 := D.n5
    have : w.1.n ≠ 5 := fun h => D.even (by rw [h]; decide)
    omega
  by_cases h' : (plc r α c t l').1 = b'
  · exact .inr ⟨h', C⟩
  · exact .inl (C.still n6 (O.no_wait ht) hj hT h')

/-- A *Look* of `g` or `g'` keeps its height. -/
theorem rest (S : Falls r α c b b' l l' g g' G X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hj : j = g ∨ j = g') (hT : Turn w.1.col (plc r α c t) j (δ / α) (tgt r α c (t + 1) j)) :
    (tgt r α c (t + 1) j).2 = (plc r α c t j).2 := by
  obtain ⟨hf, ⟨h1, h2⟩, -⟩ := S.pair j hj
  rcases S.turn O ht hf.1 hT with h | ⟨h', C⟩
  · rw [h]
  · exact ((C.room h').foll hf.1 ⟨by linarith, by linarith⟩ hT).2 hf

/-- **The state lasts**, while the start is open. -/
theorem next (S : Falls r α c b b' l l' g g' G X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : Falls r α c b b' l l' g g' G X d (t + 1) := by
  have D := O.duo
  have sm := S.small
  refine ⟨S.small, S.gg, S.hue, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · obtain ⟨hf, h1, h2⟩ := S.pair k hk
    exact ⟨SevenLastHomeFar.free_same D (t + 1) hf, SevenLastHomeInRest.keep (y := rowOf w.1.col X k) D h1 h2 fun hT => by rw [S.rest O ht hk hT]; exact h1⟩
  · obtain ⟨hj, h1, h2⟩ := S.win k hk
    refine ⟨D.inner (t + 1) hj, SevenLastHomeInRest.keep (y := rowOf w.1.col X k) D h1 h2 fun hT => ?_⟩
    rcases S.turn O ht hj hT with h | ⟨h', C⟩
    · rw [h]; exact h1
    · have h3 := ((C.room h').foll hj h1 hT).1
      have h4 : (tgt r α c (t + 1) k).2 - rowOf w.1.col X k = gap w.1.col (plc r α c t) X k + ((tgt r α c (t + 1) k).2 - (plc r α c t k).2) := by unfold gap; ring
      rw [h4]; exact h3
  · have hk := D.inner t hk
    obtain ⟨h1, h2⟩ := S.ceil k hk
    rcases D.one t k with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · rw [e1, e2]
      refine ⟨?_, h2⟩
      show _ + β * (_ - _) ≤ _
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [e1]
      refine ⟨h1, ?_⟩
      rcases S.turn O ht hk hT with h | ⟨h', C⟩
      · rw [h]; exact h1
      rcases SevenLastFalls.look_read C.tm C.even hk.foll hT (C.room h').homes with h | ⟨a, Z, V, β, u, b0, b1, ez, hs, -⟩
      · rw [h]; exact h1
      -- the reading is at most `X + 1/4`, by the one of `g`, `g'` beside `k`
      obtain ⟨g₀, gk, hg⟩ : ∃ g₀, g₀ ≠ k ∧ (g₀ = g ∨ g₀ = g') := by
        by_cases h : g = k
        · exact ⟨g', fun h' => S.gg (h.trans h'.symm), .inr rfl⟩
        · exact ⟨g, h, .inl rfl⟩
      obtain ⟨mg, -, g2⟩ := C.free g₀ hg
      have v1 := (abs_le.1 (V.others g₀ gk mg.1.foll).1).1
      rw [SevenLastHomeFew.gap_shift (X := X)] at v1
      have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
      have h3 : row Z (rk (palette w.1.col) a) + u ≤ X - 1 / 2 := by unfold row; linarith [(abs_le.1 hs).2]
      rw [ez]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
  · have good : ∀ {β p}, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p → (tgt r α c (t + 1) p).1 = β ∧ (plc r α c t l).1 = b ∧ (plc r α c t l').1 = b' := fun {β p} hp hl hS => by
      obtain ⟨z, z'⟩ := in_of_snd D hS
      have C := S.dip D z z'
      exact ⟨C.look hp (D.look hl).2.2 (O.no_wait ht) hS, C.home, (C.view hp hS).1⟩
    have h1 := lead_step (X := X) D.symm S.calm fun hl hS => ⟨(good (D.lead t) hl hS).2.1, (good (D.lead t) hl hS).1⟩
    have h2 := lead_step (X := X) D S.calm fun hl hS => ⟨(good (D.lead' t) hl hS).2.2, (good (D.lead' t) hl hS).1⟩
    obtain ⟨k1, k2⟩ := S.side
    exact ⟨h1.1 k1, k2.elim (fun h => .inl (h2.1 h)) fun ⟨h, hB⟩ => (h2.2 h).imp id fun h => ⟨h, hB⟩⟩

/-- **A follower that is far below its row, with its target, stays so through one event**, or it looks at `t`, takes a foreign colour, and the state is `Astray`. -/
theorem low_next (S : Falls r α c b b' l l' g g' G X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1)
    (h1 : gap w.1.col (plc r α c t) X i < -(1 / 4) - d) (h2 : gap w.1.col (tgt r α c t) X i < -(1 / 4) - d) :
    (gap w.1.col (plc r α c (t + 1)) X i < -(1 / 4) - d ∧ gap w.1.col (tgt r α c (t + 1)) X i < -(1 / 4) - d) ∨ ∃ a, Astray r α c b b' l l' g g' i a G X d t := by
  have D := O.duo
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · left
    unfold gap at h1 h2 ⊢
    rw [e1, e2]
    refine ⟨?_, h2⟩
    have := SevenLastBadInside.mix_lt b0 b1 (sub_lt_iff_lt_add.1 h1) (sub_lt_iff_lt_add.1 h2)
    show _ + β * (_ - _) - _ < _
    linarith
  · have stay : tgt r α c (t + 1) i = plc r α c t i → gap w.1.col (plc r α c (t + 1)) X i < -(1 / 4) - d ∧ gap w.1.col (tgt r α c (t + 1)) X i < -(1 / 4) - d := fun h => by
      unfold gap at h1 ⊢; rw [e1, h]; exact ⟨h1, h1⟩
    rcases S.turn O ht hi hT with h | ⟨h', C⟩
    · exact .inl (stay h)
    rcases SevenLastFalls.look_read C.tm C.even hi.foll hT (C.room h').homes with h | ⟨a, Z, V, -⟩
    · exact .inl (stay h)
    obtain ⟨ne, hb⟩ := C.stray hi h1 V
    exact .inr ⟨a, S.small, S.gg, S.hue, S.pair, S.win, V.mem, ne, hi, ⟨hb, by rw [e0]; exact hb⟩, .inl S.side⟩

end Falls

/-- Epochs from `Falls` to `Over`: one in which the far follower and `g` come to rest, those of a blind leader, and those from `Astray`. -/
def fallEpochs (J N : ℕ) : ℕ := 1 + (strayEpochs J N + strayEpochs J N)

/-- **The start is over in time from `Falls`, if some follower has its target more than `1/4 + d` below its row**, a statement on the state at `t` only, whatever the scheduler does after `t`; even `n`, any colours.  Once this follower has arrived no leader has a
good view, unless it takes a foreign colour, and then the state is `Astray`. -/
theorem over_of_falls (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Falls r α c b b' l l' g g' G X d t) (hi : Inner w.1.n (plc r α c t i).1) (far : gap w.1.col (tgt r α c t) X i < -(1 / 4) - d) (hE : r.EpochsBetween (fallEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  obtain ⟨u, E2, hE⟩ := epochs_add _ hE
  have h2 := epochs_le E2
  have h3 := epochs_le hE
  have all : ∀ τ, t ≤ τ → τ ≤ T → Falls r α c b b' l l' g g' G X d τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega)
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₁ g
  have rest : ∀ τ, q ≤ τ → τ ≤ T → (plc r α c τ g).2 = (plc r α c q g).2 ∧ (tgt r α c τ g).2 = (plc r α c q g).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [q4, q3]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ g with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
      · refine ⟨?_, by rw [e2]; exact i2⟩
        rw [e1]; show _ + γ * (_ - _) = _; rw [i1, i2]; ring
      · exact ⟨by rw [e1]; exact i1, ((all τ (by omega) (by omega)).rest O (by omega) (.inl rfl) hT).trans i1⟩
  -- the far follower arrives
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₁ i
  by_cases st : ∃ τ, v ≤ τ ∧ τ ≤ u ∧ ∃ a, Astray r α c b b' l l' g g' i a G X d τ
  · obtain ⟨τ, m1, m2, a, A⟩ := st
    exact hO (SevenLastHomeInRest.over_of_astray D hF hH hN hJ A (epochs_earlier m2 hE))
  have low : ∀ τ, v ≤ τ → τ ≤ u → gap w.1.col (plc r α c τ) X i < -(1 / 4) - d ∧ gap w.1.col (tgt r α c τ) X i < -(1 / 4) - d := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; unfold gap at far ⊢; rw [v3, v4]; exact ⟨far, far⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      exact ((all τ (by omega) (by omega)).low_next O (by omega) (D.inner τ hi) i1 i2).resolve_right fun h' => st ⟨τ, hτ, by omega, h'⟩
  have O' : Opn r α c e b b' l l' u := ⟨D, hF, fun v hv => O.opn v (by omega)⟩
  refine SevenLastHomeAlone.blind_over (g := g) (y := (plc r α c q g).2) (v := t₁) O' hH hN hJ (D.inner 0 (S.pair g (.inl rfl)).1.1) (fun τ a1 a2 => (all τ (by omega) (by omega)).calm)
    (fun τ a1 a2 _ hS => ?_) (fun τ a1 a2 => rest τ (by omega) (by omega)) (epochs_fewer E2 (by unfold strayEpochs; omega))
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have := (((all τ (by omega) (by omega)).dip D z z').view (D.lead' τ) hS).2.2 i (D.inner τ hi)
  linarith [(low τ (by omega) a2).1]

/-! ## 3. No follower has the colour of `l`, `l'` inside and low, at any height above the rows -/

/-- **The state while `l'` is away**: every follower at most `1/4` from its row under `X`, places and targets; `g`, `g'` at most `d` below theirs and not above; `l` not inside; `l'` at `X - 1` or lower.  `l'` may be far above the lowest row. -/
structure Away (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l l' g g' : Fin w.1.n) (X d : ℝ) (t : ℕ) : Prop where
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4
  pair : ∀ i, i = g ∨ i = g' → (-d ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ 0) ∧ (-d ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 0)
  side : Held r α c b l t
  low : (plc r α c t l').2 ≤ X - 1 ∧ (tgt r α c t l').2 ≤ X - 1

variable {M : ℝ}

/-- While no leader is outside the places are those of `Spot`. -/
theorem Away.spot (S : Away r α c b l l' g g' X d t) (D : Duo r α c e b b' l l') (K : SevenLastHomeAlone.Lone r α c e b g g' X d M) (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    Spot (plc r α c t) w.1.col e b b' l l' g g' X d := by
  refine ⟨SevenLastMono.team_in D z z', D.cells t, D.even, D.lead t, D.lead' t, D.ne, fun β p hp => ?_, K.alone, fun i hi => (S.near i hi).1, K.small, K.gg,
    fun i hi => ⟨D.inner t (K.mem i hi), (S.pair i hi).1⟩, K.mix t, offs_inj D.b0 ((le_antisymm z S.side.1).trans (offs_base D.b0).symm), .inr S.low.1⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [not_out D.b0 z, not_out D.b0' z']

theorem Away.calm (S : Away r α c b l l' g g' X d t) (K : SevenLastHomeAlone.Lone r α c e b g g' X d M) : ¬ ∃ H, HomeX (plc r α c t) H :=
  SevenLastHomeStrip.Pane.no_home (X := X) (ε := 0) (by norm_num) (K.mix t) fun i hi => by
    obtain ⟨h1, h2⟩ := abs_le.1 (S.near i hi).1; exact ⟨h1, by linarith⟩

/-- A *Look* of a follower keeps its height. -/
theorem Away.foll (S : Away r α c b l l' g g' X d t) (O : Opn r α c e b b' l l' T) (K : SevenLastHomeAlone.Lone r α c e b g g' X d M) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) : (tgt r α c (t + 1) i).2 = (plc r α c t i).2 := by
  have D := O.duo
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · rw [SevenLastInsideOld.out_still O ht hi hT (D.lead t) z]
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · rw [SevenLastInsideOld.out_still O ht hi hT (D.lead' t) z']
  exact (S.spot D K z z').foll hi hT (O.no_wait ht)

/-- **`Away` lasts while `l'` is strictly inside when it looks.** -/
theorem Away.next (S : Away r α c b l l' g g' X d t) (O : Opn r α c e b b' l l' T) (K : SevenLastHomeAlone.Lone r α c e b g g' X d M) (ht : t ≤ T) (ins : r.Looks t l' → offs b' (plc r α c t l').1 < 0) :
    Away r α c b l l' g g' X d (t + 1) := by
  have D := O.duo
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · have hi := D.inner t hi
    obtain ⟨h1, h2⟩ := S.near i hi
    have h := SevenLastHomeInRest.keep (y := rowOf w.1.col X i) D (abs_le.1 h1) (abs_le.1 h2) fun hT => by rw [S.foll O K ht hi hT]; exact abs_le.1 h1
    exact ⟨abs_le.2 h.1, abs_le.2 h.2⟩
  · obtain ⟨h1, h2⟩ := S.pair i hi
    exact SevenLastHomeInRest.keep (y := rowOf w.1.col X i) D h1 h2 fun hT => by rw [S.foll O K ht (D.inner t (K.mem i hi)) hT]; exact h1
  · refine (lead_step (X := X) D.symm (S.calm K) fun hl hS => ?_).1 S.side
    obtain ⟨z, z'⟩ := in_of_snd D hS
    have C := S.spot D K z z'
    exact ⟨C.home, C.look (D.lead t) (D.look hl).2.2 (O.no_wait ht) hS⟩
  · obtain ⟨s1, s2⟩ := S.low
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e1, e2]
      refine ⟨?_, s2⟩
      show _ + β * (_ - _) ≤ _
      nlinarith [mul_nonneg b0 (sub_nonneg.2 s2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 s1)]
    · rw [e1]
      have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
        obtain ⟨z, z'⟩ := in_of_snd D hS
        have h := ((S.spot D K z z').view (D.lead' t) hS).1 _ _ (D.lead' t)
        have h' := ins hl
        rw [h, offs_base D.b0'] at h'
        exact lt_irrefl _ h'
      exact ⟨s1, (D.bad_mono hl ⟨S.calm K, hS⟩).2.trans s1⟩

/-- Epochs from `Away` to `Over`: one in which `g` comes to rest, those of a blind leader, and those from `Quiet`. -/
def awayEpochs (J N S : ℕ) : ℕ := 1 + ((J + (N + 2 + 1) + 1) + aloneEpochs J N S)

/-- **The start is over in time from `Away`**, if no follower has the colour of a leader; even `n ≥ 8`.  While `l'` is strictly inside it is blind.  If it stays there the start ends; if not, `l'` is at some time on its base column or outside, with its
target, and `SevenLastHomeAlone.over_of_quiet` ends the start, whatever the height of `l'` is. -/
theorem over_of_away (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastHomeAlone.Lone r α c e b g g' X d M) (S : Away r α c b l l' g g' X d t) (hE : r.EpochsBetween (awayEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  obtain ⟨u, E2, hE⟩ := epochs_add _ hE
  have h2 := epochs_le E2
  have h3 := epochs_le hE
  -- the first time at which `l'` is not inside, nor its target
  by_cases back : ∃ τ, t ≤ τ ∧ τ ≤ u ∧ Held r α c b' l' τ
  · obtain ⟨k1, k2, k3⟩ := Nat.find_spec back
    have min := fun v (hv : v < Nat.find back) => Nat.find_min back hv
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = Nat.find back := ⟨_, rfl⟩
    rw [← hτ] at k1 k2 k3 min
    have all : ∀ v, t ≤ v → v ≤ τ → Away r α c b l l' g g' X d v := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ => S
      | succ v hv ih =>
        refine fun h => (ih (by omega)).next O K (by omega) fun hl => not_le.1 fun h' => min v (by omega) ⟨hv, by omega, h', ?_⟩
        rw [(D.look hl).1]; exact h'
    have A := all τ k1 le_rfl
    exact hO (SevenLastHomeAlone.over_of_quiet D n8 hF hH hN hJ K ⟨A.near, A.pair, A.side, .inl k3⟩ (epochs_earlier k2 hE))
  push Not at back
  have ins : ∀ v, t ≤ v → v ≤ u → r.Looks v l' → offs b' (plc r α c v l').1 < 0 := fun v v1 v2 hl => not_le.1 fun h' => back v v1 v2 ⟨h', by rw [(D.look hl).1]; exact h'⟩
  have all : ∀ v, t ≤ v → v ≤ u → Away r α c b l l' g g' X d v := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => S
    | succ v hv ih => exact fun h => (ih (by omega)).next O K (by omega) (ins v hv (by omega))
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₁ g
  have mg := K.mem g (.inl rfl)
  have rest : ∀ τ, q ≤ τ → τ ≤ u → (plc r α c τ g).2 = (plc r α c q g).2 ∧ (tgt r α c τ g).2 = (plc r α c q g).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [q4, q3]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ g with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
      · refine ⟨?_, by rw [e2]; exact i2⟩
        rw [e1]; show _ + γ * (_ - _) = _; rw [i1, i2]; ring
      · exact ⟨by rw [e1]; exact i1, ((all τ (by omega) (by omega)).foll O K (by omega) (D.inner τ mg) hT).trans i1⟩
  have O' : Opn r α c e b b' l l' u := ⟨D, hF, fun v hv => O.opn v (by omega)⟩
  refine SevenLastHomeAlone.blind_over (g := g) (y := (plc r α c q g).2) (v := t₁) O' hH hN hJ mg (fun τ a1 a2 => (all τ (by omega) (by omega)).calm K)
    (fun τ a1 a2 hl hS => ?_) (fun τ a1 a2 => rest τ (by omega) (by omega)) E2
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have h := (((all τ (by omega) a2).spot D K z z').view (D.lead' τ) hS).1 _ _ (D.lead' τ)
  have h' := ins τ (by omega) a2 hl
  rw [h, offs_base D.b0'] at h'
  exact lt_irrefl _ h'

/-! ## 4. `l'` low, its target strictly inside -/

/-- **Two near targets and a far one**: two free followers on their rows have targets less than `1/4` below, and some follower has its target more than `1/4` further below its row than the deeper one of the two. -/
def Sheer (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ g g' i, g ≠ g' ∧ OnRow r α c b b' l l' X t g ∧ OnRow r α c b b' l l' X t g' ∧ -(1 / 4) < gap w.1.col (tgt r α c t) X g ∧ -(1 / 4) < gap w.1.col (tgt r α c t) X g' ∧ Inner w.1.n (plc r α c t i).1 ∧
    gap w.1.col (tgt r α c t) X i < -(1 / 4) + min (gap w.1.col (tgt r α c t) X g) (gap w.1.col (tgt r α c t) X g')

/-- **Far old targets, both leaders home**: over in time from `Sheer`, if `Lean` fails, the target of `l` is not strictly inside, and the one of `l'` is not either or `l'` is `Sunk`.  `sink` is what `at_step` gives. -/
theorem over_of_sheer (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (ceil : ∀ j, Inner w.1.n (plc r α c t j).1 → (plc r α c t j).2 ≤ X - 1 / 2)
    (h : Sheer r α c b b' l l' X t) (rich : ¬ Lean r α c X t) (aim : 0 ≤ offs b (tgt r α c t l).1) (aim' : 0 ≤ offs b' (tgt r α c t l').1 ∨ Sunk r α c X l' t)
    (hE : r.EpochsBetween (fallEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  obtain ⟨g, g', i, gg, hg, hg', a1, a2, hi, far⟩ := h
  have hB : Beside w.1.col (Sturdy r α c X t) := fun j => by
    unfold Lean at rich
    push Not at rich
    obtain ⟨v, v', h1, h2, h3, h4, h5⟩ := rich j
    exact ⟨v, v', h1, h2, h3, h4, h5⟩
  have le0 : ∀ {k}, OnRow r α c b b' l l' X t k → gap w.1.col (tgt r α c t) X k ≤ 0 := fun {k} hk => by
    have h3 := sink k hk.1.1
    have h4 := hk.2
    unfold gap at h4 ⊢; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = -min (gap w.1.col (tgt r α c t) X g) (gap w.1.col (tgt r α c t) X g') := ⟨_, rfl⟩
  have d1 : -d ≤ gap w.1.col (tgt r α c t) X g := by rw [hd, neg_neg]; exact min_le_left _ _
  have d2 : -d ≤ gap w.1.col (tgt r α c t) X g' := by rw [hd, neg_neg]; exact min_le_right _ _
  have d3 : -(1 / 4) < -d := by rw [hd, neg_neg]; exact lt_min a1 a2
  have d0 : 0 ≤ d := by linarith [le0 hg]
  have wide : ∀ {y : Fin w.1.n → ℝ × ℝ} {i}, |gap w.1.col y X i| ≤ 1 / 4 → Win w.1.col y X d i := fun h => ⟨by linarith [(abs_le.1 h).1], (abs_le.1 h).2⟩
  have z : 0 ≤ offs b (plc r α c t l).1 := by rw [home, offs_base D.b0]
  have z' : 0 ≤ offs b' (plc r α c t l').1 := by rw [home', offs_base D.b0']
  refine over_of_falls (g := g) (g' := g') (i := i) (G := Sturdy r α c X t) (X := X) (d := d) D hF hH hN hJ
    ⟨by linarith, gg, ?_, fun k hk => ?_, fun k hk => ⟨hk.1, wide hk.2.1, wide hk.2.2⟩, fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩, ⟨z, aim⟩, aim'.imp (fun h => ⟨z', h⟩) fun h => ⟨h, hB⟩⟩ hi
    (by rw [hd]; linarith) hE
  · obtain ⟨v, v', -, -, h⟩ := hB g
    exact ⟨v, v', h⟩
  · rcases hk with rfl | rfl
    · exact ⟨hg.1, by rw [hg.2]; exact ⟨by linarith, le_rfl⟩, d1, le0 hg⟩
    · exact ⟨hg'.1, by rw [hg'.2]; exact ⟨by linarith, le_rfl⟩, d2, le0 hg'⟩

/-- Epochs of the cases of `Flat`. -/
def flatEpochs (J N S : ℕ) : ℕ := SevenLastHomeStrip.stripEpochs J N S + awayEpochs J N S + fallEpochs J N

/-- **`l'` low, two colours in the half of `l`, no foreign colour and no far old targets**: over in time, however high `l'` is above the lowest row (so with `TooHigh` too), and for any colours.  With a follower of the colour of `l` this is
`SevenLastHomeStrip.over_of_under`, without one `over_of_away`. -/
theorem over_of_deep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (own : ¬ Foreign r α c X t) (far : ¬ FarAims r α c X t)
    (mix : Mixed (plc r α c t) w.1.col b) (aim : 0 ≤ offs b (tgt r α c t l).1) (deep : (plc r α c t l').2 ≤ X - 1 ∧ (tgt r α c t l').2 ≤ X - 1)
    (hE : r.EpochsBetween (flatEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  have near := SevenLastHomeJoin.near_all D home home' R own far sink
  obtain ⟨g, g', gg, ⟨hg, hg'⟩, h1, h2⟩ := SevenLastHomeJoin.two_on D home home' R far
  have le0 : ∀ {i}, OnRow r α c b b' l l' X t i → gap w.1.col (tgt r α c t) X i ≤ 0 := fun {i} hi => by
    have h3 := sink i hi.1.1
    have h4 := hi.2
    unfold gap at h4 ⊢; linarith
  have g0 := le0 hg
  have g0' := le0 hg'
  by_cases hue : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l
  · refine SevenLastHomeStrip.over_of_under (g := g) (g' := g') (X := X) (d := -gap w.1.col (tgt r α c t) X g') (ε := -gap w.1.col (tgt r α c t) X g) D n8 hF hH hN hJ
      ⟨by linarith, near, hg.1, hg'.1, gg, by rw [hg.2]; exact ⟨by linarith, le_rfl⟩, by rw [hg'.2]; exact ⟨by linarith, le_rfl⟩, by rw [neg_neg], by rw [neg_neg, neg_neg]; exact ⟨le_rfl, h2⟩, hue, mix, home, aim,
        ⟨by linarith [deep.1], by linarith [deep.2]⟩, fun h => ?_⟩ (epochs_fewer hE (by unfold flatEpochs; omega))
    rw [home', offs_base D.b0'] at h; exact absurd h (lt_irrefl _)
  · push Not at hue
    refine over_of_away (g := g) (g' := g') (X := X) (d := -gap w.1.col (tgt r α c t) X g') (M := row X (palette w.1.col).card + 1 / 2) D n8 hF hH hN hJ
      ⟨SevenLastHomeAlone.alone_of D hue, by linarith, gg, fun i hi => ?_, fun τ => (same D t τ).mixed mix, fun i _ => ?_⟩
      ⟨near, fun i hi => ?_, ⟨by rw [home, offs_base D.b0], aim⟩, deep⟩ (epochs_fewer hE (by unfold flatEpochs; omega))
    · rcases hi with rfl | rfl
      exacts [D.inner 0 hg.1.1, D.inner 0 hg'.1.1]
    · have : row X (palette w.1.col).card ≤ rowOf w.1.col X i := SevenLastHomeWide.row_le _
      linarith
    · rcases hi with rfl | rfl
      · rw [hg.2]; exact ⟨⟨by linarith, le_rfl⟩, by linarith, g0⟩
      · rw [hg'.2]; exact ⟨⟨by linarith, le_rfl⟩, by linarith, g0'⟩

/-! ## 5. The smaller residual -/

/-- **What is left with the target of `l'` strictly inside**: `InLess`, and one of three.  A foreign colour is read and `Kept`.  Or none is read and `Crest`, with far old targets, one colour in the half of `l`, `HighAim` for `l`, or `TooHigh`.  Or none is read and
`Flat`, the target of `l` not strictly inside, and: far old targets, with `Lean` or not `Sheer`; or `n = 8`, no far old targets, and one colour in the half of `l`. -/
structure InCrest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InLess r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Kept r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ Crest r α c b' l' X t ∧ (FarAims r α c X t ∨ ¬ Mixed (plc r α c t) w.1.col b ∨ HighAim r α c b l X t ∨ TooHigh r α c l l' X t)) ∨
    (¬ Foreign r α c X t ∧ (∃ a, Flat r α c b' l' a t) ∧ 0 ≤ offs b (tgt r α c t l).1 ∧
      ((FarAims r α c X t ∧ (Lean r α c X t ∨ ¬ Sheer r α c b b' l l' X t)) ∨ (¬ FarAims r α c X t ∧ w.1.n = 8 ∧ ¬ Mixed (plc r α c t) w.1.col b)))

/-- With `Flat` and near places `l'` is at `X - 5/4` or lower. -/
theorem flat_low (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (F : Flat r α c b' l' a t) : (plc r α c t l').2 ≤ X - 5 / 4 := by
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tm D.even n8 (D.lead' t).1))
  have h1 := height w.1.col (plc r α c t) X f
  have h2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  linarith [(abs_le.1 (near f (inner_of tm (mem_half.1 hf).1))).2, (F f hf).2.1]

/-- The epochs of this file. -/
def crestEpochs (J N S : ℕ) : ℕ := restEpochs J N S + flatEpochs J N S

/-- **`Flat`, no foreign colour**: over in time from `InLess` at the first last step, or far old targets with `Lean` or not `Sheer`, or `n = 8` with one colour in the half of `l`.  `TooHigh` is no reason any more. -/
theorem over_or_flat (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (h : InLess r α c b b' l l' X t) (own : ¬ Foreign r α c X t) (F : Flat r α c b' l' a t) (hE : r.EpochsBetween (flatEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ (0 ≤ offs b (tgt r α c t l).1 ∧
      ((FarAims r α c X t ∧ (Lean r α c X t ∨ ¬ Sheer r α c b b' l l' X t)) ∨ (¬ FarAims r α c X t ∧ w.1.n = 8 ∧ ¬ Mixed (plc r α c t) w.1.col b))) := by
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 :=
    (SevenLastHomeStrip.near_of_reads D home home' R).resolve_right fun ⟨i, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩
  have nc : ¬ Crest r α c b' l' X t := SevenLastHomeInRest.flat_not_crest D n8 home home' F
  have aim : 0 ≤ offs b (tgt r α c t l).1 := not_lt.1 fun z => nc (h.both own z).1
  have low := flat_low D n8 home home' near F
  have down := h.old.old.down
  by_cases far : FarAims r α c X t
  · by_cases hL : Lean r α c X t
    · exact .inr ⟨aim, .inl ⟨far, .inl hL⟩⟩
    by_cases hS : Sheer r α c b b' l l' X t
    swap
    · exact .inr ⟨aim, .inl ⟨far, .inr hS⟩⟩
    refine .inl (over_of_sheer D hF hH hN hJ home home' sink (fun j hj => ?_) hS hL aim (.inr ⟨by linarith, by linarith⟩) (epochs_fewer hE (by unfold flatEpochs; omega)))
    have h1 := height w.1.col (plc r α c t) X j
    have h2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
    linarith [(abs_le.1 (near j hj)).2]
  by_cases mix : Mixed (plc r α c t) w.1.col b
  · exact .inl (over_of_deep D n8 hF hH hN hJ home home' R sink own far mix aim ⟨by linarith, by linarith⟩ hE)
  refine .inr ⟨aim, .inr ⟨far, ?_, mix⟩⟩
  have h10 : ¬ 10 ≤ w.1.n := fun h10 => mix (h.mixed own h10 ⟨a, F⟩)
  have h9 : w.1.n ≠ 9 := fun h9 => D.even (by rw [h9]; decide)
  omega

/-- `InLess` at the first last step: over in time or `InCrest`. -/
theorem over_or_inCrest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InLess r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ InCrest r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold crestEpochs restEpochs SevenLastHomeRest.leaveEpochs; omega))
  by_cases own : Foreign r α c X t
  · exact .inr ⟨h, .inl (h.why.resolve_right fun k => k.1 own)⟩
  have why := (h.why.resolve_left fun k => own k.1).2
  rcases h.shape.resolve_right fun ⟨i, _, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩ with k | ⟨a, F⟩
  · exact .inr ⟨h, .inr (.inl ⟨own, k, why.imp id (Or.imp id (Or.imp id And.left))⟩)⟩
  · exact (over_or_flat D n8 hF hH hN hJ home home' R sink h own F (epochs_fewer hE (by unfold crestEpochs; omega))).imp id fun k => ⟨h, .inr (.inr ⟨own, ⟨a, F⟩, k⟩)⟩

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomeCrest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InCrest r α c b b' l l' X t)

/-- It is part of `HomeLess`. -/
theorem HomeCrest.less (h : HomeCrest r α c b b' l l' t) : HomeLess r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- **Case B with both leaders home, the residual with `InCrest` for `InLess`.** -/
theorem over_or_homeCrest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeCrest r α c b b' l l' t ∨ HomeCrest r α c b' b l' l t := by
  have K' := SevenLastHomeInside.rooted_symm K
  rcases SevenLastHomeInRest.over_or_homeLess D n8 hF hH hN hJ K st first St home home' off (epochs_fewer hE (by unfold crestEpochs; omega)) with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inCrest D n8 hF hH hN hJ K st first hE home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inCrest D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInLess

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
