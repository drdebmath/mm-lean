module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeRest
public import MobilityMatters.Survey.Separation.Shared.DupHalfFour

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `InRest`, made smaller

Hub task 7816, after 7813 (`SevenLastHomeRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: a smaller residual `InLess` for `InRest`, which is not shown to end, nor shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is off its base column, here strictly inside.  `X` is the height that the robot reads which looks at
`t` (`Reads`).  A follower is *free* (`Free`) if it is the closest one of the colour of no leader, and *sturdy* (`Sturdy`) if its place and its target are within `1/4` of its row under `X`.  *Near places* means: all followers are at most `1/4`
from their rows under `X`; `near_of_reads` gives this unless a foreign colour is read (`Foreign`).

## Results

1. **A foreign colour is read** (`over_of_foreign`), both leaders home, any even team: over in time, if `Sparse` fails, no target of a follower is above its place (`sink`), and one of these holds (`aim`): no target of a leader is strictly inside; or
   the one of `l` is not, `l'` and its target are at `X - 5/6` or lower, and `Lean` fails; or both leaders and their targets are at `X - 5/6` or lower, and `Lean2` fails.  Not only case B with the target of `l'` inside.
2. **The shape of the half of `l'`** (`shape_of_reads`), even `n ≥ 8`, at the first last step after a rest, the target of `l'` strictly inside: `Crest` or `Flat`; or the follower that reads a foreign colour is in this half (`ForeignIn`).  Here the last
   component of `near_of_reads` is used.  So `FarAims` without `Foreign` is left with `Crest` or `Flat` only.
3. **The target of `l` strictly inside too** (`Past.level`, `crest_both`), at the first last step after a rest: both leaders are at one height (even `n ≥ 6`); with near places and `n ≥ 8` both halves have the shape `Crest`.
4. **`Flat`** at the first last step after a rest, near places, the target of `l'` strictly inside: at most three followers of the half of `l` have another colour than the half of `l'` (`flat_few`, `n ≥ 8`), and the half of `l` has two colours
   (`flat_mixed`, `n ≥ 10`).  So the reason "the half of `l` has one colour" cannot occur there with `Flat` for `n ≥ 10`.
5. **Together** (`over_or_inLess`, `over_or_homeLess`), even `n ≥ 8`, at the first last step after a rest: over in time, or `InLess` in place of `InRest`.  With `Flat`, `n ≥ 10`, no foreign colour and no far old targets only `TooHigh` is left (`InLess.flat`).

## Why

* **Item 1.**  The follower `i` that takes the foreign colour `a` is within `1/4` of the row of `a`, so more than `1/4` from its own row.  While both leaders are home each *Look* of `i` takes `a` again (`Fog.astray`): one of the two free followers
  is on its row in the view of `i` (`Fog.on_row`).  The other robots see the true colour of `i`, so no leader sees a final phase.  No leader sees a service either: two sturdy followers of different colours that no leader calls would be at the reading
  or on their rows under it (`Fog.blind`).  While a leader is strictly inside and low, no follower gets a new target (`Fog.still`).  So no leader ever has a good view again, and `SevenLastHomeAlone.blind_over` ends the start.
* **Item 3.**  The later one of the two last looks saw a service, and the other leader on its base column, so at the reading; and this was the height of the leader that looked.
* **Item 4.**  At its last look `l'` saw each follower at its own height `Y`, on its row under `Y`, or called by `l`.  A follower on its row under `Y` would be too low at `t`.  Of three followers at `Y` the two farther ones rest
  (`SevenLastHomeInside.Flow.nearer`); the first of them that is called reads `Y`, as the other one and a follower of the half of `l'` are at `Y`; so the nearest one is on its row under `Y`, which it is not.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds* are `hF : IsFrame`, `hH : Low` (at the start
no leader is more than `H` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds'* are `hH` and `hN` alone.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both
leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Inside* is `inw` (the target of `l'` strictly inside).  *Long* is `hE` with `restEpochs` epochs from `t` to `T`, *Short* with `strayEpochs J N = J + N + 5`, *Exit* with
`SevenLooseReturn.outEpochs N`.  *Past* is `P : Past` (`s₀ ≤ t`, all rest at `s₀`; from `s₀` to `t` `Loose` and no leader outside; no last step before `t`); `Past.of` gives it.  *Near* is `near` (near places at `t`).

`Astray` at `t`, in full: `d < 1/4` (`small`); `g ≠ g'` (`gg`), free, places and targets at most `d` below their rows and not above (`pair`); the followers of `G` have places and targets at most `1/4 + d` below and `1/4` above their rows (`win`); two of
`G` have different colours (`hue`); `i` is a follower (`hi`), `a` a colour of the team (`mem`) that `i` does not have (`ne`), place and target of `i` are in the same window for the row of `a` (`band`); the leaders (`side`): places and targets not
strictly inside (`Held`) for both; or this for `l`, `l'` and its target at `X - 5/6` or lower (`Sunk`), and beside each robot two colours in `G`; or both `Sunk`, and beside any two robots two colours in `G`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_inLess`** | Duo, `8 ≤ n`, Bounds, Rooted, Long, Home, Read, `h : InRest` | PROVED: over in time, or `InLess` |
| **`over_or_homeLess`** | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeLess` for one of the two leaders |
| **`over_of_foreign`** (item 1) | Duo, Bounds, Home, `sink`, `h : Foreign`, `rich` (not `Sparse`), `aim` (see item 1), Short | PROVED, over time |
| `over_of_astray` | Duo, Bounds, `S : Astray` at `t`, Short | PROVED, over time |
| **`shape_of_reads`** (item 2) | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Read, Inside | PROVED, one state |
| **`crest_both`** (item 3) | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, `inw`, `inw'` (both targets strictly inside), Near | PROVED, one state |
| `Past.level` (item 3) | Past, Duo, `6 ≤ n`, Home, `inw`, `inw'` | PROVED, one state |
| **`flat_few`** (item 4) | Past, Open, `8 ≤ n`, Bounds', Exit, `home'` (`l'` home), Inside, Near, `F : Flat` | PROVED, one state |
| **`flat_mixed`** (item 4) | the same with `10 ≤ n` | PROVED, one state |
| `InLess.flat` (item 5) | `h : InLess`, Duo, `10 ≤ n`, Home, `own` (not `Foreign`), `far` (not `FarAims`), `F : Flat` | PROVED, one state |
| `flat_not_crest` | Duo, `8 ≤ n`, Home, `F : Flat` | PROVED, one state |
| `HomeLess.rest` | `h : HomeLess` | PROVED: `HomeRest` holds |
| `Past.of` | Open, Bounds', Rooted, Exit | PROVED |
| `Past.look` | Past, Duo, `6 ≤ n`, `home'`, Inside | PROVED: the last look of `l'` |
| `Past.rests` | Past, Open, `6 ≤ n`, Bounds', Exit, `h1`, `h2` (`s₀ ≤ u ≤ t`), `hj`, `hg` (two followers of the half of `l'`), `near` (`g` is the nearer one), `up` (`g` is not lower than `l'` at `u`) | PROVED, one state |
| `Past.symm`, `Past.team` | Past; for `team` Duo and `s₀ ≤ v ≤ t` | PROVED |
| `Astray.next`, `Astray.turn`, `Astray.rest` | `S : Astray`, Open, `t ≤ T`; for `turn` `hj` (a follower), `hT` (its look); for `rest` `hj` (`g` or `g'`), `hT` | PROVED, one event |
| `Astray.blind`, `Astray.fog`, `Astray.calm` | `S : Astray`; for `blind`, `fog` Duo; for `fog` also `z`, `z'` (no leader outside) | PROVED, one state |
| `lead_next`, `keep` | Duo; for `lead_next` `hH` (no homecoming), `hS` (no good view of `l'`); for `keep` `h1`, `h2` (place and target between two bounds), `h3` (a look keeps the target there) | PROVED, one event |
| `Fog.blind` | `C : Fog`, `hp` (a leader) | PROVED, one view |
| `Fog.still` | `C : Fog`, `6 ≤ n`, `hW` (no `WaitX`), `hj`, `hT` (a follower and its look), `off` (a leader off its base column) | PROVED, one look |
| `Fog.astray` | `C : Fog`, `h`, `h'` (both leaders home), `hT` (the look of `i`) | PROVED, one look |
| `Fog.on_row` | `C : Fog`, `V` (what `i` reads) | PROVED, one view |
| `Fog.two_left`, `Fog.two_beside`, `Fog.other`, `Fog.room`, `Fog.low`, `Fog.home_no`, `Fog.no`, `Fog.calm` | `C : Fog` and what is stated | PROVED, one state |
| `serve_view` | `Team`, `Cells`, `6 ≤ n`, `n` even, `hl` (a leader), `hT` (its look), `hS` (a good view), `hin` (no leader outside), `hx` (at home), `hz` (its target off the base column) | PROVED, one look |
| `half_four`, `signal_once`, `far_row`, `clash` | as stated; `10 ≤ n` for `half_four` | PROVED, one state |
| `Band`, `Beside`, `Beside2`, `Fog`, `Held`, `Sunk`, `Astray`, `strayEpochs`, `Lean2`, `Past`, `ForeignIn`, `Kept`, `InLess`, `HomeLess` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `serve_view` follows `SevenLastHomeWide.top_view`, and `half_four` follows
`SevenLateSignals.half_three`.

**Not covered here.**

* **What follows `InLess`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InRest` and with item 2:
  * *a foreign colour is read* (`Foreign`), and `Kept`: `Sparse`; or `Lean`; or `l'` above `X - 5/6`; or the target of `l` strictly inside, and `Lean2`;
  * *no foreign colour, far old targets* (`FarAims`), with `Crest` or `Flat`.  Nothing is shown to be over there;
  * *no foreign colour, the half of `l` in one colour*: with `Crest`; with `Flat` for `n = 8`, and for `n ≥ 10` not with `Flat`;
  * *no foreign colour, `HighAim` for `l`*: both halves are then `Crest`, and both leaders at one height;
  * *no foreign colour, `TooHigh`*, with `Crest`, or with `Flat` in a colour that `l'` does not have.
* **All cases with `Crest` and near places**: no part of them is shown to be over, nor to be impossible.
* No run or state with `Astray`, `Foreign` or `InLess` is given, and `InLess` is not shown to be strictly smaller than `InRest`.  The cases are not shown to be disjoint.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeLess` as it is.  `over_of_foreign` also holds there, but is not applied to it here.
* **A leader off its base column at `t`**, but for `over_of_astray`, which asks for the state only; case C; **`n = 6`** in all statements at the first last step but `Past.level` and the lemmas on `Past`; odd teams; case A2.1.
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

namespace SevenLastHomeInRest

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
open SevenLastHomeOld (not_out)
open SevenLastHomeWide (Mixed height)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Free Reads)
open SevenLastHomeJoin (OnRow Foreign FarAims HighAim OutLeft InLeft)
open SevenLastHomeRest (Win Room no_home Sturdy Sparse Lean OutRest Crest Flat TooHigh InRest HomeRest restEpochs)

/-! ## 1. One view, a follower near the row of a foreign colour -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ X Z Ξ d : ℝ} {l l' f g g' i j p q v v' : Fin n} {a : Fin m} {G : Fin n → Prop} {z : ℝ × ℝ}

/-- **Beside each robot two followers of `G` have different colours.** -/
def Beside (col : Fin n → Fin m) (G : Fin n → Prop) : Prop := ∀ i, ∃ v v', v ≠ i ∧ v' ≠ i ∧ G v ∧ G v' ∧ col v ≠ col v'

/-- **Beside any two robots two followers of `G` have different colours.** -/
def Beside2 (col : Fin n → Fin m) (G : Fin n → Prop) : Prop := ∀ i j, ∃ v v', (v ≠ i ∧ v ≠ j) ∧ (v' ≠ i ∧ v' ≠ j) ∧ G v ∧ G v' ∧ col v ≠ col v'

/-- The height `y` is at most `1/4 + d` below the row of the colour `a` under `X`, and at most `1/4` above it. -/
def Band (col : Fin n → Fin m) (X d : ℝ) (a : Fin m) (y : ℝ) : Prop := -(1 / 4) - d ≤ y - row X (rk (palette col) a) ∧ y - row X (rk (palette col) a) ≤ 1 / 4

/-- **A follower in the band of a foreign colour is more than `1/4` from its own row**, for each reading between `X - d` and `X`. -/
theorem far_row (hd : d < 1 / 4) (ha : a ∈ palette col) (ne : a ≠ col i) (h : Band col X d a (x i).2) (h1 : X - d ≤ Z) (h2 : Z ≤ X) : ¬ |gap col x Z i| ≤ 1 / 4 := fun h3 => by
  obtain ⟨a1, a2⟩ := h
  obtain ⟨a3, a4⟩ := abs_le.1 h3
  have r := height col x Z i
  unfold row at a1 a2
  exact ne (rk_close ha (mem_palette col i) (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- Two followers of different colours in the window are not both at `Ξ` or on their rows under `Ξ`, if `Ξ` is `1/2` or more below `X`. -/
theorem clash (hd : d < 1 / 4) (hc : col v ≠ col v') (hw : Win col x X d v) (hw' : Win col x X d v') (hΞ : Ξ ≤ X - 1 / 2) (h : (x v).2 = Ξ ∨ (x v).2 = rowOf col Ξ v)
    (h' : (x v').2 = Ξ ∨ (x v').2 = rowOf col Ξ v') : False := by
  have key : ∀ {k}, Win col x X d k → (x k).2 = Ξ ∨ (x k).2 = rowOf col Ξ k → (x k).2 = Ξ := fun {k} hk h => h.resolve_right fun h => by
    have h1 : gap col x Ξ k = 0 := sub_eq_zero.2 h
    rw [SevenLastHomeFew.gap_shift (X := X)] at h1
    linarith [hk.1]
  have h1 := key hw h
  have h2 := key hw' h'
  have r1 := height col x X v
  have r2 := height col x X v'
  obtain ⟨a1, a2⟩ := hw
  obtain ⟨a3, a4⟩ := hw'
  exact hc (rk_close (mem_palette col v) (mem_palette col v') (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- **The places**, no leader outside.  Two free followers `g`, `g'` at most `d < 1/4` below their rows under `X` and not above; followers `G` in the window, two of them of different colours; a follower `i` in the band of a foreign colour `a`;
the leaders on their base columns, or `l'` at `X - 5/6` or lower, or both, and then two colours in `G` beside one robot, or beside two. -/
structure Fog (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g g' i : Fin n) (a : Fin m) (G : Fin n → Prop) (X d : ℝ) : Prop where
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
  mem : a ∈ palette col
  ne : a ≠ col i
  hi : Inner n (x i).1
  band : Band col X d a (x i).2
  side : ((x l).1 = b ∧ (x l').1 = b') ∨ ((x l).1 = b ∧ (x l').2 ≤ X - 5 / 6 ∧ Beside col G) ∨ ((x l).2 ≤ X - 5 / 6 ∧ (x l').2 ≤ X - 5 / 6 ∧ Beside2 col G)

/-- One point is the signal point of one follower at most, for one base and one reading. -/
theorem signal_once (tm : Team x col e) (hb : Base n β) (y : ℝ × ℝ) (Ξ : ℝ) : ∃ f, ∀ k, Foll n (x k).1 → Own β (x k).1 → y = signalFor col x β Ξ k → k = f := by
  by_cases h : ∃ f, Foll n (x f).1 ∧ Own β (x f).1 ∧ y = signalFor col x β Ξ f
  · obtain ⟨f, h1, h2, h3⟩ := h
    exact ⟨f, fun k k1 k2 k3 => (tm.signal_inj hb k1 k2 h1 h2 zero_le_one le_rfl (by rw [onWay_one]; exact k3.symm.trans h3)).2⟩
  · obtain ⟨f, -⟩ := tm.lead_ex hb
    exact ⟨f, fun k k1 k2 k3 => absurd ⟨k, k1, k2, k3⟩ h⟩

namespace Fog

theorem no (C : Fog x col e b b' l l' g g' i a G X d) (hf : Free x col b b' l l' f) (hp : Leads x β p) : ¬ SevenLastHomeWide.Nearest x col β p f := by
  rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hf.2.1, hf.2.2]

theorem calm (C : Fog x col e b b' l l' g g' i a G X d) : ¬ ∃ H, HomeX x H := by
  obtain ⟨u, u', hu, hu', hc⟩ := C.hue
  exact no_home C.small (C.win u hu).1 (C.win u' hu').1 hc (C.win u hu).2 (C.win u' hu').2

/-- A leader off its base column is at `X - 5/6` or lower. -/
theorem low (C : Fog x col e b b' l l' g g' i a G X d) (hp : Leads x β p) (h : (x p).1 ≠ β) : (x p).2 ≤ X - 5 / 6 := by
  rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases C.side with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [absurd h1 h, absurd h1 h, h1]
  · rcases C.side with ⟨-, h1⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    exacts [absurd h1 h, h1, h1]

/-- A leader on its base column is at no signal point. -/
theorem home_no (C : Fog x col e b b' l l' g g' i a G X d) (hp : Leads x β p) (h : (x p).1 = β) (hk : Foll n (x f).1) (ho : Own β (x f).1) : x p ≠ signalFor col x β Ξ f := fun e' =>
  SevenMixed.sig_off hp.1 (C.tm.onCol hk) ho hk (rk_pos (mem_palette col f)) (rk_le _ _) ((congrArg Prod.fst e').symm.trans h)

/-- **Two followers of different colours that no leader calls** under `Ξ`. -/
theorem two_left (C : Fog x col e b b' l l' g g' i a G X d) (Ξ : ℝ) : ∃ v v', G v ∧ G v' ∧ col v ≠ col v' ∧ ∀ k, k = v ∨ k = v' → ∀ β p, Leads x β p → Own β (x k).1 → x p ≠ signalFor col x β Ξ k := by
  have fol : ∀ {k}, G k → Foll n (x k).1 := fun hk => (C.win _ hk).1.foll
  obtain ⟨f, hf⟩ := signal_once (col := col) C.tm C.lead.1 (x l) Ξ
  obtain ⟨f', hf'⟩ := signal_once (col := col) C.tm C.lead'.1 (x l') Ξ
  rcases C.side with ⟨h1, h2⟩ | ⟨h1, -, hB⟩ | ⟨-, -, hB⟩
  · obtain ⟨u, u', hu, hu', hc⟩ := C.hue
    refine ⟨u, u', hu, hu', hc, fun k hk β p hp ho => ?_⟩
    have hk : Foll n (x k).1 := by rcases hk with rfl | rfl <;> exact fol ‹_›
    rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.home_no hp h1 hk ho, C.home_no hp h2 hk ho]
  · obtain ⟨u, u', k1, k2, hu, hu', hc⟩ := hB f'
    refine ⟨u, u', hu, hu', hc, fun k hk β p hp ho => ?_⟩
    have hk' : k ≠ f' := by rcases hk with rfl | rfl <;> assumption
    have hk : Foll n (x k).1 := by rcases hk with rfl | rfl <;> exact fol ‹_›
    rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.home_no hp h1 hk ho, fun h => hk' (hf' k hk ho h)]
  · obtain ⟨u, u', ⟨k1, k2⟩, ⟨k3, k4⟩, hu, hu', hc⟩ := hB f f'
    refine ⟨u, u', hu, hu', hc, fun k hk β p hp ho => ?_⟩
    have hk' : k ≠ f ∧ k ≠ f' := by rcases hk with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have hk : Foll n (x k).1 := by rcases hk with rfl | rfl <;> exact fol ‹_›
    rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [fun h => hk'.1 (hf k hk ho h), fun h => hk'.2 (hf' k hk ho h)]

/-- **The same beside `j`**, while the leader of `β` is off its base column: no other leader calls them. -/
theorem two_beside (C : Fog x col e b b' l l' g g' i a G X d) (Ξ : ℝ) (j : Fin n) (hq : Leads x β q) (off : (x q).1 ≠ β) :
    ∃ v v', G v ∧ G v' ∧ col v ≠ col v' ∧ ∀ k, k = v ∨ k = v' → k ≠ j ∧ ∀ ρ p, Leads x ρ p → ρ ≠ β → Own ρ (x k).1 → x p ≠ signalFor col x ρ Ξ k := by
  have fol : ∀ {k}, G k → Foll n (x k).1 := fun hk => (C.win _ hk).1.foll
  rcases C.side with ⟨h1, h2⟩ | ⟨h1, -, hB⟩ | ⟨-, -, hB⟩
  · rcases C.two β q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [absurd h1 off, absurd h2 off]
  · obtain ⟨rfl, rfl⟩ := (C.two β q hq).resolve_left fun ⟨h3, h4⟩ => off (by rw [h3, h4]; exact h1)
    obtain ⟨u, u', k1, k2, hu, hu', hc⟩ := hB j
    refine ⟨u, u', hu, hu', hc, fun k hk => ⟨by rcases hk with rfl | rfl <;> assumption, fun ρ p hp hne ho => ?_⟩⟩
    have hk : Foll n (x k).1 := by rcases hk with rfl | rfl <;> exact fol ‹_›
    obtain ⟨rfl, rfl⟩ := (C.two ρ p hp).resolve_right fun h => hne h.1
    exact C.home_no hp h1 hk ho
  · obtain ⟨f, hf⟩ : ∃ f, ∀ ρ p, Leads x ρ p → ρ ≠ β → ∀ k, Foll n (x k).1 → Own ρ (x k).1 → x p = signalFor col x ρ Ξ k → k = f := by
      obtain ⟨f, hf⟩ := signal_once (col := col) C.tm C.lead.1 (x l) Ξ
      obtain ⟨f', hf'⟩ := signal_once (col := col) C.tm C.lead'.1 (x l') Ξ
      rcases C.two β q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨f', fun ρ p hp hne => ?_⟩
        obtain ⟨rfl, rfl⟩ := (C.two ρ p hp).resolve_left fun h => hne h.1
        exact hf'
      · refine ⟨f, fun ρ p hp hne => ?_⟩
        obtain ⟨rfl, rfl⟩ := (C.two ρ p hp).resolve_right fun h => hne h.1
        exact hf
    obtain ⟨u, u', ⟨k1, k2⟩, ⟨k3, k4⟩, hu, hu', hc⟩ := hB j f
    refine ⟨u, u', hu, hu', hc, fun k hk => ?_⟩
    have hk' : k ≠ j ∧ k ≠ f := by rcases hk with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have hk : Foll n (x k).1 := by rcases hk with rfl | rfl <;> exact fol ‹_›
    exact ⟨hk'.1, fun ρ p hp hne ho h => hk'.2 (hf ρ p hp hne k hk ho h)⟩

/-- **While a leader is strictly inside no follower gets a new target**: the reading of its signal would be `1/2` or more below `X`, and two followers of different colours would be at it. -/
theorem still (C : Fog x col e b b' l l' g g' i a G X d) (n6 : 6 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hj : Inner n (x j).1) (hT : Turn col x j ρ z) (off : ∃ β p, Leads x β p ∧ (x p).1 ≠ β) : z = x j := by
  by_contra hz
  obtain ⟨β, q, Ξ, k, R, -, -⟩ := SevenLateSignals.gate_both C.tm n6 C.even hW C.calm hj.foll hT hz off
  have hq : (x q).1 ≠ β := fun h => SevenMixed.sig_off R.lead.1 (C.tm.onCol hj.foll) R.own hj.foll R.k1 R.k2 ((congrArg Prod.fst R.point).symm.trans h)
  have lowq := C.low R.lead hq
  obtain ⟨σ, A, D, -, -, hD, hN, -, F⟩ := sig_form R.lead.1 (C.tm.onCol hj.foll) R.own hj.foll R.k1 R.k2
  have p2 : (x q).2 = Ξ - D := by have := R.point; rw [F Ξ] at this; exact congrArg Prod.snd this
  have hD' : D ≤ 1 / 3 := by nlinarith [sq_nonneg A]
  obtain ⟨v, v', hv, hv', hc, hk⟩ := C.two_beside Ξ j R.lead hq
  have spot : ∀ k, k = v ∨ k = v' → G k → (x k).2 = Ξ ∨ (x k).2 = rowOf col Ξ k := fun k h1 h2 => by
    obtain ⟨h3, h4⟩ := hk k h1
    exact (R.other k (C.win k h2).1.foll h3).resolve_right fun ⟨_, _, ρ, p, hp, ho, hne, h⟩ => h4 ρ p hp hne ho h
  exact clash C.small hc (C.win v hv).2 (C.win v' hv').2 (by linarith) (spot v (.inl rfl) hv) (spot v' (.inr rfl) hv')

/-- The follower `i` is not one of the free ones. -/
theorem other (C : Fog x col e b b' l l' g g' i a G X d) {k : Fin n} (hk : k = g ∨ k = g') : k ≠ i := by
  rintro rfl
  obtain ⟨-, h1, h2⟩ := C.free k hk
  have := C.small
  exact far_row C.small C.mem C.ne C.band (by linarith) le_rfl (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **No leader has a good view**: in a final phase one of the free followers would be on its row, and `i` within `1/4` of its own; in a service each follower beside the called ones would be at the reading or on its row. -/
theorem blind (C : Fog x col e b b' l l' g g' i a G X d) (hp : Leads x β p) : ¬ Snd col x p := by
  have sm := C.small
  rintro ⟨c, hcK, -, Ξ, hI | hF⟩
  · obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm hp hI
    obtain ⟨v, v', hv, hv', hc, hk⟩ := C.two_left Ξ
    have spot : ∀ k, k = v ∨ k = v' → G k → (x k).2 = Ξ ∨ (x k).2 = rowOf col Ξ k := fun k h1 h2 => by
      rcases (S.foll k (C.win k h2).1.foll).2 with ⟨-, h⟩ | ⟨-, -, -, ρ, q, hq, ho, h, -⟩
      · exact h
      · exact absurd h (hk k h1 ρ q hq ho)
    have hv1 := spot v (.inl rfl) hv
    have hv2 := spot v' (.inr rfl) hv'
    by_cases off : ∃ ρ q, Leads x ρ q ∧ (x q).1 ≠ ρ
    · obtain ⟨ρ, q, hq, hne⟩ := off
      have h1 := C.low hq hne
      obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead ρ q hq
      have h2 := (C.tm.way_facts (col := col) (Ξ := Ξ) hq.1 hf ho s0 s1).2.2.2.1
      rw [← ex] at h2
      exact clash C.small hc (C.win v hv).2 (C.win v' hv').2 (by linarith) hv1 hv2
    push Not at off
    -- all leaders are on their base columns, so every follower is at the reading or on its row
    have all : ∀ k, Inner n (x k).1 → (x k).2 = Ξ ∨ gap col x Ξ k = 0 := fun k hk => by
      rcases (S.foll k hk.foll).2 with ⟨-, h⟩ | ⟨-, -, -, ρ, q, hq, ho, h, -⟩
      · exact h.imp id fun h => sub_eq_zero.2 h
      · exact absurd h (C.home_no hq (off ρ q hq) hk.foll ho)
    have range : X - 1 / 2 < Ξ := not_le.1 fun h => clash C.small hc (C.win v hv).2 (C.win v' hv').2 h hv1 hv2
    obtain ⟨mg, g1, g2⟩ := C.free g (.inl rfl)
    have rg := height col x X g
    have kg : (1 : ℝ) ≤ rk (palette col) (col g) := by exact_mod_cast rk_pos (mem_palette col g)
    have hg := (all g mg.1).resolve_left fun h => by linarith
    rw [SevenLastHomeFew.gap_shift (X := X)] at hg
    rcases all i C.hi with h | h
    · have ka : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos C.mem
      have h1 := C.band.2
      unfold row at h1
      linarith
    · exact far_row C.small C.mem C.ne C.band (Z := Ξ) (by linarith) (by linarith) (by rw [h, abs_zero]; norm_num)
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
    obtain ⟨-, g1, g2⟩ := C.free f hf
    rw [SevenLastHomeFew.gap_shift (X := X)] at h0
    have h := SevenSeenInside.final_near hF C.hi (ne_of C.tm C.hi.foll hp)
    rw [lev_gap] at h
    exact far_row C.small C.mem C.ne C.band (by linarith) (by linarith) h

/-- With both leaders on their base columns the places are those of `Room`. -/
theorem room (C : Fog x col e b b' l l' g g' i a G X d) (h : (x l).1 = b) (h' : (x l').1 = b') : Room x col e b b' l l' g g' X d :=
  ⟨C.tm, C.even, C.lead, C.lead', C.two, C.inn, h, h', C.small, C.gg, C.free⟩

/-- **In the view of `i` one of `g`, `g'` is on its row.**  One that is not is, beside `i`, the closest one to a leader of its colour, and `i` is closer; for both this gives two leaders, and `i` would be closer to both ends than a robot between them. -/
theorem on_row (C : Fog x col e b b' l l' g g' i a G X d) {a' : Fin m} (V : Views col x i a' Z) : ∃ f, (f = g ∨ f = g') ∧ gap col x Z f = 0 := by
  by_contra hn
  push Not at hn
  have off : ∀ f, f = g ∨ f = g' → ∃ β p, Leads x β p ∧ (∀ k, k ≠ i → Inner n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) ∧ col i = col f ∧ |(x i).1 - β| < |(x f).1 - β| := fun f hf => by
    obtain ⟨β, p, hp, hc, -, H, -⟩ := (V.others f (C.other hf) (C.free f hf).1.1.foll).2 (hn f hf)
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
  have h1 := H₁ g' (C.other (.inr rfl)) mg' cc
  have h2 := H₂ g (C.other (.inl rfl)) mg cc.symm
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
    linarith [sum i C.hi, sum g mg]

/-- **A *Look* of `i` keeps it in the band of the foreign colour**, both leaders on their base columns: it takes the same colour again. -/
theorem astray (C : Fog x col e b b' l l' g g' i a G X d) (h : (x l).1 = b) (h' : (x l').1 = b') (hT : Turn col x i ρ z) : Band col X d a z.2 := by
  have sm := C.small
  obtain ⟨w1, w2⟩ := C.band
  rcases SevenLastFalls.look_read C.tm C.even C.hi.foll hT (C.room h h').homes with h | ⟨a', Z, V, β, s, b0, b1, ez, hs, -⟩
  · rw [h]; exact ⟨w1, w2⟩
  obtain ⟨f, hf, e0⟩ := C.on_row V
  obtain ⟨-, g1, g2⟩ := C.free f hf
  rw [SevenLastHomeFew.gap_shift (X := X)] at e0
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  obtain rfl : a' = a := rk_close V.mem C.mem (by
    unfold row at o1 o2 w1 w2
    exact abs_lt.2 ⟨by linarith, by linarith⟩)
  have er : row Z (rk (palette col) a') = row X (rk (palette col) a') + (Z - X) := by unfold row; ring
  have key : z.2 - row X (rk (palette col) a') = ((x i).2 - row X (rk (palette col) a')) + β * (((Z - X) + s) - ((x i).2 - row X (rk (palette col) a'))) := by
    rw [ez, er]; ring
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  unfold Band
  rw [key]
  exact hull w1 w2 (by linarith) (by linarith) b0 b1

end Fog

end static

/-! ## 2. From such a state the start is over in time -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i j : Fin w.1.n} {a : Fin w.1.m} {G : Fin w.1.n → Prop} {s t T N J : ℕ} {H X d : ℝ}

/-- The leader `p` of the base `β` is not strictly inside, and its target neither. -/
def Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop := 0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1

/-- The leader `p` and its target are at `X - 5/6` or lower. -/
def Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop := (plc r α c t p).2 ≤ X - 5 / 6 ∧ (tgt r α c t p).2 ≤ X - 5 / 6

/-- **The state**, places and targets.  Two free followers `g`, `g'` at most `d < 1/4` below their rows under `X` and not above (`pair`); a set `G` of followers in the window (`win`), two of them of different colours (`hue`); a follower `i`
in the band of a colour `a` that is not its own (`band`); the leaders `Held`, or `l'` `Sunk` and `G` with two colours beside each robot, or both `Sunk` and `G` with two colours beside any two robots (`side`). -/
structure Astray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' i : Fin w.1.n) (a : Fin w.1.m) (G : Fin w.1.n → Prop) (X d : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  gg : g ≠ g'
  hue : ∃ u u', G u ∧ G u' ∧ w.1.col u ≠ w.1.col u'
  pair : ∀ k, k = g ∨ k = g' → Free (plc r α c t) w.1.col b b' l l' k ∧ (-d ≤ gap w.1.col (plc r α c t) X k ∧ gap w.1.col (plc r α c t) X k ≤ 0) ∧
    (-d ≤ gap w.1.col (tgt r α c t) X k ∧ gap w.1.col (tgt r α c t) X k ≤ 0)
  win : ∀ k, G k → Inner w.1.n (plc r α c t k).1 ∧ Win w.1.col (plc r α c t) X d k ∧ Win w.1.col (tgt r α c t) X d k
  mem : a ∈ palette w.1.col
  ne : a ≠ w.1.col i
  hi : Inner w.1.n (plc r α c t i).1
  band : Band w.1.col X d a (plc r α c t i).2 ∧ Band w.1.col X d a (tgt r α c t i).2
  side : (Held r α c b l t ∧ (Held r α c b' l' t ∨ (Sunk r α c X l' t ∧ Beside w.1.col G))) ∨ (Sunk r α c X l t ∧ Sunk r α c X l' t ∧ Beside2 w.1.col G)

/-- `Held` and `Sunk` last through one event, if the leader has no good view and there is no homecoming. -/
theorem lead_next (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') :
    (Held r α c b' l' t → Held r α c b' l' (t + 1)) ∧ (Sunk r α c X l' t → Sunk r α c X l' (t + 1)) := by
  unfold Held Sunk
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
    · show 0 ≤ offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 h2, mul_nonneg (sub_nonneg.2 b1) h1]
    · show _ + β * (_ - _) ≤ _
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
  · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
    rw [e1]
    exact ⟨fun ⟨h1, _⟩ => ⟨h1, (le_min (by norm_num) h1).trans m1⟩, fun ⟨h1, _⟩ => ⟨h1, m2.trans h1⟩⟩

/-- A height between two bounds, place and target, stays there through one event, if a *Look* keeps it there. -/
theorem keep (D : Duo r α c e b b' l l') {y lo hi : ℝ} (h1 : lo ≤ (plc r α c t j).2 - y ∧ (plc r α c t j).2 - y ≤ hi) (h2 : lo ≤ (tgt r α c t j).2 - y ∧ (tgt r α c t j).2 - y ≤ hi)
    (h3 : Turn w.1.col (plc r α c t) j (δ / α) (tgt r α c (t + 1) j) → lo ≤ (tgt r α c (t + 1) j).2 - y ∧ (tgt r α c (t + 1) j).2 - y ≤ hi) :
    (lo ≤ (plc r α c (t + 1) j).2 - y ∧ (plc r α c (t + 1) j).2 - y ≤ hi) ∧ (lo ≤ (tgt r α c (t + 1) j).2 - y ∧ (tgt r α c (t + 1) j).2 - y ≤ hi) := by
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · rw [e1, e2]
    have e3 : (partWay (plc r α c t j) (tgt r α c t j) β).2 - y = ((plc r α c t j).2 - y) + β * (((tgt r α c t j).2 - y) - ((plc r α c t j).2 - y)) := by
      show _ + β * (_ - _) - _ = _; ring
    rw [e3]
    exact ⟨hull h1.1 h1.2 h2.1 h2.2 b0 b1, h2⟩
  · rw [e1]; exact ⟨h1, h3 hT⟩

namespace Astray

theorem calm (S : Astray r α c b b' l l' g g' i a G X d t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  obtain ⟨u, u', hu, hu', hc⟩ := S.hue
  exact no_home S.small (S.win u hu).1 (S.win u' hu').1 hc (S.win u hu).2.1 (S.win u' hu').2.1

/-- While no leader is outside the places are those of `Fog`. -/
theorem fog (S : Astray r α c b b' l l' g g' i a G X d t) (D : Duo r α c e b b' l l') (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    Fog (plc r α c t) w.1.col e b b' l l' g g' i a G X d := by
  refine ⟨SevenLastMono.team_in D z z', D.even, D.lead t, D.lead' t, fun β p hp => D.third hp, fun β p hp => ?_, S.small, S.gg, fun k hk => ⟨(S.pair k hk).1, (S.pair k hk).2.1⟩,
    fun k hk => ⟨(S.win k hk).1, (S.win k hk).2.1⟩, S.hue, S.mem, S.ne, S.hi, S.band.1, ?_⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']
  · have hb : Held r α c b l t → (plc r α c t l).1 = b := fun h => offs_inj D.b0 ((le_antisymm z h.1).trans (offs_base D.b0).symm)
    have hb' : Held r α c b' l' t → (plc r α c t l').1 = b' := fun h => offs_inj D.b0' ((le_antisymm z' h.1).trans (offs_base D.b0').symm)
    rcases S.side with ⟨h, h' | ⟨h', hB⟩⟩ | ⟨h, h', hB⟩
    exacts [.inl ⟨hb h, hb' h'⟩, .inr (.inl ⟨hb h, h'.1, hB⟩), .inr (.inr ⟨h.1, h'.1, hB⟩)]

/-- **No leader has a good view.** -/
theorem blind (S : Astray r α c b b' l l' g g' i a G X d t) (D : Duo r α c e b b' l l') : ¬ Snd w.1.col (plc r α c t) l ∧ ¬ Snd w.1.col (plc r α c t) l' := by
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact ⟨SevenMixed.out_not_snd (D.lead t) z D.b0 l, SevenMixed.out_not_snd (D.lead t) z D.b0 l'⟩
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact ⟨SevenMixed.out_not_snd (D.lead' t) z' D.b0' l, SevenMixed.out_not_snd (D.lead' t) z' D.b0' l'⟩
  · exact ⟨(S.fog D z z').blind (D.lead t), (S.fog D z z').blind (D.lead' t)⟩

/-- A follower that looks stays, or both leaders are on their base columns. -/
theorem turn (S : Astray r α c b b' l l' g g' i a G X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hj : Inner w.1.n (plc r α c t j).1) (hT : Turn w.1.col (plc r α c t) j (δ / α) (tgt r α c (t + 1) j)) :
    tgt r α c (t + 1) j = plc r α c t j ∨ ((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b' ∧ Fog (plc r α c t) w.1.col e b b' l l' g g' i a G X d) := by
  have D := O.duo
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead' t) z')
  have C := S.fog D z z'
  have n6 : 6 ≤ w.1.n := by
    have h5 := D.n5
    have : w.1.n ≠ 5 := fun h => D.even (by rw [h]; decide)
    omega
  by_cases h : (plc r α c t l).1 = b
  · by_cases h' : (plc r α c t l').1 = b'
    · exact .inr ⟨h, h', C⟩
    · exact .inl (C.still n6 (O.no_wait ht) hj hT ⟨b', l', D.lead' t, h'⟩)
  · exact .inl (C.still n6 (O.no_wait ht) hj hT ⟨b, l, D.lead t, h⟩)

/-- A *Look* of `g` or `g'` keeps its height. -/
theorem rest (S : Astray r α c b b' l l' g g' i a G X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hj : j = g ∨ j = g') (hT : Turn w.1.col (plc r α c t) j (δ / α) (tgt r α c (t + 1) j)) :
    (tgt r α c (t + 1) j).2 = (plc r α c t j).2 := by
  obtain ⟨hf, ⟨h1, h2⟩, -⟩ := S.pair j hj
  rcases S.turn O ht hf.1 hT with h | ⟨h, h', C⟩
  · rw [h]
  · exact ((C.room h h').foll hf.1 ⟨by linarith, by linarith⟩ hT).2 hf

/-- **The state lasts**, while the start is open. -/
theorem next (S : Astray r α c b b' l l' g g' i a G X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : Astray r α c b b' l l' g g' i a G X d (t + 1) := by
  have D := O.duo
  obtain ⟨bl, bl'⟩ := S.blind D
  refine ⟨S.small, S.gg, S.hue, fun k hk => ?_, fun k hk => ?_, S.mem, S.ne, D.inner (t + 1) S.hi, ?_, ?_⟩
  · obtain ⟨hf, h1, h2⟩ := S.pair k hk
    exact ⟨SevenLastHomeFar.free_same D (t + 1) hf, keep (y := rowOf w.1.col X k) D h1 h2 fun hT => by rw [S.rest O ht hk hT]; exact h1⟩
  · obtain ⟨hj, h1, h2⟩ := S.win k hk
    refine ⟨D.inner (t + 1) hj, keep (y := rowOf w.1.col X k) D h1 h2 fun hT => ?_⟩
    rcases S.turn O ht hj hT with h | ⟨h, h', C⟩
    · rw [h]; exact h1
    · have h3 := ((C.room h h').foll hj h1 hT).1
      have h4 : (tgt r α c (t + 1) k).2 - rowOf w.1.col X k = gap w.1.col (plc r α c t) X k + ((tgt r α c (t + 1) k).2 - (plc r α c t k).2) := by unfold gap; ring
      rw [h4]; exact h3
  · exact keep (y := row X (rk (palette w.1.col) a)) D S.band.1 S.band.2 fun hT => by
      rcases S.turn O ht S.hi hT with h | ⟨h, h', C⟩
      · rw [h]; exact S.band.1
      · exact C.astray h h' hT
  · obtain ⟨n1, n2⟩ := lead_next (X := X) D.symm S.calm bl
    obtain ⟨n3, n4⟩ := lead_next (X := X) D S.calm bl'
    exact S.side.imp (fun ⟨h, h'⟩ => ⟨n1 h, h'.imp n3 fun ⟨k, hB⟩ => ⟨n4 k, hB⟩⟩) fun ⟨h, h', hB⟩ => ⟨n2 h, n4 h', hB⟩

end Astray

/-- Epochs from `Astray` to `Over`: one in which `g` comes to rest, and those of a blind leader. -/
def strayEpochs (J N : ℕ) : ℕ := 1 + (J + (N + 2 + 1) + 1)

/-- **The start is over in time from `Astray`**, a statement on the state at `t` only, whatever the scheduler does after `t`; even `n`, any colours: no leader ever has a good view again. -/
theorem over_of_astray (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Astray r α c b b' l l' g g' i a G X d t) (hE : r.EpochsBetween (strayEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  have h2 := epochs_le hE
  have all : ∀ τ, t ≤ τ → τ ≤ T → Astray r α c b b' l l' g g' i a G X d τ := by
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
  exact SevenLastHomeAlone.blind_over (g := g) (y := (plc r α c q g).2) (v := q) O hH hN hJ (D.inner 0 (S.pair g (.inl rfl)).1.1) (fun τ a1 a2 => (all τ (by omega) a2).calm)
    (fun τ a1 a2 _ => ((all τ (by omega) a2).blind D).2) rest (epochs_earlier (by omega) hE)

/-! ## 3. A foreign colour is read -/

/-- **All sturdy followers but two have one colour.** -/
def Lean2 (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop :=
  ∃ i j, ∀ v v', (v ≠ i ∧ v ≠ j) → (v' ≠ i ∧ v' ≠ j) → Sturdy r α c X t v → Sturdy r α c X t v' → w.1.col v = w.1.col v'

/-- **A foreign colour is read, both leaders home**: over in time, if `Sparse` fails and no target of a leader is strictly inside; or `l'` is at `X - 5/6` or lower with a target not above it, and `Lean` fails; or this holds for both leaders, and `Lean2`
fails.  `sink` is what `at_step` gives. -/
theorem over_of_foreign (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (h : Foreign r α c X t) (rich : ¬ Sparse r α c b b' l l' X t)
    (aim : (0 ≤ offs b (tgt r α c t l).1 ∧ (0 ≤ offs b' (tgt r α c t l').1 ∨ (Sunk r α c X l' t ∧ ¬ Lean r α c X t))) ∨ (Sunk r α c X l t ∧ Sunk r α c X l' t ∧ ¬ Lean2 r α c X t))
    (hE : r.EpochsBetween (strayEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  obtain ⟨i, a, hc, V, ne, -⟩ := h
  obtain ⟨h1, h2⟩ := not_or.1 rich
  push Not at h1 h2
  obtain ⟨g, g', hg, hg', a1, a2, gg⟩ := h1
  obtain ⟨u, u', hu, hu', huc⟩ := h2
  have le0 : ∀ {k}, OnRow r α c b b' l l' X t k → gap w.1.col (tgt r α c t) X k ≤ 0 := fun {k} hk => by
    have h3 := sink k hk.1.1
    have h4 := hk.2
    unfold gap at h4 ⊢; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = max (-gap w.1.col (tgt r α c t) X g) (-gap w.1.col (tgt r α c t) X g') := ⟨_, rfl⟩
  have d1 : -gap w.1.col (tgt r α c t) X g ≤ d := hd ▸ le_max_left _ _
  have d2 : -gap w.1.col (tgt r α c t) X g' ≤ d := hd ▸ le_max_right _ _
  have d0 : 0 ≤ d := by linarith [le0 hg]
  have wide : ∀ {y : Fin w.1.n → ℝ × ℝ} {i}, |gap w.1.col y X i| ≤ 1 / 4 → Win w.1.col y X d i := fun h => ⟨by linarith [(abs_le.1 h).1], (abs_le.1 h).2⟩
  have hb : Band w.1.col X d a (plc r α c t i).2 := by
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    exact ⟨by linarith, o2⟩
  have z : 0 ≤ offs b (plc r α c t l).1 := by rw [home, offs_base D.b0]
  have z' : 0 ≤ offs b' (plc r α c t l').1 := by rw [home', offs_base D.b0']
  refine over_of_astray (g := g) (g' := g') (i := i) (a := a) (G := Sturdy r α c X t) (X := X) (d := d) D hF hH hN hJ
    ⟨?_, gg, ⟨u, u', hu, hu', huc⟩, fun k hk => ?_, fun k hk => ⟨hk.1, wide hk.2.1, wide hk.2.2⟩, V.mem, ne, hc.1, ⟨hb, by rw [(D.look hc.2.1).1]; exact hb⟩, ?_⟩ hE
  · rw [hd]; exact max_lt (by linarith) (by linarith)
  · rcases hk with rfl | rfl
    · exact ⟨hg.1, by rw [hg.2]; exact ⟨by linarith, le_rfl⟩, by linarith, le0 hg⟩
    · exact ⟨hg'.1, by rw [hg'.2]; exact ⟨by linarith, le_rfl⟩, by linarith, le0 hg'⟩
  · refine aim.imp (fun ⟨k, k'⟩ => ⟨⟨z, k⟩, k'.imp (fun k' => ⟨z', k'⟩) fun ⟨k', hL⟩ => ⟨k', fun j => ?_⟩⟩) fun ⟨k, k', hL⟩ => ⟨k, k', fun i j => ?_⟩
    · unfold Lean at hL
      push Not at hL
      obtain ⟨v, v', h1, h2, h3, h4, h5⟩ := hL j
      exact ⟨v, v', h1, h2, h3, h4, h5⟩
    · unfold Lean2 at hL
      push Not at hL
      obtain ⟨v, v', h1, h2, h3, h4, h5⟩ := hL i j
      exact ⟨v, v', h1, h2, h3, h4, h5⟩

/-! ## 4. The last look of a leader at home whose target is strictly inside -/

/-- For even `n ≥ 10` every leader has four followers. -/
theorem half_four {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} (h : Team x col e) (ho : ¬ Odd n) (hn : 10 ≤ n) (hb : Base n b) : 4 ≤ (halfOf x b).card := DupHalfFour.half_four_of h ho hn hb

/-- **One look**: a leader exactly on its base column that gets a target off this column in a good view sees a service under its own height. -/
theorem serve_view {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ : ℝ} {l : Fin n} {z : ℝ × ℝ} (h : Team x col e) (hc : Settle.Cells x e) (hn : 6 ≤ n) (ho : ¬ Odd n)
    (hl : Leads x b l) (hT : Turn col x l ρ z) (hS : Snd col x l) (hin : ∀ β p, Leads x β p → offs β (x p).1 ≤ 0) (hx : (x l).1 = b) (hz : z.1 ≠ b) : Serve col x x (x l).2 := by
  have hout : ∀ β p, Leads x β p → ¬ Outside β (x p).1 := fun β p hp => not_out (SevenRowGroups.ne_zero h.n5 ho hp.1) (hin β p hp)
  obtain ⟨a, ha, -, Ξ, hI | hI⟩ := hS
  swap
  · obtain ⟨zt, β, -, -, e1, -, h1⟩ := SevenSeenOver.lead_go h ho hl hT (SevenLooseOver.no_home hin ho h.n5) (SevenLooseOver.no_wait hl hin) hout ha hI (SevenLooseInner.row_ex h hc hn ho hl hI)
    have h2 : zt.1 = b := by rcases h1 with ⟨-, h1⟩ | ⟨-, h1, -⟩; exacts [congrArg Prod.fst h1, h1]
    refine absurd ?_ hz
    rw [e1]; unfold partWay; simp only [hx, h2]; ring
  have S := (SevenSeenService.serve_of h hl hI).1
  obtain ⟨g, hg, hog, s, -, s0, s1, -, -, ex, -⟩ := S.lead b l hl
  have ev : x l = (b, Ξ) := by rw [ex]; exact Service.onWay_col h hl.1 hg hog s0 s1 (by rw [← ex]; exact hx)
  rw [show (x l).2 = Ξ by rw [ev]]
  exact S

/-- **From the last rest to `t`**: all rest at `s₀`; `Loose`, no leader outside, and no last step before `t`. -/
structure Past (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s₀ t : ℕ) : Prop where
  le : s₀ ≤ t
  rest : tgt r α c s₀ = plc r α c s₀
  loose : ∀ v, s₀ ≤ v → v ≤ t → SevenLooseReturn.Loose r α c b b' l l' v
  inn : ∀ v, s₀ ≤ v → v ≤ t → SevenLastHomeInside.Within r α c b b' l l' v
  first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v

namespace Past

variable {s₀ u v : ℕ}

theorem symm (P : Past r α c b b' l l' s₀ t) : Past r α c b' b l' l s₀ t := ⟨P.le, P.rest, fun v h1 h2 => (P.loose v h1 h2).symm, fun v h1 h2 => (P.inn v h1 h2).symm, P.first⟩

theorem of (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) : ∃ s₀, Past r α c b b' l l' s₀ t := by
  have D := O.duo
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have L := SevenLooseReturn.loose_on (N := N) O hB0 hR (by linarith) hE' h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h))
  refine ⟨s₀, h1, h3, L, fun u h5 h6 => ?_, h4⟩
  have h7 : ¬ (0 < offs b (plc r α c u l).1 ∨ 0 < offs b' (plc r α c u l').1) := fun h => by
    obtain ⟨v, hv, h⟩ := SevenLooseReturn.over_of_place_out D O.frame hH hN (L u h5 h6) h (epochs_earlier h6 hE)
    exact O.opn v hv h
  exact ⟨not_lt.1 fun h => h7 (.inl h), not_lt.1 fun h => h7 (.inr h)⟩

theorem team (P : Past r α c b b' l l' s₀ t) (D : Duo r α c e b b' l l') (h1 : s₀ ≤ v) (h2 : v ≤ t) : Team (plc r α c v) w.1.col e := SevenLastMono.team_in D (P.inn v h1 h2).1 (P.inn v h1 h2).2

/-- **The last look of `l'`**: it was at the place where it is at `t`, and has been there since; it saw a service under its height. -/
theorem look (P : Past r α c b b' l l' s₀ t) (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) :
    ∃ u, s₀ ≤ u ∧ u < t ∧ (∀ v, u ≤ v → v ≤ t → plc r α c v l' = plc r α c t l') ∧ Serve w.1.col (plc r α c u) (plc r α c u) (plc r α c t l').2 := by
  have key : ∀ x, s₀ ≤ x → x ≤ t → offs b' (plc r α c x l').1 = 0 → offs b' (tgt r α c x l').1 < 0 →
      ∃ u, s₀ ≤ u ∧ u < x ∧ r.Looks u l' ∧ tgt r α c x l' = tgt r α c (u + 1) l' ∧ ∀ v, u ≤ v → v ≤ x → plc r α c v l' = plc r α c x l' := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => intro _ h1 h2; rw [P.rest, h1] at h2; exact absurd h2 (lt_irrefl _)
    | succ x hx ih =>
      intro hxt h1 h2
      rcases D.one x l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2] at h2
        have h3 : (1 - β) * offs b' (plc r α c x l').1 + β * offs b' (tgt r α c x l').1 = 0 := by
          rw [e1] at h1
          have h1 : offs b' ((plc r α c x l').1 + β * ((tgt r α c x l').1 - (plc r α c x l').1)) = 0 := h1
          rw [offs_mix D.b0'] at h1; linarith
        have h4 := (P.inn x hx (by omega)).2
        have h5 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 b1) h4
        have h6 := mul_nonpos_of_nonneg_of_nonpos b0 h2.le
        obtain rfl : β = 0 := (mul_eq_zero.1 (le_antisymm h6 (by linarith))).resolve_right h2.ne
        have e3 : plc r α c (x + 1) l' = plc r α c x l' := by rw [e1]; exact SevenRowGroups.part_zero
        obtain ⟨u, u1, u2, u3, u4, u5⟩ := ih (by omega) (by rw [← e3]; exact h1) h2
        refine ⟨u, u1, by omega, u3, e2.trans u4, fun v v1 v2 => ?_⟩
        rcases v2.lt_or_eq with h | rfl
        · rw [e3]; exact u5 v v1 (by omega)
        · rfl
      · refine ⟨x, hx, Nat.lt_succ_self x, hl, rfl, fun v v1 v2 => ?_⟩
        obtain rfl | rfl : v = x ∨ v = x + 1 := by omega
        · rw [e1]
        · rfl
  obtain ⟨u, u1, u2, u3, u4, u5⟩ := key t P.le le_rfl (by rw [home', offs_base D.b0']) inw
  have hin := (P.inn u u1 u2.le).all D
  have eu := u5 u le_rfl u2.le
  have hx : (plc r α c u l').1 = b' := by rw [eu]; exact home'
  rw [u4] at inw
  have hS : Snd w.1.col (plc r α c u) l' := by
    by_contra hS
    have h1 := (D.bad_mono u3 ⟨SevenLooseOver.no_home hin D.even D.n5, hS⟩).1
    rw [hx, offs_base D.b0', min_eq_right (by norm_num)] at h1
    linarith
  refine ⟨u, u1, u2, u5, ?_⟩
  rw [← eu]
  exact serve_view (P.team D u1 u2.le) (D.cells u) n6 D.even (D.lead' u) (D.look u3).2.2 hS hin hx fun h => by rw [h, offs_base D.b0'] at inw; exact lt_irrefl _ inw

/-- **Both leaders at home with their targets strictly inside are at one height**: the later look of the two saw a service, with the other leader on its base column, so at the reading. -/
theorem level (P : Past r α c b b' l l' s₀ t) (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b (tgt r α c t l).1 < 0) (inw' : offs b' (tgt r α c t l').1 < 0) : (plc r α c t l).2 = (plc r α c t l').2 := by
  have at_top : ∀ {u β p Ξ}, s₀ ≤ u → u ≤ t → Leads (plc r α c u) β p → (plc r α c u p).1 = β → Serve w.1.col (plc r α c u) (plc r α c u) Ξ → (plc r α c u p).2 = Ξ := fun {u β p Ξ} h1 h2 hp hx S => by
    obtain ⟨g, hg, hog, s, -, s0, s1, -, -, ex, -⟩ := S.lead β p hp
    have ev : plc r α c u p = (β, Ξ) := by rw [ex]; exact Service.onWay_col (P.team D h1 h2) hp.1 hg hog s0 s1 (by rw [← ex]; exact hx)
    rw [ev]
  obtain ⟨u, u1, u2, u3, S⟩ := P.symm.look D.symm n6 home inw
  obtain ⟨u', u1', u2', u3', S'⟩ := P.look D n6 home' inw'
  rcases le_total u u' with h | h
  · have e1 := u3 u' h u2'.le
    have := at_top u1' u2'.le (D.lead u') (by rw [e1]; exact home) S'
    rwa [e1] at this
  · have e1 := u3' u h u2.le
    have := at_top u1 u2.le (D.lead' u) (by rw [e1]; exact home') S
    rw [e1] at this; exact this.symm

/-- **A follower that is not nearer than one at the height of its leader rests** (`SevenLastHomeInside.Flow.nearer` for a run), `g` nearer to `b'` than `j`. -/
theorem rests (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (h1 : s₀ ≤ u) (h2 : u ≤ t) (hj : j ∈ halfOf (plc r α c u) b') (hg : g ∈ halfOf (plc r α c u) b')
    (near : |(plc r α c u g).1 - b'| < |(plc r α c u j).1 - b'|) (up : (plc r α c u l').2 ≤ (plc r α c u g).2) : (tgt r α c u j).2 = (plc r α c u j).2 := by
  have D := O.duo
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 hB0 hR (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  have tm₀ := P.team D le_rfl P.le
  have tm := P.team D h1 h2
  have hh : ∀ {k}, k ∈ halfOf (plc r α c u) b' → k ∈ halfOf (plc r α c s₀) b' := fun hk => (SevenSeenService.same_half tm₀ tm).2 (mem_half.1 hk)
  have inn : ∀ {k}, k ∈ halfOf (plc r α c u) b' → Inner w.1.n (plc r α c 0 k).1 := fun hk => D.inner 0 (inner_of tm (mem_half.1 hk).1)
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  refine le_antisymm ((P.loose u h1 h2).sink j (inner_of tm (mem_half.1 hj).1)) (not_lt.1 fun pend => ?_)
  have := (R.flow V.mem V.min hq).nearer (hh hj) h1 h2 pend (hh hg) (by
    show |(plc r α c s₀ g).1 - b'| < |(plc r α c s₀ j).1 - b'|
    rw [D.column s₀ (inner_of tm (mem_half.1 hg).1), D.column s₀ (inner_of tm (mem_half.1 hj).1)]
    exact near)
  exact absurd up (not_le.2 this)

end Past

/-! ## 5. The halves at the first last step, all places near the rows -/

/-- **`Flat` leaves at most three followers of other colours in the half of `l`.**  At the last look `u` of `l'` each follower of this half was at the height `Y` of `l'`, but for one that `l` called; on its row under `Y` it would be too low at `t`.
Of three at `Y` the two farther ones rest at `u`, and none of them is called before `t`: the reading would be `Y`, and the nearest one on its row under `Y`.  So they are at `Y` at `t`, in the colour of the half of `l'`. -/
theorem flat_few {s₀ : ℕ} (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (F : Flat r α c b' l' a t) : ((halfOf (plc r α c t) b).filter fun f => w.1.col f ≠ a).card ≤ 3 := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  by_contra hc
  obtain ⟨u, u1, u2, u3, S⟩ := P.look D n6 home' inw
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (plc r α c t l').2 := ⟨_, rfl⟩
  rw [← hY] at S
  have tmt := P.team D P.le le_rfl
  have tmu := P.team D u1 u2.le
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tmt D.even n8 (D.lead' t).1))
  obtain ⟨ca, ky, -⟩ := F k₀ hk₀
  rw [← hY] at ky
  have i₀ : Inner w.1.n (plc r α c t k₀).1 := inner_of tmt (mem_half.1 hk₀).1
  have sink : ∀ {j v v'}, Inner w.1.n (plc r α c t j).1 → s₀ ≤ v → v ≤ v' → v' ≤ t → (plc r α c v' j).2 ≤ (plc r α c v j).2 := fun {j v v'} hj h1 h2 h3 =>
    SevenLastOutsideOld.sinks D P.loose (D.inner 0 hj) v v' h1 h2 h3
  have upper : ∀ {j}, Inner w.1.n (plc r α c t j).1 → (plc r α c u j).2 ≤ Y := fun {j} hj => by
    rcases (S.foll j (D.inner u hj).foll).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
    · exact h.le
    · rw [h]; linarith [rowOf_le w.1.col Y j]
    · exact h
  have kv : ∀ {v}, u ≤ v → v ≤ t → (plc r α c v k₀).2 = Y := fun {v} h1 h2 => le_antisymm ((sink i₀ u1 h1 h2).trans (upper i₀)) (by rw [← ky]; exact sink i₀ (by omega) h2 le_rfl)
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k₀) := by exact_mod_cast rk_pos (mem_palette w.1.col k₀)
  -- nobody is on its row under `Y` between `u` and `t`
  have low : ∀ {j v}, Inner w.1.n (plc r α c t j).1 → u ≤ v → v ≤ t → (plc r α c v j).2 ≠ rowOf w.1.col Y j := fun {j v} hj h1 h2 h => by
    have h3 := sink hj (by omega) h2 le_rfl
    have r1 := height w.1.col (plc r α c t) X j
    have r2 := height w.1.col (plc r α c t) X k₀
    obtain ⟨a1, -⟩ := abs_le.1 (near j hj)
    obtain ⟨-, a2⟩ := abs_le.1 (near k₀ i₀)
    unfold rowOf row at h
    linarith
  -- the followers of the half of `l`
  have mem : ∀ {f} v, f ∈ halfOf (plc r α c t) b → Inner w.1.n (plc r α c v f).1 ∧ Own b (plc r α c v f).1 := fun {f} v hf => by
    have h1 := inner_of tmt (mem_half.1 hf).1
    exact ⟨D.inner v h1, by rw [D.column v h1]; exact (mem_half.1 hf).2⟩
  obtain ⟨f₀, hf₀⟩ := signal_once (col := w.1.col) tmu (D.lead u).1 (plc r α c u l) Y
  obtain ⟨B, hB⟩ : ∃ B, B = ((halfOf (plc r α c t) b).filter fun f => w.1.col f ≠ a).erase f₀ := ⟨_, rfl⟩
  have cB : 3 ≤ B.card := by rw [hB]; have := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c t) b).filter fun f => w.1.col f ≠ a) (a := f₀); omega
  have mB : ∀ {f}, f ∈ B → f ∈ halfOf (plc r α c t) b ∧ w.1.col f ≠ a ∧ (plc r α c u f).2 = Y := fun {f} hf => by
    rw [hB] at hf
    obtain ⟨h0, hf⟩ := Finset.mem_erase.1 hf
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
    refine ⟨h1, h2, ?_⟩
    obtain ⟨m1, m2⟩ := mem u h1
    rcases (S.foll f m1.foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, ρ, q, hq, ho, h, -⟩
    · exact h
    · exact absurd h (low (inner_of tmt (mem_half.1 h1).1) le_rfl u2.le)
    · obtain rfl : ρ = b := own_unique hq.1 (D.lead u).1 (tmu.onCol m1.foll) ho m2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells u) hq (D.lead u)
      exact absurd (hf₀ f m1.foll m2 h) h0
  obtain ⟨g₁, hg₁, min⟩ := Finset.exists_min_image B (fun f => |(plc r α c t f).1 - b|) (Finset.card_pos.1 (by omega))
  obtain ⟨j, hj, j', hj', jj⟩ := Finset.one_lt_card.1 (by have := Finset.pred_card_le_card_erase (s := B) (a := g₁); omega : 1 < (B.erase g₁).card)
  have fol : ∀ {f} v, f ∈ B → Inner w.1.n (plc r α c v f).1 ∧ Own b (plc r α c v f).1 := fun v hf => mem v (mB hf).1
  have lt : ∀ {f}, f ∈ B.erase g₁ → ∀ v, |(plc r α c v g₁).1 - b| < |(plc r α c v f).1 - b| := fun {f} hf v => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hf
    have m1 := (fol t h2).1
    have m2 := (fol t hg₁).1
    rw [D.column v m1, D.column v m2]
    exact lt_of_le_of_ne (min f h2) fun h => h1 (tmt.foll_inj m1.foll m2.foll (dist_one D.even (D.lead t).1 (tmt.onCol m1.foll) (tmt.onCol m2.foll) h.symm))
  -- one of the two farther ones is not called while the other one is at `Y`
  have step : ∀ {p p' v}, p ∈ B.erase g₁ → p' ∈ B → p' ≠ p → u ≤ v → v < t → (plc r α c v p).2 = Y → (tgt r α c v p).2 = Y → (plc r α c v p').2 = Y →
      (plc r α c (v + 1) p).2 = Y ∧ (tgt r α c (v + 1) p).2 = Y := fun {p p' v} hp hp' pp v1 v2 e1 e2 e3 => by
    have hpB := (Finset.mem_erase.1 hp).2
    obtain ⟨m1, m2⟩ := fol v hpB
    rcases D.one v p with ⟨β, -, -, e4, e5⟩ | ⟨hl, -, e4, hT⟩
    · refine ⟨?_, by rw [e5]; exact e2⟩
      rw [e4]; show _ + β * (_ - _) = _; rw [e1, e2]; ring
    refine ⟨by rw [e4]; exact e1, by_contra fun hz => ?_⟩
    have hne : tgt r α c (v + 1) p ≠ plc r α c v p := fun h => hz (by rw [h]; exact e1)
    have hin := (P.inn v (by omega) v2.le).all D
    have tm := P.team D (v := v) (by omega) v2.le
    have off : ∃ β q, Leads (plc r α c v) β q ∧ (plc r α c v q).1 ≠ β := by
      by_contra h
      push Not at h
      exact P.first v (by omega) v2 (.inl ⟨p, ⟨m1, hl, hne⟩, h⟩)
    obtain ⟨β, q, Ξ, k, R, -, -⟩ := SevenLateSignals.gate_both tm n6 D.even (SevenLooseOver.no_wait (D.lead v) hin) (SevenLooseOver.no_home hin D.even D.n5) m1.foll hT hne off
    obtain rfl : β = b := own_unique R.lead.1 (D.lead v).1 (tm.onCol m1.foll) R.own m2
    obtain ⟨m3, m4⟩ := fol v hp'
    have h1 := R.half p' m3.foll m4 pp
    have h2 : (plc r α c v k₀).2 = Ξ ∨ (plc r α c v k₀).2 = rowOf w.1.col Ξ k₀ := by
      refine (R.other k₀ (D.inner v i₀).foll fun h => (mB hpB).2.1 (by rw [← h]; exact ca)).resolve_right fun ⟨_, _, ρ, q', hq', ho, hρ, h⟩ => ?_
      obtain ⟨rfl, rfl⟩ := (D.third hq').resolve_left fun h => hρ h.1
      have hx : (plc r α c v q').1 = ρ := by rw [u3 v v1 v2.le]; exact home'
      exact SevenMixed.sig_off hq'.1 (tm.onCol (D.inner v i₀).foll) ho (D.inner v i₀).foll (rk_pos (mem_palette w.1.col k₀)) (rk_le _ _) ((congrArg Prod.fst h).symm.trans hx)
    rw [e3] at h1
    rw [kv v1 v2.le] at h2
    have hΞ : Ξ = Y := by
      rcases h1 with h1 | h1
      · exact h1.symm
      rcases h2 with h2 | h2
      · exact h2.symm
      refine absurd (rk_close (mem_palette w.1.col p') (mem_palette w.1.col k₀) ?_) fun h => (mB hp').2.1 (h.trans ca)
      unfold rowOf row at h1 h2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have h3 := R.clear g₁ (fol v hg₁).1.foll (fol v hg₁).2 (lt hp v)
    rw [hΞ] at h3
    exact low (fol t hg₁).1 v1 v2.le h3
  have hjB := (Finset.mem_erase.1 hj).2
  have hjB' := (Finset.mem_erase.1 hj').2
  -- at `u` both rest
  have lowl : (plc r α c u l).2 ≤ Y := by
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead b l (D.lead u)
    have := (tmu.way_facts (col := w.1.col) (Ξ := Y) (D.lead u).1 hf ho s0 s1).2.2.1
    rwa [← ex] at this
  have rest : ∀ {p}, p ∈ B.erase g₁ → (tgt r α c u p).2 = Y := fun {p} hp => by
    have hpB := (Finset.mem_erase.1 hp).2
    have h1 : ∀ {f}, f ∈ B → f ∈ halfOf (plc r α c u) b := fun hf => mem_half.2 ⟨(fol u hf).1.foll, (fol u hf).2⟩
    rw [P.symm.rests O.symm n6 hH.symm hN hE u1 u2.le (h1 hpB) (h1 hg₁) (lt hp u) (by rw [(mB hg₁).2.2]; exact lowl)]
    exact (mB hpB).2.2
  have all : ∀ v, u ≤ v → v ≤ t → ((plc r α c v j).2 = Y ∧ (tgt r α c v j).2 = Y) ∧ ((plc r α c v j').2 = Y ∧ (tgt r α c v j').2 = Y) := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => ⟨⟨(mB hjB).2.2, rest hj⟩, (mB hjB').2.2, rest hj'⟩
    | succ v hv ih =>
      intro h
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih (by omega)
      exact ⟨step hj hjB' jj.symm hv (by omega) a1 a2 a3, step hj' hjB jj hv (by omega) a3 a4 a1⟩
  exact (mB hjB).2.1 ((SevenLastHomeJoin.one_hue (near j (fol t hjB).1) (near k₀ i₀) ((all t u2.le le_rfl).1.1.trans ky.symm)).trans ca)

/-- **With `Flat` the half of `l` has two colours**, `n ≥ 10`: one colour in it would be that of the half of `l'`, but `l'` saw followers of two colours; or `flat_few` fails, as the half has four followers. -/
theorem flat_mixed {s₀ : ℕ} (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (F : Flat r α c b' l' a t) : Mixed (plc r α c t) w.1.col b := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  by_contra hm
  have one : ∀ f ∈ halfOf (plc r α c t) b, ∀ f' ∈ halfOf (plc r α c t) b, w.1.col f = w.1.col f' := fun f hf f' hf' => by_contra fun h =>
    hm ⟨f, f', ⟨inner_of tm (mem_half.1 hf).1, (mem_half.1 hf).2⟩, ⟨inner_of tm (mem_half.1 hf').1, (mem_half.1 hf').2⟩, h⟩
  have h4 := half_four tm D.even n10 (D.lead t).1
  have h3 := flat_few P O (by omega) hH hN hE home' inw near F
  by_cases ha : ∃ f ∈ halfOf (plc r α c t) b, w.1.col f = a
  · obtain ⟨f, hf, hfa⟩ := ha
    obtain ⟨u, u1, u2, -, S⟩ := P.look D (by omega) home' inw
    obtain ⟨k, k', hk, hk', hc⟩ := S.two
    have all : ∀ {k}, Foll w.1.n (plc r α c u k).1 → w.1.col k = a := fun {k} hk => by
      have hk : Inner w.1.n (plc r α c t k).1 := D.inner t (inner_of (P.team D u1 u2.le) hk)
      rcases SevenLastHomeFew.own_or (SevenLastHomeWide.bases D.even (D.lead t).1 (D.lead' t).1 D.ne) (plc r α c t k).1 with ho | ho
      · exact (one k (mem_half.2 ⟨hk.foll, ho⟩) f hf).trans hfa
      · exact (F k (mem_half.2 ⟨hk.foll, ho⟩)).1
    exact hc ((all hk).trans (all hk').symm)
  · push Not at ha
    rw [Finset.filter_true_of_mem ha] at h3
    omega

/-- **If the target of `l` is strictly inside too, both halves have the shape `Crest`**: otherwise both halves rest at one height, so all followers have one colour, but `l'` saw two. -/
theorem crest_both (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b (tgt r α c t l).1 < 0) (inw' : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) : Crest r α c b' l' X t ∧ Crest r α c b l X t := by
  have D := O.duo
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have tm := P.team D P.le le_rfl
  have lev := P.level D (by omega) home home' inw inw'
  have A := SevenLastHomeJoin.half_or_high O n8 hH hN K st first hE home home' inw' near
  have B := SevenLastHomeJoin.half_or_high O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE home' home inw near
  -- a follower at the height of its leader makes this height low
  have flat : ∀ {β Y}, Base w.1.n β → (∀ g ∈ halfOf (plc r α c t) β, (plc r α c t g).2 = Y ∧ (tgt r α c t g).2 = Y) → ¬ X - 1 / 4 ≤ Y := fun {β Y} hβ h h' => by
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tm D.even n8 hβ))
    have r1 := height w.1.col (plc r α c t) X g
    have r2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have r3 := (abs_le.1 (near g (inner_of tm (mem_half.1 hg).1))).2
    linarith [(h g hg).1]
  rcases A with A | A
  · exfalso
    rcases B with B | B
    · obtain ⟨u, u1, u2, -, S⟩ := P.look D (by omega) home' inw'
      obtain ⟨k, k', hk, hk', hc⟩ := S.two
      have all : ∀ {k}, Foll w.1.n (plc r α c u k).1 → Inner w.1.n (plc r α c t k).1 ∧ (plc r α c t k).2 = (plc r α c t l').2 := fun {k} hk => by
        have hk : Inner w.1.n (plc r α c t k).1 := D.inner t (inner_of (P.team D u1 u2.le) hk)
        refine ⟨hk, ?_⟩
        rcases SevenLastHomeFew.own_or (SevenLastHomeWide.bases D.even (D.lead t).1 (D.lead' t).1 D.ne) (plc r α c t k).1 with ho | ho
        · exact (B k (mem_half.2 ⟨hk.foll, ho⟩)).1.trans lev
        · exact (A k (mem_half.2 ⟨hk.foll, ho⟩)).1
      exact hc (SevenLastHomeJoin.one_hue (near k (all hk).1) (near k' (all hk').1) ((all hk).2.trans (all hk').2.symm))
    · exact flat (D.lead' t).1 A (by rw [← lev]; exact B.1)
  · refine ⟨A, B.resolve_left fun B => flat (D.lead t).1 B (by rw [lev]; exact A.1)⟩

/-! ## 6. The smaller residual -/

/-- A follower of the half of `l'` looks and takes a foreign colour, more than `1/2` from its row; all other followers are at most `1/4` from their rows. -/
def ForeignIn (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' X : ℝ) (t : ℕ) : Prop :=
  ∃ i ∈ halfOf (plc r α c t) b', ∃ a, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ 1 / 2 < |gap w.1.col (plc r α c t) X i| ∧
    ∀ j, j ≠ i → Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4

/-- **What keeps `over_of_foreign` from applying** with the target of `l'` strictly inside: `Sparse`; or `Lean`; or `l'` is above `X - 5/6`; or the target of `l` is strictly inside too, and `Lean2` holds. -/
def Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  Sparse r α c b b' l l' X t ∨ Lean r α c X t ∨ X - 5 / 6 < (plc r α c t l').2 ∨ (offs b (tgt r α c t l).1 < 0 ∧ Lean2 r α c X t)

/-- **What is left with the target of `l'` strictly inside**: `InRest`; `Crest` or `Flat`, or the misreading follower is in the half of `l'` (`shape`); and a foreign colour is read and `Kept`, or no foreign colour is read, and there are far old targets or
one of the three other reasons of `InRest` (`why`).  If the target of `l` is strictly inside too, both leaders are at one height (`level`).  If no foreign colour is read: then both halves have the shape `Crest` (`both`); with `Flat` the half of `l`
has at most three followers of other colours (`few`), and for `n ≥ 10` two colours (`mixed`). -/
structure InLess (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InRest r α c b b' l l' X t
  shape : (Crest r α c b' l' X t ∨ ∃ a, Flat r α c b' l' a t) ∨ ForeignIn r α c b' X t
  why : (Foreign r α c X t ∧ Kept r α c b b' l l' X t) ∨ (¬ Foreign r α c X t ∧ (FarAims r α c X t ∨ ¬ Mixed (plc r α c t) w.1.col b ∨ HighAim r α c b l X t ∨
    (TooHigh r α c l l' X t ∧ (Crest r α c b' l' X t ∨ ∃ a, a ≠ w.1.col l' ∧ Flat r α c b' l' a t))))
  level : offs b (tgt r α c t l).1 < 0 → (plc r α c t l).2 = (plc r α c t l').2
  both : ¬ Foreign r α c X t → offs b (tgt r α c t l).1 < 0 → Crest r α c b' l' X t ∧ Crest r α c b l X t
  few : ¬ Foreign r α c X t → ∀ a, Flat r α c b' l' a t → ((halfOf (plc r α c t) b).filter fun f => w.1.col f ≠ a).card ≤ 3
  mixed : ¬ Foreign r α c X t → 10 ≤ w.1.n → (∃ a, Flat r α c b' l' a t) → Mixed (plc r α c t) w.1.col b

/-- **The shape of the half of `l'`** at the first last step, its target strictly inside: `Crest` or `Flat`, unless the follower that misreads its colour is in this half.  Only the last component of `near_of_reads` is needed. -/
theorem shape_of_reads (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (inw : offs b' (tgt r α c t l').1 < 0) :
    (Crest r α c b' l' X t ∨ ∃ a, Flat r α c b' l' a t) ∨ ForeignIn r α c b' X t := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have inn : ∀ {f}, f ∈ halfOf (plc r α c t) b' → Inner w.1.n (plc r α c t f).1 := fun hf => inner_of tm (mem_half.1 hf).1
  by_cases hin : ForeignIn r α c b' X t
  · exact .inr hin
  have near : ∀ f ∈ halfOf (plc r α c t) b', |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 := fun f hf => by
    rcases SevenLastHomeStrip.near_of_reads D home home' R with h | ⟨i, a, h1, h2, h3, h4, h5⟩
    · exact h f (inn hf)
    · exact h5 f (fun h => hin ⟨i, h ▸ hf, a, h1, h2, h3, h4, h5⟩) (inn hf)
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
  rcases SevenLastHomeInside.home_inwards O n8 hH hN K st first hE home' inw near with h | ⟨j, hj, h1, h2⟩
  · obtain ⟨g, hg⟩ := Finset.card_pos.1 (by omega : 0 < (halfOf (plc r α c t) b').card)
    exact .inl (.inr ⟨w.1.col g, fun f hf => ⟨SevenLastHomeJoin.one_hue (near f hf) (near g hg) ((h f hf).1.trans (h g hg).1.symm), h f hf⟩⟩)
  · refine .inl (.inl ⟨?_, j, hj, h1, h2⟩)
    obtain ⟨f, hf, fj⟩ := Finset.exists_mem_ne (by omega : 1 < (halfOf (plc r α c t) b').card) j
    have h4 := h2 f hf fj
    have h5 := (abs_le.1 (near f hf)).1
    unfold gap rowOf row at h4 h5
    linarith

/-- `Flat` and `Crest` exclude each other: with `Flat` each follower of the half is above its row under the height of `l'`. -/
theorem flat_not_crest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (F : Flat r α c b' l' a t) : ¬ Crest r α c b' l' X t := fun ⟨_, j, _, _, h⟩ => by
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨f, hf, fj⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tm D.even n8 (D.lead' t).1) : 1 < (halfOf (plc r α c t) b').card) j
  have h1 := h f hf fj
  have h2 := height w.1.col (plc r α c t) (plc r α c t l').2 f
  have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  linarith [(F f hf).2.1]

/-- **`Flat` in the residual**, `n ≥ 10`, no foreign colour read and no far old targets: only `TooHigh` is left, the target of `l` is not inside, the half of `l` has two colours, at most three of its followers another one than `a`, and `a` is not the colour of `l'`. -/
theorem InLess.flat (h : InLess r α c b b' l l' X t) (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (own : ¬ Foreign r α c X t)
    (far : ¬ FarAims r α c X t) (F : Flat r α c b' l' a t) :
    TooHigh r α c l l' X t ∧ 0 ≤ offs b (tgt r α c t l).1 ∧ Mixed (plc r α c t) w.1.col b ∧ ((halfOf (plc r α c t) b).filter fun f => w.1.col f ≠ a).card ≤ 3 ∧ a ≠ w.1.col l' := by
  have nc : ¬ Crest r α c b' l' X t := flat_not_crest D (by omega) home home' F
  have aim : ¬ offs b (tgt r α c t l).1 < 0 := fun z => nc (h.both own z).1
  have mix := h.mixed own n10 ⟨a, F⟩
  obtain ⟨-, k | k | k | ⟨k1, k2⟩⟩ := h.why.resolve_left fun k => own k.1
  · exact absurd k far
  · exact absurd mix k
  · exact absurd k.1 aim
  · obtain ⟨a', ha, F'⟩ := k2.resolve_left nc
    have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tm D.even (by omega) (D.lead' t).1))
    exact ⟨k1, not_lt.1 aim, mix, h.few own a F, by rw [← (F f hf).1, (F' f hf).1]; exact ha⟩

/-- `InRest` at the first last step: over in time or `InLess`. -/
theorem over_or_inLess (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InRest r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ InLess r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold restEpochs SevenLastHomeRest.leaveEpochs; omega)
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first E2
  obtain ⟨-, down⟩ := SevenLastHomeJoin.at_step O.symm (by omega) hH.symm hN (SevenLastHomeInside.rooted_symm K) st first E2
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first E1
  have lev := fun z => P.level D (by omega) home home' z h.old.inw
  have near : ¬ Foreign r α c X t → ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 := fun own =>
    (SevenLastHomeStrip.near_of_reads D home home' R).resolve_right fun ⟨i, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩
  refine .inr ⟨h, shape_of_reads O n8 hH hN K st first E1 home home' R h.old.inw, ?_, lev, fun own z => crest_both O n8 hH hN K st first E1 home home' z h.old.inw (near own),
    fun own a F => flat_few P O n8 hH hN E1 home' h.old.inw (near own) F, fun own n10 ⟨a, F⟩ => flat_mixed P O n10 hH hN E1 home' h.old.inw (near own) F⟩
  by_cases hf : Foreign r α c X t
  · refine .inl ⟨hf, by_contra fun hk => hO ?_⟩
    simp only [Kept, not_or, not_and_or, not_lt] at hk
    obtain ⟨k1, k2, k3, k4⟩ := hk
    have s' : Sunk r α c X l' t := ⟨k3, h.old.down.le.trans k3⟩
    refine over_of_foreign D hF hH hN hJ home home' sink hf k1 ?_ (epochs_fewer hE (by unfold restEpochs SevenLastHomeRest.leaveEpochs strayEpochs; omega))
    rcases le_or_gt 0 (offs b (tgt r α c t l).1) with z | z
    · exact .inl ⟨z, .inr ⟨s', k2⟩⟩
    · have k6 := k4.resolve_left (not_le.2 z)
      have k5 : (plc r α c t l).2 ≤ X - 5 / 6 := by rw [lev z]; exact k3
      exact .inr ⟨⟨k5, (down home z).1.le.trans k5⟩, s', k6⟩
  · exact .inr ⟨hf, (h.why.resolve_left hf).imp id fun k => k.2⟩

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomeLess (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InLess r α c b b' l l' X t)

/-- It is part of `HomeRest`. -/
theorem HomeLess.rest (h : HomeLess r α c b b' l l' t) : HomeRest r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- **Case B with both leaders home, the residual with `InLess` for `InRest`.** -/
theorem over_or_homeLess (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeLess r α c b b' l l' t ∨ HomeLess r α c b' b l' l t := by
  have K' := SevenLastHomeInside.rooted_symm K
  rcases SevenLastHomeRest.over_or_homeRest D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inLess D n8 hF hH hN hJ K st first hE home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inLess D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInRest

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
