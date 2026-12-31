module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeFew
public import MobilityMatters.Survey.Separation.Async.SevenLastManyRoot

@[expose] public section

/-!
# Even teams, a last step with both leaders on their base columns: old targets of followers cost no margin where the target of `l'` is not outside

Hub tasks 7784 and 7806, after 7780 (`SevenLastHomeFew.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of task 7784 is closed, with the strip of the least depth
(task 7806, `over_of_strip`), here if some follower has the colour of `l`; `SevenLastHomeAlone.over_of_lane` (task 7809) closes it for any colours.  Item (2) is answered: yes for places; no for targets, for `n = 8` and without the hypothesis of case B on the targets of the leaders.
Item (3) as asked is refuted in the same sense only, for `n = 8` and by a run of case C.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns.  `SevenLastHomeFew.over_of_step` closes it from `Margin`: if targets of followers are up to `d < 1/4` below their
rows, `l'` must be lost for `F - d`, `M - d`, and be `d` lower.  Three positions of `l'` were left open for `d > 0`: its target on its base column between `F - d` and `F`, a point of its way strictly inside between `M - d` and
`M`, and `l'` itself between `X - 7/12 - d` and `X - 7/12`.

A follower is *free* if it is the closest one of the colour of no leader.  Under the reading `X` all but at most three followers (`E`) are free and exactly on their rows (`rows_of_reads`).

## Results

1. **Item (1): with one free follower at rest the three positions are closed** (`over_of_rest`), any colours, even `n ≥ 8`: from `Calm` the start is over in time.  `Calm` has no margin for `l'`, however deep (`d < 1/4`) the other old
   targets are.
2. **For a count of old targets the margin is the least depth** `ε` of an old target of a free follower beside `U`, not the greatest `d` (`over_of_least`).
   **The strip that this leaves is over in time too** (`over_of_strip`, task 7806): the target of `l'` on its base column or strictly inside, its way `Gone` for `F`, `M` themselves, with no margin.  It asks for the state at `t` only, not for a rest
   before or for a first last step; two free followers on their rows with targets at most `d < 1/4` below are enough (`pair_of_reads` finds them).  `over_of_under` is the criterion behind it: `l'` need only be more than `7/12 + ε` under `X`,
   with its target, and no row or way is named.
3. **Item (2), places** (`near_of_reads`): under the height `X` that the robot reads which looks at `t`, every follower is at most `1/4` from its row; or a follower looks and takes a foreign colour for its own, and then this holds
   for all others and fails for this one.  `Reads` is the link between `X` and the look; `reads_of_step` gives such an `X` at each last step with both leaders home.
4. **Item (2), targets, and item (3): refuted for `n = 8` without the hypothesis of case B** (`targets_far`).  In the run of `SevenLastManyRoot.root_reached` (`n = 8`) at the first last step after a rest, both leaders home, for every `X` with near places and every set `U` of at most
   `n - 7` robots some follower beside `U` has a target `3/4` or more below its row.  So neither `Margin.near` for targets nor `Margin.old` follows from the run, and `Margin` fails for all its parameters.
   The four followers were called for a wrong rank.  In this run the leaders have their targets at home (case C); for case B no such run is given here; `SevenLastHomeLeast.lean` (task 7797) gives one.

No run that is never over was found, so the revision is not refuted here.

## Why the margin goes away

Heights are taken under `X - ε`, so that the free follower `g` with the least depth goes exactly to its row.
* **Free followers never get a new height** (`Pane.foll`).  One that looks sees another free one exactly on its row, so it takes its own colour, and it is on its row itself, as it calls nobody.  So after one epoch they rest for ever.
* **A lower reading needs `g` as a caller** (`Pane.call`).  Under it `g` is above its row, and calls the leader that looks, and this leader is the one of the other half (the direction of a last signal).
* **`l'` stays lost** (`Pane.sink`): under a lower reading it goes at most to the row of `g`'s colour, on or above which it already is.  Here some follower must have the colour of `l` (`hue`), else `l'` could go up to the reading.
* **One leader is blind for ever** (`Lasts.ends`).  Let `g'`, `h` be two other free followers.  If `g` is in the half of `l`, or `g'` is on its row, or `g'` and `h` rest at different distances from their rows, `l` reads `X - ε` or more
  (`Pane.reads_top`), and then the lost `l'` makes it blind (`Pane.blind`).  Else `g` is in the half of `l'` and `g'`, `h` are equally low, and then `l'` is blind (`Pane.dark`).  `SevenLastHomeFew.blind_ends` ends the start in both cases.

**The strip** (section 5) has another proof, as there `l'` may be seen in a good view and no leader need be blind for ever.
* **A good look does not raise a leader** (`Pane.descend`), if each colour is on some follower (`all_hues`): it stays on its base column, and goes at most to the row of its assumed colour, on or above which it already is.
* **The potential** (`pot`) of a leader is the height of its target less how far this is outside.  A good look does not raise it (`Tame.keep`).  A bad look lowers it by the least move `δ/α`, or to `κ + 1` below `g`, or finishes the break
  (`pot_drop`).  If a target is outside, or a potential is `κ + 1` below `g`, the start ends (`pot_end`).
* **So bad looks are few**, and between two of them a stretch of `43 · size` epochs with good looks only is over by `SevenSeenService.over_of_final` (`Tame.ends`), as each good view shows a final phase (`Pane.view`).

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders; `O : Opn` is `D` with a frame and a start that is not over up to `T`.  *Bounds* are `hF : IsFrame`, `hH : Low` (in the frame each
leader is at most `H` above each robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* (`hE`) are `J + N + 5` epochs from the time of the state to `T`.  *Rested* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step
from `s` to `t`, `t` not counted).  *Home* is `home`, `home'`: both leaders exactly on their base columns at `t`.  *Read* is `R : Reads` at `t` for `X`.

`Least` at `t`, in full, for sets `E`, `U` and a follower `g` beside them (`gE`, `gU`, `mg`): `d < 1/4` (`small`); all places at most `1/4` from their rows (`near`); no target more than `1/4` below its row (`tgts`); beside `U` targets at most
`d` below (`old`); the target of `g` exactly `ε` below its row (`aimg`), and none beside `E`, `U` higher than that (`high`); `U` has at most `n - 8` robots, or `n - 7` with `g` in the half of `l` (`few`); some follower has the colour of `l`,
or `g` is in the half of `l'` (`hue`); the half of `l` has two colours (`mix`); `F` is the lowest row, or the row of `l'` while both leader colours occur among the followers (`floor`); `M` at most `1/2` above each row (`roof`); `l'` below
`X - 7/12 - ε` (`low`); its way to its target, the first point left out, `Gone` for `F - ε`, `M - ε` (`way`); the target of `l` not strictly inside (`aim`).

`Calm` at `t`, in full: `small`, `near`, `tgts`, `old`, `few`, `hue`, `mix`, `floor`, `roof`, `aim` as in `Least`; `low` and `way` with `ε = 0`.

`Strip` at `t`, in full, for followers `g ≠ g'` (`gg`): `d < 1/4` (`small`); all places and targets of followers at most `1/4` from their rows (`near`); `g`, `g'` free, on their rows, with targets at most `d` below and not above (`free`); some
follower has the colour of `l` (`hue`); `mix`, `floor`, `roof`, `aim` as in `Least`; both leaders on their base columns (`home`, `home'`); the target of `l'` not outside (`strip`); its way, the first point left out, `Gone` for `F`, `M` (`way`).

`Under` at `t`, in full: `small`, `near`, `gg`, `hue`, `mix`, `home`, `aim` as in `Strip`; `g`, `g'` free (`fg`, `fg'`), `g` between `0` and `ε` below its row (`on`), its target `ε` below (`aimg`); `g'` between `0` and `d` below (`on'`), its target
between `ε` and `d` below (`aimg'`); `l'` and its target below `X - 7/12 - ε` (`low`); if `l'` is outside, so is its target (`out`).

*Long* is `hE` with `stripEpochs J N size = 2 J · 43 size + N + 4` epochs from `t` to `T`; `size` (`SevenStartEnds.size`) depends on the start and `δ` only.  *Hues* is `hP`: each colour of the team is on some follower.  *Tame* is `S : Tame`, `O`, `K : Two`,
Hues.  *Fall* is `O`, `hB0`, `hR` (`Rel` for both leaders with `B`), `hN` (a lower bound for `N`).

*View* is `C : Pane`, the places of `Lasts` at one time with no leader outside, `n` even, `Team`.  *Open* is `O`, `K : Fixed` (what does not change), `S : Lasts` (the state that lasts) and `t ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_rest`** | `D`, Bounds, Rested, Home, Epochs, Read; in the conclusion, for the `E` of `rows_of_reads`: `g` a follower beside `E` and `U` that rests at `t`, `Calm` at `t` | PROVED, over time |
| **`over_of_least`** | `D`, Bounds, Rested, Home, Epochs, `hc` (`E` has at most three robots), `hr` (all other followers are free and exactly on their rows under `X`), `Least` at `t` | PROVED, over time |
| **`over_of_strip`** | `D`, `8 ≤ n`, Bounds, `Strip` at `t`, Long | PROVED, over time |
| **`over_of_under`** | `D`, `8 ≤ n`, Bounds, `Under` at `t`, Long | PROVED, over time |
| **`pair_of_reads`** | `D`, Home, Read, `few` (`U` has at most `n - 7` robots), `old` (followers beside `U` have targets at most `d` below and not above their rows): `g`, `g'` as in `Strip.free` | PROVED, one state |
| **`near_of_reads`** | `D`, Home, Read | PROVED, one state |
| **`targets_far`** | `0 < δ ≤ 1/50`; eight robots, the run of `root_reached` | PROVED: a run is given |
| `rows_of_reads` | `D`, Home, Read | PROVED, one state |
| `reads_of_step` | `D`, `6 ≤ n`, `St : LastStep` at `t`, Home | PROVED, one step |
| `homes` | `D`, Home | PROVED, one state |
| `Lasts.ends` | Open at `s` without `t ≤ T`, `hH`, `hN`, `hJ`, Epochs | PROVED, over time: no such open run |
| `Lasts.next` | Open | PROVED, one step |
| `Core.next` | `S : Core`, `O`, `K : Two`, `t ≤ T`, `hlow` (`l'` is low or outside after the step) | PROVED, one step |
| `Tame.ends` | Tame, `8 ≤ n`, Fall, a bound for the two potentials by `k`, `43 k · size + N + 4` epochs | PROVED, over time: no such open run |
| `Tame.next` | Tame, `t ≤ T` | PROVED, one step |
| `Tame.keep` | Tame, `t ≤ T`, `b0`, `hp` (a leader), `h` (its target is not outside), `good` (if it looks, its view is good) | PROVED, one step |
| `Tame.inside` | `S : Tame`, `h`, `h'` (no target of a leader is outside) | PROVED, one state |
| `pot_drop` | Fall; `hl`, `hH`, `hS` (`l'` looks, no homecoming, no good view), `hg`, `hy` (a follower at `y + 1` or lower), `h` (the target of `l'` is not outside), `hE` (`N + 3` epochs) | PROVED, one look |
| `pot_end` | Fall; `hg`, `hy` (a follower at `y` or higher from `s` on, with its target), `calm` (no homecoming from `s` on), `h` (the target of `l'` is outside or its potential is low), `hE` (`N + 3` epochs) | PROVED, over time: no such open run |
| `Strip.low` | `D`, `Strip` at `t` | PROVED, one state |
| `all_hues` | `D`, `hue` (some follower has the colour of `l`) | PROVED |
| `Core.foll` | `S : Core`, `O`, `K : Two`, `t ≤ T`, `hi` (a follower) | PROVED, one step |
| `Lasts.gone` | Open; `hl` (`l'` looks), `h` (its place is `Gone`), `b0`, `b1` | PROVED, one look |
| `Lasts.blind` | `S : Lasts`, `D`, `K : Fixed`, `h` (`l'` is `Gone`), `hv` (a good view of `l` reads `X` or more) | PROVED, one state |
| `Core.pane`, `Core.no_home` | `S : Core`, `K : Two`; for `pane` also `D`, `z`, `z'` (no leader outside) | PROVED, one state |
| `Fixed.low` | `K : Fixed`, `h` (a `Gone` point) | PROVED |
| `Pane.foll` | View, `hi` (a follower), `hT` (its look), `hW` (no `WaitX`) | PROVED, one look |
| `Pane.sink`, `Pane.look` | View, `hT`, `hW`, `hS` (a good view); for `sink` `hR : Floor`, `hue`, `hlow` (`l'` below `F`) | PROVED, one look |
| `Pane.descend` | View, `hP` (each colour is on some follower), `hp` (a leader), `hT`, `hW`, `hS` | PROVED, one look |
| `Pane.reads_top` | View, `h0` (`g` on its row), `h` (one of the three cases above), `hS` | PROVED, one view |
| `Pane.dark` | View, `h0`, `ho` (`g` in the half of `l'`), `hh`, `hg` (a free `h ≠ g'`), `h1`, `h2` (`g'` and `h` equally far below their rows) | PROVED, one view |
| `Pane.blind` | View, `hR`, `hd` (`l'` below `F`), `hZ` (`X ≤ Z`), `hF` (a final view of `l` for `Z`): impossible | PROVED, one view |
| `Pane.view`, `Pane.home_of_snd` | View, `hp`, `hS`; for `home_of_snd` also `hlow` (a leader below `X - 7/12`), `hq` | PROVED, one view |
| `Pane.call`, `Pane.two` | View, `hp`, `hF` (a final view), `hf` (a free follower), `h` (off its row); for `two` two free ones | PROVED, one view |
| `Pane.no_service`, `Pane.no_final` | View, `hP` (colours of the palette; only the first), `hκ` (true colours of the followers beside `i`); for `no_final` `hp`, `hx`, `hlow` (a leader off its base column, below `X - 7/12`) | PROVED, one view |
| `Pane.no_home`, `Pane.calm`, `Pane.lead_or`, `Pane.no`, `Pane.pick` | `sm` (`ε < 1/4`), `hm : Mixed`, `near`; View; View, `hp`; View, `hf`, `hp`; View | PROVED, one state |
| `Free`, `Pane`, `Two`, `Fixed`, `Core`, `Lasts`, `Reads`, `Least`, `Calm`, `pot`, `Tame`, `stripEpochs`, `Under`, `Strip` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  Several proofs follow those of `SevenLastHomeFew.Band` and `Lasts` for wider bounds.

**Not covered here.**

* **The strip where no follower has the colour of `l`** (`hue` in `Strip`).  Then both leaders have one colour, which only they have.  A leader may then go up to the reading, so `Pane.descend` fails, and the potential with it.  This case is
  proved without a potential in `SevenLastHomeAlone.lean` (`over_of_strip_alone`; `over_of_lane` for any colours).
* **Fewer than two free followers beside `U` with near targets** in the strip, and a target of any follower more than `1/4` from its row (`near`).
* **The target of `l'` outside**, in a strip or not: `SevenLastHomeFar.lean`; `over_of_under` has it only if `l'` and its target are below `X - 7/12 - ε`.
* **Targets more than `1/4` below their rows** (`tgts`), and more than `U` allows at `1/4` or below: `targets_far` shows that such targets occur at a first last step with both leaders home.  Whether the start is then over in case B is open;
  for that one run, of case C, `SevenLastManyAfter.root_ends` shows it.
* **A run of case B with far targets**: `targets_far` is a run in which both leaders have their targets at home.  Such runs are in `SevenLastHomeLeast.lean`: `far_eight` (`n = 8`, all four free followers) and `far_all` (even `n ≥ 8`, one
  free follower, so for `Margin.near` only).
* **A follower that looks and takes a foreign colour for its own**: excluded by `near`; it is not shown whether it occurs at a first last step.
* **No follower with the colour of `l`** while `g` is in the half of `l` (`hue`).  `over_of_step` has no such condition, so it is not a special case of `over_of_least`; nor is its count of `U` (`few`).
* **Item (3)** in a weaker form, for example how many followers can have old targets in case B: not treated.
* From task 7780, unchanged: the target of `l` strictly inside (`aim`; cases (R) and (M) of `SevenLastHomeInside.home_inwards`); `l'` at `X - 7/12` or more, or with a way that is not `Gone`; all followers of the half of `l` of one colour
  (`mix`), and, with `F` above the lowest row, a leader whose colour no follower has; a time `t` that is not the first last step after a rest (not asked in `over_of_strip`, `over_of_under`).
* **Which states occur**: it is not shown here that `Least`, `Calm`, `Under` or `Strip` is reached at a first last step, so nothing says that a run enters the strip.  `SevenLastHomeLeast.calm_run` reaches `Calm` with `d = 0`; for `Least` with `ε > 0` it is open.
* **Case A2.1**, **case C**, `n = 6`, and odd teams.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeStrip

open SevenSpan (plc tgt)
open SevenHaltSix (Rim)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy lev)
open SevenSeenOver (lev_gap)
open SevenLastBadInside (Shown)
open SevenLooseBreak (Low Opn Rel)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenRowGroups (offs_base ne_zero)
open SevenReturns (offs_mix offs_end offs_inj)
open SevenLastFalls (Views)
open SevenLastHomeOld (shown_seen gap_diff not_out in_of_snd)
open SevenLastHomeWide (Mem Mixed Nearest Floor Same Gone height desc_one seen_true straight same low_way)
open SevenLastHomeFew (hull no_half floor_shift own_or first_one blind_ends)

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col κ : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ Ξ X Z F M s ε η : ℝ} {l l' i f f' p q g g' h : Fin n} {z : ℝ × ℝ} {c : Fin m}

/-- **A free follower**: it is the closest one of the colour of no leader, so it calls none. -/
def Free (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b b' : ℝ) (l l' f : Fin n) : Prop := Inner n (x f).1 ∧ ¬ Nearest x col b l f ∧ ¬ Nearest x col b' l' f

/-- **The places**, no leader outside, `l` on its base column.  Two free followers `g`, `g'`, anywhere in the team: `g` between `0` and `ε` above its row under `X`, `g'` between `-η` and `ε`, `ε + η < 1/4`; every
follower is between `-1/4` and `1/4 + ε`; the leader `l'` is more than `7/12` under `X`; the half of `l` has two colours. -/
structure Pane (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g g' : Fin n) (X ε η : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  ne : b ≠ b'
  inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1
  fg : Free x col b b' l l' g
  fg' : Free x col b b' l l' g'
  gg : g ≠ g'
  small : ε + η < 1 / 4
  e0 : 0 ≤ ε
  n0 : 0 ≤ η
  near : ∀ i, Inner n (x i).1 → -(1 / 4) ≤ gap col x X i ∧ gap col x X i ≤ 1 / 4 + ε
  top : 0 ≤ gap col x X g ∧ gap col x X g ≤ ε
  win : -η ≤ gap col x X g' ∧ gap col x X g' ≤ ε
  low : (x l').2 < X - 7 / 12
  mix : Mixed x col b
  home : (x l).1 = b

namespace Pane

theorem lead_or (C : Pane x col e b b' l l' g g' X ε η) (hp : Leads x β p) : (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
  by_cases h : β = b
  · subst h; exact .inl ⟨rfl, C.tm.lead_one hp C.lead⟩
  · have h1 := SevenLastHomeWide.bases C.even C.lead.1 hp.1 (Ne.symm h)
    have h2 := SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne
    obtain rfl : β = b' := h1.trans h2.symm
    exact .inr ⟨rfl, C.tm.lead_one hp C.lead'⟩

/-- A free follower is the closest one for no leader. -/
theorem no (C : Pane x col e b b' l l' g g' X ε η) (hf : Free x col b b' l l' f) (hp : Leads x β p) : ¬ Nearest x col β p f := by
  rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hf.2.1, hf.2.2]

/-- One of `g`, `g'` is not the robot `i`. -/
theorem pick (C : Pane x col e b b' l l' g g' X ε η) (i : Fin n) : ∃ h, h ≠ i ∧ Free x col b b' l l' h ∧ -η ≤ gap col x X h ∧ gap col x X h ≤ ε := by
  by_cases h : g = i
  · exact ⟨g', fun h' => C.gg (h.trans h'.symm), C.fg', C.win⟩
  · exact ⟨g, h, C.fg, by linarith [C.top.1, C.n0], C.top.2⟩

/-- **These places are no service**, whatever the colours of the leaders and of one robot `i` are taken to be. -/
theorem no_service (C : Pane x col e b b' l l' g g' X ε η) (hP : ∀ j, κ j ∈ palette col) (hκ : ∀ j, j ≠ i → Foll n (x j).1 → κ j = col j) :
    ¬ InService n (palette col) (Shown x κ s) Ξ := fun hI => by
  have r0 := height col x X
  have sm := C.small
  have e0 := C.e0
  have n0 := C.n0
  have top : Ξ + s < X - 1 / 4 := by
    have h1 := SevenLastMono.service_high (hI.2.2 b' C.lead'.1 _ (Shown.mem l') C.lead'.2)
    have h1 : Ξ - 1 / 3 ≤ (x l').2 - s := h1
    linarith [C.low]
  let D : Fin n → Prop := fun f => Descends n (palette col) (Shown x κ s) Ξ (((x f).1, (x f).2 - s), κ f)
  have good : ∀ f, Inner n (x f).1 → ((x f).2 = Ξ + s ∨ (x f).2 = Ξ + s - rk (palette col) (κ f) - 1 / 2) ∨ D f := fun f hf => by
    rcases hI.2.1 _ (Shown.mem f) hf.foll with (h1 | h1) | h1
    · have h1 : (x f).2 - s = Ξ := h1
      exact .inl (.inl (by linarith))
    · have h1 : (x f).2 - s = Ξ - ((rk (palette col) (κ f) : ℝ) + 1 / 2) := h1
      exact .inl (.inr (by linarith))
    · exact .inr h1
  have tru : ∀ f, f ≠ i → Inner n (x f).1 → ¬ D f → (x f).2 = Ξ + s := fun f fi hf hD => by
    rcases good f hf with (h | h) | h
    · exact h
    · rw [hκ f fi hf.foll] at h
      linarith [r0 f, (C.near f hf).1]
    · exact absurd h hD
  have one' : ∀ f f', Mem x b' f → Mem x b' f' → D f → D f' → f = f' := fun f f' hf hf' h h' =>
    desc_one C.tm C.lead' hP hf.1.foll hf.2 hf'.1.foll hf'.2 h h'
  -- two followers at the reading have one colour
  have eqc : ∀ f f', Inner n (x f).1 → Inner n (x f').1 → (x f).2 = Ξ + s → (x f').2 = Ξ + s → col f = col f' := fun f f' hf hf' h h' =>
    SevenLastFalls.rk_close (mem_palette col f) (mem_palette col f')
      (abs_lt.2 ⟨by linarith [r0 f, r0 f', (C.near f hf).1, (C.near f' hf').2], by linarith [r0 f, r0 f', (C.near f hf).2, (C.near f' hf').1]⟩)
  have wg : -η ≤ gap col x X g ∧ gap col x X g ≤ ε := ⟨by linarith [C.top.1], C.top.2⟩
  -- `i` is not under the reading beside a follower at the reading, if one of the two is `g` or `g'`
  have off : ∀ w, Inner n (x i).1 → Inner n (x w).1 → (x w).2 = Ξ + s → (x i).2 = Ξ + s - rk (palette col) (κ i) - 1 / 2 →
      ((-η ≤ gap col x X i ∧ gap col x X i ≤ ε) ∨ (-η ≤ gap col x X w ∧ gap col x X w ≤ ε)) → False := fun w hi hw h h' hb => by
    have a1 := C.near i hi
    have a2 := C.near w hw
    refine no_half (a := rk (palette col) (col i)) (b := rk (palette col) (col w)) (k := rk (palette col) (κ i)) ?_ ?_ <;> rcases hb with hb | hb <;> linarith [r0 i, r0 w, a1.1, a1.2, a2.1, a2.2, hb.1, hb.2]
  have wit : ∀ w, Inner n (x i).1 → Inner n (x w).1 → (x w).2 = Ξ + s → (x i).2 = Ξ + s - rk (palette col) (κ i) - 1 / 2 → (g ≠ i → g' ≠ i → ¬ D g ∨ ¬ D g') → False := fun w hi hw h h' hd => by
    by_cases h1 : g = i
    · exact off w hi hw h h' (.inl (h1 ▸ wg))
    by_cases h2 : g' = i
    · exact off w hi hw h h' (.inl (h2 ▸ C.win))
    rcases hd h1 h2 with h3 | h3
    · exact off g hi C.fg.1 (tru g h1 C.fg.1 h3) h' (.inr wg)
    · exact off g' hi C.fg'.1 (tru g' h2 C.fg'.1 h3) h' (.inr C.win)
  have noD : ∀ f, Mem x b f → ¬ D f := fun f hf h =>
    SevenMixed.sig_off C.lead.1 (C.tm.onCol hf.1.foll) hf.2 hf.1.foll (rk_pos (hP f)) (rk_le _ _)
      ((congrArg Prod.fst (SevenLastHomeWide.desc_at C.tm C.lead hf.1.foll hf.2 h)).symm.trans C.home)
  have clash : ∀ w, Mem x b i → Mem x b w → w ≠ i → col i ≠ col w → False := fun w hi hw wi hc => by
    have h1 := tru w wi hw.1 (noD w hw)
    rcases good i hi.1 with (h | h) | h
    · exact hc (eqc i w hi.1 hw.1 h h1)
    · refine wit w hi.1 hw.1 h1 h fun _ _ => ?_
      by_contra hn
      obtain ⟨d1, d2⟩ := not_or.1 hn
      have d1 := not_not.1 d1
      have d2 := not_not.1 d2
      have bb := SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne
      exact C.gg (one' g g' ⟨C.fg.1, (own_or bb _).resolve_left fun h => noD g ⟨C.fg.1, h⟩ d1⟩ ⟨C.fg'.1, (own_or bb _).resolve_left fun h => noD g' ⟨C.fg'.1, h⟩ d2⟩ d1 d2)
    · exact noD i hi h
  obtain ⟨u, u', hu, hu', hc⟩ := C.mix
  by_cases h1 : u = i
  · subst h1; exact clash u' hu hu' (fun h => hc (by rw [h])) hc
  by_cases h2 : u' = i
  · subst h2; exact clash u hu' hu h1 (Ne.symm hc)
  exact hc (eqc u u' hu.1 hu'.1 (tru u h1 hu.1 (noD u hu)) (tru u' h2 hu'.1 (noD u' hu')))

/-- **With a leader off its base column, and low, they are no final phase.** -/
theorem no_final (C : Pane x col e b b' l l' g g' X ε η) (hp : Leads x β p) (hx : (x p).1 ≠ β) (hlow : (x p).2 < X - 7 / 12)
    (hκ : ∀ j, j ≠ i → Foll n (x j).1 → κ j = col j) : ¬ InFinal n (palette col) (Shown x κ s) Ξ := fun hF => by
  rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hr, h | ⟨-, h, -⟩⟩
  · exact hx h
  · exact hx (congrArg Prod.fst h)
  · exact hx h
  · obtain ⟨g₀, gi, mg, g0, -⟩ := C.pick i
    have h3 : (x g₀).2 - s = Ξ - ((rk (palette col) (κ g₀) : ℝ) + 1 / 2) := hr _ (Shown.mem g₀) mg.1.foll
    rw [hκ g₀ gi mg.1.foll] at h3
    have h1 : Ξ - 1 / 3 ≤ (x p).2 - s := SevenLastMono.service_high h
    have h2 := height col x X g₀
    linarith [C.small, C.e0]
  · exact hx h

/-- **What a free follower off its row means in a final view of a leader**: it calls the leader that looks, which takes the colour of the follower for its own; from below its row if it is in the half of this leader,
from above if it is not. -/
theorem call (C : Pane x col e b b' l l' g g' X ε η) (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p c) Z) (hf : Free x col b b' l l' f) (h : gap col x Z f ≠ 0) :
    c = col f ∧ (∀ k, Inner n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) ∧ ((gap col x Z f < 0 ∧ Own β (x f).1) ∨ (0 < gap col x Z f ∧ ¬ Own β (x f).1)) := by
  have hl := lev_gap (col := col) (x := x) (i := f) (Ξ := Z)
  obtain ⟨β', q, hq, hcq, hcl, hd⟩ := SevenSeenInside.final_off hF hf.1 (ne_of C.tm hf.1.foll hp) fun h' => h (by linarith)
  by_cases hqp : q = p
  · subst hqp
    rw [ite_eq_left rfl] at hcq
    obtain rfl := C.tm.lead_base hq hp
    exact ⟨hcq, fun k hk hc => hcl k (ne_of C.tm hk.foll hp) hk hc, hd.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨by linarith [h.1], h.2⟩⟩
  · rw [ite_eq_right hqp] at hcq
    exact absurd ⟨hcq.symm, fun k hk hc => hcl k (ne_of C.tm hk.foll hp) hk (hc.trans hcq)⟩ (C.no hf hq)

/-- Of two free followers one is exactly on its row in a final view of a leader. -/
theorem two (C : Pane x col e b b' l l' g g' X ε η) (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p c) Z) (hf : Free x col b b' l l' f) (hf' : Free x col b b' l l' f')
    (ff : f ≠ f') : gap col x Z f = 0 ∨ gap col x Z f' = 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  obtain ⟨c1, k1, -⟩ := C.call hp hF hf h1
  obtain ⟨c2, k2, -⟩ := C.call hp hF hf' h2
  exact ff (C.tm.foll_inj hf.1.foll hf'.1.foll (dist_one C.even hp.1 (C.tm.onCol hf.1.foll) (C.tm.onCol hf'.1.foll) (le_antisymm (k1 f' hf'.1 (c2.symm.trans c1)) (k2 f hf.1 (c1.symm.trans c2)))))

/-- **A good view of a leader is a final one for a height between `X - η` and `X + ε`**, under which `g` or `g'` is exactly on its row. -/
theorem view (C : Pane x col e b b' l l' g g' X ε η) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ c ∈ palette col, ∃ Z, X - η ≤ Z ∧ (∃ f, Foll n (x f).1 ∧ gap col x Z f = 0) ∧ InFinal n (palette col) (seenBy col x p c) Z ∧ (gap col x Z g = 0 ∨ gap col x Z g' = 0) := by
  obtain ⟨c, hc, -, Ξ, hI | hF⟩ := hS
  · refine absurd ?_ (C.no_service (κ := fun j => if j = p then c else col j) (i := p) (s := 0) (Ξ := Ξ) (fun j => ?_) (seen_true p c))
    · rw [shown_seen]; exact hI
    · split_ifs
      · exact hc
      · exact mem_palette col j
  have n0 := C.n0
  rcases C.two hp hF C.fg C.fg' C.gg with h | h
  · exact ⟨c, hc, Ξ, by rw [SevenLastHomeFew.gap_shift (X := X)] at h; linarith [C.top.1], ⟨g, C.fg.1.foll, h⟩, hF, .inl h⟩
  · exact ⟨c, hc, Ξ, by rw [SevenLastHomeFew.gap_shift (X := X)] at h; linarith [C.win.1], ⟨g', C.fg'.1.foll, h⟩, hF, .inr h⟩

/-- There is no homecoming, as two followers have different heights. -/
theorem no_home (sm : ε < 1 / 4) (hm : Mixed x col b) (near : ∀ i, Inner n (x i).1 → -(1 / 4) ≤ gap col x X i ∧ gap col x X i ≤ 1 / 4 + ε) : ¬ ∃ H, HomeX x H :=
  SevenLastHomeFew.Band.no_home sm hm near

theorem calm (C : Pane x col e b b' l l' g g' X ε η) : ¬ ∃ H, HomeX x H := no_home (by linarith [C.small, C.n0]) C.mix C.near

/-- A leader with a good view is on its base column. -/
theorem home_of_snd (C : Pane x col e b b' l l' g g' X ε η) (hp : Leads x β p) (hlow : (x p).2 < X - 7 / 12) (hq : Leads x ρ q) (hS : Snd col x q) : (x p).1 = β := by
  by_contra h
  obtain ⟨c, -, Z, -, -, hF, -⟩ := C.view hq hS
  exact C.no_final (κ := fun j => if j = q then c else col j) (s := 0) hp h hlow (seen_true q c) (by rw [shown_seen]; exact hF)

/-- **A *Look* of `l` with a good view leaves it on its base column.** -/
theorem look (C : Pane x col e b b' l l' g g' X ε η) (hT : Turn col x l ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) : z.1 = b := by
  obtain ⟨c, hc, Z, -, hl, hF, -⟩ := C.view C.lead hS
  obtain ⟨zt, β, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead hT C.calm hW C.inn hc hF hl
  have h1 : zt.1 = b := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  rw [ez]; unfold partWay; simp only [h1, C.home]; ring

/-- **When `l'` is below `F`, the leader `l` has no final view for a height `X` or more.** -/
theorem blind (C : Pane x col e b b' l l' g g' X ε η) (hR : Floor x col X F l' l) (hd : (x l').2 < F) (hZ : X ≤ Z) (hF : InFinal n (palette col) (seenBy col x l c) Z) : False := by
  have ll : l' ≠ l := fun h => C.ne (C.tm.lead_base C.lead (h ▸ C.lead'))
  have m' : (x l', col l') ∈ seenBy col x l c := SevenSeenInside.mem_seenBy ll
  have f1 := hR.le_row
  have f2 := hR.le_top
  have f3 : rowOf col X l' ≤ rowOf col Z l' := by unfold rowOf; rw [SevenLastHomeFew.row_shift (X := X) (Z := Z)]; linarith
  have f4 := SevenLastHomeFew.row_shift (X := X) (Z := Z) (palette col).card
  rcases hF.2 b' C.lead'.1 _ m' C.lead'.2 with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨-, h | ⟨h, -, h', -⟩⟩
  · have h : (x l').2 = rowOf col Z l' := h
    linarith
  · have h : (x l').2 = Z := congrArg Prod.snd h
    linarith
  · have h : rowOf col Z l' ≤ (x l').2 := h
    linarith
  · have h : Z - 1 / 3 ≤ (x l').2 := SevenLastMono.service_high h
    linarith [C.low]
  · rcases hR with hR | ⟨-, ⟨f, hf, hc⟩, -⟩
    · have h' : row Z (palette col).card ≤ (x l').2 := h'
      linarith
    · exact h _ (SevenSeenInside.mem_seenBy (ne_of C.tm hf.foll C.lead)) hf.foll hc

/-- **A *Look* of `l'` below `F` with a good view keeps it below `F`**, also under a height below `X`.  There `g` is above its row and calls `l'`, so `g` is in the half of `l`; the colour of `l` must then be the colour of
some follower, else `l'` could go up. -/
theorem sink (C : Pane x col e b b' l l' g g' X ε η) (hR : Floor x col X F l' l) (hue : (∃ f, Inner n (x f).1 ∧ col f = col l) ∨ Own b' (x g).1) (hlow : (x l').2 < F) (hT : Turn col x l' ρ z)
    (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l') : z.2 < F := by
  have hx := C.home_of_snd C.lead' C.low C.lead' hS
  obtain ⟨c, hc, Z, hZ, hl, hF, -⟩ := C.view C.lead' hS
  have f2 := hR.le_top
  have sm := C.small
  have e0 := C.e0
  have ml : (x l', c) ∈ seenBy col x l' c := Finset.mem_image.2 ⟨l', Finset.mem_univ _, by simp⟩
  have place := hF.2 b' C.lead'.1 _ ml C.lead'.2
  have reach : ¬ Reach n (palette col) (seenBy col x l' c) b' Z (x l') := fun h => by
    have h : Z - 1 / 3 ≤ (x l').2 := SevenLastMono.service_high h
    linarith [C.low]
  have notop : (x l').2 ≠ Z := fun h => by linarith
  -- what is needed of the colours
  have key : (∃ f, Inner n (x f).1 ∧ col f = col l) ∧ ((∀ f, Inner n (x f).1 → gap col x Z f = 0) → ¬ ∀ f, Inner n (x f).1 → col f ≠ c) := by
    rcases hR with hR | ⟨-, ⟨f₁, i1, c1⟩, f₂, i2, c2⟩
    swap
    · refine ⟨⟨f₂, i2, c2⟩, fun _ h => ?_⟩
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hc
      rcases C.tm.foll_or j with hf | ⟨β', hq⟩
      · exact h j (inner_of C.tm hf) hj
      · rcases C.lead_or hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact h f₂ i2 (c2.trans hj)
        · exact h f₁ i1 (c1.trans hj)
    have low : Z < X := by
      by_contra hZX
      have hZX := not_lt.1 hZX
      have k := SevenLastHomeWide.row_le (X := Z) (col := col) c
      have k' := SevenLastHomeFew.row_shift (X := X) (Z := Z) (palette col).card
      rcases place with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨-, h | ⟨-, -, h, -⟩⟩
      · have h : (x l').2 = row Z (rk (palette col) c) := h
        linarith
      · exact notop (congrArg Prod.snd h)
      · have h : row Z (rk (palette col) c) ≤ (x l').2 := h
        linarith
      · exact reach h
      · have h : row Z (palette col).card ≤ (x l').2 := h
        linarith
    have g0 : 0 < gap col x Z g := by rw [SevenLastHomeFew.gap_shift (X := X)]; linarith [C.top.1]
    refine ⟨hue.resolve_right fun ho => ?_, fun h => absurd (h g C.fg.1) g0.ne'⟩
    rcases (C.call C.lead' hF C.fg g0.ne').2.2 with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · exact h ho
  obtain ⟨⟨f₂, i2, c2⟩, last⟩ := key
  obtain ⟨zt, β, b0, b1, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead' hT C.calm hW C.inn hc hF hl
  have onr : (∀ q ∈ seenBy col x l' c, Foll n q.1.1 → Right (palette col) Z q) → ∀ f, Inner n (x f).1 → gap col x Z f = 0 := fun hr f hf => by
    have h : (x f).2 = rowOf col Z f := hr _ (SevenSeenInside.mem_seenBy (ne_of C.tm hf.foll C.lead')) hf.foll
    unfold gap; rw [h, sub_self]
  have h1 : zt.2 < F := by
    rcases h with ⟨h | ⟨β', q, hq, hne, hall⟩, -⟩ | ⟨-, -, ⟨f, hf, hfu, h⟩ | ⟨hno, ⟨h, -⟩ | ⟨-, hk⟩⟩⟩
    · exact absurd hx h
    · rcases C.lead_or hq with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact absurd c2 (hall f₂ i2.foll)
      · exact absurd h hne
    · have hf' := inner_of C.tm hf
      have fl := ne_of C.tm hf C.lead'
      have hg : gap col x Z f ≠ 0 := by rcases hfu with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
      have elv := lev_gap (col := col) (x := x) (i := f) (Ξ := Z)
      obtain ⟨β', q, hq, hcq, -, hdir⟩ := SevenSeenInside.final_off hF hf' fl (fun h => hg (by rw [← elv, h, sub_self]))
      have hq' : β' = b' ∧ q = l' := by
        rcases C.lead_or hq with ⟨rfl, rfl⟩ | h
        · exfalso
          have bb := SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne
          rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfu with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact C.ne (own_unique C.lead.1 C.lead'.1 (C.tm.onCol hf) h2 h3)
          · linarith
          · linarith
          · have h2 : ¬ 0 ≤ (x f).1 * β' := h2
            have h3 : ¬ 0 ≤ (x f).1 * b' := h3
            rw [bb, mul_neg] at h3
            linarith [not_le.1 h2, not_le.1 h3]
        · exact h
      rw [ite_eq_left hq'.2] at hcq
      have ezt : zt.2 = row Z (rk (palette col) c) := by rw [h, hcq]; rfl
      rw [ezt]
      rcases place with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨hr, -⟩
      · have h : (x l').2 = row Z (rk (palette col) c) := h
        linarith
      · exact absurd (congrArg Prod.snd h) notop
      · have h : row Z (rk (palette col) c) ≤ (x l').2 := h
        linarith
      · exact absurd (onr hr f hf') hg
    · rw [h]; exact hlow
    · exfalso
      rcases place with ⟨-, -, h⟩ | h | ⟨-, -, -, q, hq, hqf, hqc, hcall, hoff⟩ | ⟨hr, h | ⟨h, -⟩⟩
      · exact hk _ (rk_pos hc) (rk_le _ _) h
      · exact notop (congrArg Prod.snd h)
      · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
        have hfl : f ≠ l' := ne_of C.tm hqf C.lead'
        have e1 : (if f = l' then c else col f) = col f := ite_eq_right hfl
        rw [e1] at hqc hoff hcall
        have hoff : |gap col x Z f| = 1 / 4 := hoff
        obtain ⟨-, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := hcall
        · have h : gap col x Z f < 0 := h
          rw [abs_of_neg h] at hoff
          exact hno ⟨f, hqf, .inl ⟨h', by linarith⟩⟩
        · have h : 0 < gap col x Z f := h
          rw [abs_of_pos h] at hoff
          exact hno ⟨f, hqf, .inr ⟨h', hoff⟩⟩
      · exact reach h
      · exact last (onr hr) fun f hf => h _ (SevenSeenInside.mem_seenBy (ne_of C.tm hf.foll C.lead')) hf.foll
  rw [ez]; unfold partWay; dsimp only
  exact SevenLastBadInside.mix_lt b0 b1 hlow h1

/-- **A *Look* of a follower**: a free one between `-η` and `ε` keeps its height, and each follower stays between `-1/4` and `1/4 + ε`. -/
theorem foll (C : Pane x col e b b' l l' g g' X ε η) (hi : Inner n (x i).1) (hT : Turn col x i ρ z) (hW : ¬ ∃ H, WaitX x H) :
    (-(1 / 4) ≤ gap col x X i + (z.2 - (x i).2) ∧ gap col x X i + (z.2 - (x i).2) ≤ 1 / 4 + ε) ∧
      (Free x col b b' l l' i → z.2 = (x i).2) := by
  have hg := C.near i hi
  have sm := C.small
  have e0 := C.e0
  have n0 := C.n0
  have stay : z.2 = (x i).2 → (-(1 / 4) ≤ gap col x X i + (z.2 - (x i).2) ∧ gap col x X i + (z.2 - (x i).2) ≤ 1 / 4 + ε) ∧ (Free x col b b' l l' i → z.2 = (x i).2) := fun h => by
    rw [h, sub_self, add_zero]; exact ⟨hg, fun _ => rfl⟩
  by_cases hx' : (x l').1 = b'
  swap
  · refine stay (congrArg Prod.snd (?_ : z = x i))
    rcases SevenLastBadInside.gate C.tm hW C.calm hi.foll hT with h | ⟨κ, hP, hκ, Ξ, h | h⟩
    · exact h
    · exact absurd h (C.no_service hP hκ)
    · exact absurd h (C.no_final C.lead' hx' C.low hκ)
  have home : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by
    rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.home, hx']
  rcases SevenLastFalls.look_read C.tm C.even hi.foll hT home with h | ⟨a, Z, V, β, s, b0, b1, ez, hs, hcall⟩
  · exact stay (congrArg Prod.snd h)
  have r0 := height col x X
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  -- the follower `i` takes its own colour, and another free follower is exactly on its row under the reading
  have read : ∀ g₀, g₀ ≠ i → Free x col b b' l l' g₀ → -η ≤ gap col x X g₀ → gap col x X g₀ ≤ ε → a = col i ∧ gap col x Z g₀ = 0 := fun g₀ gi mg g1 g2 => by
    have sh := SevenLastHomeFew.gap_shift (col := col) (x := x) (X := X) (Z := Z) g₀
    obtain ⟨v1, v2⟩ := V.others g₀ gi mg.1.foll
    obtain ⟨v3, v4⟩ := abs_le.1 v1
    have ea : a = col i := SevenLastFalls.rk_close V.mem (mem_palette col i) (by
      unfold row at o1 o2
      exact abs_lt.2 ⟨by linarith [r0 i, hg.1, hg.2], by linarith [r0 i, hg.1, hg.2]⟩)
    refine ⟨ea, ?_⟩
    by_contra h
    obtain ⟨β', p, hp, hc, -, H, H'⟩ := v2 h
    refine C.no mg hp ⟨hc.symm, fun k hk hkc => ?_⟩
    by_cases hki : k = i
    · rw [hki]; exact H' (by rw [ea, ← hki, hkc, hc])
    · exact H k hki hk.foll (hkc.trans hc)
  obtain ⟨g₀, gi, mg, g1, g2⟩ := C.pick i
  have ea := (read g₀ gi mg g1 g2).1
  have hfree : Free x col b b' l l' i → z.2 = (x i).2 := fun hf => by
    have near : ∀ {β' p}, Leads x β' p → col p = a → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β'| ≤ |(x k).1 - β'|) → False := fun {β' p} hp hc H =>
      C.no hf hp ⟨(hc.trans ea).symm, fun k hk hkc => by
        by_cases hki : k = i
        · rw [hki]
        · exact H k hki hk.foll (hkc.trans hc)⟩
    have s0 : s = 0 := by
      by_contra h
      obtain ⟨β', p, hp, hc, H⟩ := hcall h
      exact near hp hc H
    have o0 : (x i).2 - row Z (rk (palette col) a) = 0 := by
      by_contra h
      obtain ⟨β', p, hp, hc, -, H⟩ := V.own.2 h
      exact near hp hc H
    rw [ez, s0, add_zero, show row Z (rk (palette col) a) - (x i).2 = 0 by linarith, mul_zero, add_zero]
  by_cases hig : g = i
  · exact stay (hfree (hig ▸ C.fg))
  refine ⟨?_, hfree⟩
  have ge := (read g hig C.fg (by linarith [C.top.1]) C.top.2).2
  rw [SevenLastHomeFew.gap_shift (X := X)] at ge
  have key : gap col x X i + (z.2 - (x i).2) = gap col x X i + β * ((gap col x X g + s) - gap col x X i) := by
    have : row Z (rk (palette col) a) - (x i).2 = gap col x X g - gap col x X i := by
      rw [ea]; have := r0 i; unfold row; linarith
    rw [ez, show row Z (rk (palette col) a) + s - (x i).2 = (row Z (rk (palette col) a) - (x i).2) + s by ring, this]; ring
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  rw [key]
  exact hull hg.1 hg.2 (by linarith [C.top.1]) (by linarith [C.top.2]) b0 b1

/-- **When `g` is on its row and `g'` not above, `l` reads `X` or more**, if `g` is in the half of `l`, or `g'` is on its row too, or a third free follower is at another distance from its row than `g'`. -/
theorem reads_top (C : Pane x col e b b' l l' g g' X ε η) (h0 : gap col x X g = 0)
    (h : Own b (x g).1 ∨ gap col x X g' = 0 ∨ ∃ h, Free x col b b' l l' h ∧ h ≠ g ∧ gap col x X h ≠ gap col x X g') (hS : Snd col x l) :
    ∃ c Z, X ≤ Z ∧ InFinal n (palette col) (seenBy col x l c) Z := by
  obtain ⟨c, -, Z, -, -, hF, hv⟩ := C.view C.lead hS
  refine ⟨c, Z, ?_, hF⟩
  have sg := SevenLastHomeFew.gap_shift (col := col) (x := x) (X := X) (Z := Z) g
  have sg' := SevenLastHomeFew.gap_shift (col := col) (x := x) (X := X) (Z := Z) g'
  by_contra hZ
  have hZ := not_le.1 hZ
  have g1 : 0 < gap col x Z g := by linarith
  have g2 := hv.resolve_left g1.ne'
  rcases h with h | h | ⟨k, hk, kg, hne⟩
  · rcases (C.call C.lead hF C.fg g1.ne').2.2 with ⟨h', -⟩ | ⟨-, h'⟩
    · linarith
    · exact h' h
  · linarith
  · have h3 := (C.two C.lead hF hk C.fg kg).resolve_right g1.ne'
    rw [SevenLastHomeFew.gap_shift (X := X)] at h3
    exact hne (by linarith)

/-- **When `g`, of the half of `l'`, is on its row and two other free followers are at one height below theirs, `l'` has no good view.** -/
theorem dark (C : Pane x col e b b' l l' g g' X ε η) (h0 : gap col x X g = 0) (ho : Own b' (x g).1) (hh : Free x col b b' l l' h) (hg : h ≠ g') (h1 : gap col x X g' < 0) (h2 : gap col x X h = gap col x X g') :
    ¬ Snd col x l' := fun hS => by
  obtain ⟨c, -, Z, -, -, hF, hv⟩ := C.view C.lead' hS
  have sg := SevenLastHomeFew.gap_shift (col := col) (x := x) (X := X) (Z := Z) g
  have sg' := SevenLastHomeFew.gap_shift (col := col) (x := x) (X := X) (Z := Z) g'
  have sh := SevenLastHomeFew.gap_shift (col := col) (x := x) (X := X) (Z := Z) h
  by_cases hz : gap col x Z g = 0
  · rcases C.two C.lead' hF hh C.fg' hg with h3 | h3 <;> linarith
  · have h3 := hv.resolve_left hz
    rcases (C.call C.lead' hF C.fg hz).2.2 with ⟨h', -⟩ | ⟨-, h'⟩
    · linarith
    · exact h' ho

/-- **A *Look* of a leader with a good view never raises it**, if each colour occurs among the followers: the leader is on its base column, stays on it, and its target is not above its place.  Without a complete signal it stays; with one
it goes to the row of its assumed colour, on or above which it is. -/
theorem descend (C : Pane x col e b b' l l' g g' X ε η) (hP : ∀ a ∈ palette col, ∃ f, Inner n (x f).1 ∧ col f = a) (hp : Leads x β p) (hT : Turn col x p ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x p) :
    (x p).1 = β ∧ z.1 = β ∧ z.2 ≤ (x p).2 := by
  have hx : (x p).1 = β := by
    rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.home, C.home_of_snd C.lead' C.low C.lead' hS]
  obtain ⟨c, hc, Z, -, hl, hF, -⟩ := C.view hp hS
  have pl := SevenSeenOver.home_place C.tm (fun f hf => ne_of C.tm hf hp) hF hp hx
  simp only [↓reduceIte] at pl
  obtain ⟨f₀, i0, c0⟩ := hP c hc
  have n0 := ne_of C.tm i0.foll hp
  obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even hp hT C.calm hW C.inn hc hF hl
  have h1 : zt.1 = β ∧ zt.2 ≤ (x p).2 := by
    rcases h with ⟨h | ⟨β', q, hq, hne, hall⟩, -⟩ | ⟨-, hz, ⟨f, hf, hfu, h⟩ | ⟨hno, ⟨h, -⟩ | ⟨h, hk⟩⟩⟩
    · exact absurd hx h
    · obtain ⟨f, hf, hfc⟩ := hP _ (mem_palette col q)
      exact absurd hfc (hall f hf.foll)
    · refine ⟨hz, ?_⟩
      have hf' := inner_of C.tm hf
      have fl := ne_of C.tm hf hp
      have hg : gap col x Z f ≠ 0 := by rcases hfu with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
      have elv := lev_gap (col := col) (x := x) (i := f) (Ξ := Z)
      obtain ⟨β', q, hq, hcq, -, hdir⟩ := SevenSeenInside.final_off hF hf' fl (fun h => hg (by rw [← elv, h, sub_self]))
      have hb : β = β' := by
        by_contra hne
        have bb := SevenLastHomeWide.bases C.even hq.1 hp.1 (Ne.symm hne)
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfu with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hne (own_unique hp.1 hq.1 (C.tm.onCol hf) h3 h2)
        · linarith
        · linarith
        · have h2 : ¬ 0 ≤ (x f).1 * β' := h2
          have h3 : ¬ 0 ≤ (x f).1 * β := h3
          rw [bb, mul_neg] at h3
          linarith [not_le.1 h2, not_le.1 h3]
      subst hb
      rw [ite_eq_left (C.tm.lead_one hq hp)] at hcq
      have ezt : zt.2 = row Z (rk (palette col) c) := by rw [h, hcq]; rfl
      have low := rowOf_le col Z f
      rcases pl with ⟨h2, -⟩ | h2 | ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [ezt, h2]
      · rw [h, h2]; linarith
      · rw [ezt]; exact h2
      · exact absurd ((ite_eq_right n0).trans c0) (h2 f₀ i0.foll)
    · rw [h]; exact ⟨hx, le_rfl⟩
    · refine ⟨hz, ?_⟩
      rcases pl with ⟨h2, -⟩ | h2 | ⟨-, -, f, hf, -, hcall, hoff⟩ | ⟨h2, -⟩
      · exact absurd h2 (hk _ (rk_pos hc) (rk_le _ _))
      · rw [h, h2]
      · exfalso
        have e1 : (if f = p then c else col f) = col f := ite_eq_right (ne_of C.tm hf hp)
        rw [e1] at hoff hcall
        have hoff : |gap col x Z f| = 1 / 4 := hoff
        obtain ⟨-, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := hcall
        · have h : gap col x Z f < 0 := h
          rw [abs_of_neg h] at hoff
          exact hno ⟨f, hf, .inl ⟨h', by linarith⟩⟩
        · have h : 0 < gap col x Z f := h
          rw [abs_of_pos h] at hoff
          exact hno ⟨f, hf, .inr ⟨h', hoff⟩⟩
      · exact absurd ((ite_eq_right n0).trans c0) (h2 f₀ i0.foll)
  refine ⟨hx, ?_, ?_⟩ <;> rw [ez] <;> unfold partWay <;> dsimp only
  · rw [h1.1, hx]; ring
  · nlinarith [h1.2]

end Pane

end static

/-! ## 2. Over time -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' v i : Fin w.1.n} {W : Finset (Fin w.1.n)}
  {s t u T N J : ℕ} {B H X F M y β ε η d : ℝ} {a : Fin w.1.m}

/-- **What two free followers need in the run**: a set `W` of free followers with `g ≠ g'` in it, and two colours in the half of `l`. -/
structure Two (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (W : Finset (Fin w.1.n)) : Prop where
  free : ∀ i ∈ W, ∀ t, Free (plc r α c t) w.1.col b b' l l' i
  mg : g ∈ W
  mg' : g' ∈ W
  gg : g ≠ g'
  mix : ∀ t, Mixed (plc r α c t) w.1.col b

/-- What is fixed in the run: the columns and the colours.  `W` is a set of free followers with `g`, `g'` in it; `g` is in the half of `l`, or `W` has a third one (`third`); some follower has the colour of `l`, or `g` is in the
half of `l'` (`hue`). -/
structure Fixed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (W : Finset (Fin w.1.n)) (X F M : ℝ) : Prop extends Two r α c b b' l l' g g' W where
  third : Own b (plc r α c 0 g).1 ∨ ∃ h ∈ W, h ≠ g ∧ h ≠ g'
  hue : (∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col l) ∨ Own b' (plc r α c 0 g).1
  floor : ∀ t, Floor (plc r α c t) w.1.col X F l' l
  high : ∀ i, Inner w.1.n (plc r α c 0 i).1 → M ≤ rowOf w.1.col X i + 1 / 2

/-- **The state of the followers and of `l` that lasts**: the bounds of `Pane` for places and targets; the followers of `W` go to heights between `-η` and `0` from their rows, `g` to its row, from above; `l'` is low or outside;
`l` is on its base column or outside with its target. -/
structure Core (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (W : Finset (Fin w.1.n)) (X ε η : ℝ) (t : ℕ) : Prop where
  small : ε + η < 1 / 4
  e0 : 0 ≤ ε
  n0 : 0 ≤ η
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → (-(1 / 4) ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ 1 / 4 + ε) ∧
    (-(1 / 4) ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 1 / 4 + ε)
  win : ∀ i ∈ W, (-η ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ ε) ∧ (-η ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 0)
  top : 0 ≤ gap w.1.col (plc r α c t) X g ∧ gap w.1.col (tgt r α c t) X g = 0
  low : (plc r α c t l').2 < X - 7 / 12 ∨ 0 < offs b' (plc r α c t l').1
  side : Rim r α c b l t

/-- **`Core`, and the way of `l'` to its target is `Gone`**, but for the first point. -/
structure Lasts (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (W : Finset (Fin w.1.n)) (X ε η F M : ℝ) (t : ℕ) : Prop extends Core r α c b b' l l' g W X ε η t where
  way : ∀ β, 0 < β → β ≤ 1 → Gone b' F M (partWay (plc r α c t l') (tgt r α c t l') β)

theorem Fixed.low (K : Fixed r α c b b' l l' g g' W X F M) {q : ℝ × ℝ} (h : Gone b' F M q) : q.2 < X - 7 / 12 ∨ 0 < offs b' q.1 := by
  have h1 := K.high g (K.free g K.mg 0).1
  have h2 := rowOf_le w.1.col X g
  have h3 := (K.floor 0).le_top
  rcases h with h | h | ⟨-, h⟩
  · exact .inr h
  · exact .inl (by linarith)
  · exact .inl (by linarith)

/-- While no leader is outside the places are those of `Pane`. -/
theorem Core.pane (S : Core r α c b b' l l' g W X ε η t) (D : Duo r α c e b b' l l') (K : Two r α c b b' l l' g g' W) (z : offs b (plc r α c t l).1 ≤ 0)
    (z' : offs b' (plc r α c t l').1 ≤ 0) : Pane (plc r α c t) w.1.col e b b' l l' g g' X ε η := by
  refine ⟨SevenLastMono.team_in D z z', D.even, D.lead t, D.lead' t, D.ne, fun β p hp => ?_, K.free g K.mg t, K.free g' K.mg' t, K.gg, S.small, S.e0, S.n0, fun i hi => (S.near i hi).1,
    ⟨S.top.1, (S.win g K.mg).1.2⟩, (S.win g' K.mg').1, S.low.resolve_right (not_lt.2 z'), K.mix t, offs_inj D.b0 ((le_antisymm z S.side.1).trans (offs_base D.b0).symm)⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_out D.b0 z
  · exact not_out D.b0' z'

theorem Core.no_home (S : Core r α c b b' l l' g W X ε η t) (K : Two r α c b b' l l' g g' W) : ¬ ∃ H, HomeX (plc r α c t) H :=
  Pane.no_home (by linarith [S.small, S.n0]) (K.mix t) fun i hi => (S.near i hi).1

/-- **While the place of `l'` is lost, `l` has no final view for a height `X` or more.** -/
theorem Lasts.blind (S : Lasts r α c b b' l l' g W X ε η F M t) (D : Duo r α c e b b' l l') (K : Fixed r α c b b' l l' g g' W X F M) (h : Gone b' F M (plc r α c t l'))
    (hv : Pane (plc r α c t) w.1.col e b b' l l' g g' X ε η → Snd w.1.col (plc r α c t) l → ∃ (a : Fin w.1.m) (Z : ℝ), X ≤ Z ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Z) :
    ¬ Snd w.1.col (plc r α c t) l := fun hS => by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have C := S.pane D K.toTwo z z'
  obtain ⟨a, Z, hZ, hF⟩ := hv C hS
  rcases h with h | h | ⟨h, -⟩
  · exact absurd h (not_lt.2 z')
  · exact C.blind (K.floor t) h hZ hF
  · rw [C.home_of_snd C.lead' C.low C.lead hS, offs_base D.b0'] at h; exact lt_irrefl _ h

/-- **A *Look* of `l'` from a lost place gives it a way of lost places.** -/
theorem Lasts.gone (S : Lasts r α c b b' l l' g W X ε η F M t) (O : Opn r α c e b b' l l' T) (K : Fixed r α c b b' l l' g g' W X F M) (ht : t ≤ T) (hl : r.Looks t l')
    (h : Gone b' F M (plc r α c t l')) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Gone b' F M (partWay (plc r α c t l') (tgt r α c (t + 1) l') β) := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home K.toTwo
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨z, z'⟩ := in_of_snd D hS
    have C := S.pane D K.toTwo z z'
    have hx := C.home_of_snd C.lead' C.low C.lead' hS
    have h : (plc r α c t l').2 < F := by
      rcases h with h | h | ⟨h, -⟩
      · exact absurd h (not_lt.2 z')
      · exact h
      · rw [hx, offs_base D.b0'] at h; exact absurd h (lt_irrefl _)
    have hue : (∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l) ∨ Own b' (plc r α c t g).1 :=
      K.hue.imp (fun ⟨f, h1, h2⟩ => ⟨f, D.inner t h1, h2⟩) fun h => by rw [(same D 0 t g (K.free g K.mg 0).1).2]; exact h
    exact low_way h (C.sink (K.floor t) hue h (D.look hl).2.2 hW hS) b0 b1
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  rcases h with h | h | ⟨h1, h2⟩
  · have h3 : 0 < offs b' (tgt r α c (t + 1) l').1 := (lt_min (by norm_num) h).trans_le m1
    refine .inl ?_
    show 0 < offs b' (_ + β * (_ - _))
    rw [offs_mix D.b0']
    rcases b1.eq_or_lt with rfl | b1
    · linarith
    · nlinarith [mul_nonneg b0 h3.le, mul_pos (sub_pos.2 b1) h]
  · exact low_way h (m2.trans_lt h) b0 b1
  obtain ⟨V, ⟨f₀, hf₀, e₀⟩, hlo, -⟩ := O.bad_look ht hl hH hS
  have hi := K.high f₀ (D.inner 0 hf₀)
  have n1 := (S.near f₀ hf₀).1.1
  have eg : gap w.1.col (plc r α c t) X f₀ = (plc r α c t f₀).2 - rowOf w.1.col X f₀ := rfl
  by_cases deep : (plc r α c t l').2 ≤ V - 2 * (palette w.1.col).card - 2
  · have h3 := (K.floor t).ge
    have h4 := rowOf_le w.1.col X f₀
    have n2 := (S.near f₀ hf₀).1.2
    have sm := S.small
    have n0 := S.n0
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have h5 : (plc r α c t l').2 < F := by unfold row at h3; linarith
    exact low_way h5 (m2.trans_lt h5) b0 b1
  · have h3 := straight D.n5 (D.lead' t) (D.look hl).2.2 hH hW hS ⟨f₀, hf₀, e₀⟩ hlo (by linarith) (by linarith) (not_le.1 deep)
    refine .inr (.inr ⟨?_, ?_⟩)
    · show offs b' (_ + β * (_ - _)) < 0
      rw [h3, sub_self, mul_zero, add_zero]; exact h1
    · show _ + β * (_ - _) ≤ M
      nlinarith

/-- **One event for a follower**: the bounds stay, and a follower of `W` does not change the height of its target. -/
theorem Core.foll (S : Core r α c b b' l l' g W X ε η t) (O : Opn r α c e b b' l l' T) (K : Two r α c b b' l l' g g' W) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1) :
    ((-(1 / 4) ≤ gap w.1.col (plc r α c (t + 1)) X i ∧ gap w.1.col (plc r α c (t + 1)) X i ≤ 1 / 4 + ε) ∧
      (-(1 / 4) ≤ gap w.1.col (tgt r α c (t + 1)) X i ∧ gap w.1.col (tgt r α c (t + 1)) X i ≤ 1 / 4 + ε)) ∧
    (i ∈ W → gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i)) := by
  have D := O.duo
  have hW := O.no_wait ht
  obtain ⟨n1, n2⟩ := S.near i hi
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) := by
      have : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
      unfold gap; rw [this]; ring
    have e4 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i := by unfold gap; rw [e2]
    refine ⟨?_, fun _ => ⟨e4, β, b0, b1, e3⟩⟩
    rw [e3, e4]
    exact ⟨hull n1.1 n1.2 n2.1 n2.2 b0 b1, n2⟩
  · have key : (-(1 / 4) ≤ gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ∧
          gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ≤ 1 / 4 + ε) ∧
        (Free (plc r α c t) w.1.col b b' l l' i → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) := by
      have still : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → tgt r α c (t + 1) i = plc r α c t i := fun hp h => SevenLastInsideOld.out_still O ht hi hT hp h
      rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
      · rw [still (D.lead t) z, sub_self, add_zero]; exact ⟨n1, fun _ => rfl⟩
      rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
      · rw [still (D.lead' t) z', sub_self, add_zero]; exact ⟨n1, fun _ => rfl⟩
      exact (S.pane D K z z').foll hi hT hW
    rw [e1, gap_diff (x := plc r α c t) (y := tgt r α c (t + 1))]
    refine ⟨⟨n1, key.1⟩, fun h => ⟨?_, 0, le_rfl, zero_le_one, by ring⟩⟩
    rw [key.2 (K.free i h t), sub_self, add_zero]
    unfold gap; rw [e0]

/-- **`Core` lasts**, while the start is open, if `l'` stays low or outside. -/
theorem Core.next (S : Core r α c b b' l l' g W X ε η t) (O : Opn r α c e b b' l l' T) (K : Two r α c b b' l l' g g' W) (ht : t ≤ T)
    (hlow : (plc r α c (t + 1) l').2 < X - 7 / 12 ∨ 0 < offs b' (plc r α c (t + 1) l').1) : Core r α c b b' l l' g W X ε η (t + 1) := by
  have D := O.duo
  have hH := S.no_home K
  have e0 := S.e0
  have fo := fun i (h : i ∈ W) => (S.foll O K ht (K.free i h t).1).2 h
  refine ⟨S.small, S.e0, S.n0, fun i hi => (S.foll O K ht (D.inner t hi)).1, fun i hi => ?_, ?_, hlow, ?_⟩
  · obtain ⟨h1, β, b0, b1, h2⟩ := fo i hi
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := S.win i hi
    rw [h1, h2]
    exact ⟨hull a1 a2 a3 (a4.trans e0) b0 b1, a3, a4⟩
  · obtain ⟨h1, β, b0, b1, h2⟩ := fo g K.mg
    obtain ⟨a1, a2⟩ := S.top
    rw [h1, h2, a2]
    exact ⟨by nlinarith, rfl⟩
  by_cases hl : r.Looks t l
  · obtain ⟨-, e1, hT⟩ := D.look hl
    by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨z, z'⟩ := in_of_snd D hS
      have C := S.pane D K z z'
      unfold Rim
      rw [e1, C.look hT (O.no_wait ht) hS, C.home, offs_base D.b0]
      exact ⟨le_rfl, le_rfl, fun h => h⟩
    · exact SevenLastMono.rim_quiet D.symm S.side ⟨hH, hS⟩
  · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
    · exact SevenLastMono.rim_move D.symm S.side b0 b1 e1 e2
    · exact absurd h hl

/-- **It lasts**, while the start is open. -/
theorem Lasts.next (S : Lasts r α c b b' l l' g W X ε η F M t) (O : Opn r α c e b b' l l' T) (K : Fixed r α c b b' l l' g g' W X F M) (ht : t ≤ T) :
    Lasts r α c b b' l l' g W X ε η F M (t + 1) := by
  have D := O.duo
  have lead : ((plc r α c (t + 1) l').2 < X - 7 / 12 ∨ 0 < offs b' (plc r α c (t + 1) l').1) ∧
      ∀ β, 0 < β → β ≤ 1 → Gone b' F M (partWay (plc r α c (t + 1) l') (tgt r α c (t + 1) l') β) := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      rcases b0.eq_or_lt with rfl | b0
      · have : partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' := by unfold partWay; simp
        rw [this]; exact ⟨S.low, S.way⟩
      refine ⟨K.low (S.way β b0 b1), fun γ g0 g1 => ?_⟩
      have : partWay (partWay (plc r α c t l') (tgt r α c t l') β) (tgt r α c t l') γ = partWay (plc r α c t l') (tgt r α c t l') (β + γ * (1 - β)) := by
        unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
      rw [this]
      exact S.way _ (by nlinarith) (by nlinarith)
    · rw [e1]
      have h := S.way 1 one_pos le_rfl
      rw [e0, SevenLooseRun.part_one] at h
      exact ⟨S.low, fun β b0 b1 => S.gone O K ht hl h b0.le b1⟩
  exact ⟨S.toCore.next O K.toTwo ht lead.1, lead.2⟩

/-- **From such a state an open run has less than `J + N + 5` epochs.** -/
theorem Lasts.ends (S : Lasts r α c b b' l l' g W X ε η F M s) (O : Opn r α c e b b' l l' T) (K : Fixed r α c b b' l l' g g' W X F M) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E l'
  have und : ∀ t, s ≤ t → t ≤ T → Lasts r α c b b' l l' g W X ε η F M t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next O K (by omega)
  have gone : ∀ t, q ≤ t → t ≤ T → Gone b' F M (plc r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have h := S.way 1 one_pos le_rfl
      rw [SevenLooseRun.part_one] at h
      rw [q3]; exact h
    | succ t ht ih =>
      intro h
      have ih := ih (by omega)
      rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        rcases b0.eq_or_lt with rfl | b0
        · have : partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' := by unfold partWay; simp
          rw [this]; exact ih
        · exact (und t (by omega) (by omega)).way β b0 b1
      · rw [e1]; exact ih
  -- after one epoch the followers of `W` rest for ever, where they went at `s`
  have aims : ∀ i ∈ W, ∀ t, s ≤ t → t ≤ T → gap w.1.col (tgt r α c t) X i = gap w.1.col (tgt r α c s) X i := by
    intro i hi t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ t ht ih => exact fun h => (((und t ht (by omega)).foll O K.toTwo (by omega) (K.free i hi t).1).2 hi).1.trans (ih (by omega))
  have rests : ∀ i ∈ W, ∀ t, u ≤ t → t ≤ T → gap w.1.col (plc r α c t) X i = gap w.1.col (tgt r α c s) X i := by
    intro i hi
    obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E i
    have key : ∀ t, v ≤ t → t ≤ T → gap w.1.col (plc r α c t) X i = gap w.1.col (tgt r α c s) X i := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; unfold gap; rw [v3]
      | succ t ht ih =>
        intro h
        obtain ⟨-, β, -, -, h2⟩ := ((und t (by omega) (by omega)).foll O K.toTwo (by omega) (K.free i hi t).1).2 hi
        rw [h2, ih (by omega), aims i hi t (by omega) (by omega)]; ring
    exact fun t h1 h2 => key t (by omega) h2
  have g0 : ∀ t, u ≤ t → t ≤ T → gap w.1.col (plc r α c t) X g = 0 := fun t h1 h2 => (rests g K.mg t h1 h2).trans S.top.2
  have sm := S.small
  have hy : ∀ τ, u ≤ τ → τ ≤ T → (rowOf w.1.col X g ≤ (plc r α c τ g).2 ∧ (plc r α c τ g).2 ≤ rowOf w.1.col X g + 1) ∧ rowOf w.1.col X g ≤ (tgt r α c τ g).2 := fun τ m1 m2 => by
    have h1 := g0 τ m1 m2
    have h2 := (und τ (by omega) m2).top.2
    unfold gap at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hy' := (hy u le_rfl huT).1.2
  have hoff : ∀ {β p}, β ≠ 0 → (∀ t, Leads (plc r α c t) β p) → -(1 / 3) ≤ offs β (tgt r α c u p).1 := fun {β p} hβ hp => by
    obtain ⟨u₁, E₁, -⟩ := id hE
    obtain ⟨v, -, -, -, v3, -⟩ := SevenLooseCut.next_look D E₁ p
    rw [← v3]
    by_contra h
    have h := not_le.1 h
    obtain ⟨h1, h2⟩ := abs_lt.1 (SevenSeenOver.inside_abs hβ (hp v).2 (not_out hβ (by linarith)))
    rw [offs_end hβ] at h
    rcases sign_cases hβ with hs | hs <;> rw [hs] at h <;> linarith
  have own : ∀ {β} t, Own β (plc r α c 0 g).1 → Own β (plc r α c t g).1 := fun t h => by rw [(same D 0 t g (K.free g K.mg 0).1).2]; exact h
  have calm : ∀ τ, u ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ m1 m2 => (und τ (by omega) m2).no_home K.toTwo
  -- `l` is blind if it reads `X` or more
  have first : (∀ τ, u ≤ τ → τ ≤ T → Own b (plc r α c τ g).1 ∨ gap w.1.col (plc r α c τ) X g' = 0 ∨
      ∃ h, Free (plc r α c τ) w.1.col b b' l l' h ∧ h ≠ g ∧ gap w.1.col (plc r α c τ) X h ≠ gap w.1.col (plc r α c τ) X g') → False := fun hh => by
    have hrel := ((hR u huT).1 g (K.free g K.mg u).1).2.1
    have h1 := hoff D.b0 D.lead
    refine blind_ends (g := g) (y := rowOf w.1.col X g) O.symm hB (fun t ht => (hR t ht).symm) (N := N) (by linarith) (K.free g K.mg 0).1 J u calm
      (fun τ m1 m2 _ => (und τ (by omega) m2).blind D K (gone τ (by omega) m2) fun C hS =>
        C.reads_top (g0 τ m1 m2) (hh τ m1 m2) hS) hy ?_ hE
    linarith
  rcases own_or (SevenLastHomeWide.bases D.even (D.lead 0).1 (D.lead' 0).1 D.ne) (plc r α c 0 g).1 with ho | ho
  · exact first fun τ _ _ => .inl (own τ ho)
  by_cases a0 : gap w.1.col (tgt r α c s) X g' = 0
  · exact first fun τ m1 m2 => .inr (.inl ((rests g' K.mg' τ m1 m2).trans a0))
  rcases K.third with ho' | ⟨h, hh, hg, hg'⟩
  · exact first fun τ _ _ => .inl (own τ ho')
  by_cases a1 : gap w.1.col (tgt r α c s) X h = gap w.1.col (tgt r α c s) X g'
  swap
  · exact first fun τ m1 m2 => .inr (.inr ⟨h, K.free h hh τ, hg, by rw [rests h hh τ m1 m2, rests g' K.mg' τ m1 m2]; exact a1⟩)
  -- else `l'` is blind
  have hrel := ((hR u huT).2 g (K.free g K.mg u).1).2.1
  have h1 := hoff D.b0' D.lead'
  refine blind_ends (g := g) (y := rowOf w.1.col X g) O hB hR (N := N) (by linarith) (K.free g K.mg 0).1 J u calm (fun τ m1 m2 _ hS => ?_) hy ?_ hE
  · obtain ⟨z, z'⟩ := in_of_snd D hS
    refine ((und τ (by omega) m2).pane D K.toTwo z z').dark (g0 τ m1 m2) (own τ ho) (K.free h hh τ) hg' ?_ ?_ hS
    · rw [rests g' K.mg' τ m1 m2]; exact lt_of_le_of_ne (S.win g' K.mg').2.2 a0
    · rw [rests h hh τ m1 m2, rests g' K.mg' τ m1 m2]; exact a1
  · linarith

/-! ## 3. The reading of the robot that looks -/

/-- **`X` is the height that the robot reads which looks at `t`**: a follower `i` gets a new target, takes `a` for its own colour and reads `X`; or a leader `p` looks, takes `a` for its own colour and sees a final phase under `X`. -/
def Reads (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (X : ℝ) : Prop :=
  (∃ i a, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X) ∨
    ∃ β p a, Leads (plc r α c t) β p ∧ r.Looks t p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X

theorem homes (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [home, home']

theorem reads_of_step (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (St : LastStep r α c t) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') : ∃ X, Reads r α c t X := by
  rcases SevenLastJoined.kind_of_home D n6 St (homes D home home') with ⟨i, a, X, hc, V⟩ | ⟨β, p, a, X, hp, -, hl, -, ha, hI, -, -⟩
  · exact ⟨X, .inl ⟨i, a, hc, V⟩⟩
  · exact ⟨X, .inr ⟨β, p, a, hp, hl, ha, hI⟩⟩

/-- **Under the reading at most three followers are off their rows or call a leader** (`SevenLastHomeFew.rows_of_step`, for the height that is read). -/
theorem rows_of_reads (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) :
    ∃ E : Finset (Fin w.1.n), E.card ≤ 3 ∧ ∀ j ∉ E, Inner w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) X j = 0 ∧ Free (plc r α c t) w.1.col b b' l l' j := by
  have hm := homes D home home'
  have tm := SevenLoosePending.team_le D (t := t) fun β p hp => by rw [hm β p hp, offs_base (ne_zero D.n5 D.even hp.1)]
  have three : ∀ E₁ E₂ E₃ : Finset (Fin w.1.n), E₁.card ≤ 1 → E₂.card ≤ 1 → E₃.card ≤ 1 → (E₁ ∪ E₂ ∪ E₃).card ≤ 3 := fun E₁ E₂ E₃ h1 h2 h3 => by
    have := Finset.card_union_le (E₁ ∪ E₂) E₃
    have := Finset.card_union_le E₁ E₂
    omega
  rcases R with ⟨i, a, -, V⟩ | ⟨β, p, a, hp, -, -, hI⟩
  · let K := Finset.univ.filter fun k => k ≠ i ∧ Inner w.1.n (plc r α c t k).1
    have mK : ∀ {k}, k ∈ K ↔ k ≠ i ∧ Inner w.1.n (plc r α c t k).1 := by simp [K]
    have fK : ∀ k ∈ K, Foll w.1.n (plc r α c t k).1 := fun k hk => (mK.1 hk).2.foll
    refine ⟨{i} ∪ K.filter (SevenLastHomeFew.First (plc r α c t) w.1.col K b (w.1.col l)) ∪ K.filter (SevenLastHomeFew.First (plc r α c t) w.1.col K b' (w.1.col l')),
      three _ _ _ (Finset.card_singleton i).le (first_one tm D.even (D.lead t).1 fK) (first_one tm D.even (D.lead' t).1 fK), fun j hj hi => ?_⟩
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, not_or] at hj
    obtain ⟨⟨j1, j2⟩, j3⟩ := hj
    have jK := mK.2 ⟨j1, hi⟩
    refine ⟨by_contra fun h => ?_, hi, fun h => j2 ⟨jK, jK, h.1, fun k hk => h.2 k (mK.1 hk).2⟩, fun h => j3 ⟨jK, jK, h.1, fun k hk => h.2 k (mK.1 hk).2⟩⟩
    obtain ⟨β, p, hp, hc, -, H, -⟩ := (V.others j j1 hi.foll).2 h
    have : SevenLastHomeFew.First (plc r α c t) w.1.col K β (w.1.col p) j := ⟨jK, hc.symm, fun k hk hkc => H k (mK.1 hk).1 (fK k hk) (hkc.trans hc)⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [j2 ⟨jK, this⟩, j3 ⟨jK, this⟩]
  · let K := Finset.univ.filter fun k => Inner w.1.n (plc r α c t k).1
    have mK : ∀ {k}, k ∈ K ↔ Inner w.1.n (plc r α c t k).1 := by simp [K]
    have fK : ∀ k ∈ K, Foll w.1.n (plc r α c t k).1 := fun k hk => (mK.1 hk).foll
    refine ⟨K.filter (SevenLastHomeFew.First (plc r α c t) w.1.col K β a) ∪ K.filter (SevenLastHomeFew.First (plc r α c t) w.1.col K b (w.1.col l)) ∪ K.filter (SevenLastHomeFew.First (plc r α c t) w.1.col K b' (w.1.col l')),
      three _ _ _ (first_one tm D.even hp.1 fK) (first_one tm D.even (D.lead t).1 fK) (first_one tm D.even (D.lead' t).1 fK), fun j hj hi => ?_⟩
    simp only [Finset.mem_union, Finset.mem_filter, not_or] at hj
    obtain ⟨⟨j1, j2⟩, j3⟩ := hj
    have jK := mK.2 hi
    refine ⟨by_contra fun h => ?_, hi, fun h => j2 ⟨jK, jK, h.1, fun k hk => h.2 k (mK.1 hk)⟩, fun h => j3 ⟨jK, jK, h.1, fun k hk => h.2 k (mK.1 hk)⟩⟩
    obtain ⟨β', q, hq, hcq, hcl, -⟩ := SevenSeenInside.final_off hI hi (ne_of tm hi.foll hp) fun h' => h (by
      have := lev_gap (col := w.1.col) (x := plc r α c t) (i := j) (Ξ := X); linarith)
    by_cases hqp : q = p
    · subst hqp
      rw [ite_eq_left rfl] at hcq
      obtain rfl := tm.lead_base hq hp
      exact j1 ⟨jK, jK, hcq.symm, fun k hk hkc => hcl k (ne_of tm (fK k hk) hp) (mK.1 hk) (hkc.trans hcq)⟩
    · rw [ite_eq_right hqp] at hcq
      have : SevenLastHomeFew.First (plc r α c t) w.1.col K β' (w.1.col q) j := ⟨jK, hcq.symm, fun k hk hkc => hcl k (ne_of tm (fK k hk) hp) (mK.1 hk) (hkc.trans hcq)⟩
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [j2 ⟨jK, this⟩, j3 ⟨jK, this⟩]

/-- **`Margin.near` for the places follows from the look**: under the reading `X` every follower is at most `1/4` from its row; or a follower `i` looks and takes a foreign colour for its own, then this holds for all others, and `i` is more
than `1/2` from its row. -/
theorem near_of_reads (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) :
    (∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) ∨
      ∃ i a, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ 1 / 2 < |gap w.1.col (plc r α c t) X i| ∧
        ∀ j, j ≠ i → Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 := by
  have hm := homes D home home'
  have tm := SevenLoosePending.team_le D (t := t) fun β p hp => by rw [hm β p hp, offs_base (ne_zero D.n5 D.even hp.1)]
  rcases R with ⟨i, a, hc, V⟩ | ⟨β, p, a, hp, -, -, hI⟩
  · by_cases ha : a = w.1.col i
    · refine .inl fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        have h := V.own.1
        rw [ha] at h; exact h
      · exact (V.others j hji hj.foll).1
    · refine .inr ⟨i, a, hc, V, ha, ?_, fun j hji hj => (V.others j hji hj.foll).1⟩
      by_contra h
      obtain ⟨h1, h2⟩ := abs_le.1 (not_lt.1 h)
      obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
      have h3 := height w.1.col (plc r α c t) X i
      unfold row at o1 o2
      exact ha (SevenLastFalls.rk_close V.mem (mem_palette w.1.col i) (abs_lt.2 ⟨by linarith, by linarith⟩))
  · refine .inl fun j hj => ?_
    have h := SevenSeenInside.final_near hI hj (ne_of tm hj.foll hp)
    rwa [lev_gap] at h

/-! ## 4. At the first last step, `n ≥ 8` -/

/-- **What is asked at the last step `t`** under the reading `X`, with the exceptions `E` of `rows_of_reads` and a free follower `g` whose target is `ε` below its row.
`near`: the robot that looks does not take a foreign colour for its own, that is, places are near.  `tgts`: no target is more than `1/4` below its row.  `old`: beside `U` the targets are at most `d < 1/4` below their rows.  `g` is not in
`E` or `U`, and no follower beside `E` and `U` has a target nearer to its row (`high`, `aimg`).  `U` has at most `n - 8` robots, or `n - 7` if `g` is in the half of `l` (`few`).  `hue`: some follower has the colour of `l`, or `g` is in the
half of `l'`.  The other fields are those of `SevenLastHomeFew.Margin`, but with `ε` in place of `d`. -/
structure Least (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (E U : Finset (Fin w.1.n)) (X d ε F M : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4
  tgts : ∀ i, Inner w.1.n (plc r α c t i).1 → -(1 / 4) ≤ gap w.1.col (tgt r α c t) X i
  old : ∀ j ∉ U, Inner w.1.n (plc r α c t j).1 → -d ≤ gap w.1.col (tgt r α c t) X j
  gE : g ∉ E
  gU : g ∉ U
  mg : Inner w.1.n (plc r α c t g).1
  aimg : gap w.1.col (tgt r α c t) X g = -ε
  high : ∀ j, j ∉ E → j ∉ U → Inner w.1.n (plc r α c t j).1 → gap w.1.col (tgt r α c t) X j ≤ -ε
  few : U.card + 8 ≤ w.1.n ∨ (U.card + 7 ≤ w.1.n ∧ Own b (plc r α c t g).1)
  hue : (∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l) ∨ Own b' (plc r α c t g).1
  mix : Mixed (plc r α c t) w.1.col b
  floor : Floor (plc r α c t) w.1.col X F l' l
  roof : ∀ i, Inner w.1.n (plc r α c t i).1 → M ≤ rowOf w.1.col X i + 1 / 2
  low : (plc r α c t l').2 < X - 7 / 12 - ε
  way : ∀ β, 0 < β → β ≤ 1 → Gone b' (F - ε) (M - ε) (partWay (plc r α c t l') (tgt r α c t l') β)
  aim : 0 ≤ offs b (tgt r α c t l).1

/-- **At the first last step after a rest, both leaders home, `n ≥ 8`, any colours: over in time from `Least`**, whose margin is the least depth of an old target of a free follower, not the greatest. -/
theorem over_of_least (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T)
    {E U : Finset (Fin w.1.n)} (hc : E.card ≤ 3) (hr : ∀ j ∉ E, Inner w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) X j = 0 ∧ Free (plc r α c t) w.1.col b b' l l' j)
    (S : Least r α c b b' l l' g E U X d ε F M t) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  -- targets of followers are not above their places
  have sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2 := by
    obtain ⟨hB0, hR⟩ := O.rels hH
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
    exact (SevenLooseReturn.loose_on (N := N) O hB0 hR (by linarith) (epochs_fewer hE (by omega)) h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h)) t h1 le_rfl).sink
  have down : ∀ j, Inner w.1.n (plc r α c t j).1 → gap w.1.col (tgt r α c t) X j ≤ gap w.1.col (plc r α c t) X j := fun j hj => by
    have := sink j hj; unfold gap; linarith
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have p0 : 0 ≤ ε := by have h1 := down g S.mg; rw [S.aimg, (hr g S.gE S.mg).1] at h1; linarith
  have pd : ε ≤ d := by have h1 := S.old g S.gU S.mg; rw [S.aimg] at h1; linarith
  let W := Finset.univ.filter fun j => j ∉ E ∧ j ∉ U ∧ Inner w.1.n (plc r α c t j).1
  have mW : ∀ {j}, j ∈ W ↔ j ∉ E ∧ j ∉ U ∧ Inner w.1.n (plc r α c t j).1 := by simp [W]
  have gW : g ∈ W := mW.2 ⟨S.gE, S.gU, S.mg⟩
  have cW : w.1.n ≤ (W.erase g).card + U.card + 6 := by
    have c0 : (Finset.univ : Finset (Fin w.1.n)) ⊆ W.erase g ∪ {g} ∪ (E ∪ U) ∪ {l, l'} := fun j _ => by
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_insert, mW]
      rcases tm.foll_or j with h | ⟨β, hp⟩
      · have := inner_of tm h
        tauto
      · rcases D.third hp with ⟨-, h⟩ | ⟨-, h⟩
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    have c1 := Finset.card_le_card c0
    have c2 := Finset.card_union_le (W.erase g ∪ {g} ∪ (E ∪ U)) {l, l'}
    have c3 := Finset.card_union_le (W.erase g ∪ {g}) (E ∪ U)
    have c4 := Finset.card_union_le (W.erase g) {g}
    have c5 := Finset.card_union_le E U
    have c6 := Finset.card_le_two (a := l) (b := l')
    rw [Finset.card_univ, Fintype.card_fin] at c1
    rw [Finset.card_singleton] at c4
    omega
  have ow : ∀ {β}, Own β (plc r α c t g).1 → Own β (plc r α c 0 g).1 := fun h => by rw [(same D t 0 g S.mg).2]; exact h
  obtain ⟨g', hg', third⟩ : ∃ g' ∈ W.erase g, Own b (plc r α c 0 g).1 ∨ ∃ h ∈ W, h ≠ g ∧ h ≠ g' := by
    rcases S.few with h | ⟨h, ho⟩
    · obtain ⟨g', h1, k, h2, h3⟩ := Finset.one_lt_card.1 (by omega : 1 < (W.erase g).card)
      exact ⟨g', h1, .inr ⟨k, Finset.mem_of_mem_erase h2, Finset.ne_of_mem_erase h2, h3.symm⟩⟩
    · obtain ⟨g', h1⟩ := Finset.card_pos.1 (by omega : 0 < (W.erase g).card)
      exact ⟨g', h1, .inl (ow ho)⟩
  have sh : ∀ (x : Fin w.1.n → ℝ × ℝ) j, gap w.1.col x (X - ε) j = gap w.1.col x X j + ε := fun x j => by rw [SevenLastHomeFew.gap_shift (X := X)]; ring
  have sm := fun τ => same D t τ
  have F' : Fixed r α c b b' l l' g g' W (X - ε) (F - ε) (M - ε) := by
    refine ⟨⟨fun i hi τ => ?_, gW, Finset.mem_of_mem_erase hg', (Finset.ne_of_mem_erase hg').symm, fun τ => (sm τ).mixed S.mix⟩, third, S.hue.imp (fun ⟨f, h1, h2⟩ => ⟨f, D.inner 0 h1, h2⟩) ow, fun τ => ?_, fun i hi => ?_⟩
    · obtain ⟨h1, -, h2⟩ := mW.1 hi
      obtain ⟨-, h3, h4, h5⟩ := hr i h1 h2
      exact ⟨D.inner τ h3, fun h => h4 ((sm τ).nearest h2 h), fun h => h5 ((sm τ).nearest h2 h)⟩
    · have := floor_shift (Z := X - ε) S.floor
      rw [show F + (X - ε - X) = F - ε by ring] at this
      exact (sm τ).floor this
    · have h1 := S.roof i (D.inner t hi)
      have h2 : rowOf w.1.col (X - ε) i = rowOf w.1.col X i - ε := by unfold rowOf row; ring
      rw [h2]; linarith
  refine Lasts.ends (g := g) (g' := g') (W := W) (X := X - ε) (ε := ε) (η := d - ε) (F := F - ε) (M := M - ε)
    ⟨⟨by linarith [S.small], p0, by linarith, fun i hi => ?_, fun i hi => ?_, ?_, .inl (by linarith [S.low]), ⟨by rw [home, offs_base D.b0], S.aim, fun h => ?_⟩⟩, S.way⟩ O F' hH hN hJ hE
  · obtain ⟨h1, h2⟩ := abs_le.1 (S.near i hi)
    have h3 := S.tgts i hi
    have h4 := down i hi
    rw [sh, sh]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3⟩ := mW.1 hi
    have a1 := (hr i h1 h3).1
    have a2 := S.old i h2 h3
    have a3 := S.high i h1 h2 h3
    rw [sh, sh, a1]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [sh, sh, S.aimg, (hr g S.gE S.mg).1]; exact ⟨by linarith, by ring⟩
  · rw [home, offs_base D.b0] at h; exact absurd h (lt_irrefl _)

/-- **What is asked beside a free follower at rest**: `Least` without any margin, and without a word on old targets that are nearer to their rows. -/
structure Calm (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (U : Finset (Fin w.1.n)) (X d F M : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4
  tgts : ∀ i, Inner w.1.n (plc r α c t i).1 → -(1 / 4) ≤ gap w.1.col (tgt r α c t) X i
  old : ∀ j ∉ U, Inner w.1.n (plc r α c t j).1 → -d ≤ gap w.1.col (tgt r α c t) X j
  few : U.card + 8 ≤ w.1.n ∨ (U.card + 7 ≤ w.1.n ∧ Own b (plc r α c t g).1)
  hue : (∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l) ∨ Own b' (plc r α c t g).1
  mix : Mixed (plc r α c t) w.1.col b
  floor : Floor (plc r α c t) w.1.col X F l' l
  roof : ∀ i, Inner w.1.n (plc r α c t i).1 → M ≤ rowOf w.1.col X i + 1 / 2
  low : (plc r α c t l').2 < X - 7 / 12
  way : ∀ β, 0 < β → β ≤ 1 → Gone b' F M (partWay (plc r α c t l') (tgt r α c t l') β)
  aim : 0 ≤ offs b (tgt r α c t l).1

/-- **The three open positions of `l'` are closed beside one free follower at rest.**  At the first last step after a rest, both leaders home, `n ≥ 8`, any colours: for every reading `X` of the robot that looks there are at most three
exceptions `E`, and if a follower `g` beside `E` and `U` rests, the start is over in time from `Calm`, which has no margin for `l'`, however deep (`d < 1/4`) the old targets of the others are. -/
theorem over_of_rest (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) (R : Reads r α c t X) :
    ∃ E : Finset (Fin w.1.n), (E.card ≤ 3 ∧ ∀ j ∉ E, Inner w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) X j = 0 ∧ Free (plc r α c t) w.1.col b b' l l' j) ∧
      ∀ U g d F M, g ∉ E → g ∉ U → Inner w.1.n (plc r α c t g).1 → tgt r α c t g = plc r α c t g → Calm r α c b b' l l' g U X d F M t → ∃ u ≤ T, Over r α c u := by
  obtain ⟨E, hc, hr⟩ := rows_of_reads D home home' R
  refine ⟨E, ⟨hc, hr⟩, fun U g d F M gE gU mg rest S => ?_⟩
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2 := by
    obtain ⟨hB0, hR⟩ := O.rels hH
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
    exact (SevenLooseReturn.loose_on (N := N) O hB0 hR (by linarith) (epochs_fewer hE (by omega)) h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h)) t h1 le_rfl).sink
  refine hO (over_of_least (ε := 0) D hF hH hN hJ K st first home home' hE hc hr ⟨S.small, S.near, S.tgts, S.old, gE, gU, mg, ?_, fun j h1 h2 h3 => ?_, S.few, S.hue, S.mix, S.floor, S.roof,
    by linarith [S.low], by simpa using S.way, S.aim⟩)
  · have := (hr g gE mg).1
    unfold gap at this ⊢; rw [rest, this, neg_zero]
  · have h4 := (hr j h1 h3).1
    have h5 := sink j h3
    unfold gap at h4 ⊢; linarith

/-! ## 5. The strip: a potential of the two leaders -/

/-- **The potential of a leader** `p` with base `β`: the height of its target, less how far this is outside. -/
def pot (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (t : ℕ) : ℝ := (tgt r α c t p).2 - offs β (tgt r α c t p).1

/-- **`Core`, and `l'` is low with its target**; if it is outside, so is its target.  No height is lost and no way is `Gone`. -/
structure Tame (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (W : Finset (Fin w.1.n)) (X ε η : ℝ) (t : ℕ) : Prop extends Core r α c b b' l l' g W X ε η t where
  deep : (plc r α c t l').2 < X - 7 / 12 ∧ (tgt r α c t l').2 < X - 7 / 12
  out : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1

/-- **`Tame` lasts**, while the start is open, if each colour occurs among the followers. -/
theorem Tame.next (S : Tame r α c b b' l l' g W X ε η t) (O : Opn r α c e b b' l l' T) (K : Two r α c b b' l l' g g' W)
    (hP : ∀ a ∈ palette w.1.col, ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = a) (ht : t ≤ T) : Tame r α c b b' l l' g W X ε η (t + 1) := by
  have D := O.duo
  have hH := S.no_home K
  obtain ⟨d1, d2⟩ := S.deep
  have key : ((plc r α c (t + 1) l').2 < X - 7 / 12 ∧ (tgt r α c (t + 1) l').2 < X - 7 / 12) ∧ (0 < offs b' (plc r α c (t + 1) l').1 → 0 < offs b' (tgt r α c (t + 1) l').1) := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · rw [e1, e2]
      refine ⟨⟨SevenLastBadInside.mix_lt b0 b1 d1 d2, d2⟩, fun h => ?_⟩
      have h : 0 < offs b' (_ + β * (_ - _)) := h
      rw [offs_mix D.b0'] at h
      by_contra h2
      have h1 := not_lt.1 fun h1 => h2 (S.out h1)
      nlinarith [mul_nonneg b0 (neg_nonneg.2 (not_lt.1 h2)), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 h1)]
    · rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        obtain ⟨-, -, h⟩ := (S.pane D K z z').descend (fun a ha => (hP a ha).imp fun f h => ⟨D.inner t h.1, h.2⟩) (D.lead' t) hT (O.no_wait ht) hS
        exact ⟨⟨d1, h.trans_lt d1⟩, fun h => absurd h (not_lt.2 z')⟩
      · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
        exact ⟨⟨d1, m2.trans_lt d1⟩, fun h => (lt_min (by norm_num) h).trans_le m1⟩
  exact ⟨S.toCore.next O K ht (.inl key.1.1), key.1, key.2⟩

/-- With its target not outside, a leader is not outside. -/
theorem Tame.inside (S : Tame r α c b b' l l' g W X ε η t) (h : offs b (tgt r α c t l).1 ≤ 0) (h' : offs b' (tgt r α c t l').1 ≤ 0) :
    offs b (plc r α c t l).1 ≤ 0 ∧ offs b' (plc r α c t l').1 ≤ 0 :=
  ⟨not_lt.1 fun h1 => absurd (S.side.2.2 h1) (not_lt.2 h), not_lt.1 fun h1 => absurd (S.out h1) (not_lt.2 h')⟩

/-- **One event without a bad look of `p`**: no target gets outside, and the potential of `p` does not rise. -/
theorem Tame.keep (S : Tame r α c b b' l l' g W X ε η t) (O : Opn r α c e b b' l l' T) (K : Two r α c b b' l l' g g' W)
    (hP : ∀ a ∈ palette w.1.col, ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = a) (ht : t ≤ T) {p : Fin w.1.n} (b0 : β ≠ 0) (hp : Leads (plc r α c t) β p)
    (h : offs β (tgt r α c t p).1 ≤ 0) (good : r.Looks t p → Snd w.1.col (plc r α c t) p) : offs β (tgt r α c (t + 1) p).1 ≤ 0 ∧ pot r α c β p (t + 1) ≤ pot r α c β p t := by
  have D := O.duo
  unfold pot
  rcases D.one t p with ⟨-, -, -, -, e2⟩ | ⟨hl, e0, -, hT⟩
  · rw [e2]; exact ⟨h, le_rfl⟩
  · have hS := good hl
    obtain ⟨z, z'⟩ := in_of_snd D hS
    obtain ⟨h1, h2, h3⟩ := (S.pane D K z z').descend (fun a ha => (hP a ha).imp fun f h => ⟨D.inner t h.1, h.2⟩) hp hT (O.no_wait ht) hS
    rw [e0, h1, h2, offs_base b0]
    exact ⟨le_rfl, by linarith⟩

/-- **A bad look of `l'` lowers its potential** by the least move, or to `κ + 1` below `g`, or `N + 3` more epochs do not fit into the open run. -/
theorem pot_drop (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') (hg : Inner w.1.n (plc r α c t g).1) (hy : (plc r α c t g).2 ≤ y + 1)
    (h : offs b' (tgt r α c t l').1 ≤ 0) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) :
    pot r α c b' l' (t + 1) ≤ pot r α c b' l' t - δ / α ∨ pot r α c b' l' (t + 1) ≤ y - (palette w.1.col).card - 1 := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have ht : t + 1 ≤ T := epochs_le hE
  have e0 := (D.look hl).1
  unfold pot
  rw [e0] at h ⊢
  rcases O.break_leg (by omega) ⟨hl, hS, hH, O.no_wait (by omega)⟩ (by linarith) with hf | ⟨z, h4, W, hW, h3⟩ | ⟨h4, h3, -⟩ | ⟨h3, h4, -⟩
  · exact (O.finished_end hB0 hR hl hH hS hf hN hE).elim
  · right
    have := hW.2 g hg
    rw [h4, z]; linarith
  · left; rw [h4]; linarith
  · left; linarith

/-- **An open run has no `N + 3` epochs left** once the target of `l'` is outside, or its potential is `κ + 1` below `g`. -/
theorem pot_end (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hg : Inner w.1.n (plc r α c 0 g).1) (calm : ∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) (hy : ∀ τ, s ≤ τ → τ ≤ T → y ≤ (plc r α c τ g).2 ∧ y ≤ (tgt r α c τ g).2)
    (h : 0 < offs b' (tgt r α c s l').1 ∨ pot r α c b' l' s ≤ y - (palette w.1.col).card - 1) (hE : r.EpochsBetween (N + 2 + 1) s T) : False := by
  obtain ⟨u, E, hE'⟩ := epochs_add 1 (show r.EpochsBetween (1 + (N + 2)) s T by rwa [Nat.add_comm])
  obtain ⟨u', E, hu⟩ := E
  have hu : u' ≤ u := hu
  have huT := epochs_le hE'
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look O.duo E l'
  have E' := epochs_earlier (by omega : v ≤ u) hE'
  rcases lt_or_ge 0 (offs b' (tgt r α c s l').1) with h1 | h1
  · exact O.outside_end hB0 hR (s := v) ⟨by rw [v3]; exact h1, by rw [v4]; exact h1⟩ (fun τ m1 m2 => calm τ (by omega) m2) hN E'
  have h2 := h.resolve_left (not_lt.2 h1)
  unfold pot at h2
  obtain ⟨y1, y2⟩ := hy v v1 (by omega)
  refine O.lost_end hB0 hR hg (s := v) (.inr (SevenLooseBreak.deep_iff.2 ?_)) hN E'
  rw [v3, v4]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **From a `Tame` state an open run has fewer than `43 k · size + N + 4` epochs**, if the potentials of the two leaders are together at most `k` least moves above twice the height `κ + 1` below the row of `g`; `n ≥ 8`. -/
theorem Tame.ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (K : Two r α c b b' l l' g g' W) (hP : ∀ a ∈ palette w.1.col, ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = a)
    (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) : ∀ (k s : ℕ),
    Tame r α c b b' l l' g W X ε η s → pot r α c b l s + pot r α c b' l' s ≤ 2 * (rowOf w.1.col X g - (palette w.1.col).card - 1) + k * (δ / α) →
    r.EpochsBetween (k * (43 * SevenStartEnds.size δ w.1) + (N + 2 + 1 + 1)) s T → False := by
  have D := O.duo
  have hg := (K.free g K.mg 0).1
  have hR' : ∀ t ≤ T, Rel r α c B l' t ∧ Rel r α c B l t := fun t ht => (hR t ht).symm
  have und : ∀ {s}, Tame r α c b b' l l' g W X ε η s → ∀ t, s ≤ t → t ≤ T → Tame r α c b b' l l' g W X ε η t := by
    intro s S t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next O K hP (by omega)
  have hy : ∀ {t}, Tame r α c b b' l l' g W X ε η t → (rowOf w.1.col X g ≤ (plc r α c t g).2 ∧ rowOf w.1.col X g ≤ (tgt r α c t g).2) ∧ (plc r α c t g).2 ≤ rowOf w.1.col X g + 1 := fun {t} S => by
    obtain ⟨h1, h2⟩ := S.top
    have h3 := (S.win g K.mg).1.2
    have := S.small
    have := S.n0
    unfold gap at h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have stop : ∀ {s}, Tame r α c b b' l l' g W X ε η s → r.EpochsBetween (N + 2 + 1) s T →
      ((0 < offs b (tgt r α c s l).1 ∨ pot r α c b l s ≤ rowOf w.1.col X g - (palette w.1.col).card - 1) ∨
        (0 < offs b' (tgt r α c s l').1 ∨ pot r α c b' l' s ≤ rowOf w.1.col X g - (palette w.1.col).card - 1)) → False := fun {s} S E h => by
    have c1 : ∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ m1 m2 => (und S τ m1 m2).no_home K
    have c2 := fun τ m1 m2 => (hy (und S τ m1 m2)).1
    rcases h with h | h
    · exact pot_end O.symm hB0 hR' hN hg c1 c2 h E
    · exact pot_end O hB0 hR hN hg c1 c2 h E
  intro k
  induction k with
  | zero =>
    intro s S h E
    refine stop S (epochs_fewer E (by omega)) ?_
    by_contra hn
    simp only [not_or, not_lt, not_le] at hn
    push_cast at h
    linarith [hn.1.2, hn.2.2]
  | succ k ih =>
    intro s S h E
    by_cases h1 : 0 < offs b (tgt r α c s l).1
    · exact stop S (epochs_fewer E (by omega)) (.inl (.inl h1))
    by_cases h1' : 0 < offs b' (tgt r α c s l').1
    · exact stop S (epochs_fewer E (by omega)) (.inr (.inl h1'))
    rw [show (k + 1) * (43 * SevenStartEnds.size δ w.1) + (N + 2 + 1 + 1) = 43 * SevenStartEnds.size δ w.1 + (k * (43 * SevenStartEnds.size δ w.1) + (N + 2 + 1 + 1)) by ring] at E
    obtain ⟨u, E1, E2⟩ := epochs_add _ E
    have hsu := epochs_le E1
    have huT := epochs_le E2
    -- while all looks of the leaders are good
    have calm : ∀ v, s ≤ v → v ≤ u → (∀ τ, s ≤ τ → τ < v → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p) →
        (offs b (tgt r α c v l).1 ≤ 0 ∧ pot r α c b l v ≤ pot r α c b l s) ∧ (offs b' (tgt r α c v l').1 ≤ 0 ∧ pot r α c b' l' v ≤ pot r α c b' l' s) := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ _ => ⟨⟨not_lt.1 h1, le_rfl⟩, not_lt.1 h1', le_rfl⟩
      | succ v hv iv =>
        intro h2 G
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := iv (by omega) fun τ m1 m2 => G τ m1 (by omega)
        have Sv := und S v hv (by omega)
        obtain ⟨c1, c2⟩ := Sv.keep O K hP (by omega) D.b0 (D.lead v) a1 (G v hv (by omega) b l (D.lead v))
        obtain ⟨c3, c4⟩ := Sv.keep O K hP (by omega) D.b0' (D.lead' v) a3 (G v hv (by omega) b' l' (D.lead' v))
        exact ⟨⟨c1, c2.trans a2⟩, c3, c4.trans a4⟩
    by_cases bad : ∃ v, s ≤ v ∧ v < u ∧ ∃ β p, Leads (plc r α c v) β p ∧ r.Looks v p ∧ ¬ Snd w.1.col (plc r α c v) p
    · obtain ⟨v1, v2, β, p, hp, hl, hS⟩ := Nat.find_spec bad
      have mn := fun τ (h : τ < Nat.find bad) => Nat.find_min bad h
      generalize Nat.find bad = v at v1 v2 hp hl hS mn
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := calm v v1 v2.le fun τ m1 m2 β p hp hl => by_contra fun h => mn τ m2 ⟨m1, by omega, β, p, hp, hl, h⟩
      have Sv := und S v v1 (by omega)
      have S1 := und S (v + 1) (by omega) (by omega)
      have E3 := epochs_earlier (by omega : v + 1 ≤ u) E2
      have E4 : r.EpochsBetween (N + 2 + 1) (v + 1) T := epochs_fewer E3 (by omega)
      have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead v).1 (D.lead' v).1 (D.lead v).2 (h ▸ (D.lead' v).2))
      have other : ∀ q, q ≠ p → tgt r α c (v + 1) q = tgt r α c v q := fun q hq => by
        rcases D.one v q with ⟨-, -, -, -, e2⟩ | ⟨hl', -⟩
        · exact e2
        · exact absurd (SevenNoSink.looks_same hl' hl) hq
      push_cast at h
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases pot_drop (g := g) O.symm hB0 hR' hN hl (Sv.no_home K) hS (K.free g K.mg v).1 (hy Sv).2 a1 E4 with h2 | h2
        · refine ih (v + 1) S1 ?_ E3
          have : pot r α c b' l' (v + 1) = pot r α c b' l' v := by unfold pot; rw [other l' ll.symm]
          linarith
        · exact stop S1 E4 (.inl (.inr h2))
      · rcases pot_drop (g := g) O hB0 hR hN hl (Sv.no_home K) hS (K.free g K.mg v).1 (hy Sv).2 a3 E4 with h2 | h2
        · refine ih (v + 1) S1 ?_ E3
          have : pot r α c b l (v + 1) = pot r α c b l v := by unfold pot; rw [other l ll]
          linarith
        · exact stop S1 E4 (.inr (.inr h2))
    · -- a long stretch with good looks only
      have G : ∀ τ, s ≤ τ → τ < u → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p := fun τ m1 m2 β p hp hl => by_contra fun h => bad ⟨τ, m1, m2, β, p, hp, hl, h⟩
      have ins : ∀ τ, s ≤ τ → τ ≤ u → (offs b (tgt r α c τ l).1 ≤ 0 ∧ offs b' (tgt r α c τ l').1 ≤ 0) ∧ offs b (plc r α c τ l).1 ≤ 0 ∧ offs b' (plc r α c τ l').1 ≤ 0 := fun τ m1 m2 => by
        obtain ⟨⟨a1, -⟩, a3, -⟩ := calm τ m1 m2 fun σ k1 k2 => G σ k1 (by omega)
        exact ⟨⟨a1, a3⟩, (und S τ m1 (by omega)).inside a1 a3⟩
      obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame E1
        (fun q τ m1 m2 hL => SevenMixed.Duo.sees_iff.2 (.inr (by obtain ⟨hl, ⟨β, hp⟩, -⟩ := hL; exact G τ m1 m2 β q hp hl)))
        (fun τ m1 m2 β p hp => by
          obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ins τ m1 m2
          rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨not_out D.b0 a3, not_out D.b0 a1⟩, ⟨not_out D.b0' a4, not_out D.b0' a2⟩])
        (fun τ m1 m2 β p hp hl => by
          obtain ⟨-, a3, a4⟩ := ins τ m1 m2.le
          obtain ⟨a, ha, Z, -, -, hF, -⟩ := ((und S τ m1 (by omega)).pane D K a3 a4).view hp (G τ m1 m2 β p hp hl)
          exact ⟨a, ha, Z, hF⟩)
      exact O.opn x (by omega) hO

/-- How many epochs the strip takes: `J`, `N` are as in `over_of_least`, `S` is `SevenStartEnds.size`. -/
def stripEpochs (J N S : ℕ) : ℕ := 2 * J * (43 * S) + (N + 2 + 1 + 1)

/-- Each colour occurs among the followers, if the colour of `l` does: each colour is on two robots. -/
theorem all_hues (D : Duo r α c e b b' l l') (hue : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l) : ∀ a ∈ palette w.1.col, ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = a := by
  obtain ⟨f, hf, hc⟩ := hue
  have hf := D.inner 0 hf
  have kind : ∀ j, Inner w.1.n (plc r α c 0 j).1 ∨ j = l ∨ j = l' := fun j => by
    by_cases h : Inner w.1.n (plc r α c 0 j).1
    · exact .inl h
    · unfold Inner at h
      push Not at h
      obtain ⟨β, h1, h2⟩ := h
      rcases D.third ⟨h1, h2⟩ with ⟨-, h⟩ | ⟨-, h⟩
      exacts [.inr (.inl h), .inr (.inr h)]
  intro a ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
  rcases kind j with h | rfl | rfl
  · exact ⟨j, h, rfl⟩
  · exact ⟨f, hf, hc⟩
  · obtain ⟨k, k1, k2⟩ := w.2.2.2 j
    rcases kind k with h | rfl | rfl
    · exact ⟨k, h, k2⟩
    · exact ⟨f, hf, hc.trans k2⟩
    · exact absurd rfl k1

/-- **What is asked of the state at `t`**, and of nothing before `t`: two free followers `g`, `g'` not above their rows and at most `d < 1/4` below, with targets `ε` (`g`) and between `ε` and `d` (`g'`) below; all followers within
`1/4` of their rows, with targets; some follower has the colour of `l`; the half of `l` has two colours; `l` on its base column, its target not strictly inside; `l'` with its target below `X - 7/12 - ε`, and not outside
unless its target is. -/
structure Under (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (X d ε : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4
  fg : Free (plc r α c t) w.1.col b b' l l' g
  fg' : Free (plc r α c t) w.1.col b b' l l' g'
  gg : g ≠ g'
  on : -ε ≤ gap w.1.col (plc r α c t) X g ∧ gap w.1.col (plc r α c t) X g ≤ 0
  on' : -d ≤ gap w.1.col (plc r α c t) X g' ∧ gap w.1.col (plc r α c t) X g' ≤ 0
  aimg : gap w.1.col (tgt r α c t) X g = -ε
  aimg' : -d ≤ gap w.1.col (tgt r α c t) X g' ∧ gap w.1.col (tgt r α c t) X g' ≤ -ε
  hue : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l
  mix : Mixed (plc r α c t) w.1.col b
  home : (plc r α c t l).1 = b
  aim : 0 ≤ offs b (tgt r α c t l).1
  low : (plc r α c t l').2 < X - 7 / 12 - ε ∧ (tgt r α c t l').2 < X - 7 / 12 - ε
  out : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1

/-- **The start is over in time from `Under`**, a statement on the state at `t` only; even `n ≥ 8`, if some follower has the colour of `l` (`hue`), whatever the scheduler does after `t`. -/
theorem over_of_under (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Under r α c b b' l l' g g' X d ε t) (hE : r.EpochsBetween (stripEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have sh : ∀ (x : Fin w.1.n → ℝ × ℝ) j, gap w.1.col x (X - ε) j = gap w.1.col x X j + ε := fun x j => by rw [SevenLastHomeFew.gap_shift (X := X)]; ring
  have fr : ∀ {i}, Free (plc r α c t) w.1.col b b' l l' i → ∀ τ, Free (plc r α c τ) w.1.col b b' l l' i := fun {i} h τ =>
    ⟨D.inner τ h.1, fun h' => h.2.1 ((same D t τ).nearest h.1 h'), fun h' => h.2.2 ((same D t τ).nearest h.1 h')⟩
  have p0 : 0 ≤ ε := by linarith [S.on.1, S.on.2]
  have pd : ε ≤ d := by linarith [S.aimg'.1, S.aimg'.2]
  have mW : ∀ {i : Fin w.1.n}, i ∈ ({g, g'} : Finset (Fin w.1.n)) → i = g ∨ i = g' := fun h => by simpa using h
  have K : Two r α c b b' l l' g g' {g, g'} := ⟨fun i hi τ => by rcases mW hi with rfl | rfl; exacts [fr S.fg τ, fr S.fg' τ], by simp, by simp, S.gg, fun τ => (same D t τ).mixed S.mix⟩
  have T0 : Tame r α c b b' l l' g {g, g'} (X - ε) ε (d - ε) t := by
    refine ⟨⟨by linarith [S.small], p0, by linarith, fun i hi => ?_, fun i hi => ?_, ?_, .inl (by linarith [S.low.1]), ⟨by rw [S.home, offs_base D.b0], S.aim, fun h => ?_⟩⟩, ⟨by linarith [S.low.1], by linarith [S.low.2]⟩, S.out⟩
    · obtain ⟨h1, h2⟩ := S.near i hi
      obtain ⟨h1, h1'⟩ := abs_le.1 h1
      obtain ⟨h2, h2'⟩ := abs_le.1 h2
      rw [sh, sh]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [sh, sh]
      rcases mW hi with rfl | rfl
      · rw [S.aimg]; exact ⟨⟨by linarith [S.on.1], by linarith [S.on.2]⟩, by linarith, by linarith⟩
      · exact ⟨⟨by linarith [S.on'.1], by linarith [S.on'.2]⟩, by linarith [S.aimg'.1], by linarith [S.aimg'.2]⟩
    · rw [sh, sh, S.aimg]; exact ⟨by linarith [S.on.1], by ring⟩
    · rw [S.home, offs_base D.b0] at h; exact absurd h (lt_irrefl _)
  have htT := epochs_le hE
  have h1 := ((hR t htT).1 g S.fg.1).2.1
  have h2 := ((hR t htT).2 g S.fg.1).2.1
  have h3 : -(1 / 3) ≤ offs b' (tgt r α c t l').1 := by
    by_contra h
    have h := not_le.1 h
    have hp : Leads (tgt r α c t) b' l' := Settle.same_lead D.n5 (D.cells t) (fun j => ((D.stay t).2 j).2) (D.lead' t)
    obtain ⟨h1, h2⟩ := abs_lt.1 (SevenSeenOver.inside_abs D.b0' hp.2 (not_out D.b0' (by linarith)))
    rw [offs_end D.b0'] at h
    rcases sign_cases D.b0' with hs | hs <;> rw [hs] at h <;> linarith
  have h4 : (plc r α c t g).2 ≤ rowOf w.1.col (X - ε) g + 1 / 4 := by
    have := T0.win g K.mg
    have h5 := this.1.2
    unfold gap at h5
    linarith [S.small]
  refine T0.ends n8 O K (all_hues D S.hue) hB hR (N := N) (by linarith) (2 * J) t ?_ hE
  unfold pot
  have := S.aim
  push_cast
  linarith

/-- **The strip**: `l'` on its base column at `t` and its target on this column or strictly inside, the way `Gone` for `F`, `M` themselves, with no margin for the depth of old targets.  Two free followers `g`, `g'` stand on their rows, their targets at most
`d < 1/4` below; the other fields are those of `Calm`, with near targets of all followers and `hue` for the colour of `l` alone. -/
structure Strip (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (X d F M : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4
  gg : g ≠ g'
  free : ∀ i, i = g ∨ i = g' → Free (plc r α c t) w.1.col b b' l l' i ∧ gap w.1.col (plc r α c t) X i = 0 ∧ -d ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 0
  hue : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l
  mix : Mixed (plc r α c t) w.1.col b
  floor : Floor (plc r α c t) w.1.col X F l' l
  roof : ∀ i, Inner w.1.n (plc r α c t i).1 → M ≤ rowOf w.1.col X i + 1 / 2
  home : (plc r α c t l).1 = b
  home' : (plc r α c t l').1 = b'
  aim : 0 ≤ offs b (tgt r α c t l).1
  strip : offs b' (tgt r α c t l').1 ≤ 0
  way : ∀ β, 0 < β → β ≤ 1 → Gone b' F M (partWay (plc r α c t l') (tgt r α c t l') β)

/-- **In the strip `l'` and its target are at least `1` below the reading.** -/
theorem Strip.low (D : Duo r α c e b b' l l') (S : Strip r α c b b' l l' g g' X d F M t) : (plc r α c t l').2 ≤ X - 1 ∧ (tgt r α c t l').2 ≤ X - 1 := by
  have f1 := S.floor.le_top
  have f2 := S.roof g (S.free g (.inl rfl)).1.1
  have f3 := rowOf_le w.1.col X g
  have key : ∀ β, 0 < β → β ≤ 1 → (partWay (plc r α c t l') (tgt r α c t l') β).2 ≤ X - 1 := fun β b0 b1 => by
    rcases S.way β b0 b1 with h | h | ⟨-, h⟩
    · have h : 0 < offs b' (_ + β * (_ - _)) := h
      rw [offs_mix D.b0', S.home', offs_base D.b0'] at h
      nlinarith [mul_nonneg b0.le (neg_nonneg.2 S.strip)]
    · linarith
    · linarith
  refine ⟨?_, by simpa [SevenLooseRun.part_one] using key 1 one_pos le_rfl⟩
  by_contra h
  have h := not_le.1 h
  have t1 : (tgt r α c t l').2 ≤ X - 1 := by simpa [SevenLooseRun.part_one] using key 1 one_pos le_rfl
  obtain ⟨p, hp⟩ : ∃ p, p = (plc r α c t l').2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (tgt r α c t l').2 := ⟨_, rfl⟩
  rw [← hp] at h; rw [← hq] at t1
  have h6 : 0 < p - q := by linarith
  have h7 := key ((p - (X - 1)) / (2 * (p - q))) (div_pos (by linarith) (by linarith)) (by rw [div_le_one (by linarith)]; linarith)
  unfold partWay at h7; dsimp only at h7; rw [← hp, ← hq] at h7
  have h8 : (p - (X - 1)) / (2 * (p - q)) * (q - p) = -(p - (X - 1)) / 2 := by field_simp; ring
  linarith

/-- **The strip is over in time**, items (1) and (2) of the task when some follower has the colour of `l` (`hue`; without one see `SevenLastHomeAlone.over_of_strip_alone`): the target of `l'` on its base column or strictly inside; from the state at `t` only, even `n ≥ 8`. -/
theorem over_of_strip (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Strip r α c b b' l l' g g' X d F M t) (hE : r.EpochsBetween (stripEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨p1, p2⟩ := S.low D
  have out : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1 := fun h => by rw [S.home', offs_base D.b0'] at h; exact absurd h (lt_irrefl _)
  have key : ∀ {g g'}, (g ≠ g' ∧ ∀ i, i = g ∨ i = g' → Free (plc r α c t) w.1.col b b' l l' i ∧ gap w.1.col (plc r α c t) X i = 0 ∧ -d ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 0) →
      gap w.1.col (tgt r α c t) X g' ≤ gap w.1.col (tgt r α c t) X g → ∃ u ≤ T, Over r α c u := fun {g g'} h hle => by
    obtain ⟨a1, a2, a3, a4⟩ := h.2 g (.inl rfl)
    obtain ⟨c1, c2, c3, c4⟩ := h.2 g' (.inr rfl)
    have := S.small
    exact over_of_under D n8 hF hH hN hJ (ε := -gap w.1.col (tgt r α c t) X g) ⟨S.small, S.near, a1, c1, h.1, by rw [a2]; exact ⟨by linarith, le_rfl⟩, by rw [c2]; exact ⟨by linarith, le_rfl⟩, by ring, ⟨c3, by linarith⟩, S.hue, S.mix,
      S.home, S.aim, ⟨by linarith, by linarith⟩, out⟩ hE
  rcases le_total (gap w.1.col (tgt r α c t) X g') (gap w.1.col (tgt r α c t) X g) with h | h
  · exact key ⟨S.gg, S.free⟩ h
  · exact key ⟨S.gg.symm, fun i hi => S.free i hi.symm⟩ h

/-- **Two free followers for `Strip`, from the reading**: with both leaders home at least `n - 5` followers are free and on their rows under the height `X` that is read, so two of them are beside any set `U` of at most `n - 7` robots. -/
theorem pair_of_reads (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) {U : Finset (Fin w.1.n)} (few : U.card + 7 ≤ w.1.n)
    (old : ∀ j ∉ U, Inner w.1.n (plc r α c t j).1 → -d ≤ gap w.1.col (tgt r α c t) X j ∧ gap w.1.col (tgt r α c t) X j ≤ 0) :
    ∃ g g', g ≠ g' ∧ ∀ i, i = g ∨ i = g' → Free (plc r α c t) w.1.col b b' l l' i ∧ gap w.1.col (plc r α c t) X i = 0 ∧ -d ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 0 := by
  obtain ⟨E, hc, hr⟩ := rows_of_reads D home home' R
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  let W := Finset.univ.filter fun j => j ∉ E ∧ j ∉ U ∧ Inner w.1.n (plc r α c t j).1
  have mW : ∀ {j}, j ∈ W ↔ j ∉ E ∧ j ∉ U ∧ Inner w.1.n (plc r α c t j).1 := by simp [W]
  have cW : w.1.n ≤ W.card + U.card + 5 := by
    have c0 : (Finset.univ : Finset (Fin w.1.n)) ⊆ W ∪ (E ∪ U) ∪ {l, l'} := fun j _ => by
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, mW]
      rcases tm.foll_or j with h | ⟨β, hp⟩
      · have := inner_of tm h
        tauto
      · rcases D.third hp with ⟨-, h⟩ | ⟨-, h⟩
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    have c1 := Finset.card_le_card c0
    have c2 := Finset.card_union_le (W ∪ (E ∪ U)) {l, l'}
    have c3 := Finset.card_union_le W (E ∪ U)
    have c5 := Finset.card_union_le E U
    have c6 := Finset.card_le_two (a := l) (b := l')
    rw [Finset.card_univ, Fintype.card_fin] at c1
    omega
  obtain ⟨g, h1, g', h2, h3⟩ := Finset.one_lt_card.1 (by omega : 1 < W.card)
  refine ⟨g, g', h3, fun i hi => ?_⟩
  have hi : i ∈ W := by rcases hi with rfl | rfl; exacts [h1, h2]
  obtain ⟨a1, a2, a3⟩ := mW.1 hi
  exact ⟨(hr i a1 a3).2, (hr i a1 a3).1, old i a2 a3⟩

end time

/-! ## 6. Targets are not near at every first last step -/

section eight

open SevenLastManyRoot (late late' hue first)

/-- **`Margin.near` for targets, and `Margin.old`, do not follow from the last looks.**  The run of `SevenLastManyRoot.root_reached` (eight robots, two colours, `0 < δ ≤ 1/50`) is admitted, starts at rest in a frame, and has its first
last step at a time `t` with both leaders on their base columns.  Follower `4` looks and reads `0` with its true colour.  For every height `X` under which all places are near, and every set `U` of at most `n - 7` robots, some
follower beside `U` has its target `3/4` or more below its row.  So `Margin` fails for all `X`, `d`, `F`, `M` and both orders of the leaders.  In this run the leaders have their targets at home: it is a run of case C, not of case B. -/
theorem targets_far {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : SevenLooseRun.Run SevenLastHomeOld.five8 SevenLastManyRoot.twice δ first SevenLastManyRoot.first_cells) (t : ℕ),
    (EAdmitted (axesAt δ) (SevenNotRich.team SevenLastHomeOld.five8 hue SevenLastManyRoot.twice first SevenLastManyRoot.first_cells).1 r ∧ Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧
      SevenLastOutsideOld.RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0) ∧
    ((∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (plc r 1 0 t 7).1 = 7 / 2 ∧ (plc r 1 0 t 0).1 = -(7 / 2) ∧ Reads r 1 0 t 0) ∧
    (∀ X, (∀ i, Inner 8 (plc r 1 0 t i).1 → |gap hue (plc r 1 0 t) X i| ≤ 1 / 4) → ∀ U : Finset (Fin 8), U.card + 7 ≤ 8 → ∃ j ∉ U, Inner 8 (plc r 1 0 t j).1 ∧ gap hue (tgt r 1 0 t) X j ≤ -(3 / 4)) ∧
    ∀ X d F M, ¬ SevenLastHomeFew.Margin r 1 0 (7 / 2) (-(7 / 2)) 7 0 X d F M t ∧ ¬ SevenLastHomeFew.Margin r 1 0 (-(7 / 2)) (7 / 2) 0 7 X d F M t := by
  obtain ⟨r, t, ⟨hr, D, -, -, K⟩, ⟨no, nl, L⟩, ⟨ex, ey, hm⟩, ⟨C, -, V, -⟩, -⟩ := SevenLastManyRoot.root_reached hδ hδ'
  have far : ∀ X, (∀ i, Inner 8 (plc r 1 0 t i).1 → |gap hue (plc r 1 0 t) X i| ≤ 1 / 4) → ∀ j : Fin 8, j = 1 ∨ j = 2 → Inner 8 (plc r 1 0 t j).1 ∧ gap hue (tgt r 1 0 t) X j ≤ -(3 / 4) := fun X h j hj => by
    have j0 : j ≠ 0 ∧ j ≠ 7 := by rcases hj with rfl | rfl <;> decide
    have hi : Inner 8 (plc r 1 0 t j).1 := by rw [ex]; exact SevenLastManyRoot.late_inner.2 j0
    refine ⟨hi, ?_⟩
    have h1 := (abs_le.1 (h j hi)).1
    have h2 : (tgt r 1 0 t j).2 = (plc r 1 0 t j).2 - 1 := by
      rw [ex, ey]
      rcases hj with rfl | rfl
      · show (-(5 / 2) : ℝ) = -(3 / 2) - 1; norm_num
      · show (-(5 / 2) : ℝ) = -(3 / 2) - 1; norm_num
    have h3 := SevenLastManyRoot.late_rows j j0
    have h4 := (abs_le.1 (h j hi)).2
    unfold gap at h1 h4 ⊢
    linarith
  have two : ∀ X, (∀ i, Inner 8 (plc r 1 0 t i).1 → |gap hue (plc r 1 0 t) X i| ≤ 1 / 4) → ∀ U : Finset (Fin 8), U.card + 7 ≤ 8 → ∃ j ∉ U, Inner 8 (plc r 1 0 t j).1 ∧ gap hue (tgt r 1 0 t) X j ≤ -(3 / 4) := fun X h U hU => by
    by_cases h1 : (1 : Fin 8) ∈ U
    · refine ⟨2, fun h2 => ?_, far X h 2 (.inr rfl)⟩
      have := Finset.one_lt_card.2 ⟨1, h1, 2, h2, by decide⟩
      omega
    · exact ⟨1, h1, far X h 1 (.inl rfl)⟩
  refine ⟨r, t, ⟨hr, D, K⟩, ⟨nl, L, no, (hm _ _ (D.lead t)).1, (hm _ _ (D.lead' t)).1, .inl ⟨4, 1, C, V⟩⟩, two, fun X d F M => ⟨fun S => ?_, fun S => ?_⟩⟩ <;>
  · obtain ⟨j, -, hj, h⟩ := two X (fun i hi => (S.near i hi).1) ∅ (by simp)
    have := (abs_le.1 (S.near j hj).2).1
    have h' : -(1 / 4) ≤ gap hue (tgt r 1 0 t) X j := this
    linarith

end eight

end SevenLastHomeStrip
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
