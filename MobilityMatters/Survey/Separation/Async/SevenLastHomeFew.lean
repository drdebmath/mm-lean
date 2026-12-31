module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInside

@[expose] public section

/-!
# Even teams, a last step with both leaders on their base columns: `n = 8` and `n = 10`, without two followers at rest

Hub task 7780, after 7751 (`SevenLastHomeWide.lean`) and 7764 (`SevenLastHomeInside.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for
robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns.  `SevenLastHomeWide.over_of_wide` closes it for any colours, but asks for two followers *of the half of `l`* that
*rest on their rows* and call no leader.  For `n ≥ 12` they were found (`two_free`); for `n = 8` all three followers of this half can be exceptions.

## Results

1. **A weaker state is enough** (`over_of_strip`, any even `n ≥ 5`, any colours): two followers `g`, `g'` *anywhere in the team* that call no leader and are, places and targets, between `0` and `ω < 1/4` above their rows under `X`.
   They need not rest.  `Wide` is the part `ω = 0` with both in the half of `l` (`strip_of_wide`).
2. **At a last step with both leaders home** at most three followers are off their rows or call a leader (`rows_of_step`), under the reading `X` of the robot that looks.  So at least `n - 5` followers stand on their rows and call none.
3. **`n ≥ 8`, any colours** (`over_of_step`): at the first last step after a rest the start is over in time from `Margin`, which asks for no follower at rest.  The price is a margin `d < 1/4`, a bound for how far targets of followers are
   below their rows: `l'` must be lost for `F - d` and `M - d`, and be `d` lower.  Up to `n - 7` followers may have lower targets (one for `n = 8`, three for `n = 10`).  With `d = 0` there is no margin.
4. **The old target of `l'` outside** (`over_of_out`): there the margin of the way plays no part, and `d` is gone from the statement.

## Why

* **The height of a good view.**  In a final view of a leader one of `g`, `g'` is exactly on its row: both off it would call the leader that looks, with one colour and one distance (`Band.view`).  So the view reads a height
  between `X` and `X + ω`.  A follower that looks reads such a height too, and takes its own colour for its own (`Band.foll`).  If all old targets are `d` below the rows, a later view can read `X - d`; this is why the margin is there.
* **No service** (`Band.no_service`): `l'` is too low for a reading near `X`; under a lower one all followers of the half of `l` but one would be at one height, while this half has two colours.
* **The band lasts** (`Lasts.next`), as every new target lies between old bounds.  While `l'` is lost, `l` has no good view (`Band.blind`), and `blind_ends` ends the start beside a follower that moves by less than `1/4`.
* **The count** (`rows_of_step`): off its row is, beside the robot `i` that looks, only the closest follower of the colour of a leader, one for each leader.  A true caller is one of these or `i`.  If a leader looks, the closest one
  of the colour that it takes for its own is the third.

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders; `O : Opn` is `D` with a frame and a start that is not over up to `T`.  *Bounds* are `hF : IsFrame`, `hH : Low` (in the frame each
leader is at most `H` above each robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* (`hE`) are `J + N + 5` epochs from the time of the state to `T`.  *Rested* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from
`s` to `t`, `t` not counted); `St` is `LastStep` at `t`.  *Home* is `home`, `home'`: both leaders exactly on their base columns at `t`.

`Strip` at `t`, in full: followers `g ≠ g'` (`mg`, `mg'`, `gg`), neither of them `Nearest` for a leader (`free`, `free'`); the half of `l` has two colours (`mix`); `F` is the lowest row, or the row of `l'` while both leader colours occur
among the followers (`floor`); `M` is at most `1/2` above each row (`high`); and `Lasts`: `ω < 1/4` (`small`), all followers, places and targets, between `-1/4` and `1/4 + ω` from their rows (`near`), `g` and `g'` between `0` and `ω`
(`rest`), `l'` below `X - 7/12` or outside (`low`), its way to the target, the first point left out, `Gone` (`way`), and `l` on its base column or outside with its target not inside, or `l`, place and target, below `X - 7/12`, two followers
of its half with rows below the row of a third one, and `g`, `g'` in this half (`side`).

`Margin` at `t`, in full: `0 ≤ d < 1/4` (`pos`, `small`); all followers, places and targets, at most `1/4` from their rows under `X` (`near`); all but at most `n - 7` of them with targets at most `d` below their rows (`old`); `mix`,
`floor`, `high` as in `Strip`; `l'` below `X - 7/12 - d` (`low`); its way `Gone` for `F - d`, `M - d` (`way`); the target of `l` not strictly inside (`aim`).

*View* is `C : Band`, the places of `Strip` at one time with no leader outside, `n` even, `Team`.  *Open* is `O`, `K : Fixed` (the parts of `Strip` that do not change), `S : Lasts` and `t ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_step`** | `D`, `8 ≤ n`, Bounds, Rested, `St`, Home, Epochs; in the conclusion, for the `X` of `rows_of_step`: `Margin` at `t` | PROVED, over time |
| **`over_of_out`** | as `over_of_step`, `mix`, `aim`, `out` (the target of `l'` outside); in the conclusion: `near` as in `Margin` with no target exactly `1/4` below its row, and `l'` below `X - 5/6` | PROVED, over time |
| **`over_of_strip`** | `D`, Bounds, `K : Strip` at `t`, Epochs | PROVED, over time |
| **`rows_of_step`** | `D`, `6 ≤ n`, `St`, Home | PROVED, one step |
| `strip_of_wide` | `K : SevenLastHomeWide.Wide` | PROVED: `Wide` is a part of `Strip` |
| `margin_of_out` | `home'`, `hb` (`b'` is not `0`), `d0`, `d1` (`0 ≤ d < 1/4`), `near`, `old`, `mix`, `low`, `aim` as in `Margin`, `out` | PROVED, one state |
| `Lasts.ends` | Open at `s` without `t ≤ T`, `hH`, `hN`, `hJ`, Epochs | PROVED, over time: no such open run |
| `Lasts.next` | Open | PROVED, one step |
| `Lasts.gone` | Open; `hl` (`l'` looks), `h` (its place is `Gone`), `b0`, `b1` | PROVED, one look |
| `blind_ends` | `O`, `hB0`, `hR` (`Rel` for both leaders up to `T`), `hN`, `hg` (a follower); from `s` to `T`: no `HomeX`, no good view of `l'` when it looks, `g` between `y` and `y + 1` and its target not below `y`; the target of `l'` at `s` below a bound; `J + (N + 3) + 1` epochs | PROVED, over time |
| `Lasts.band`, `Lasts.no_home`, `Lasts.blind` | `S`, `K : Fixed`; for `band`, `blind` also `D`; for `band` `z`, `z'` (no leader outside); for `blind` `h` (`l'` is `Gone`) | PROVED, one state |
| `Fixed.low` | `K : Fixed`, `h` (a `Gone` point) | PROVED |
| `Band.view`, `Band.blind` | View; for `view` `hp` (a leader), `hS : Snd`; for `blind` `hR : Floor`, `hd` (`l'` off its base column or below `F`) | PROVED, one view |
| `Band.look`, `Band.sink`, `Band.foll` | View; `hT` (the look), `hW` (no `WaitX`); for the first two `hS : Snd`; for `sink` `hR : Floor`, `hlow` (`l'` below `F`); for `foll` `hi` (a follower) | PROVED, one look |
| `Band.no_service`, `Band.no_final` | View; `hP` (colours of the palette; only the first), `hκ` (true colours of the followers beside `i`); for `no_final` `hp`, `hx`, `hlow` (a leader off its base column, below `X - 7/12`) | PROVED, one view |
| `Band.home_of_snd` | View; `hp`, `hlow` (a leader below `X - 7/12`), `hq` (a leader), `hS` (it has a good view) | PROVED, one view |
| `Band.no_home` | `sm` (`ω < 1/4`), `hm : Mixed`, `near` | PROVED, one state |
| `Band.lead_or`, `Band.pick` | View; for `lead_or` `hp` (a leader) | PROVED, one state |
| `first_one` | `Team`, `n` even, `hβ` (a base), `hK` (`K` has only followers) | PROVED, one state |
| `floor_shift` | `h : Floor` at `X` | PROVED: numbers |
| `own_or` | `h` (`b' = -b`) | PROVED: numbers |
| `hull` | `h1` to `h4` (bounds of `u` and `v`), `b0`, `b1` | PROVED: numbers |
| `no_half` | `h1`, `h2` | PROVED: numbers |
| `row_shift`, `gap_shift` | none | PROVED: numbers |
| `Strip`, `Lasts`, `Fixed`, `Band`, `Margin`, `First` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **Targets of `l'` in the margin**: if followers have old targets `d` below their rows, a target of `l'` on its base column between `F - d` and `F`, or a point strictly inside between `M - d` and `M`, or `l'` itself between `X - 7/12 - d` and `X - 7/12`, is not treated.  It is not shown whether a run is then over.  If all but `n - 7` followers have targets on their rows, `d = 0` and nothing is left here.
* **That old targets are near**: `near` is a hypothesis on the targets, as in `Wide`, and it is asked under the reading `X` of the last step.  How many followers have old targets at a first last step is not shown.  A target exactly `1/4` below its row is allowed for at most `n - 7` followers.
* **The cases (R) and (M) of `SevenLastHomeInside.home_inwards`** for other colourings, item (2) of the task: not treated.  `aim` leaves them out: the target of `l` strictly inside is not covered by `over_of_step`.
* **`l'` too high**, item (3) of the task: `l'` at `X - 7/12 - d` or more, or with a way that is not `Gone`: not treated.
* **All followers of the half of `l` of one colour** (`mix`), and, with `F` above the lowest row, a leader whose colour no follower has.
* **A time `t` that is not the first last step after a rest**, for `over_of_step` and `over_of_out`; `over_of_strip` does not ask for it.
* **Which states occur**: it is not shown that `Strip` or `Margin` is reached.  No run is given that is not over.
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

namespace SevenLastHomeFew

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
open SevenLastHomeOld (shown_seen gap_diff not_out in_of_snd)
open SevenLastHomeWide (Mem Mixed Lower Nearest Floor Same Gone height desc_one seen_true straight same low_way)

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col κ : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ Ξ X Z F M s ω : ℝ} {l l' i f f' p q g g' : Fin n} {z : ℝ × ℝ}

/-- A number on the way from `u` to `v` stays between two bounds of both. -/
theorem hull {lo hi u v : ℝ} (h1 : lo ≤ u) (h2 : u ≤ hi) (h3 : lo ≤ v) (h4 : v ≤ hi) (b0 : 0 ≤ β) (b1 : β ≤ 1) : lo ≤ u + β * (v - u) ∧ u + β * (v - u) ≤ hi :=
  ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)],
    by nlinarith [mul_nonneg b0 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)]⟩

/-- A half is no difference of whole numbers. -/
theorem no_half {a b k : ℕ} (h1 : -(1 / 2) < (a : ℝ) - b - k - 1 / 2) (h2 : (a : ℝ) - b - k - 1 / 2 < 1 / 2) : False := by
  rcases Nat.lt_or_ge (b + k) a with h3 | h3
  · have : (b : ℝ) + k + 1 ≤ a := by exact_mod_cast h3
    linarith
  · have : (a : ℝ) ≤ b + k := by exact_mod_cast h3
    linarith

theorem row_shift (k : ℕ) : row Z k = row X k + (Z - X) := by unfold row; ring

theorem gap_shift (f : Fin n) : gap col x Z f = gap col x X f - (Z - X) := by unfold gap rowOf row; ring

/-- The height `F` goes with the reading. -/
theorem floor_shift (h : Floor x col X F p q) : Floor x col Z (F + (Z - X)) p q := by
  rcases h with h | ⟨h, h'⟩
  · exact .inl (by rw [h, row_shift (X := X) (Z := Z)])
  · exact .inr ⟨by rw [h]; unfold rowOf row; ring, h'⟩

/-- A follower is in one of the two halves. -/
theorem own_or (h : b' = -b) (u : ℝ) : Own b u ∨ Own b' u := by
  rcases le_total 0 (u * b) with h1 | h1
  · exact .inl h1
  · right; show 0 ≤ u * b'; rw [h, mul_neg]; linarith

/-- **The places**, no leader outside.  Two followers `g`, `g'`, anywhere in the team, call nobody and are between `0` and `ω` above their rows under `X`, `ω < 1/4`; every follower is between `-1/4` and `1/4 + ω`.
The leader `l'` is more than `7/12` under `X`; the half of `l` has two colours.  The leader `l` is on its base column; or it is that low too, two followers of its half have rows below the row of a third one, and
`g`, `g'` are in its half. -/
structure Band (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g g' : Fin n) (X ω : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  ne : b ≠ b'
  inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1
  mg : Inner n (x g).1
  mg' : Inner n (x g').1
  gg : g ≠ g'
  free : ¬ Nearest x col b l g ∧ ¬ Nearest x col b' l' g
  free' : ¬ Nearest x col b l g' ∧ ¬ Nearest x col b' l' g'
  small : ω < 1 / 4
  near : ∀ i, Inner n (x i).1 → -(1 / 4) ≤ gap col x X i ∧ gap col x X i ≤ 1 / 4 + ω
  rest : 0 ≤ gap col x X g ∧ gap col x X g ≤ ω
  rest' : 0 ≤ gap col x X g' ∧ gap col x X g' ≤ ω
  low : (x l').2 < X - 7 / 12
  mix : Mixed x col b
  apt : (x l).1 = b ∨ (x l).2 < X - 7 / 12 ∧ Lower x col b ∧ Own b (x g).1 ∧ Own b (x g').1

namespace Band

theorem lead_or (C : Band x col e b b' l l' g g' X ω) (hp : Leads x β p) : (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
  by_cases h : β = b
  · subst h; exact .inl ⟨rfl, C.tm.lead_one hp C.lead⟩
  · have h1 := SevenLastHomeWide.bases C.even C.lead.1 hp.1 (Ne.symm h)
    have h2 := SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne
    obtain rfl : β = b' := h1.trans h2.symm
    exact .inr ⟨rfl, C.tm.lead_one hp C.lead'⟩

/-- One of `g`, `g'` is not the robot `i`. -/
theorem pick (C : Band x col e b b' l l' g g' X ω) (i : Fin n) :
    ∃ h, h ≠ i ∧ Inner n (x h).1 ∧ (0 ≤ gap col x X h ∧ gap col x X h ≤ ω) ∧ ∀ β p, Leads x β p → ¬ Nearest x col β p h := by
  have no : ∀ {f}, (¬ Nearest x col b l f ∧ ¬ Nearest x col b' l' f) → ∀ β p, Leads x β p → ¬ Nearest x col β p f := fun h β p hp => by
    rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h.1, h.2]
  by_cases h : g = i
  · exact ⟨g', fun h' => C.gg (h.trans h'.symm), C.mg', C.rest', no C.free'⟩
  · exact ⟨g, h, C.mg, C.rest, no C.free⟩

/-- **These places are no service**, whatever the colours of the leaders and of one robot `i` are taken to be. -/
theorem no_service (C : Band x col e b b' l l' g g' X ω) (hP : ∀ j, κ j ∈ palette col) (hκ : ∀ j, j ≠ i → Foll n (x j).1 → κ j = col j) :
    ¬ InService n (palette col) (Shown x κ s) Ξ := fun hI => by
  have r0 := height col x X
  have sm := C.small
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
  have le : ∀ f, Inner n (x f).1 → (x f).2 ≤ Ξ + s := fun f hf => by
    have r1 : (0 : ℝ) ≤ rk (palette col) (κ f) := Nat.cast_nonneg _
    rcases good f hf with (h | h) | ⟨-, -, -, ⟨-, h⟩, -⟩
    · exact h.le
    · linarith
    · have h : (x f).2 - s < Ξ := h
      linarith
  have tru : ∀ f, f ≠ i → Inner n (x f).1 → ¬ D f → (x f).2 = Ξ + s := fun f fi hf hD => by
    rcases good f hf with (h | h) | h
    · exact h
    · rw [hκ f fi hf.foll] at h
      linarith [r0 f, (C.near f hf).1]
    · exact absurd h hD
  have one : ∀ f f', Mem x b f → Mem x b f' → D f → D f' → f = f' := fun f f' hf hf' h h' =>
    desc_one C.tm C.lead hP hf.1.foll hf.2 hf'.1.foll hf'.2 h h'
  have one' : ∀ f f', Mem x b' f → Mem x b' f' → D f → D f' → f = f' := fun f f' hf hf' h h' =>
    desc_one C.tm C.lead' hP hf.1.foll hf.2 hf'.1.foll hf'.2 h h'
  -- two followers at the reading have one colour
  have eqc : ∀ f f', Inner n (x f).1 → Inner n (x f').1 → (x f).2 = Ξ + s → (x f').2 = Ξ + s → col f = col f' := fun f f' hf hf' h h' =>
    SevenLastFalls.rk_close (mem_palette col f) (mem_palette col f')
      (abs_lt.2 ⟨by linarith [r0 f, r0 f', (C.near f hf).1, (C.near f' hf').2], by linarith [r0 f, r0 f', (C.near f hf).2, (C.near f' hf').1]⟩)
  -- `i` is not under the reading beside a follower at the reading, if one of the two is in the band
  have off : ∀ w, Inner n (x i).1 → Inner n (x w).1 → (x w).2 = Ξ + s → (x i).2 = Ξ + s - rk (palette col) (κ i) - 1 / 2 →
      ((0 ≤ gap col x X i ∧ gap col x X i ≤ ω) ∨ (0 ≤ gap col x X w ∧ gap col x X w ≤ ω)) → False := fun w hi hw h h' hb => by
    have a1 := C.near i hi
    have a2 := C.near w hw
    refine no_half (a := rk (palette col) (col i)) (b := rk (palette col) (col w)) (k := rk (palette col) (κ i)) ?_ ?_ <;> rcases hb with hb | hb <;> linarith [r0 i, r0 w, a1.1, a1.2, a2.1, a2.2, hb.1, hb.2]
  -- so a witness in the band is enough for the robot `i`
  have wit : ∀ w, Inner n (x i).1 → Inner n (x w).1 → (x w).2 = Ξ + s → (x i).2 = Ξ + s - rk (palette col) (κ i) - 1 / 2 → (g ≠ i → g' ≠ i → ¬ D g ∨ ¬ D g') → False := fun w hi hw h h' hd => by
    by_cases h1 : g = i
    · exact off w hi hw h h' (.inl (h1 ▸ C.rest))
    by_cases h2 : g' = i
    · exact off w hi hw h h' (.inl (h2 ▸ C.rest'))
    rcases hd h1 h2 with h3 | h3
    · exact off g hi C.mg (tru g h1 C.mg h3) h' (.inr C.rest)
    · exact off g' hi C.mg' (tru g' h2 C.mg' h3) h' (.inr C.rest')
  rcases C.apt with hh | ⟨-, ⟨u, f, f', hu, hf, hf', ff, r1, r2⟩, og, og'⟩
  · have noD : ∀ f, Mem x b f → ¬ D f := fun f hf h =>
      SevenMixed.sig_off C.lead.1 (C.tm.onCol hf.1.foll) hf.2 hf.1.foll (rk_pos (hP f)) (rk_le _ _)
        ((congrArg Prod.fst (SevenLastHomeWide.desc_at C.tm C.lead hf.1.foll hf.2 h)).symm.trans hh)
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
        exact C.gg (one' g g' ⟨C.mg, (own_or bb _).resolve_left fun h => noD g ⟨C.mg, h⟩ d1⟩ ⟨C.mg', (own_or bb _).resolve_left fun h => noD g' ⟨C.mg', h⟩ d2⟩ d1 d2)
      · exact noD i hi h
    obtain ⟨u, u', hu, hu', hc⟩ := C.mix
    by_cases h1 : u = i
    · subst h1; exact clash u' hu hu' (fun h => hc (by rw [h])) hc
    by_cases h2 : u' = i
    · subst h2; exact clash u hu' hu h1 (Ne.symm hc)
    exact hc (eqc u u' hu.1 hu'.1 (tru u h1 hu.1 (noD u hu)) (tru u' h2 hu'.1 (noD u' hu')))
  have core : ∀ f f', Mem x b f → Mem x b f' → f ≠ f' → rk (palette col) (col u) < rk (palette col) (col f) → rk (palette col) (col u) < rk (palette col) (col f') →
      f = i → D f' → False := by
    intro f f' hf hf' ff r1 r2 fi hD
    subst fi
    have uf : u ≠ f := by rintro rfl; exact lt_irrefl _ r1
    have uf' : u ≠ f' := by rintro rfl; exact lt_irrefl _ r2
    have hu0 := tru u uf hu.1 fun h => uf' (one _ _ hu hf' h hD)
    rcases good f hf.1 with (h | h) | h
    · rw [eqc f u hf.1 hu.1 h hu0] at r1; exact lt_irrefl _ r1
    · refine wit u hf.1 hu.1 hu0 h fun _ _ => ?_
      by_contra hn
      obtain ⟨d1, d2⟩ := not_or.1 hn
      exact C.gg (one g g' ⟨C.mg, og⟩ ⟨C.mg', og'⟩ (not_not.1 d1) (not_not.1 d2))
    · exact ff (one _ _ hf hf' h hD)
  have cl : ∀ f, Mem x b f → rk (palette col) (col u) < rk (palette col) (col f) → f = i ∨ D f := fun f hf r1 => by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h3 := tru f h1 hf.1 h2
    have h4 := le u hu.1
    have r1' : (rk (palette col) (col u) : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast r1
    linarith [r0 u, r0 f, (C.near u hu.1).1, (C.near f hf.1).2]
  rcases cl f hf r1 with h1 | h1 <;> rcases cl f' hf' r2 with h2 | h2
  · exact ff (h1.trans h2.symm)
  · exact core f f' hf hf' ff r1 r2 h1 h2
  · exact core f' f hf' hf ff.symm r2 r1 h2 h1
  · exact ff (one _ _ hf hf' h1 h2)

/-- **With a leader off its base column, and low, they are no final phase.** -/
theorem no_final (C : Band x col e b b' l l' g g' X ω) (hp : Leads x β p) (hx : (x p).1 ≠ β) (hlow : (x p).2 < X - 7 / 12)
    (hκ : ∀ j, j ≠ i → Foll n (x j).1 → κ j = col j) : ¬ InFinal n (palette col) (Shown x κ s) Ξ := fun hF => by
  rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hr, h | ⟨-, h, -⟩⟩
  · exact hx h
  · exact hx (congrArg Prod.fst h)
  · exact hx h
  · obtain ⟨g₀, gi, mg, ⟨g0, -⟩, -⟩ := C.pick i
    have h3 : (x g₀).2 - s = Ξ - ((rk (palette col) (κ g₀) : ℝ) + 1 / 2) := hr _ (Shown.mem g₀) mg.foll
    rw [hκ g₀ gi mg.foll] at h3
    have h1 : Ξ - 1 / 3 ≤ (x p).2 - s := SevenLastMono.service_high h
    have h2 := height col x X g₀
    linarith
  · exact hx h

/-- **A good view of a leader is a final one for a height between `X` and `X + ω`**, under which `g` or `g'` is exactly on its row. -/
theorem view (C : Band x col e b b' l l' g g' X ω) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ c ∈ palette col, ∃ Z, X ≤ Z ∧ (∃ f, Foll n (x f).1 ∧ gap col x Z f = 0) ∧ InFinal n (palette col) (seenBy col x p c) Z := by
  obtain ⟨c, hc, -, Ξ, hI | hF⟩ := hS
  · refine absurd ?_ (C.no_service (κ := fun j => if j = p then c else col j) (i := p) (s := 0) (Ξ := Ξ) (fun j => ?_) (seen_true p c))
    · rw [shown_seen]; exact hI
    · split_ifs
      · exact hc
      · exact mem_palette col j
  have lv : ∀ {f}, lev col x f = Ξ → gap col x Ξ f = 0 := fun {f} h => by
    have := lev_gap (col := col) (x := x) (i := f) (Ξ := Ξ); linarith
  have ge : ∀ {f}, 0 ≤ gap col x X f → gap col x Ξ f = 0 → X ≤ Ξ := fun {f} h h' => by
    rw [gap_shift (X := X)] at h'; linarith
  by_cases h1 : lev col x g = Ξ
  · exact ⟨c, hc, Ξ, ge C.rest.1 (lv h1), ⟨g, C.mg.foll, lv h1⟩, hF⟩
  by_cases h2 : lev col x g' = Ξ
  · exact ⟨c, hc, Ξ, ge C.rest'.1 (lv h2), ⟨g', C.mg'.foll, lv h2⟩, hF⟩
  exfalso
  -- both would call the leader that looks, with the colour `c`
  have call : ∀ {f}, Inner n (x f).1 → (¬ Nearest x col b l f ∧ ¬ Nearest x col b' l' f) → lev col x f ≠ Ξ → c = col f ∧ ∀ k, Inner n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β| :=
    fun {f} hf hn h => by
      obtain ⟨β', q, hq, hcq, hcl, -⟩ := SevenSeenInside.final_off hF hf (ne_of C.tm hf.foll hp) h
      by_cases hqp : q = p
      · subst hqp
        rw [ite_eq_left rfl] at hcq
        obtain rfl := C.tm.lead_base hq hp
        exact ⟨hcq, fun k hk hc => hcl k (ne_of C.tm hk.foll hp) hk hc⟩
      · exfalso
        rw [ite_eq_right hqp] at hcq
        have : Nearest x col β' q f := ⟨hcq.symm, fun k hk hc => hcl k (ne_of C.tm hk.foll hp) hk (hc.trans hcq)⟩
        rcases C.lead_or hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hn.1 this
        · exact hn.2 this
  obtain ⟨c1, k1⟩ := call C.mg C.free h1
  obtain ⟨c2, k2⟩ := call C.mg' C.free' h2
  exact C.gg (C.tm.foll_inj C.mg.foll C.mg'.foll (dist_one C.even hp.1 (C.tm.onCol C.mg.foll) (C.tm.onCol C.mg'.foll) (le_antisymm (k1 g' C.mg' (c2.symm.trans c1)) (k2 g C.mg (c1.symm.trans c2)))))

/-- There is no homecoming, as two followers have different heights. -/
theorem no_home (sm : ω < 1 / 4) (hm : Mixed x col b) (near : ∀ i, Inner n (x i).1 → -(1 / 4) ≤ gap col x X i ∧ gap col x X i ≤ 1 / 4 + ω) : ¬ ∃ H, HomeX x H := fun ⟨H, h⟩ => by
  obtain ⟨u, u', hu, hu', hc⟩ := hm
  have h1 := h.1 u hu.1
  have h2 := h.1 u' hu'.1
  rw [height col x X] at h1 h2
  have n1 := near u hu.1
  have n2 := near u' hu'.1
  exact hc (SevenLastFalls.rk_close (mem_palette col u) (mem_palette col u') (abs_lt.2 ⟨by linarith [n1.1, n2.2], by linarith [n1.2, n2.1]⟩))

/-- A leader with a good view is on its base column. -/
theorem home_of_snd (C : Band x col e b b' l l' g g' X ω) (hp : Leads x β p) (hlow : (x p).2 < X - 7 / 12) (hq : Leads x ρ q) (hS : Snd col x q) : (x p).1 = β := by
  by_contra h
  obtain ⟨c, -, Z, -, -, hF⟩ := C.view hq hS
  exact C.no_final (κ := fun j => if j = q then c else col j) (s := 0) hp h hlow (seen_true q c) (by rw [shown_seen]; exact hF)

/-- **A *Look* of `l` with a good view leaves it on its base column.** -/
theorem look (C : Band x col e b b' l l' g g' X ω) (hT : Turn col x l ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) : (x l).1 = b ∧ z.1 = b := by
  have hx : (x l).1 = b := C.apt.elim id fun h => C.home_of_snd C.lead h.1 C.lead hS
  obtain ⟨c, hc, Z, -, hl, hF⟩ := C.view C.lead hS
  obtain ⟨zt, β, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead hT (no_home C.small C.mix C.near) hW C.inn hc hF hl
  have h1 : zt.1 = b := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  refine ⟨hx, ?_⟩
  rw [ez]; unfold partWay; simp only [h1, hx]; ring

/-- **When `l'` is off its base column, or below `F`, the leader `l` has no good view.** -/
theorem blind (C : Band x col e b b' l l' g g' X ω) (hR : Floor x col X F l' l) (hd : (x l').1 ≠ b' ∨ (x l').2 < F) : ¬ Snd col x l := fun hS => by
  rcases hd with hd | hd
  · exact hd (C.home_of_snd C.lead' C.low C.lead hS)
  obtain ⟨c, -, Z, hZ, -, hF⟩ := C.view C.lead hS
  have ll : l' ≠ l := fun h => C.ne (C.tm.lead_base C.lead (h ▸ C.lead'))
  have m' : (x l', col l') ∈ seenBy col x l c := SevenSeenInside.mem_seenBy ll
  have f1 := hR.le_row
  have f2 := hR.le_top
  have f3 : rowOf col X l' ≤ rowOf col Z l' := by unfold rowOf; rw [row_shift (X := X) (Z := Z)]; linarith
  have f4 := row_shift (X := X) (Z := Z) (palette col).card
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

/-- **A *Look* of `l'` below `F` with a good view keeps it below `F`.** -/
theorem sink (C : Band x col e b b' l l' g g' X ω) (hR : Floor x col X F l' l) (hlow : (x l').2 < F) (hT : Turn col x l' ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l') : z.2 < F := by
  have hx := C.home_of_snd C.lead' C.low C.lead' hS
  obtain ⟨c, hc, Z, hZ, hl, hF⟩ := C.view C.lead' hS
  have f2 := hR.le_top
  have ml : (x l', c) ∈ seenBy col x l' c := Finset.mem_image.2 ⟨l', Finset.mem_univ _, by simp⟩
  have place := hF.2 b' C.lead'.1 _ ml C.lead'.2
  have reach : ¬ Reach n (palette col) (seenBy col x l' c) b' Z (x l') := fun h => by
    have h : Z - 1 / 3 ≤ (x l').2 := SevenLastMono.service_high h
    linarith [C.low]
  have notop : (x l').2 ≠ Z := fun h => by linarith
  rcases hR with hR | ⟨-, ⟨f₁, i1, c1⟩, f₂, i2, c2⟩
  · exfalso
    have k := SevenLastHomeWide.row_le (X := Z) (col := col) c
    have k' := row_shift (X := X) (Z := Z) (palette col).card
    rcases place with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨-, h | ⟨-, -, h, -⟩⟩
    · have h : (x l').2 = row Z (rk (palette col) c) := h
      linarith
    · exact notop (congrArg Prod.snd h)
    · have h : row Z (rk (palette col) c) ≤ (x l').2 := h
      linarith
    · exact reach h
    · have h : row Z (palette col).card ≤ (x l').2 := h
      linarith
  obtain ⟨zt, β, b0, b1, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead' hT (no_home C.small C.mix C.near) hW C.inn hc hF hl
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
      · refine absurd ?_ hg
        have h : (x f).2 = rowOf col Z f := hr _ (SevenSeenInside.mem_seenBy fl) hf
        unfold gap; rw [h, sub_self]
    · rw [h]; exact hlow
    · exfalso
      rcases place with ⟨-, -, h⟩ | h | ⟨-, -, -, q, hq, hqf, hqc, hcall, hoff⟩ | ⟨-, h | ⟨h, -⟩⟩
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
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hc
        rcases C.tm.foll_or j with hf | ⟨β', hq⟩
        · exact h _ (SevenSeenInside.mem_seenBy (ne_of C.tm hf C.lead')) hf hj
        · rcases C.lead_or hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact h _ (SevenSeenInside.mem_seenBy (ne_of C.tm i2.foll C.lead')) i2.foll (c2.trans hj)
          · exact h _ (SevenSeenInside.mem_seenBy (ne_of C.tm i1.foll C.lead')) i1.foll (c1.trans hj)
  rw [ez]; unfold partWay; dsimp only
  exact SevenLastBadInside.mix_lt b0 b1 hlow h1

/-- **A *Look* of a follower keeps the bounds**: `g` and `g'` stay between `0` and `ω` above their rows, and each follower between `-1/4` and `1/4 + ω`. -/
theorem foll (C : Band x col e b b' l l' g g' X ω) (hi : Inner n (x i).1) (hT : Turn col x i ρ z) (hW : ¬ ∃ H, WaitX x H) :
    (-(1 / 4) ≤ gap col x X i + (z.2 - (x i).2) ∧ gap col x X i + (z.2 - (x i).2) ≤ 1 / 4 + ω) ∧
      (i = g ∨ i = g' → 0 ≤ gap col x X i + (z.2 - (x i).2) ∧ gap col x X i + (z.2 - (x i).2) ≤ ω) := by
  have hg := C.near i hi
  have own : i = g ∨ i = g' → 0 ≤ gap col x X i ∧ gap col x X i ≤ ω := by rintro (rfl | rfl); exacts [C.rest, C.rest']
  have sm := C.small
  have stay : z = x i → (-(1 / 4) ≤ gap col x X i + (z.2 - (x i).2) ∧ gap col x X i + (z.2 - (x i).2) ≤ 1 / 4 + ω) ∧
      (i = g ∨ i = g' → 0 ≤ gap col x X i + (z.2 - (x i).2) ∧ gap col x X i + (z.2 - (x i).2) ≤ ω) := fun h => by
    rw [h, sub_self, add_zero]; exact ⟨hg, own⟩
  have far : ∀ {β p}, Leads x β p → (x p).1 ≠ β → (x p).2 < X - 7 / 12 → z = x i := fun hp hx hlow => by
    rcases SevenLastBadInside.gate C.tm hW (no_home C.small C.mix C.near) hi.foll hT with h | ⟨κ, hP, hκ, Ξ, h | h⟩
    · exact h
    · exact absurd h (C.no_service hP hκ)
    · exact absurd h (C.no_final hp hx hlow hκ)
  by_cases hx' : (x l').1 = b'
  swap
  · exact stay (far C.lead' hx' C.low)
  by_cases hx : (x l).1 = b
  swap
  · exact stay (far C.lead hx (C.apt.resolve_left hx).1)
  have home : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by
    rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hx, hx']
  rcases SevenLastFalls.look_read C.tm C.even hi.foll hT home with h | ⟨a, Z, V, β, s, b0, b1, ez, hs, hcall⟩
  · exact stay h
  obtain ⟨g₀, gi, mg, g0, hno⟩ := C.pick i
  have r0 := height col x X
  have sh := gap_shift (col := col) (x := x) (X := X) (Z := Z) g₀
  obtain ⟨v1, v2⟩ := V.others g₀ gi mg.foll
  obtain ⟨v3, v4⟩ := abs_le.1 v1
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  -- the follower `i` takes its own colour
  have ea : a = col i := SevenLastFalls.rk_close V.mem (mem_palette col i) (by
    unfold row at o1 o2
    exact abs_lt.2 ⟨by linarith [r0 i, hg.1, hg.2, g0.1, g0.2], by linarith [r0 i, hg.1, hg.2, g0.1, g0.2]⟩)
  -- and `g₀` is exactly on its row under the reading
  have ge : gap col x Z g₀ = 0 := by
    by_contra h
    obtain ⟨β', p, hp, hc, -, H, H'⟩ := v2 h
    refine hno β' p hp ⟨hc.symm, fun k hk hkc => ?_⟩
    by_cases hki : k = i
    · rw [hki]; exact H' (by rw [ea, ← hki, hkc, hc])
    · exact H k hki hk.foll (hkc.trans hc)
  have key : gap col x X i + (z.2 - (x i).2) = gap col x X i + β * ((gap col x X g₀ + s) - gap col x X i) := by
    have : row Z (rk (palette col) a) - (x i).2 = gap col x X g₀ - gap col x X i := by
      rw [ea]; have := r0 i; unfold row; linarith
    rw [ez, show row Z (rk (palette col) a) + s - (x i).2 = (row Z (rk (palette col) a) - (x i).2) + s by ring, this]; ring
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  rw [key]
  refine ⟨hull hg.1 hg.2 (by linarith [g0.1]) (by linarith [g0.2]) b0 b1, fun hii => ?_⟩
  have s0 : s = 0 := by
    by_contra h
    obtain ⟨β', p, hp, hc, H⟩ := hcall h
    have hN : Nearest x col β' p i := ⟨(hc.trans ea).symm, fun k hk hkc => by
      by_cases hki : k = i
      · rw [hki]
      · exact H k hki hk.foll (hkc.trans hc)⟩
    rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hii with rfl | rfl
    exacts [C.free.1 hN, C.free'.1 hN, C.free.2 hN, C.free'.2 hN]
  rw [s0, add_zero]
  exact hull (own hii).1 (own hii).2 g0.1 g0.2 b0 b1

end Band

end static

/-! ## 2. Over time -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' v i : Fin w.1.n}
  {s t u T N J : ℕ} {B H X F M y β ω d : ℝ} {a : Fin w.1.m}

/-- What is fixed in the run: the columns and the colours. -/
structure Fixed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (X F M : ℝ) : Prop where
  mg : Inner w.1.n (plc r α c 0 g).1
  mg' : Inner w.1.n (plc r α c 0 g').1
  gg : g ≠ g'
  free : ∀ t, ¬ Nearest (plc r α c t) w.1.col b l g ∧ ¬ Nearest (plc r α c t) w.1.col b' l' g
  free' : ∀ t, ¬ Nearest (plc r α c t) w.1.col b l g' ∧ ¬ Nearest (plc r α c t) w.1.col b' l' g'
  mix : ∀ t, Mixed (plc r α c t) w.1.col b
  floor : ∀ t, Floor (plc r α c t) w.1.col X F l' l
  high : ∀ i, Inner w.1.n (plc r α c 0 i).1 → M ≤ rowOf w.1.col X i + 1 / 2

/-- **The state that lasts**: the bounds of `Band` for places and targets; the way of `l'` to its target is `Gone`, but for the first point; and `l` is on its base column or outside with its target, or it is low with
its target, two followers of its half have rows below the row of a third one, and `g`, `g'` are in its half. -/
structure Lasts (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (X ω F M : ℝ) (t : ℕ) : Prop where
  small : ω < 1 / 4
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → (-(1 / 4) ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ 1 / 4 + ω) ∧
    (-(1 / 4) ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 1 / 4 + ω)
  rest : ∀ i, i = g ∨ i = g' → (0 ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ ω) ∧ (0 ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ ω)
  low : (plc r α c t l').2 < X - 7 / 12 ∨ 0 < offs b' (plc r α c t l').1
  way : ∀ β, 0 < β → β ≤ 1 → Gone b' F M (partWay (plc r α c t l') (tgt r α c t l') β)
  side : Rim r α c b l t ∨ (((plc r α c t l).2 < X - 7 / 12 ∧ (tgt r α c t l).2 < X - 7 / 12) ∧ Lower (plc r α c t) w.1.col b ∧ Own b (plc r α c t g).1 ∧ Own b (plc r α c t g').1)

theorem Fixed.low (K : Fixed r α c b b' l l' g g' X F M) {q : ℝ × ℝ} (h : Gone b' F M q) : q.2 < X - 7 / 12 ∨ 0 < offs b' q.1 := by
  have h1 := K.high g K.mg
  have h2 := rowOf_le w.1.col X g
  have h3 := (K.floor 0).le_top
  rcases h with h | h | ⟨-, h⟩
  · exact .inr h
  · exact .inl (by linarith)
  · exact .inl (by linarith)

/-- While no leader is outside the places are those of `Band`. -/
theorem Lasts.band (S : Lasts r α c b b' l l' g g' X ω F M t) (D : Duo r α c e b b' l l') (K : Fixed r α c b b' l l' g g' X F M) (z : offs b (plc r α c t l).1 ≤ 0)
    (z' : offs b' (plc r α c t l').1 ≤ 0) : Band (plc r α c t) w.1.col e b b' l l' g g' X ω := by
  refine ⟨SevenLastMono.team_in D z z', D.even, D.lead t, D.lead' t, D.ne, fun β p hp => ?_, D.inner t K.mg, D.inner t K.mg', K.gg, K.free t, K.free' t, S.small, fun i hi => (S.near i hi).1,
    (S.rest g (.inl rfl)).1, (S.rest g' (.inr rfl)).1, S.low.resolve_right (not_lt.2 z'), K.mix t, ?_⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_out D.b0 z
    · exact not_out D.b0' z'
  · rcases S.side with h | ⟨⟨h, -⟩, h'⟩
    · exact .inl (offs_inj D.b0 ((le_antisymm z h.1).trans (offs_base D.b0).symm))
    · exact .inr ⟨h, h'⟩

theorem Lasts.no_home (S : Lasts r α c b b' l l' g g' X ω F M t) (K : Fixed r α c b b' l l' g g' X F M) : ¬ ∃ H, HomeX (plc r α c t) H :=
  Band.no_home S.small (K.mix t) fun i hi => (S.near i hi).1

/-- **While the place of `l'` is lost, `l` has no good view.** -/
theorem Lasts.blind (S : Lasts r α c b b' l l' g g' X ω F M t) (D : Duo r α c e b b' l l') (K : Fixed r α c b b' l l' g g' X F M) (h : Gone b' F M (plc r α c t l')) :
    ¬ Snd w.1.col (plc r α c t) l := fun hS => by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  refine (S.band D K z z').blind (K.floor t) ?_ hS
  rcases h with h | h | ⟨h, -⟩
  · exact absurd h (not_lt.2 z')
  · exact .inr h
  · exact .inl fun h' => by rw [h', offs_base D.b0'] at h; exact lt_irrefl _ h

/-- **A *Look* of `l'` from a lost place gives it a way of lost places.** -/
theorem Lasts.gone (S : Lasts r α c b b' l l' g g' X ω F M t) (O : Opn r α c e b b' l l' T) (K : Fixed r α c b b' l l' g g' X F M) (ht : t ≤ T) (hl : r.Looks t l')
    (h : Gone b' F M (plc r α c t l')) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Gone b' F M (partWay (plc r α c t l') (tgt r α c (t + 1) l') β) := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home K
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨z, z'⟩ := in_of_snd D hS
    have C := S.band D K z z'
    have hx := C.home_of_snd C.lead' C.low C.lead' hS
    have h : (plc r α c t l').2 < F := by
      rcases h with h | h | ⟨h, -⟩
      · exact absurd h (not_lt.2 z')
      · exact h
      · rw [hx, offs_base D.b0'] at h; exact absurd h (lt_irrefl _)
    exact low_way h (C.sink (K.floor t) h (D.look hl).2.2 hW hS) b0 b1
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
  obtain ⟨W, ⟨f₀, hf₀, e₀⟩, hlo, -⟩ := O.bad_look ht hl hH hS
  have hi := K.high f₀ (D.inner 0 hf₀)
  have n1 := (S.near f₀ hf₀).1.1
  have eg : gap w.1.col (plc r α c t) X f₀ = (plc r α c t f₀).2 - rowOf w.1.col X f₀ := rfl
  by_cases deep : (plc r α c t l').2 ≤ W - 2 * (palette w.1.col).card - 2
  · have h3 := (K.floor t).ge
    have h4 := rowOf_le w.1.col X f₀
    have n2 := (S.near f₀ hf₀).1.2
    have sm := S.small
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have h5 : (plc r α c t l').2 < F := by unfold row at h3; linarith
    exact low_way h5 (m2.trans_lt h5) b0 b1
  · have h3 := straight D.n5 (D.lead' t) (D.look hl).2.2 hH hW hS ⟨f₀, hf₀, e₀⟩ hlo (by linarith) (by linarith) (not_le.1 deep)
    refine .inr (.inr ⟨?_, ?_⟩)
    · show offs b' (_ + β * (_ - _)) < 0
      rw [h3, sub_self, mul_zero, add_zero]; exact h1
    · show _ + β * (_ - _) ≤ M
      nlinarith

/-- **It lasts**, while the start is open. -/
theorem Lasts.next (S : Lasts r α c b b' l l' g g' X ω F M t) (O : Opn r α c e b b' l l' T) (K : Fixed r α c b b' l l' g g' X F M) (ht : t ≤ T) :
    Lasts r α c b b' l l' g g' X ω F M (t + 1) := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home K
  have foll : ∀ i, Inner w.1.n (plc r α c t i).1 →
      ((-(1 / 4) ≤ gap w.1.col (plc r α c (t + 1)) X i ∧ gap w.1.col (plc r α c (t + 1)) X i ≤ 1 / 4 + ω) ∧
        (-(1 / 4) ≤ gap w.1.col (tgt r α c (t + 1)) X i ∧ gap w.1.col (tgt r α c (t + 1)) X i ≤ 1 / 4 + ω)) ∧
      (i = g ∨ i = g' → (0 ≤ gap w.1.col (plc r α c (t + 1)) X i ∧ gap w.1.col (plc r α c (t + 1)) X i ≤ ω) ∧
        (0 ≤ gap w.1.col (tgt r α c (t + 1)) X i ∧ gap w.1.col (tgt r α c (t + 1)) X i ≤ ω)) := fun i hi => by
    obtain ⟨n1, n2⟩ := S.near i hi
    have rs := S.rest i
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · have e3 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) := by
        have : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
        unfold gap; rw [this]; ring
      have e4 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i := by unfold gap; rw [e2]
      rw [e3, e4]
      exact ⟨⟨hull n1.1 n1.2 n2.1 n2.2 b0 b1, n2⟩, fun h => ⟨hull (rs h).1.1 (rs h).1.2 (rs h).2.1 (rs h).2.2 b0 b1, (rs h).2⟩⟩
    · have key : (-(1 / 4) ≤ gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ∧
            gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ≤ 1 / 4 + ω) ∧
          (i = g ∨ i = g' → 0 ≤ gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ∧
            gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ≤ ω) := by
        have still : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → tgt r α c (t + 1) i = plc r α c t i := fun hp h => SevenLastInsideOld.out_still O ht hi hT hp h
        rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
        · rw [still (D.lead t) z, sub_self, add_zero]; exact ⟨n1, fun h => (rs h).1⟩
        rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
        · rw [still (D.lead' t) z', sub_self, add_zero]; exact ⟨n1, fun h => (rs h).1⟩
        exact (S.band D K z z').foll hi hT hW
      rw [e1, gap_diff (x := plc r α c t) (y := tgt r α c (t + 1))]
      exact ⟨⟨n1, key.1⟩, fun h => ⟨(rs h).1, key.2 h⟩⟩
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
  have own : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Own b (plc r α c t f).1 → Own b (plc r α c (t + 1) f).1 := fun {f} hf h => by
    rw [(same D t (t + 1) f (D.inner t hf)).2]; exact h
  refine ⟨S.small, fun i hi => (foll i (D.inner t hi)).1, fun i hi => (foll i (by rcases hi with rfl | rfl; exacts [D.inner t K.mg, D.inner t K.mg'])).2 hi, lead.1, lead.2, ?_⟩
  by_cases hl : r.Looks t l
  · obtain ⟨-, e1, hT⟩ := D.look hl
    by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨z, z'⟩ := in_of_snd D hS
      obtain ⟨h0, h1⟩ := (S.band D K z z').look hT hW hS
      refine .inl ?_
      unfold Rim
      rw [e1, h1, h0, offs_base D.b0]
      exact ⟨le_rfl, le_rfl, fun h => h⟩
    · rcases S.side with h | ⟨⟨h1, h2⟩, h3, h4, h5⟩
      · exact .inl (SevenLastMono.rim_quiet D.symm h ⟨hH, hS⟩)
      · refine .inr ⟨?_, (same D t (t + 1)).lower h3, own K.mg h4, own K.mg' h5⟩
        rw [e1]; exact ⟨h1, (D.symm.bad_mono hl ⟨hH, hS⟩).2.trans_lt h1⟩
  · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
    swap
    · exact absurd h hl
    rcases S.side with h | ⟨⟨h1, h2⟩, h3, h4, h5⟩
    · exact .inl (SevenLastMono.rim_move D.symm h b0 b1 e1 e2)
    · refine .inr ⟨?_, (same D t (t + 1)).lower h3, own K.mg h4, own K.mg' h5⟩
      rw [e2, e1]; exact ⟨SevenLastBadInside.mix_lt b0 b1 h1 h2, h2⟩

/-- **A blind leader ends the start** beside a follower `g` that stays between `y` and `y + 1`, place and target; it need not rest.  (`SevenLastHomeWide.lone_end` with a follower at rest.) -/
theorem blind_ends (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hg : Inner w.1.n (plc r α c 0 g).1) : ∀ (J s : ℕ),
    (∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) → (∀ τ, s ≤ τ → τ ≤ T → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l') →
    (∀ τ, s ≤ τ → τ ≤ T → (y ≤ (plc r α c τ g).2 ∧ (plc r α c τ g).2 ≤ y + 1) ∧ y ≤ (tgt r α c τ g).2) →
    (tgt r α c s l').2 - offs b' (tgt r α c s l').1 ≤ y - (palette w.1.col).card - 1 + J * (δ / α) → r.EpochsBetween (J + (N + 2 + 1) + 1) s T → False := by
  have D := O.duo
  have hρ := D.step_pos
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro J
  induction J with
  | zero =>
    rintro s Q Q' hy h2 ⟨u, E, hE⟩
    have hu := epochs_le hE
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier v2.le (epochs_fewer hE (by omega : N + 2 ≤ _))
    rcases lt_or_ge 0 (offs b' (tgt r α c s l').1) with h | h
    · exact O.outside_end hB0 hR (s := v) ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩ (fun τ m1 m2 => Q τ (by omega) m2) hN E'
    obtain ⟨⟨y1, -⟩, y2⟩ := hy v v1 (by omega)
    push_cast at h2
    refine O.lost_end hB0 hR hg (s := v) (.inr (SevenLooseBreak.deep_iff.2 ?_)) hN E'
    rw [v3, v4]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  | succ J ih =>
    rintro s Q Q' hy h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, v5⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    have hv : v + 1 ≤ T := epochs_le E'
    rcases lt_or_ge 0 (offs b' (tgt r α c s l').1) with h | h
    · exact O.outside_end hB0 hR (s := v) ⟨by rw [v4]; exact h, by rw [v5]; exact h⟩ (fun τ m1 m2 => Q τ (by omega) m2) hN
        (epochs_earlier v2.le (epochs_fewer hE (by omega)))
    have hno := Q v v1 (by omega)
    have hS := Q' v v1 (by omega) v3
    have fall : (tgt r α c (v + 1) l').2 - offs b' (tgt r α c (v + 1) l').1 ≤ y - (palette w.1.col).card - 1 + J * (δ / α) := by
      push_cast at h2
      rcases O.break_leg (by omega) ⟨v3, hS, hno, O.no_wait (by omega)⟩ (by rw [v4]; linarith) with hf | ⟨z, h4, W, hW, h3⟩ | ⟨h4, h3, -⟩ | ⟨h3, h4, -⟩
      · exact (O.finished_end hB0 hR v3 hno hS hf hN E').elim
      · have := hW.2 g (D.inner v hg)
        have := (hy v v1 (by omega)).1.2
        have : 0 ≤ (J : ℝ) * (δ / α) := mul_nonneg (Nat.cast_nonneg _) hρ.le
        rw [h4, z]; linarith
      · rw [v4] at h3 h4; rw [h4]; linarith
      · rw [v4] at h3 h4; linarith
    refine ih (v + 1) (fun τ h => Q τ (by omega)) (fun τ h => Q' τ (by omega)) (fun τ h => hy τ (by omega)) fall (epochs_earlier (by omega : v + 1 ≤ u) ?_)
    rw [show J + (N + 2 + 1) + 1 = J + 1 + (N + 2 + 1) by ring]; exact hE

/-- **From such a state an open run has less than `J + N + 5` epochs.** -/
theorem Lasts.ends (S : Lasts r α c b b' l l' g g' X ω F M s) (O : Opn r α c e b b' l l' T) (K : Fixed r α c b b' l l' g g' X F M) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E l'
  have und : ∀ t, s ≤ t → t ≤ T → Lasts r α c b b' l l' g g' X ω F M t := by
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
  have sm := S.small
  have hy : ∀ τ, u ≤ τ → τ ≤ T → (rowOf w.1.col X g ≤ (plc r α c τ g).2 ∧ (plc r α c τ g).2 ≤ rowOf w.1.col X g + 1) ∧ rowOf w.1.col X g ≤ (tgt r α c τ g).2 := fun τ m1 m2 => by
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := (und τ (by omega) m2).rest g (.inl rfl)
    unfold gap at h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hrel := ((hR u huT).1 g (D.inner u K.mg)).2.1
  have hy' := (hy u le_rfl huT).1.2
  have hoff : -(1 / 3) ≤ offs b (tgt r α c u l).1 := by
    obtain ⟨u₁, E₁, -⟩ := hE
    obtain ⟨v, -, -, -, v3, -⟩ := SevenLooseCut.next_look D E₁ l
    rw [← v3]
    by_contra h
    have h := not_le.1 h
    obtain ⟨h1, h2⟩ := abs_lt.1 (SevenSeenOver.inside_abs D.b0 (D.lead v).2 (not_out D.b0 (by linarith)))
    rw [offs_end D.b0] at h
    rcases sign_cases D.b0 with hs | hs <;> rw [hs] at h <;> linarith
  refine blind_ends (g := g) (y := rowOf w.1.col X g) O.symm hB (fun t ht => (hR t ht).symm) (N := N) (by linarith) K.mg J u
    (fun τ m1 m2 => (und τ (by omega) m2).no_home K) (fun τ m1 m2 _ => (und τ (by omega) m2).blind D K (gone τ (by omega) m2)) hy ?_ hE
  linarith

/-- **The state `Strip` at `t`**, all of it about the time `t`: `Wide` of `SevenLastHomeWide` with two followers `g`, `g'` anywhere in the team that call no leader and are, places and targets, between `0` and `ω`
above their rows under `X` (`lasts`), instead of two followers of the half of `l` that rest on their rows. -/
structure Strip (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (X ω F M : ℝ) (t : ℕ) : Prop where
  mg : Inner w.1.n (plc r α c t g).1
  mg' : Inner w.1.n (plc r α c t g').1
  gg : g ≠ g'
  free : ¬ Nearest (plc r α c t) w.1.col b l g ∧ ¬ Nearest (plc r α c t) w.1.col b' l' g
  free' : ¬ Nearest (plc r α c t) w.1.col b l g' ∧ ¬ Nearest (plc r α c t) w.1.col b' l' g'
  mix : Mixed (plc r α c t) w.1.col b
  floor : Floor (plc r α c t) w.1.col X F l' l
  high : ∀ i, Inner w.1.n (plc r α c t i).1 → M ≤ rowOf w.1.col X i + 1 / 2
  lasts : Lasts r α c b b' l l' g g' X ω F M t

/-- **From the state `Strip` the start is over in time**, whatever the scheduler does, for every even `n ≥ 5` and any number of colours. -/
theorem over_of_strip (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : Strip r α c b b' l l' g g' X ω F M t) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hno ⟨u, hu, h⟩⟩
  have sm := fun τ => same D t τ
  exact K.lasts.ends O ⟨D.inner 0 K.mg, D.inner 0 K.mg', K.gg,
    fun τ => ⟨fun h => K.free.1 ((sm τ).nearest K.mg h), fun h => K.free.2 ((sm τ).nearest K.mg h)⟩,
    fun τ => ⟨fun h => K.free'.1 ((sm τ).nearest K.mg' h), fun h => K.free'.2 ((sm τ).nearest K.mg' h)⟩,
    fun τ => (sm τ).mixed K.mix, fun τ => (sm τ).floor K.floor, fun i hi => K.high i (D.inner t hi)⟩ hH hN hJ hE

/-- **The state `Wide` is a part of `Strip`**, with `ω = 0`. -/
theorem strip_of_wide (K : SevenLastHomeWide.Wide r α c b b' l l' g g' X F M t) : Strip r α c b b' l l' g g' X 0 F M t := by
  refine ⟨K.mg.1, K.mg'.1, K.gg, K.free, K.free', K.mix, K.floor, K.high, by norm_num, fun i hi => ?_, fun i hi => ?_, K.held.low, K.held.way, K.held.side.imp_right fun h => ⟨h.1, h.2, K.mg.2, K.mg'.2⟩⟩
  · obtain ⟨h1, h2⟩ := K.held.near i hi
    rw [add_zero]; exact ⟨abs_le.1 h1, abs_le.1 h2⟩
  · rcases hi with rfl | rfl
    · rw [K.held.rest.1, K.held.rest.2]; exact ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
    · rw [K.held.rest'.1, K.held.rest'.2]; exact ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩

/-! ## 3. At the first last step with both leaders home, `n ≥ 8` -/

/-- `j` is the closest one to `β` of the colour `a` among the robots of `K`. -/
def First {n m : ℕ} (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (K : Finset (Fin n)) (β : ℝ) (a : Fin m) (j : Fin n) : Prop :=
  j ∈ K ∧ col j = a ∧ ∀ k ∈ K, col k = a → |(x j).1 - β| ≤ |(x k).1 - β|

/-- Among followers there is at most one. -/
theorem first_one {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {K : Finset (Fin n)} {β : ℝ} {a : Fin m} (tm : Team x col e) (ho : ¬ Odd n) (hβ : Base n β)
    (hK : ∀ k ∈ K, Foll n (x k).1) : (K.filter (First x col K β a)).card ≤ 1 := Finset.card_le_one.2 fun g hg k hk => by
  obtain ⟨g1, -, g2, g3⟩ := Finset.mem_filter.1 hg
  obtain ⟨k1, -, k2, k3⟩ := Finset.mem_filter.1 hk
  exact tm.foll_inj (hK g g1) (hK k k1) (dist_one ho hβ (tm.onCol (hK g g1)) (tm.onCol (hK k k1)) (le_antisymm (g3 k k1 k2) (k3 g g1 g2)))

/-- **At a last step with both leaders home at most three followers are off their rows or call a leader**: the reading `X` is that of the robot that looks. -/
theorem rows_of_step (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (St : LastStep r α c t) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') :
    ∃ (X : ℝ) (E : Finset (Fin w.1.n)), E.card ≤ 3 ∧ ∀ j ∉ E, Inner w.1.n (plc r α c t j).1 →
      gap w.1.col (plc r α c t) X j = 0 ∧ ¬ Nearest (plc r α c t) w.1.col b l j ∧ ¬ Nearest (plc r α c t) w.1.col b' l' j := by
  have hm : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [home, home']
  have tm := SevenLoosePending.team_le D (t := t) fun β p hp => by rw [hm β p hp, offs_base (ne_zero D.n5 D.even hp.1)]
  have three : ∀ E₁ E₂ E₃ : Finset (Fin w.1.n), E₁.card ≤ 1 → E₂.card ≤ 1 → E₃.card ≤ 1 → (E₁ ∪ E₂ ∪ E₃).card ≤ 3 := fun E₁ E₂ E₃ h1 h2 h3 => by
    have := Finset.card_union_le (E₁ ∪ E₂) E₃
    have := Finset.card_union_le E₁ E₂
    omega
  rcases SevenLastJoined.kind_of_home D n6 St hm with ⟨i, a, X, -, V⟩ | ⟨β, p, a, X, hp, -, -, -, -, hI, -, -⟩
  · -- a follower `i` looks
    let K := Finset.univ.filter fun k => k ≠ i ∧ Inner w.1.n (plc r α c t k).1
    have mK : ∀ {k}, k ∈ K ↔ k ≠ i ∧ Inner w.1.n (plc r α c t k).1 := by simp [K]
    have fK : ∀ k ∈ K, Foll w.1.n (plc r α c t k).1 := fun k hk => (mK.1 hk).2.foll
    refine ⟨X, {i} ∪ K.filter (First (plc r α c t) w.1.col K b (w.1.col l)) ∪ K.filter (First (plc r α c t) w.1.col K b' (w.1.col l')),
      three _ _ _ (Finset.card_singleton i).le (first_one tm D.even (D.lead t).1 fK) (first_one tm D.even (D.lead' t).1 fK), fun j hj hi => ?_⟩
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, not_or] at hj
    obtain ⟨⟨j1, j2⟩, j3⟩ := hj
    have jK := mK.2 ⟨j1, hi⟩
    refine ⟨by_contra fun h => ?_, fun h => j2 ⟨jK, jK, h.1, fun k hk => h.2 k (mK.1 hk).2⟩, fun h => j3 ⟨jK, jK, h.1, fun k hk => h.2 k (mK.1 hk).2⟩⟩
    obtain ⟨β, p, hp, hc, -, H, -⟩ := (V.others j j1 hi.foll).2 h
    have : First (plc r α c t) w.1.col K β (w.1.col p) j := ⟨jK, hc.symm, fun k hk hkc => H k (mK.1 hk).1 (fK k hk) (hkc.trans hc)⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [j2 ⟨jK, this⟩, j3 ⟨jK, this⟩]
  · -- a leader `p` looks, with the colour `a`
    let K := Finset.univ.filter fun k => Inner w.1.n (plc r α c t k).1
    have mK : ∀ {k}, k ∈ K ↔ Inner w.1.n (plc r α c t k).1 := by simp [K]
    have fK : ∀ k ∈ K, Foll w.1.n (plc r α c t k).1 := fun k hk => (mK.1 hk).foll
    refine ⟨X, K.filter (First (plc r α c t) w.1.col K β a) ∪ K.filter (First (plc r α c t) w.1.col K b (w.1.col l)) ∪ K.filter (First (plc r α c t) w.1.col K b' (w.1.col l')),
      three _ _ _ (first_one tm D.even hp.1 fK) (first_one tm D.even (D.lead t).1 fK) (first_one tm D.even (D.lead' t).1 fK), fun j hj hi => ?_⟩
    simp only [Finset.mem_union, Finset.mem_filter, not_or] at hj
    obtain ⟨⟨j1, j2⟩, j3⟩ := hj
    have jK := mK.2 hi
    refine ⟨by_contra fun h => ?_, fun h => j2 ⟨jK, jK, h.1, fun k hk => h.2 k (mK.1 hk)⟩, fun h => j3 ⟨jK, jK, h.1, fun k hk => h.2 k (mK.1 hk)⟩⟩
    obtain ⟨β', q, hq, hcq, hcl, -⟩ := SevenSeenInside.final_off hI hi (ne_of tm hi.foll hp) fun h' => h (by
      have := lev_gap (col := w.1.col) (x := plc r α c t) (i := j) (Ξ := X); linarith)
    by_cases hqp : q = p
    · subst hqp
      rw [ite_eq_left rfl] at hcq
      obtain rfl := tm.lead_base hq hp
      exact j1 ⟨jK, jK, hcq.symm, fun k hk hkc => hcl k (ne_of tm (fK k hk) hp) (mK.1 hk) (hkc.trans hcq)⟩
    · rw [ite_eq_right hqp] at hcq
      have : First (plc r α c t) w.1.col K β' (w.1.col q) j := ⟨jK, hcq.symm, fun k hk hkc => hcl k (ne_of tm (fK k hk) hp) (mK.1 hk) (hkc.trans hcq)⟩
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [j2 ⟨jK, this⟩, j3 ⟨jK, this⟩]

/-- **What is asked at the last step** `t` under the reading `X`, with a margin `d < 1/4`.  All followers, places and targets, are at most `1/4` from their rows; all but `n - 7` of them have targets at most `d`
below their rows; the half of `l` has two colours; `F` and `M` as in `Wide`; `l'` is more than `7/12 + d` under `X`, and its way to its target, the first point left out, is `Gone` for `F - d` and `M - d`; the
target of `l` is not strictly inside. -/
structure Margin (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X d F M : ℝ) (t : ℕ) : Prop where
  pos : 0 ≤ d
  small : d < 1 / 4
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4
  old : ∃ U : Finset (Fin w.1.n), U.card + 7 ≤ w.1.n ∧ ∀ j ∉ U, Inner w.1.n (plc r α c t j).1 → -d ≤ gap w.1.col (tgt r α c t) X j
  mix : Mixed (plc r α c t) w.1.col b
  floor : Floor (plc r α c t) w.1.col X F l' l
  high : ∀ i, Inner w.1.n (plc r α c t i).1 → M ≤ rowOf w.1.col X i + 1 / 2
  low : (plc r α c t l').2 < X - 7 / 12 - d
  way : ∀ β, 0 < β → β ≤ 1 → Gone b' (F - d) (M - d) (partWay (plc r α c t l') (tgt r α c t l') β)
  aim : 0 ≤ offs b (tgt r α c t l).1

/-- **At the first last step after a rest, both leaders home, `n ≥ 8`, any colours: over in time from `Margin`.**  No follower is asked to rest, and none to call no leader. -/
theorem over_of_step (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) :
    ∃ (X : ℝ) (E : Finset (Fin w.1.n)), (E.card ≤ 3 ∧ ∀ j ∉ E, Inner w.1.n (plc r α c t j).1 →
        gap w.1.col (plc r α c t) X j = 0 ∧ ¬ Nearest (plc r α c t) w.1.col b l j ∧ ¬ Nearest (plc r α c t) w.1.col b' l' j) ∧
      ∀ d F M, Margin r α c b b' l l' X d F M t → ∃ u ≤ T, Over r α c u := by
  obtain ⟨X, E, hc, hr⟩ := rows_of_step D (by omega) St home home'
  refine ⟨X, E, ⟨hc, hr⟩, fun d F M S => ?_⟩
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  -- targets of followers are not above their places
  have sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2 := by
    obtain ⟨hB0, hR⟩ := O.rels hH
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
    exact (SevenLooseReturn.loose_on (N := N) O hB0 hR (by linarith) (epochs_fewer hE (by omega)) h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h)) t h1 le_rfl).sink
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨U, hU, old⟩ := S.old
  -- two followers beside `E` and `U`
  obtain ⟨g, g', ⟨gE, gU, mg⟩, ⟨gE', gU', mg'⟩, gg⟩ : ∃ g g', (g ∉ E ∧ g ∉ U ∧ Inner w.1.n (plc r α c t g).1) ∧ (g' ∉ E ∧ g' ∉ U ∧ Inner w.1.n (plc r α c t g').1) ∧ g ≠ g' := by
    have c1 := Finset.le_card_sdiff (E ∪ U ∪ {l, l'}) Finset.univ
    have c2 := Finset.card_union_le (E ∪ U) {l, l'}
    have c3 := Finset.card_union_le E U
    have c4 := Finset.card_le_two (a := l) (b := l')
    rw [Finset.card_univ, Fintype.card_fin] at c1
    obtain ⟨g, hg, g', hg', gg⟩ := Finset.one_lt_card.1 (by omega : 1 < (Finset.univ \ (E ∪ U ∪ {l, l'})).card)
    have un : ∀ {g}, g ∈ Finset.univ \ (E ∪ U ∪ {l, l'}) → g ∉ E ∧ g ∉ U ∧ Inner w.1.n (plc r α c t g).1 := fun {g} hg => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hg
      refine ⟨h1, h2, ?_⟩
      rcases tm.foll_or g with h | ⟨β, hp⟩
      · exact inner_of tm h
      · rcases D.third hp with ⟨-, h⟩ | ⟨-, h⟩
        exacts [absurd h h3, absurd h h4]
    exact ⟨g, g', un hg, un hg', gg⟩
  have sh : ∀ (x : Fin w.1.n → ℝ × ℝ) j, gap w.1.col x (X - d) j = gap w.1.col x X j + d := fun x j => by rw [gap_shift (X := X)]; ring
  have rs : ∀ {j}, j ∉ E → j ∉ U → Inner w.1.n (plc r α c t j).1 → (0 ≤ gap w.1.col (plc r α c t) (X - d) j ∧ gap w.1.col (plc r α c t) (X - d) j ≤ d) ∧
      (0 ≤ gap w.1.col (tgt r α c t) (X - d) j ∧ gap w.1.col (tgt r α c t) (X - d) j ≤ d) := fun {j} h1 h2 h3 => by
    have a1 := (hr j h1 h3).1
    have a2 := old j h2 h3
    have a3 := gap_diff (col := w.1.col) (x := plc r α c t) (y := tgt r α c t) (Ξ := X) (i := j)
    have a4 := sink j h3
    have a5 := S.pos
    rw [sh, sh, a1]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have p0 := S.pos
  refine hO (over_of_strip (g := g) (g' := g') (X := X - d) (ω := d) (F := F - d) (M := M - d) D hF hH hN hJ ⟨mg, mg', gg, (hr g gE mg).2, (hr g' gE' mg').2, S.mix, ?_, fun i hi => ?_,
    S.small, fun i hi => ?_, fun i hi => ?_, .inl (by linarith [S.low]), S.way, .inl ⟨by rw [home, offs_base D.b0], S.aim, fun h => ?_⟩⟩ hE)
  · have := floor_shift (Z := X - d) S.floor
    rwa [show F + (X - d - X) = F - d by ring] at this
  · have h1 := S.high i hi
    have h2 : rowOf w.1.col (X - d) i = rowOf w.1.col X i - d := by unfold rowOf row; ring
    rw [h2]; linarith
  · obtain ⟨h1, h2⟩ := S.near i hi
    obtain ⟨h1, h1'⟩ := abs_le.1 h1
    obtain ⟨h2, h2'⟩ := abs_le.1 h2
    rw [sh, sh]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rcases hi with rfl | rfl
    exacts [rs gE gU mg, rs gE' gU' mg']
  · rw [home, offs_base D.b0] at h; exact absurd h (lt_irrefl _)

/-- **The old target of `l'` outside**: then no `F`, `M` and no margin for the way of `l'` is needed. -/
theorem margin_of_out (home' : (plc r α c t l').1 = b') (hb : b' ≠ 0) (d0 : 0 ≤ d) (d1 : d < 1 / 4)
    (near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4)
    (old : ∃ U : Finset (Fin w.1.n), U.card + 7 ≤ w.1.n ∧ ∀ j ∉ U, Inner w.1.n (plc r α c t j).1 → -d ≤ gap w.1.col (tgt r α c t) X j)
    (mix : Mixed (plc r α c t) w.1.col b) (low : (plc r α c t l').2 < X - 7 / 12 - d) (out : 0 < offs b' (tgt r α c t l').1) (aim : 0 ≤ offs b (tgt r α c t l).1) :
    Margin r α c b b' l l' X d (row X (palette w.1.col).card) (row X (palette w.1.col).card) t := by
  refine ⟨d0, d1, near, old, mix, .inl rfl, fun i _ => ?_, low, fun β b0 b1 => .inl ?_, aim⟩
  · have := SevenLastHomeWide.row_le (X := X) (col := w.1.col) (w.1.col i)
    unfold rowOf; linarith
  · show 0 < offs b' (_ + β * (_ - _))
    rw [offs_mix hb, home', offs_base hb, sub_zero, zero_add]
    exact mul_pos b0 out

/-- **The old target of `l'` outside, for `n ≥ 8` and any colours**: at the first last step after a rest, both leaders home, the start is over in time.  Nothing is asked about followers that rest or that call no leader:
only that all followers are near their rows under the reading `X`, no target exactly `1/4` below its row. -/
theorem over_of_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (mix : Mixed (plc r α c t) w.1.col b) (aim : 0 ≤ offs b (tgt r α c t l).1) (out : 0 < offs b' (tgt r α c t l').1)
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) :
    ∃ (X : ℝ) (E : Finset (Fin w.1.n)), (E.card ≤ 3 ∧ ∀ j ∉ E, Inner w.1.n (plc r α c t j).1 →
        gap w.1.col (plc r α c t) X j = 0 ∧ ¬ Nearest (plc r α c t) w.1.col b l j ∧ ¬ Nearest (plc r α c t) w.1.col b' l' j) ∧
      ((∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4 ∧ -(1 / 4) < gap w.1.col (tgt r α c t) X i) →
        (plc r α c t l').2 < X - 5 / 6 → ∃ u ≤ T, Over r α c u) := by
  obtain ⟨X, E, h1, h2⟩ := over_of_step D n8 hF hH hN hJ K st first St home home' hE
  refine ⟨X, E, h1, fun near low => ?_⟩
  obtain ⟨u, -, hu, -⟩ := id mix
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => Inner w.1.n (plc r α c t i).1) (fun i => gap w.1.col (tgt r α c t) X i) ⟨u, by simpa using hu.1⟩
  have hk : Inner w.1.n (plc r α c t k).1 := by simpa using hk
  have d1 : max 0 (-gap w.1.col (tgt r α c t) X k) < 1 / 4 := max_lt (by norm_num) (by linarith [(near k hk).2.2])
  refine h2 _ _ _ (margin_of_out home' D.b0' (le_max_left _ _) d1 (fun i hi => ⟨(near i hi).1, (near i hi).2.1⟩) ⟨∅, by simp; omega, fun j _ hj => ?_⟩ mix (by linarith) out aim)
  have := hmin j (by simpa using hj)
  linarith [le_max_right (0 : ℝ) (-gap w.1.col (tgt r α c t) X k)]

end time

end SevenLastHomeFew
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
