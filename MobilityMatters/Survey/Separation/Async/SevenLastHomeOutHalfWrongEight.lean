module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfWrongLeft

@[expose] public section

/-!
# Even teams, case B with both leaders home: two wrong old targets on the followers' own rows for `n = 8`, two colours

Hub task 7988, after 7962 (`SevenLastHomeOutHalfWrongLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `HalfWrongRest`: exactly two wrong targets of the kind `Stray` are over in time for `n = 8` too; the rest is open.

**The question.**  In `HalfWrong` the leader `l'` looks from its end `(b', H)`, the places are those of a service on `H`, and some old target (one from an earlier look) is wrong.  7962 ends the start for a set `F` of wrong targets, each a `Stray`, if `|F| + 7 ≤ n`; so for
two of them only if `n ≥ 10`.  A `Stray` is a follower on its own row under `H`, with a target at least `1/2` and less than `3/2` below it, whose leader (the one of its half) has another colour, and which has the second colour or shares its colour with a follower outside `F`.

## Results

1. **`over_of_two`**: exactly two wrong targets, each a `Stray`, and every even `n ≥ 8`: the start is over in time.  New for `n = 8`.
2. **`over_of_strayed`**: the same for a set `F` with `|F| + 6 ≤ n` instead of `|F| + 7 ≤ n`; here not all other followers have to rest, their state has to be orderly under `H`.
3. **`over_or_flat`, `over_or_flat_two`**: the same **without the condition on the colours of other followers** (`Kin`): the start is over in time, or a state `Flat` is reached, in which all followers are level at `H - 5/2`, some robot of `F` has the first colour, and all
   followers outside `F` have the second.  This is a part of the case "first colour, no other follower of it outside `F`"; what follows `Flat` is open.
4. **The smaller residual** (`over_or_eight`): `HalfWrong` with two colours is over in time or `EightRest`, a condition on one state.  It is contained in `HalfWrongRest` (`EightRest.old`), and what it takes out is over in time.  `over_or_homeEightRest` is the same for case B
   with both leaders home.

## Why two marks are enough

*Marks* are followers outside `F` that rest on `H` or on their rows.  An orderly state has at most two followers under way, so `n - 2 - 2 - |F|` marks are left, and for `n = 8` and `|F| = 2` these are two.  7962 uses three marks at three places.

* **No signal is read under a level below `H`** (`disc_level`).  7962 knew only that a leader inside is at most `1/3` below `H`, so two leaders could seem to signal for two marks under a level just below `H`.  But the way of a leader stays in the closed disc of radius `1/3`
  about its end `(b, H)`, as in `SevenLowWide.lean`: a bad look moves it level and outwards.  A signal point under `Z < H` is on the lower half of the circle of radius `1/3` about `(b, Z)`, so outside this disc.  Hence one mark that is seen fixes the level of any service at
  `H - 3/2` or lower (`Slid.svc`).
* **The level of a final phase is not above `H`** (`Slid.final`, `not_three`).  Three followers below their rows would call in their own halves, so two in one half.  The fallen follower `f` is one of the three, with two marks.  If `f` itself looks, a level between `H` and
  `H + 1/4` still keeps `f` in its band (`Slid.falls`).
* **A mark `i` that looks does not read a level below `H`** (`Slid.level_ge`).  If two other followers are not below their rows under `H`, both would call across, which is impossible.  Else, when `f` left, two followers outside `F` were below their rows, place or target.  They
  called the leaders of their halves in a final phase, one in each half, each with the colour of its leader (`more_of_order`).  This stays true (`Mates`), and then the other mark, which would call across, is not the closest of its colour.
* **Without `Kin`** a service or a home line can be seen only if all followers are level (`Slid.level_at`, `no_home`, `no_service`), and then the level is `H - 5/2`.

## Status

The names of hypotheses are those of 7940 and 7962.  *Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, `Duo`, Frame and not over up to `T`; with *`ht`*, `t ≤ T`.  *Two*: `hκ`, exactly two colours.
*Frame*: `hF`.  *Low*: `hB`.  *Sizes*: `hN`, `hJ`.  *Epochs*: `hE`, `halfWrongEpochs J N` epochs from the state to `T`.  *Team*: `h : Team` for the places.  *Even*: `ho`.  *Slid*: `S : Slid` for places and targets.  *No wait*: `hW`, no complete break.  *Not level*: `hL`, the
followers are not all at `H - 5/2`.  *Turn*: `hT`, one look with its new target.  *Order*: `hC`, an orderly state under `H`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_two`** | Duo, `n ≥ 8`, Two, Frame, Low, Sizes, Epochs; `HalfAway` at `s`; `f`, `f'` are `Stray` (so with `Stray.kin`) for the set `{f, f'}`; `rest`: every other robot is at its target | PROVED: over by `T` |
| **`over_of_strayed`** | Duo, Two, Frame, Low, Sizes, Epochs; `Strayed` and `Kin` for `F` at `s` | PROVED: over by `T` |
| **`over_or_flat`** | Duo, Two, Frame, Low, Sizes, Epochs; `Strayed` for `F` at `s` | PROVED: over by `T`, or `Flat` at some `u` in `[s, T]` |
| `over_or_flat_two` | the hypotheses of `over_of_two` with `Lone` for `Stray` | PROVED: as before, for `{f, f'}` |
| **`over_or_eight`** | Duo, Two, Frame, Low, Sizes, Epochs; `HalfWrong` at `t` | PROVED: over by `T`, or `EightRest` at `t` |
| `over_or_homeEightRest` | Duo, `n ≥ 8`, Two, Frame, Low, Sizes; `K : RestRooted` at `s`; `st : s ≤ t`; `first`: no last step from `s` on before `t`; `St : LastStep` at `t`; `home`, `home'`: both leaders on their base columns; `off`: the target of one of them is off its base column; `hE₁`, `hE₂`, `hE₃` (epochs from `t` to `T₁`, `T`, `T'`) | PROVED: over by `T'`, or `HomeEightRest` for one of the leaders |
| `EightRest.old`; `EightStep.restStep`; `HomeEightRest.homeHalfRest`; `strayed_of_many` | the smaller residual; for the last `ManyWrong` | PROVED: containment |
| `strayed_of_rest`; `strayed_of_two`; `Lone.of_stray` | `HalfAway`, Duo, `F` nonempty with `card F + 6 ≤ n`, `Lone` for its robots, `rest`; for two robots `n ≥ 8`; `Stray` | PROVED |
| `Strayed.next` | Strayed, Duo | PROVED, one event |
| `Slid.next` | Slid, Open, `ht`, Two, Not level | PROVED, one event |
| `bad_kept` | Open, `ht`; `l'` looks; no home line; no good view for `l'`; its way is in the disc; a follower more than `3/2` below `H` | PROVED, one event |
| `Slid.dark`; `Slid.ends` | Slid at `s`, Open, Two; `hL`: Not level at every time in `[s, T]` at which `Slid` holds; for the first a mark; for the second Low, Sizes, `darkEpochs J N` epochs | PROVED, over time; the second is a contradiction |
| `Slid.good` | Slid, Team, Even, Two, Not level, No wait, Turn, a good view of `l` | PROVED, one look |
| `Slid.still`, `Slid.falls` | Slid, Team, Even, Two, Not level, No wait, Turn; `still`: a follower `i ≠ f`; `falls`: `f` is at its target | PROVED, one look |
| `Slid.blind`, `Slid.no_service` | Slid, Team, Even, Two, Not level; the second also `hc`: all followers are shown right | PROVED, one state |
| `Slid.no_home`; `Slid.level_at`; `Slid.level_ranks` | Slid, Two; Not level; all followers on one height; all followers at `H - 5/2` | PROVED, one state |
| `Slid.plain`, `Slid.svc`, `Slid.final`, `Slid.on_base` | Slid, a service or final view that shows `f` right (`svc`, `on_base`: and a mark; `final`: all followers); but for `on_base` also Team, Even | PROVED, one state |
| `Slid.level_ge`, `Slid.calls`, `Slid.top_of`, `Slid.rows` | Slid, a pattern `P : Pat`; Team, Even, the pattern shows all but `i`; Team, `f` is seen and the level is at least `H`; `f` is seen; a mark is seen and the level is below `H + 5/4` | PROVED, one state |
| `not_below`; `not_three` | Team, Even, `P : Pat`; two followers that are seen and not below their rows under `H`; three that are seen and below their rows | PROVED: level at least `H`; a contradiction |
| `Slid.sent`, `Slid.high`, `Slid.lane_of`; `Slid.l_ne`; `Slid.low`, `mark_ne`, `mark_up`, `pair`, `other` | Slid, Team, Even, a leader (`sent`: at a signal point for a follower of its half; `high`: strictly inside); Slid, Team; Slid (and a mark) | PROVED, one state |
| `disc_level` | Team, a base `β ≠ 0`, a leader place in the disc that is a signal point under `Z` for a follower of this half | PROVED: `H ≤ Z` |
| `disc_ray`, `kept_ray`, `kept_outside`, `kept_end`, `disc_high`, `kept_of_order` | as in their statements; the last: Team, Order, a leader, `β ≠ 0` | PROVED: helpers |
| `marks_two`, `more_of_order` | Team, Even, Order, the two leaders with `b ≠ b'`, `card F + 6 ≤ n` | PROVED, one state |
| `Mates.symm` | `Mates` | PROVED |
| `Slid`, `Up`, `Mates`, `Level`, `Lone`, `Strayed`, `Kin`, `Flat`, `EightRest`, `EightStep`, `HomeEightRest` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  Many proofs about `Slid` follow those of 7962 step by step; the accepted file is not changed.

**Not covered here**, neither proved nor refuted, all in `EightRest`:

* **More than `n - 6` wrong targets**, for example three or more for `n = 8`.
* **A wrong target of a robot of the first colour when no follower outside `F` has this colour**: only `over_or_flat` is proved, and what follows `Flat` is open, also whether `Flat` occurs.
* **A wrong target of a follower that is not on its own row**: it is on `H`, or between `H` and its row, or below its row.
* **Another depth**: a target above the place, or less than `1/2` below it, or `3/2` or more below it.
* **The leader of its half has its colour**.
* **The leader `l` with a wrong target**, for example straight up from its end.
* **Which of these cases, and which states of `Strayed`, occur** in an admitted run: no run is given.  So it is not proved that `EightRest` is strictly smaller than `HalfWrongRest`, only that it is contained in it and that the difference is over in time.
* **Whether any of it occurs after a first last step** of case B (7932), and **three or more colours**.
* **`HalfStuck`**, the other alternative of `EightStep`, and everything else that 7940, 7962 and the files before them list as open: taken over.  So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutHalfWrongEight

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenSeenInside (seenBy)
open SevenLastBadInside (Shown svc_foll rank_ge gate)
open SevenLastAloneAfter (Dark darkEpochs dark_over snd_shown)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLowWide (InDisc Kept Fair fair_circle)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (fullEpochs)
open SevenLastHomeOutHalf (halfEpochs steepMoves)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutHalfAway
open SevenLastHomeOutHalfWrong
open SevenLastHomeOutHalfWrongLeft (mix_gt hold hold_in hold_out Stray ManyWrong HalfWrongRest RestStep HomeHalfRest over_or_homeHalfRest)

/-! ## 1. A leader inside stays in the disc about the end of its base -/

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β H Z v X ρ s s' : ℝ} {i j k k' p q l l' f : Fin n} {u z : ℝ × ℝ}
  {c d : Fin n → Fin m} {M F : Finset (Fin n)} {V : Fin n → Prop}

/-- A leader on a way of the service under `H` is in the disc. -/
theorem disc_ray (h : Team x col e) (hb : Base n β) (hq : Foll n (x q).1) (oq : Own β (x q).1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    InDisc e col β H (onWay β H (signalFor col x β H q) s) := by
  obtain ⟨-, -, h1, -, h3, -, -⟩ := h.way_facts (col := col) (Ξ := H) hb hq oq s0 s1
  refine ⟨h1, .inr ?_⟩
  rcases s1.eq_or_lt with rfl | s1
  · right
    rw [onWay_one]
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [← h.abs_foll hq]; exact hq
    · rw [← h.abs_foll hq]; exact oq
    · unfold signalFor; rw [h.abs_foll hq]
  · left
    rw [sq_abs] at h3
    rw [h3]; nlinarith

theorem kept_ray (h : Team x col e) (hb : Base n β) (hq : Foll n (x q).1) (oq : Own β (x q).1) (s0 : 0 ≤ s) (s1 : s ≤ 1) (s0' : 0 ≤ s') (s1' : s' ≤ 1) :
    Kept e col β H (onWay β H (signalFor col x β H q) s) (onWay β H (signalFor col x β H q) s') := by
  intro γ g0 g1
  rw [mix_onWay]
  exact disc_ray h hb hq oq (mix_ge g0 g1 s0 s0') (SevenLastInside.mix_le g0 g1 s1 s1')

/-- A way that is nowhere inside and nowhere above `H`. -/
theorem kept_outside (hb0 : β ≠ 0) (h1 : 0 ≤ offs β u.1) (h2 : 0 ≤ offs β z.1) (h3 : u.2 ≤ H) (h4 : z.2 ≤ H) : Kept e col β H u z := by
  intro γ g0 g1
  refine ⟨SevenLastInside.mix_le g0 g1 h3 h4, .inl ?_⟩
  show 0 ≤ offs β (u.1 + γ * (z.1 - u.1))
  rw [offs_mix hb0]
  exact mix_ge g0 g1 h1 h2

theorem kept_end (h : Kept e col β H u z) : InDisc e col β H z := by
  have := h 1 zero_le_one le_rfl
  rwa [show partWay u z 1 = z by unfold partWay; ext <;> simp] at this

/-- In the disc a leader strictly inside is at most `1/3` below `H`. -/
theorem disc_high (hb : Base n β) (h : InDisc e col β H u) (hs : offs β u.1 < 0) : H - 1 / 3 ≤ u.2 := by
  rcases h.2 with h1 | h1 | h1
  · exact absurd h1 (not_le.2 hs)
  · nlinarith [sq_nonneg (u.1 - β)]
  · have := (fair_circle hb h1).1
    nlinarith [sq_nonneg (u.1 - β)]

/-- **An orderly state keeps the way of each leader in the disc.** -/
theorem kept_of_order (h : Team x col e) (hC : Service.InOrder col x y H) (hp : Leads x β p) (hb : β ≠ 0) : Kept e col β H (x p) (y p) := by
  have ob := offs_base hb
  rcases hC.1 with ⟨hS, -⟩ | hF
  · obtain ⟨q, hq, oq, s, s', s0, s1, s0', s1', ex, ey, -⟩ := hS.lead β p hp
    rw [ex, ey]; exact kept_ray h hp.1 hq oq s0 s1 s0' s1'
  · rcases hF.lead β p hp with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5, -⟩ | ⟨-, ⟨q, hq, oq, s, s', s0, s1, s2, ex, ey⟩ | ⟨-, h1, h2, h3, h4⟩⟩
    · have := rowOf_le col H p
      rw [h2, h1]
      exact kept_outside hb ob.ge ob.ge (by simp only; linarith) (by simp only; linarith)
    · rw [h2, h1]; exact kept_outside hb ob.ge ob.ge le_rfl le_rfl
    · exact kept_outside hb (by rw [h1]; exact ob.ge) (by rw [h2]; exact ob.ge) h5 (h4.trans h5)
    · rw [ex, ey]; exact kept_ray h hp.1 hq oq (s0.trans s1) s2 s0 (s1.trans s2)
    · exact kept_outside hb (by rw [h1]; exact ob.ge) (by rw [h2]; exact ob.ge) (h3.trans h4) h4

/-- **A signal is never read under a level below `H`** from a leader in the disc about `(β, H)`. -/
theorem disc_level (h : Team x col e) (hb : Base n β) (hb0 : β ≠ 0) (hD : InDisc e col β H (x p)) (hf : Foll n (x j).1) (hj : Own β (x j).1) (hs : x p = signalFor col x β Z j) : H ≤ Z := by
  by_contra lt
  have lt := not_le.1 lt
  have e1 := h.abs_foll hf
  have := (hD.right hb hb0 (i := j) (k := rk (palette col) (col j)) (Ξ := Z) (by rw [← e1]; exact hf) (by rw [← e1]; exact hj) (rk_pos (mem_palette col j)) (rk_le _ _)
    (by rw [← e1]; exact hs) lt.le).1
  linarith

/-! ## 2. Places and targets after a wrong follower has left its row -/

/-- **All followers are level at `H - 5/2`**, the row of the second colour. -/
def Level (x : Fin n → ℝ × ℝ) (H : ℝ) : Prop := ∀ j, Inner n (x j).1 → (x j).2 = H - 5 / 2

/-- The follower `k` is not in `F`, and its place and target are not below its row. -/
def Up (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (F : Finset (Fin n)) (H : ℝ) (k : Fin n) : Prop :=
  k ∉ F ∧ Inner n (x k).1 ∧ rowOf col H k ≤ (x k).2 ∧ rowOf col H k ≤ (y k).2

/-- In each half some follower other than `i` has the colour of the leader of this half. -/
def Mates (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b b' : ℝ) (l l' i : Fin n) : Prop :=
  (∃ d, d ≠ i ∧ Inner n (x d).1 ∧ Own b (x d).1 ∧ col d = col l) ∧ ∃ d, d ≠ i ∧ Inner n (x d).1 ∧ Own b' (x d).1 ∧ col d = col l'

theorem Mates.symm (h : Mates col x b b' l l' i) : Mates col x b' b l' l i := ⟨h.2, h.1⟩

/-- **The state after a wrong follower `f` of `F` has left its row downwards**: places `x` and targets `y`.  `f` belongs to the half of `b`, and the leader `l` of its half has not its colour; `f` is below its row, and its target at least `1/2` below.  Every follower and
its target is less than `3/2` below its row, and at most `1/4` if it is not in `F`.  At least **two** followers outside `F`, the *marks* `M`, rest on `H` or on their rows.  For each mark `i`, two other followers are `Up`, or `Mates` holds.  The ways of the leaders are in
the discs about `(b, H)` and `(b', H)`. -/
structure Slid (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (x y : Fin n → ℝ × ℝ) (b b' : ℝ) (l l' f : Fin n) (F M : Finset (Fin n)) (H : ℝ) : Prop where
  ld : Leads x b l
  ld' : Leads x b' l'
  ne : b ≠ b'
  b0 : b ≠ 0
  b0' : b' ≠ 0
  ff : Inner n (x f).1
  fF : f ∈ F
  own : Own b (x f).1
  lead : col l ≠ col f
  two : 2 ≤ M.card
  mark : ∀ k ∈ M, k ∉ F ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k)
  more : ∀ i ∈ M, (∃ k k', k ≠ k' ∧ k ≠ i ∧ k' ≠ i ∧ Up col x y F H k ∧ Up col x y F H k') ∨ Mates col x b b' l l' i
  floor : ∀ j, j ∉ F → Inner n (x j).1 → rowOf col H j - 1 / 4 ≤ (x j).2 ∧ rowOf col H j - 1 / 4 ≤ (y j).2
  deep : ∀ j, Inner n (x j).1 → rowOf col H j - 3 / 2 < (x j).2 ∧ rowOf col H j - 3 / 2 < (y j).2
  place : (x f).2 < rowOf col H f
  aim : (y f).2 ≤ rowOf col H f - 1 / 2
  lane : Kept e col b H (x l) (y l)
  lane' : Kept e col b' H (x l') (y l')

namespace Slid

variable (S : Slid col e x y b b' l l' f F M H)

include S

theorem low : (x f).2 < H - 3 / 2 := by
  have h1 := S.place
  have h2 := rowOf_le col H f
  linarith

theorem mark_ne (hk : k ∈ M) : k ≠ f := fun h => (S.mark k hk).1 (h ▸ S.fF)

theorem mark_up (hk : k ∈ M) : rowOf col H k ≤ (x k).2 := by
  have := rowOf_le col H k
  rcases (S.mark k hk).2.2.2 with h | h <;> rw [h]
  linarith

theorem pair : ∃ k₁ ∈ M, ∃ k₂ ∈ M, k₁ ≠ k₂ := Finset.one_lt_card.1 (show 1 < M.card from S.two)

/-- A mark that is not `i`. -/
theorem other (i : Fin n) : ∃ k ∈ M, k ≠ i := by
  obtain ⟨k₁, h1, k₂, h2, ne⟩ := S.pair
  by_cases h : k₁ = i
  · exact ⟨k₂, h2, fun h' => ne (h.trans h'.symm)⟩
  · exact ⟨k₁, h1, h⟩

/-- The two leaders are the only ones, and the way of each is in its disc. -/
theorem lane_of (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) : β ≠ 0 ∧ Kept e col β H (x p) (y p) ∧ ((β = b ∧ p = l) ∨ (β = b' ∧ p = l')) := by
  rcases SevenColumnReturns.two_bases ho S.ld.1 S.ld'.1 S.ne.symm hp.1 with rfl | rfl
  · obtain rfl := h.lead_one hp S.ld; exact ⟨S.b0, S.lane, .inl ⟨rfl, rfl⟩⟩
  · obtain rfl := h.lead_one hp S.ld'; exact ⟨S.b0', S.lane', .inr ⟨rfl, rfl⟩⟩

theorem l_ne (h : Team x col e) : l ≠ l' := fun e' => S.ne (h.lead_base S.ld (e' ▸ S.ld'))

theorem high (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hs : offs β (x p).1 < 0) : H - 1 / 3 ≤ (x p).2 :=
  disc_high hp.1 (S.lane_of h ho hp).2.1.start hs

/-- **A signal has a level of at least `H`.** -/
theorem sent (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hf : Foll n (x j).1) (hj : Own β (x j).1) (hs : x p = signalFor col x β Z j) : H ≤ Z :=
  disc_level h hp.1 (S.lane_of h ho hp).1 (S.lane_of h ho hp).2.1.start hf hj hs

/-- If all followers are level, then at `H - 5/2`. -/
theorem level_at (hκ : (palette col).card = 2) (hZ : ∀ j, Inner n (x j).1 → (x j).2 = Z) : Level x H := by
  obtain ⟨k, hk, -⟩ := S.pair
  obtain ⟨-, k1, -, k2⟩ := S.mark k hk
  have e1 := hZ k k1
  have e2 := hZ f S.ff
  have h1 := S.low
  have key : Z = H - 5 / 2 := by
    rcases k2 with k2 | k2
    · linarith
    · rw [row_val] at k2
      rcases two_ranks hκ (mem_palette col k) with r | r <;> rw [r] at k2 <;> linarith
  exact fun j hj => (hZ j hj).trans key

/-- **If all followers are level, `f` has the first colour and every follower outside `F` the second.** -/
theorem level_ranks (hκ : (palette col).card = 2) (hL : Level x H) : (rk (palette col) (col f) : ℝ) = 1 ∧ ∀ g, g ∉ F → Inner n (x g).1 → (rk (palette col) (col g) : ℝ) = 2 := by
  constructor
  · have h1 := S.place
    rw [hL f S.ff, row_val] at h1
    rcases two_ranks hκ (mem_palette col f) with r | r
    · exact r
    · rw [r] at h1; linarith
  · intro g hg fg
    have h1 := (S.floor g hg fg).1
    rw [hL g fg, row_val] at h1
    rcases two_ranks hκ (mem_palette col g) with r | r
    · rw [r] at h1; linarith
    · exact r

theorem no_home (hκ : (palette col).card = 2) (hL : ¬ Level x H) : ¬ ∃ Z, HomeX x Z := by
  rintro ⟨Z, hZ, -⟩
  exact hL (S.level_at hκ hZ)

/-- **What a service view says.**  The level is below `H`, and every follower that is shown right is on the level or on its row under it. -/
theorem plain (h : Team x col e) (ho : ¬ Odd n) (hI : InService n (palette col) (Shown x c v) X) (cf : c f = col f) :
    X + v < H ∧ ∀ j, Foll n (x j).1 → c j = col j → (x j).2 = X + v ∨ (x j).2 = rowOf col (X + v) j := by
  have hr := rank_ge col f
  have h3 := S.place
  have lt : X + v < H := by
    rcases svc_foll cf S.ff.foll hI with h1 | h1 | ⟨-, -, -, -, -, h1, -⟩ <;> rw [row_val] at * <;> linarith
  refine ⟨lt, fun j hj cj => ?_⟩
  rcases svc_foll cj hj hI with h1 | h1 | ⟨β, p, hp, hb, hs, -⟩
  · exact .inl h1
  · exact .inr h1
  · exact absurd (S.sent h ho hp hj hb hs) (not_le.2 lt)

/-- **A mark that is shown right is on the level of the service**, and this level is at most `H - 3/2`. -/
theorem svc (h : Team x col e) (ho : ¬ Odd n) (hI : InService n (palette col) (Shown x c v) X) (cf : c f = col f) (hk : k ∈ M) (ck : c k = col k) :
    (x k).2 = X + v ∧ X + v ≤ H - 3 / 2 := by
  obtain ⟨lt, all⟩ := S.plain h ho hI cf
  obtain ⟨-, k1, -, k2⟩ := S.mark k hk
  have hr := rowOf_le col H k
  have hr' := rowOf_le col (X + v) k
  rcases all k k1.foll ck with h1 | h1 <;> rcases k2 with k2 | k2
  · linarith
  · exact ⟨h1, by linarith⟩
  · linarith
  · rw [row_val] at h1 k2; linarith

/-- **No service is read** if all followers are shown right and they are not all level. -/
theorem no_service (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hL : ¬ Level x H) (hc : ∀ j, Foll n (x j).1 → c j = col j) :
    ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have cf := hc f S.ff.foll
  obtain ⟨k, hk, -⟩ := S.pair
  obtain ⟨-, h2⟩ := S.svc h ho hI cf hk (hc k (S.mark k hk).2.1.foll)
  refine hL (S.level_at hκ (Z := X + v) fun j hj => ((S.plain h ho hI cf).2 j hj.foll (hc j hj.foll)).resolve_right fun h1 => ?_)
  have h3 := (S.deep j hj).1
  rw [row_val] at h1 h3
  linarith

/-- **In a final phase that is not read too high every mark is on its row.** -/
theorem rows (P : Pat col x V d Z) (top : Z < H + 5 / 4) (hk : k ∈ M) (vk : V k) : (x k).2 = rowOf col H k ∧ gap col x Z k = H - Z := by
  obtain ⟨-, k1, -, k2⟩ := S.mark k hk
  have h1 := (abs_le.1 (P.near k vk k1.foll)).2
  have hr := rank_ge col k
  have h2 : (x k).2 = rowOf col H k := k2.resolve_left fun h => by
    unfold gap at h1; rw [row_val, h] at h1; linarith
  exact ⟨h2, by unfold gap; rw [h2, row_val, row_val]; ring⟩

/-- The follower `f` bounds the level. -/
theorem top_of (P : Pat col x V d Z) (vf : V f) : Z < H + 1 / 4 := by
  have h1 := (abs_le.1 (P.near f vf S.ff.foll)).1
  have h2 := S.place
  unfold gap at h1; rw [row_val] at h1 h2; linarith

/-- **From the level `H` or higher `f` calls the leader of its half**, so this leader has the colour of `f` in the view. -/
theorem calls (h : Team x col e) (P : Pat col x V d Z) (vf : V f) (le : H ≤ Z) : d l = col f := by
  have h2 := S.place
  have g1 : gap col x Z f < 0 := by unfold gap; rw [row_val] at h2 ⊢; linarith
  obtain ⟨β, p, hp, hd, t1, -⟩ := P.call f vf S.ff.foll g1.ne
  have o : Own β (x f).1 := t1.elim (fun h => h.2) fun h => by linarith [h.1]
  obtain rfl := own_unique hp.1 S.ld.1 (h.onCol S.ff.foll) o S.own
  rwa [h.lead_one hp S.ld] at hd

/-- **A final phase that shows `f` and a mark right has all leaders on their base columns.** -/
theorem on_base (hF : InFinal n (palette col) (Shown x c v) X) (cf : c f = col f) (hk : k ∈ M) (ck : c k = col k) (hp : Leads x β p) : (x p).1 = β := by
  rcases hF.2 β hp.1 _ (SevenLastBadInside.Shown.mem p) hp.2 with h | h | h | ⟨h, -⟩
  · exact h.2.1
  · exact congrArg Prod.fst h
  · exact h.1
  · exfalso
    obtain ⟨-, k1, -, k2⟩ := S.mark k hk
    have e1 : (x f).2 - v = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h _ (SevenLastBadInside.Shown.mem f) S.ff.foll
    have e2 : (x k).2 - v = X - ((rk (palette col) (c k) : ℝ) + 1 / 2) := h _ (SevenLastBadInside.Shown.mem k) k1.foll
    have k3 : (x k).2 = H ∨ (x k).2 = H - ((rk (palette col) (col k) : ℝ) + 1 / 2) := k2
    have h2 := S.place
    rw [cf] at e1; rw [ck] at e2; rw [row_val] at h2
    have := rank_ge col k
    rcases k3 with k3 | k3 <;> linarith

end Slid

/-- **Two followers that are not below their rows under `H` exclude a final phase with a level below `H`**: both would call across, both as the closest one. -/
theorem not_below (h : Team x col e) (ho : ¬ Odd n) (P : Pat col x V d Z) (f1 : Foll n (x k).1) (f2 : Foll n (x k').1) (vk : V k) (vk' : V k') (hne : k ≠ k') (r1 : rowOf col H k ≤ (x k).2)
    (r2 : rowOf col H k' ≤ (x k').2) : H ≤ Z := by
  by_contra lt
  have lt := not_le.1 lt
  have g1 : 0 < gap col x Z k := by unfold gap; rw [row_val] at r1 ⊢; linarith
  have g2 : 0 < gap col x Z k' := by unfold gap; rw [row_val] at r2 ⊢; linarith
  have hc := P.one k k' vk vk' f1 f2 g1.ne' g2.ne'
  obtain ⟨β, p, hp, -, t1, c1⟩ := P.call k vk f1 g1.ne'
  obtain ⟨β', p', hp', -, t2, c2⟩ := P.call k' vk' f2 g2.ne'
  have t1 : ¬ Own β (x k).1 := t1.elim (fun h => by linarith [h.1]) fun h => h.2
  have t2 : ¬ Own β' (x k').1 := t2.elim (fun h => by linarith [h.1]) fun h => h.2
  have c1 := c1 k' vk' f2 hc.symm
  have c2 := c2 k vk f1 hc
  by_cases hb : β = β'
  · subst hb
    exact hne (h.foll_inj f1 f2 (dist_one ho hp.1 (h.onCol f1) (h.onCol f2) (le_antisymm c1 c2)))
  · have o : Own β' (x k).1 := by_contra fun o => hb (not_own_one hp.1 hp'.1 t1 o)
    exact absurd (own_closer hp'.1 (h.onCol f1) o t2) (not_lt.2 c2)

/-- **Three followers cannot all be below their rows in a final phase**: each would call the leader of its half, and two of them have one half. -/
theorem not_three (h : Team x col e) (ho : ¬ Odd n) (P : Pat col x V d Z) {k₁ k₂ k₃ : Fin n} (n1 : k₁ ≠ k₂) (n2 : k₁ ≠ k₃) (n3 : k₂ ≠ k₃)
    (h1 : Foll n (x k₁).1 ∧ V k₁ ∧ gap col x Z k₁ < 0) (h2 : Foll n (x k₂).1 ∧ V k₂ ∧ gap col x Z k₂ < 0) (h3 : Foll n (x k₃).1 ∧ V k₃ ∧ gap col x Z k₃ < 0) : False := by
  have key : ∀ k, (Foll n (x k).1 ∧ V k ∧ gap col x Z k < 0) → ∃ β, Base n β ∧ ∀ k', (Foll n (x k').1 ∧ V k' ∧ gap col x Z k' < 0) → |(x k).1 - β| ≤ |(x k').1 - β| := fun k ⟨f1, vk, g1⟩ => by
    obtain ⟨β, p, hp, -, -, c1⟩ := P.call k vk f1 g1.ne
    exact ⟨β, hp.1, fun k' ⟨f2, vk', g2⟩ => c1 k' vk' f2 (P.one k' k vk' vk f2 f1 g2.ne g1.ne)⟩
  have two : ∀ {k k' β}, Foll n (x k).1 → Foll n (x k').1 → k ≠ k' → Base n β → |(x k).1 - β| ≤ |(x k').1 - β| → |(x k').1 - β| ≤ |(x k).1 - β| → False :=
    fun {k k' β} f1 f2 hne hb c1 c2 => hne (h.foll_inj f1 f2 (dist_one ho hb (h.onCol f1) (h.onCol f2) (le_antisymm c1 c2)))
  obtain ⟨β₁, l1, o1⟩ := key k₁ h1
  obtain ⟨β₂, l2, o2⟩ := key k₂ h2
  obtain ⟨β₃, l3, o3⟩ := key k₃ h3
  have d1 : β₁ ≠ β₂ := by rintro rfl; exact two h1.1 h2.1 n1 l1 (o1 _ h2) (o2 _ h1)
  have d2 : β₁ ≠ β₃ := by rintro rfl; exact two h1.1 h3.1 n2 l1 (o1 _ h3) (o3 _ h1)
  have d3 : β₂ ≠ β₃ := by rintro rfl; exact two h2.1 h3.1 n3 l2 (o2 _ h3) (o3 _ h2)
  exact (SevenColumnReturns.two_bases ho l1 l2 d1.symm l3).elim (fun h => d2 h.symm) fun h => d3 h.symm

namespace Slid

variable (S : Slid col e x y b b' l l' f F M H)

include S

/-- **A final phase that shows all followers right** is read under `H`, and `l` has the colour of `f` in it. -/
theorem final (h : Team x col e) (ho : ¬ Odd n) (hF : InFinal n (palette col) (Shown x c v) X) (hc : ∀ j, Foll n (x j).1 → c j = col j) : X + v = H ∧ c l = col f := by
  have P : Pat col x (fun j => Foll n (x j).1) c (X + v) := pat_of_final hF hc
  have top := S.top_of P S.ff.foll
  have mk := fun k hk => (S.mark k hk).2.1.foll
  obtain ⟨k₁, h1, k₂, h2, n1⟩ := S.pair
  have le := not_below h ho P (mk _ h1) (mk _ h2) (mk _ h1) (mk _ h2) n1 (S.mark_up h1) (S.mark_up h2)
  refine ⟨le_antisymm ?_ le, S.calls h P S.ff.foll le⟩
  by_contra lt
  have lt := not_le.1 lt
  have g := fun k hk => (S.rows P (by linarith) hk (mk k hk)).2
  exact not_three h ho P n1 (S.mark_ne h1) (S.mark_ne h2) ⟨mk _ h1, mk _ h1, by rw [g _ h1]; linarith⟩ ⟨mk _ h2, mk _ h2, by rw [g _ h2]; linarith⟩
    ⟨S.ff.foll, S.ff.foll, by have := S.place; unfold gap; rw [row_val] at this ⊢; linarith⟩

/-- **The other leader never has a good view.** -/
theorem blind (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hL : ¬ Level x H) : ¬ Snd col x l' := by
  intro hS
  obtain ⟨c, hc, X, hI | hF⟩ := snd_shown hS
  · exact S.no_service h ho hκ hL (fun j hj => hc j fun e' => h.not_foll S.ld' (e' ▸ hj)) hI
  · have h1 := (S.final h ho hF fun j hj => hc j fun e' => h.not_foll S.ld' (e' ▸ hj)).2
    rw [hc l (S.l_ne h)] at h1
    exact S.lead h1

/-- **A good view of the leader `l`** is a final phase under `H`; `l` is on its base column, and it stays there, not above `H`. -/
theorem good (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hL : ¬ Level x H) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) (hT : Turn col x l ρ z) :
    (x l).1 = b ∧ z.1 = b ∧ z.2 ≤ H := by
  obtain ⟨a, ha, hin, X, hX⟩ := hS
  have eS : Shown x (fun j => if j = l then a else col j) 0 = seenBy col x l a := by unfold Shown; simp only [sub_zero]
  have hc : ∀ j, Foll n (x j).1 → (fun j => if j = l then a else col j) j = col j := fun j hj => by
    show (if j = l then a else col j) = col j
    exact ite_eq_right fun e' : j = l => h.not_foll S.ld (e' ▸ hj)
  rcases hX with hI | hF
  · exact absurd (by rw [eS]; exact hI) (S.no_service (v := 0) (X := X) h ho hκ hL hc)
  have hF' : InFinal n (palette col) (Shown x (fun j => if j = l then a else col j) 0) X := by rw [eS]; exact hF
  obtain ⟨k, hk, -⟩ := S.pair
  have mk := (S.mark k hk).2.1.foll
  obtain rfl : X = H := by linarith [(S.final h ho hF' hc).1]
  have hb := S.on_base hF' (hc f S.ff.foll) hk (hc k mk) S.ld
  have P : Pat col x (fun j => Foll n (x j).1) _ (X + 0) := pat_of_final hF' hc
  have g1 := (S.rows P (by linarith) hk mk).2
  obtain ⟨zt, γ, g0, g2, hz, -, hzt⟩ := SevenSeenOver.lead_go h ho S.ld hT (S.no_home hκ hL) hW
    (fun β p hp => (hin β hp.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)) hp.2).2) ha hF ⟨k, mk, by rw [add_zero] at g1; rw [g1]; ring⟩
  have le := S.lane.start.1
  have key : zt.1 = b ∧ zt.2 ≤ X := by
    rcases hzt with ⟨-, rfl⟩ | ⟨-, h1, ⟨f, -, -, h2⟩ | ⟨-, ⟨rfl, -⟩ | ⟨h2, -⟩⟩⟩
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨h1, by rw [h2]; linarith [rowOf_le col X f]⟩
    · exact ⟨h1, le⟩
    · exact ⟨h1, h2.le⟩
  refine ⟨hb, ?_, ?_⟩
  · rw [hz]; show (x l).1 + γ * (zt.1 - (x l).1) = b
    rw [hb, key.1]; ring
  · rw [hz]; exact SevenLastInside.mix_le g0 g2 le key.2

/-- **The level that a follower other than `f` reads is not below `H`.** -/
theorem level_ge (h : Team x col e) (ho : ¬ Odd n) (P : Pat col x (· ≠ i) col X) : H ≤ X := by
  by_cases hM : i ∈ M
  · rcases S.more i hM with ⟨k, k', n1, n2, n3, ⟨-, a1, a2, -⟩, -, b1, b2, -⟩ | hm
    · exact not_below h ho P a1.foll b1.foll n2 n3 n1 a2 b2
    · by_contra lt
      have lt := not_le.1 lt
      obtain ⟨k, hk, ki⟩ := S.other i
      have f1 := (S.mark k hk).2.1.foll
      have g1 : 0 < gap col x X k := by have := S.mark_up hk; unfold gap; rw [row_val] at this ⊢; linarith
      obtain ⟨β, p, hp, hd, t1, c1⟩ := P.call k ki f1 g1.ne'
      have t1 : ¬ Own β (x k).1 := t1.elim (fun h => by linarith [h.1]) fun h => h.2
      have key : ∀ d, d ≠ i → Inner n (x d).1 → Own β (x d).1 → col d = col p → False := fun d di fd od cd =>
        absurd (own_closer hp.1 (h.onCol fd.foll) od t1) (not_lt.2 (c1 d di fd.foll (cd.trans hd)))
      rcases (S.lane_of h ho hp).2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨d, d1, d2, d3, d4⟩ := hm.1; exact key d d1 d2 d3 d4
      · obtain ⟨d, d1, d2, d3, d4⟩ := hm.2; exact key d d1 d2 d3 d4
  · obtain ⟨k₁, h1, k₂, h2, n1⟩ := S.pair
    exact not_below h ho P (S.mark k₁ h1).2.1.foll (S.mark k₂ h2).2.1.foll (fun h => hM (h ▸ h1)) (fun h => hM (h ▸ h2)) n1 (S.mark_up h1) (S.mark_up h2)

/-- **Every follower but `f` stays**, also one with a wrong old target, as soon as it looks. -/
theorem still (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hL : ¬ Level x H) (hW : ¬ ∃ H, WaitX x H) (hi : Foll n (x i).1) (hif : i ≠ f) (hT : Turn col x i ρ z) : z = x i := by
  obtain ⟨k, hk, ki⟩ := S.other i
  have mk := (S.mark k hk).2.1.foll
  rcases SevenSeenService.foll_look h hW (S.no_home hκ hL) hi hT with h3 | home | ⟨β, p, hp, hob, Ξ, q, q1, q2, hs, -, -⟩
  · exact h3
  · rcases look_pat h ho hi hT home with h3 | ⟨a, X, -, P, -⟩
    · exact h3
    · exact absurd (S.calls h P hif.symm (S.level_ge h ho P)) S.lead
  rcases gate h hW (S.no_home hκ hL) hi hT with h3 | ⟨c, hc, ht, X, hI | hF⟩
  · exact h3
  · exfalso
    obtain ⟨p0, -⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h hi hob q1 q2 hs
    have hi' := S.high h ho hp p0
    have le : (x p).2 - (x i).2 ≤ X := reach_le h hc hp.1 (hI.2.2 β hp.1 _ (SevenLastBadInside.Shown.mem p) hp.2)
    linarith [(S.svc h ho hI (ht f hif.symm S.ff.foll) hk (ht k ki mk)).2]
  · exfalso
    obtain ⟨p0, -⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h hi hob q1 q2 hs
    rw [S.on_base hF (ht f hif.symm S.ff.foll) hk (ht k ki mk) hp, offs_base (S.lane_of h ho hp).1] at p0
    exact lt_irrefl _ p0

/-- **The follower `f` keeps its band** when it looks. -/
theorem falls (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hL : ¬ Level x H) (hW : ¬ ∃ H, WaitX x H) (idle : y f = x f) (hT : Turn col x f ρ z) :
    rowOf col H f - 3 / 2 < z.2 ∧ z.2 ≤ rowOf col H f - 1 / 2 := by
  have A : rowOf col H f - 3 / 2 < (y f).2 ∧ (y f).2 ≤ rowOf col H f - 1 / 2 := ⟨(S.deep f S.ff).2, S.aim⟩
  rw [idle] at A
  rcases SevenSeenService.foll_look h hW (S.no_home hκ hL) S.ff.foll hT with h3 | home | ⟨β, p, hp, hob, Ξ, q, q1, q2, hs, -, -, z1, z2⟩
  · rw [h3]; exact A
  · rcases look_pat h ho S.ff.foll hT home with h3 | ⟨a, X, ha, P, near, γ, s, g0, g1, hz, hs⟩
    · rw [h3]; exact A
    · obtain ⟨m1, m2⟩ := abs_le.1 near
      obtain ⟨s1, s2⟩ := abs_le.1 hs
      have er : row X (rk (palette col) a) = X - ((rk (palette col) a : ℝ) + 1 / 2) := rfl
      have ra := two_ranks hκ ha
      have rf := two_ranks hκ (mem_palette col f)
      rw [row_val] at A ⊢
      rw [er] at m1 m2 hz
      have top : X < H + 5 / 4 := by rcases ra with ra | ra <;> rcases rf with rf | rf <;> rw [ra] at m1 <;> rw [rf] at A <;> linarith [A.2]
      obtain ⟨k₁, h1, k₂, h2, n1⟩ := S.pair
      have ge : H ≤ X := not_below h ho P (S.mark k₁ h1).2.1.foll (S.mark k₂ h2).2.1.foll (S.mark_ne h1) (S.mark_ne h2) n1 (S.mark_up h1) (S.mark_up h2)
      have le : X ≤ H + 1 / 4 := by
        have h3 := (abs_le.1 (P.near k₁ (S.mark_ne h1) (S.mark k₁ h1).2.1.foll)).1
        rw [(S.rows P top h1 (S.mark_ne h1)).2] at h3; linarith
      obtain ⟨A1, A2⟩ := A
      rcases ra with ra | ra <;> rcases rf with rf | rf <;> rw [ra] at m1 m2 hz <;> rw [rf] at A1 A2 ⊢
      · linarith
      · linarith
      · rw [hz]; exact ⟨mix_gt g0 g1 A1 (by linarith), SevenLastInside.mix_le g0 g1 A2 (by linarith)⟩
      · linarith
  · obtain ⟨p0, p1⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h S.ff.foll hob q1 q2 hs
    have hi := S.high h ho hp p0
    have q3 : (q : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ q2
    have z1 : Ξ - ((q : ℝ) + 1 / 2) ≤ z.2 := z1
    refine ⟨?_, z2.trans A.2⟩
    rw [row_val]
    linarith [rank_ge col f]

end Slid

/-! ## 3. What an orderly state gives for the followers outside `F` -/

/-- **Two marks outside `F`**: in an orderly state of `n ≥ |F| + 6` robots at least two followers that are not in `F` rest on `H` or on their rows. -/
theorem marks_two (h : Team x col e) (ho : ¬ Odd n) (hC : Service.InOrder col x y H) (hl : Leads x b l) (hl' : Leads x b' l') (ne : b ≠ b') (F : Finset (Fin n)) (few : F.card + 6 ≤ n) :
    ∃ M : Finset (Fin n), 2 ≤ M.card ∧ ∀ k ∈ M, k ∉ F ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k) := by
  obtain ⟨d, d', hd⟩ := rest_of_order h ho hC hl.1 hl'.1 ne l
  refine ⟨Finset.univ.filter fun k => k ∉ F ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k), ?_, fun k hk => (Finset.mem_filter.1 hk).2⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.filter fun k => k ∉ F ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k) := ⟨_, rfl⟩
  rw [← hM]
  have sub : (Finset.univ : Finset (Fin n)) ⊆ (M ∪ F) ∪ {l, l', d, d'} := by
    intro j _
    rw [Finset.mem_union, Finset.mem_union]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hj : Inner n (x j).1
    · rcases hd j hj.foll with h1 | h1 | h1
      · by_cases hf : j ∈ F
        · exact .inl (.inr hf)
        · exact .inl (.inl (by rw [hM]; exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hf, hj, h1⟩))
      · exact .inr (.inr (.inr (.inl h1)))
      · exact .inr (.inr (.inr (.inr h1)))
    · unfold Inner at hj
      push Not at hj
      obtain ⟨β, h1, h2⟩ := hj
      rcases SevenColumnReturns.two_bases ho hl.1 hl'.1 ne.symm h1 with rfl | rfl
      · exact .inr (.inl (h.lead_one ⟨h1, h2⟩ hl))
      · exact .inr (.inr (.inl (h.lead_one ⟨h1, h2⟩ hl')))
  have c1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have c2 := Finset.card_union_le M F
  rw [Finset.card_univ, Fintype.card_fin] at c1
  have c3 : ({l, l', d, d'} : Finset (Fin n)).card ≤ 4 := Finset.card_le_four
  omega

/-- **In an orderly state of `n ≥ |F| + 6` robots, for every robot `i`**: two other followers outside `F` are not below their rows, or in each half another follower has the colour of the leader.  For a follower below its row, place or target, calls the leader of its half in
a final phase, and there is one such caller in each half. -/
theorem more_of_order (h : Team x col e) (ho : ¬ Odd n) (hC : Service.InOrder col x y H) (hl : Leads x b l) (hl' : Leads x b' l') (ne : b ≠ b') (F : Finset (Fin n)) (few : F.card + 6 ≤ n) (i : Fin n) :
    (∃ k k', k ≠ k' ∧ k ≠ i ∧ k' ≠ i ∧ Up col x y F H k ∧ Up col x y F H k') ∨ Mates col x b b' l l' i := by
  obtain ⟨N, hN⟩ : ∃ N, N = Finset.univ.filter fun k => k ∉ F ∧ Inner n (x k).1 ∧ k ≠ i := ⟨_, rfl⟩
  have mem : ∀ k ∈ N, k ∉ F ∧ Inner n (x k).1 ∧ k ≠ i := fun k hk => by rw [hN] at hk; exact (Finset.mem_filter.1 hk).2
  have sub : (Finset.univ : Finset (Fin n)) ⊆ (N ∪ F) ∪ {l, l', i} := by
    intro j _
    rw [Finset.mem_union, Finset.mem_union]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hj : Inner n (x j).1
    · by_cases hf : j ∈ F
      · exact .inl (.inr hf)
      · by_cases hi : j = i
        · exact .inr (.inr (.inr hi))
        · exact .inl (.inl (by rw [hN]; exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hf, hj, hi⟩))
    · unfold Inner at hj
      push Not at hj
      obtain ⟨β, h1, h2⟩ := hj
      rcases SevenColumnReturns.two_bases ho hl.1 hl'.1 ne.symm h1 with rfl | rfl
      · exact .inr (.inl (h.lead_one ⟨h1, h2⟩ hl))
      · exact .inr (.inr (.inl (h.lead_one ⟨h1, h2⟩ hl')))
  have c0 : 2 < N.card := by
    have c1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have c2 := Finset.card_union_le N F
    rw [Finset.card_univ, Fintype.card_fin] at c1
    have c3 : ({l, l', i} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    omega
  have key : ∀ k ∈ N, Up col x y F H k ∨ ∃ β p, Leads x β p ∧ Caller col x β p k ∧ Own β (x k).1 := by
    intro k hk
    obtain ⟨k1, k2, -⟩ := mem k hk
    have hr := rowOf_le col H k
    rcases hC.1 with ⟨hS, -⟩ | hF
    · left
      rcases (hS.foll k k2.foll).2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2, -⟩
      · exact ⟨k1, k2, by linarith, by rw [h1]; linarith⟩
      · exact ⟨k1, k2, h2.ge, by rw [h1]; exact h2.ge⟩
      · exact ⟨k1, k2, h1.trans h2, h1⟩
    · rcases lt_or_ge (x k).2 (rowOf col H k) with a1 | a1
      · right
        have g1 : gap col x H k < 0 := by unfold gap; linarith
        obtain ⟨β, p, h1, h2, h3, -⟩ := hF.back k k2.foll g1.ne
        exact ⟨β, p, h1, h2, h3.elim (fun h => h.2) fun h => by linarith [h.1]⟩
      rcases lt_or_ge (y k).2 (rowOf col H k) with a2 | a2
      · right
        have g1 : gap col y H k < 0 := by unfold gap; linarith
        obtain ⟨β, p, h1, h2, h3, -⟩ := hF.out k k2.foll g1.ne
        exact ⟨β, p, h1, h2, h3.elim (fun h => h.2) fun h => by linarith [h.1]⟩
      · exact .inl ⟨k1, k2, a1, a2⟩
  have down : ∀ k ∈ N, ∀ k' ∈ N, k ≠ k' → (∃ β p, Leads x β p ∧ Caller col x β p k ∧ Own β (x k).1) → (∃ β p, Leads x β p ∧ Caller col x β p k' ∧ Own β (x k').1) →
      Mates col x b b' l l' i := by
    rintro k hk k' hk' hne ⟨β, p, h1, ⟨h2, h3, h4⟩, h5⟩ ⟨β', p', h1', ⟨h2', h3', h4'⟩, h5'⟩
    have hb : β ≠ β' := by
      rintro rfl
      obtain rfl := h.lead_one h1 h1'
      exact hne (h.foll_inj h2 h2' (dist_one ho h1.1 (h.onCol h2) (h.onCol h2') (le_antisymm (h4 k' h2' h3') (h4' k h2 h3))))
    obtain ⟨-, i1, i2⟩ := mem k hk
    obtain ⟨-, i1', i2'⟩ := mem k' hk'
    rcases SevenColumnReturns.two_bases ho hl.1 hl'.1 ne.symm h1.1 with rfl | rfl <;> rcases SevenColumnReturns.two_bases ho hl.1 hl'.1 ne.symm h1'.1 with rfl | rfl
    · exact absurd rfl hb
    · obtain rfl := h.lead_one h1 hl
      obtain rfl := h.lead_one h1' hl'
      exact ⟨⟨k, i2, i1, h5, h3⟩, k', i2', i1', h5', h3'⟩
    · obtain rfl := h.lead_one h1 hl'
      obtain rfl := h.lead_one h1' hl
      exact ⟨⟨k', i2', i1', h5', h3'⟩, k, i2, i1, h5, h3⟩
    · exact absurd rfl hb
  have up : ∀ k ∈ N, ∀ k' ∈ N, k ≠ k' → Up col x y F H k → Up col x y F H k' → ∃ k k', k ≠ k' ∧ k ≠ i ∧ k' ≠ i ∧ Up col x y F H k ∧ Up col x y F H k' :=
    fun k hk k' hk' hne u u' => ⟨k, k', hne, (mem k hk).2.2, (mem k' hk').2.2, u, u'⟩
  obtain ⟨k₁, h1, k₂, h2, k₃, h3, n1, n2, n3⟩ := Finset.two_lt_card.1 c0
  rcases key k₁ h1 with a1 | a1 <;> rcases key k₂ h2 with a2 | a2
  · exact .inl (up _ h1 _ h2 n1 a1 a2)
  · rcases key k₃ h3 with a3 | a3
    · exact .inl (up _ h1 _ h3 n2 a1 a3)
    · exact .inr (down _ h2 _ h3 n3 a2 a3)
  · rcases key k₃ h3 with a3 | a3
    · exact .inl (up _ h2 _ h3 n3 a2 a3)
    · exact .inr (down _ h1 _ h3 n2 a1 a3)
  · exact .inr (down _ h1 _ h2 n1 a1 a2)

end static

/-! ## 4. The class, and the first phase: no wrong follower has left -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f f' i : Fin w.1.n}
  {s t T T' T₁ N J : ℕ} {H B : ℝ} {M F : Finset (Fin w.1.n)}

/-- **A follower `f` with a wrong old target on its own row** under `H`: the target is at least `1/2` and less than `3/2` below the row, and the leader of the half of `f` has not its colour.  (`Stray` of 7962 without its last condition.) -/
structure Lone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop where
  ff : Fo r α c f
  row : (plc r α c t f).2 = rowOf w.1.col H f
  aim : rowOf w.1.col H f - 3 / 2 < (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col H f - 1 / 2
  side : (Own b (plc r α c 0 f).1 ∧ w.1.col l ≠ w.1.col f) ∨ (Own b' (plc r α c 0 f).1 ∧ w.1.col l' ≠ w.1.col f)

/-- **Wrong old targets on the followers' own rows, with at most `n - 6` of them**, a condition on one state: every robot of `F` is `Lone`; `F` has at least one robot; the places are those of a team (so no leader is outside); and with their places for the targets of the robots
of `F` the state is orderly under `H`. -/
structure Strayed (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) (H : ℝ) (t : ℕ) : Prop where
  some : F.Nonempty
  few : F.card + 6 ≤ w.1.n
  lone : ∀ f ∈ F, Lone r α c b b' l l' H t f
  tm : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (hold F (plc r α c t) (tgt r α c t)) H

/-- **Every robot of `F` has the second colour, or some follower outside `F` has its colour.** -/
def Kin (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (F : Finset (Fin w.1.n)) : Prop :=
  ∀ f ∈ F, (rk (palette w.1.col) (w.1.col f) : ℝ) = 2 ∨ ∃ g, g ∉ F ∧ Fo r α c g ∧ w.1.col g = w.1.col f

/-- **The first event at which a robot of `F` leaves**, or none: `Strayed` holds on with the same places of `F`, or the state is `Slid` for one of the two halves. -/
theorem Strayed.next (L : Strayed r α c e b b' l l' F H t) (D : Duo r α c e b b' l l') :
    (Strayed r α c e b b' l l' F H (t + 1) ∧ ∀ f ∈ F, plc r α c (t + 1) f = plc r α c t f) ∨
      ∃ f M, Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b b' l l' f F M H ∨ Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b' b l' l f F M H := by
  have hne : ∀ f ∈ F, tgt r α c t f ≠ plc r α c t f := fun f hf h => by
    have h1 := (L.lone f hf).aim.2; rw [h, (L.lone f hf).row] at h1; linarith
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have hi' : i ∉ F := fun h => hne i h idle
    have ef : ∀ f ∈ F, tgt r α c (t + 1) f = tgt r α c t f := fun f hf => tgt_keep D hi fun e' => hi' (e' ▸ hf)
    refine .inl ⟨⟨L.some, L.few, fun f hf => ?_, by rw [eP]; exact L.tm, ?_⟩, fun f _ => by rw [eP]⟩
    · have S := L.lone f hf
      exact ⟨S.ff, by rw [eP]; exact S.row, by rw [ef f hf]; exact S.aim, S.side⟩
    · have h1 := order_look L.tm L.order (i := i) (by rw [hold_out hi']; exact idle) hT
      have h2 : hold F (plc r α c t) (tgt r α c (t + 1)) = Function.update (hold F (plc r α c t) (tgt r α c t)) i (tgt r α c (t + 1) i) := by
        funext j
        by_cases hj : j = i
        · rw [hj, Function.update_self, hold_out hi']
        · rw [Function.update_of_ne hj]
          by_cases hf : j ∈ F
          · rw [hold_in hf, hold_in hf]
          · rw [hold_out hf, hold_out hf, tgt_keep D hi hj]
      rw [eP, h2]
      exact h1
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    obtain ⟨tm, or⟩ := Service.inOrder_stop L.tm L.order hγ
    obtain ⟨x, hx⟩ : ∃ x, x = fun j => partWay (plc r α c t j) (hold F (plc r α c t) (tgt r α c t) j) (γ j) := ⟨_, rfl⟩
    rw [← hx] at tm or
    have xF : ∀ f ∈ F, x f = plc r α c t f := fun f hf => by rw [hx]; simp only; rw [hold_in hf, mix_self]
    have xj : ∀ j, j ∉ F → x j = plc r α c (t + 1) j := fun j hj => by rw [hx, h1 j]; simp only; rw [hold_out hj]
    have yj : ∀ j, j ∉ F → hold F (plc r α c t) (tgt r α c t) j = tgt r α c (t + 1) j := fun j hj => by rw [hold_out hj, h2 j]
    by_cases hs : ∀ f ∈ F, plc r α c (t + 1) f = plc r α c t f
    · have ex : x = plc r α c (t + 1) := by
        funext j
        by_cases hj : j ∈ F
        · rw [xF j hj, hs j hj]
        · exact xj j hj
      rw [ex] at tm or
      have ey : hold F (plc r α c (t + 1)) (tgt r α c (t + 1)) = hold F (plc r α c t) (tgt r α c t) := by
        funext j
        by_cases hj : j ∈ F
        · rw [hold_in hj, hold_in hj, hs j hj]
        · rw [hold_out hj, hold_out hj, h2 j]
      refine .inl ⟨⟨L.some, L.few, fun f hf => ?_, tm, by rw [ey]; exact or⟩, hs⟩
      have S := L.lone f hf
      exact ⟨S.ff, by rw [hs f hf]; exact S.row, by rw [h2 f]; exact S.aim, S.side⟩
    · right
      push Not at hs
      obtain ⟨f, hf, hs⟩ := hs
      have S := L.lone f hf
      have fresh : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [h1 j]; rfl
      have xc : ∀ j, Inner w.1.n (x j).1 → (x j).1 = (plc r α c (t + 1) j).1 := fun j hj => by
        by_cases hm : j ∈ F
        · rw [xF j hm] at hj ⊢; exact (D.column (t + 1) hj).symm
        · rw [xj j hm]
      have key : ∀ {b₁ b₂ : ℝ} {l₁ l₂ : Fin w.1.n}, Duo r α c e b₁ b₂ l₁ l₂ → Own b₁ (plc r α c 0 f).1 → w.1.col l₁ ≠ w.1.col f →
          ∃ M, Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b₁ b₂ l₁ l₂ f F M H := by
        intro b₁ b₂ l₁ l₂ D' own lead
        have fl : ∀ {β p}, Leads (plc r α c (t + 1)) β p → p ∉ F := fun hp hm => D'.inner (t + 1) (L.lone _ hm).ff _ hp.1 hp.2
        have ll := D'.lead (t + 1)
        have ll' := D'.lead' (t + 1)
        have lx : Leads x b₁ l₁ := ⟨ll.1, by rw [xj l₁ (fl ll)]; exact ll.2⟩
        have lx' : Leads x b₂ l₂ := ⟨ll'.1, by rw [xj l₂ (fl ll')]; exact ll'.2⟩
        obtain ⟨M, m2, hM⟩ := marks_two tm D'.even or lx lx' D'.ne F L.few
        have la := kept_of_order tm or lx D'.b0
        have la' := kept_of_order tm or lx' D'.b0'
        rw [xj l₁ (fl ll), yj l₁ (fl ll)] at la
        rw [xj l₂ (fl ll'), yj l₂ (fl ll')] at la'
        have floor : ∀ j, j ∉ F → Inner w.1.n (plc r α c (t + 1) j).1 → rowOf w.1.col H j - 1 / 4 ≤ (plc r α c (t + 1) j).2 ∧ rowOf w.1.col H j - 1 / 4 ≤ (tgt r α c (t + 1) j).2 := fun j hj hin => by
          have := floor_of_order or (j := j) (by rw [xj j hj]; exact hin.foll)
          rwa [xj j hj, yj j hj] at this
        have g0 : 0 < γ f := lt_of_le_of_ne (hγ f).1 fun h0 => hs (by rw [h1 f, ← h0]; unfold partWay; simp)
        have up : ∀ k, Up w.1.col x (hold F (plc r α c t) (tgt r α c t)) F H k → Up w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) F H k := fun k ⟨k1, k2, k3, k4⟩ => by
          rw [xj k k1] at k2 k3; rw [yj k k1] at k4; exact ⟨k1, k2, k3, k4⟩
        refine ⟨M, ll, ll', D'.ne, D'.b0, D'.b0', D'.inner _ S.ff, hf, by rw [D'.column (t + 1) S.ff]; exact own, lead, m2, fun k hk => ?_, fun i _ => ?_, floor, fun j hin => ?_, ?_, by rw [h2 f]; exact S.aim.2, la, la'⟩
        · obtain ⟨k1, k2, k3, k4⟩ := hM k hk
          rw [xj k k1] at k2 k3 k4
          rw [yj k k1] at k3
          exact ⟨k1, k2, k3, k4⟩
        · rcases more_of_order tm D'.even or lx lx' D'.ne F L.few i with ⟨k, k', n1, n2, n3, u, u'⟩ | ⟨⟨d, d1, d2, d3, d4⟩, d', d1', d2', d3', d4'⟩
          · exact .inl ⟨k, k', n1, n2, n3, up k u, up k' u'⟩
          · have a1 := xc d d2
            have a2 := xc d' d2'
            rw [a1] at d2 d3; rw [a2] at d2' d3'
            exact .inr ⟨⟨d, d1, d2, d3, d4⟩, d', d1', d2', d3', d4'⟩
        · by_cases hj : j ∈ F
          · have Sj := L.lone j hj
            refine ⟨?_, by rw [h2 j]; exact Sj.aim.1⟩
            rw [fresh j]
            exact mix_gt (hγ j).1 (hγ j).2 (by rw [Sj.row]; linarith) Sj.aim.1
          · obtain ⟨a1, a2⟩ := floor j hj hin
            constructor <;> linarith
        · have a1 := S.aim.2
          rw [fresh f, S.row]
          nlinarith [mul_pos g0 (show 0 < rowOf w.1.col H f - (tgt r α c t f).2 by linarith)]
      rcases S.side with ⟨o, hc⟩ | ⟨o, hc⟩
      · obtain ⟨M, h⟩ := key D o hc
        exact ⟨f, M, .inl h⟩
      · obtain ⟨M, h⟩ := key D.symm o hc
        exact ⟨f, M, .inr h⟩

/-! ## 5. The second phase: the other leader has no good view any more -/

/-- **A bad look keeps the way of a leader in the disc** while some follower is `3/2` below `H` and there is no home line: it goes level and outwards. -/
theorem bad_kept (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (K : Kept e w.1.col b' H (plc r α c t l') (tgt r α c t l')) (hf : Inner w.1.n (plc r α c t f).1) (low : (plc r α c t f).2 < H - 3 / 2) :
    Kept e w.1.col b' H (plc r α c t l') (tgt r α c (t + 1) l') := by
  have D := O.duo
  obtain ⟨h1, h2⟩ := D.bad_mono hl ⟨hH, hS⟩
  have K := K.start
  rcases le_or_gt 0 (offs b' (plc r α c t l').1) with h3 | h3
  · exact kept_outside D.b0' h3 ((le_min (by norm_num) h3).trans h1) K.1 (h2.trans K.1)
  · have h4 := disc_high (D.lead' t).1 K h3
    obtain ⟨W, ⟨-, hW⟩, h5⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' (D.look hl).2.2 (by linarith) hH (O.no_wait ht) hS
    have h6 := hW f hf
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    rcases h5 with h5 | ⟨h5, h7, -⟩ | ⟨-, -, h5⟩
    · linarith
    · exact SevenLowWide.Kept.out (D.lead' t).1 D.b0' K h5 h7
    · linarith

/-- **One event from a `Slid` state** whose followers are not all level: the state stays `Slid` with the same marks, and the marks do not move. -/
theorem Slid.next (S : Slid w.1.col e (plc r α c t) (tgt r α c t) b b' l l' f F M H) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hκ : (palette w.1.col).card = 2) (hL : ¬ Level (plc r α c t) H) :
    Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b b' l l' f F M H ∧ ∀ k ∈ M, plc r α c (t + 1) k = plc r α c t k := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home hκ hL
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have team : offs b (plc r α c t l).1 ≤ 0 → offs b' (plc r α c t l').1 ≤ 0 → Team (plc r α c t) w.1.col e := SevenLastMono.team_in D
    have stay : ∀ j, j ≠ f → Inner w.1.n (plc r α c t j).1 → j = i → tgt r α c (t + 1) j = plc r α c t j := by
      rintro j hj hin rfl
      rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
      · exact SevenLastMono.out_stay O ht hin hT (D.lead t) z
      rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
      · exact SevenLastMono.out_stay O ht hin hT (D.lead' t) z'
      exact S.still (team z z') D.even hκ hL hW hin.foll hj hT
    have band : rowOf w.1.col H f - 3 / 2 < (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ rowOf w.1.col H f - 1 / 2 := by
      have A : rowOf w.1.col H f - 3 / 2 < (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col H f - 1 / 2 := ⟨(S.deep f S.ff).2, S.aim⟩
      by_cases h : f = i
      · subst h
        rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
        · rw [SevenLastMono.out_stay O ht S.ff hT (D.lead t) z, ← idle]; exact A
        rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
        · rw [SevenLastMono.out_stay O ht S.ff hT (D.lead' t) z', ← idle]; exact A
        exact S.falls (team z z') D.even hκ hL hW idle hT
      · rw [tgt_keep D hi h]; exact A
    have nf : ∀ {j}, j ∉ F → j ≠ f := fun hj h => hj (h ▸ S.fF)
    have up : ∀ k, Up w.1.col (plc r α c t) (tgt r α c t) F H k → Up w.1.col (plc r α c t) (tgt r α c (t + 1)) F H k := fun k ⟨k1, k2, k3, k4⟩ => by
      refine ⟨k1, k2, k3, ?_⟩
      by_cases h : k = i
      · rw [stay k (nf k1) k2 h]; exact k3
      · rw [tgt_keep D hi h]; exact k4
    rw [eP]
    refine ⟨⟨S.ld, S.ld', S.ne, S.b0, S.b0', S.ff, S.fF, S.own, S.lead, S.two, fun k hk => ?_, fun j hj => ?_, fun j hj hin => ⟨(S.floor j hj hin).1, ?_⟩, fun j hin => ⟨(S.deep j hin).1, ?_⟩, S.place, band.2, ?_, ?_⟩, fun _ _ => rfl⟩
    · obtain ⟨k1, k2, k3, k4⟩ := S.mark k hk
      refine ⟨k1, k2, ?_, k4⟩
      by_cases h : k = i
      · exact stay k (nf k1) k2 h
      · rw [tgt_keep D hi h]; exact k3
    · exact (S.more j hj).imp (fun ⟨k, k', n1, n2, n3, u, u'⟩ => ⟨k, k', n1, n2, n3, up k u, up k' u'⟩) id
    · by_cases h : j = i
      · rw [stay j (nf hj) hin h]; exact (S.floor j hj hin).1
      · rw [tgt_keep D hi h]; exact (S.floor j hj hin).2
    · by_cases hj : j = f
      · rw [hj]; exact band.1
      by_cases h : j = i
      · rw [stay j hj hin h]; exact (S.deep j hin).1
      · rw [tgt_keep D hi h]; exact (S.deep j hin).2
    · by_cases h : l = i
      · subst h
        by_cases hS : Snd w.1.col (plc r α c t) l
        · have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l hS
          have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l hS
          obtain ⟨h1, h2, h3⟩ := S.good (team z z') D.even hκ hL hW hS hT
          exact kept_outside D.b0 (by rw [h1]; exact (offs_base D.b0).ge) (by rw [h2]; exact (offs_base D.b0).ge) S.lane.start.1 h3
        · exact bad_kept O.symm ht hi hH hS S.lane S.ff S.low
      · rw [tgt_keep D hi h]; exact S.lane
    · by_cases h : l' = i
      · subst h
        refine bad_kept O ht hi hH (fun hS => ?_) S.lane' S.ff S.low
        have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l' hS
        have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l' hS
        exact S.blind (team z z') D.even hκ hL hS
      · rw [tgt_keep D hi h]; exact S.lane'
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    have mk : ∀ k ∈ M, plc r α c (t + 1) k = plc r α c t k := fun k hk => by rw [h1 k, (S.mark k hk).2.2.1, mix_self]
    have h2' : tgt r α c (t + 1) = tgt r α c t := funext h2
    have fresh : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [h1 j]; rfl
    have up : ∀ k, Up w.1.col (plc r α c t) (tgt r α c t) F H k → Up w.1.col (plc r α c (t + 1)) (tgt r α c t) F H k := fun k ⟨k1, k2, k3, k4⟩ =>
      ⟨k1, D.inner _ k2, by rw [fresh k]; exact mix_ge (hγ k).1 (hγ k).2 k3 k4, k4⟩
    rw [h2']
    refine ⟨⟨D.lead _, D.lead' _, S.ne, S.b0, S.b0', D.inner _ S.ff, S.fF, by rw [D.column (t + 1) S.ff]; exact S.own, S.lead, S.two, fun k hk => ?_, fun j hj => ?_, fun j hj hin => ?_, fun j hin => ?_, ?_, S.aim, ?_, ?_⟩, mk⟩
    · rw [mk k hk]; exact S.mark k hk
    · rcases S.more j hj with ⟨k, k', n1, n2, n3, u, u'⟩ | ⟨⟨d, d1, d2, d3, d4⟩, d', d1', d2', d3', d4'⟩
      · exact .inl ⟨k, k', n1, n2, n3, up k u, up k' u'⟩
      · exact .inr ⟨⟨d, d1, D.inner _ d2, by rw [D.column (t + 1) d2]; exact d3, d4⟩, d', d1', D.inner _ d2', by rw [D.column (t + 1) d2']; exact d3', d4'⟩
    · have A := S.floor j hj (D.inner t hin)
      refine ⟨?_, A.2⟩
      rw [fresh j]; exact mix_ge (hγ j).1 (hγ j).2 A.1 A.2
    · have A := S.deep j (D.inner t hin)
      refine ⟨?_, A.2⟩
      rw [fresh j]; exact mix_gt (hγ j).1 (hγ j).2 A.1 A.2
    · have A := S.place
      have A' := S.aim
      rw [fresh f]
      exact (SevenLastInside.mix_le (hγ f).1 (hγ f).2 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt A (by linarith))
    · rw [h1 l]; exact S.lane.move (hγ l).1 (hγ l).2
    · rw [h1 l']; exact S.lane'.move (hγ l').1 (hγ l').2

/-- **From a `Slid` state the leader `l'` is dark** as long as the followers are never all level: no good view, no home line, and a mark rests. -/
theorem Slid.dark (S : Slid w.1.col e (plc r α c s) (tgt r α c s) b b' l l' f F M H) (O : Opn r α c e b b' l l' T) (hκ : (palette w.1.col).card = 2) {k : Fin w.1.n} (hk : k ∈ M)
    (hL : ∀ τ, s ≤ τ → τ ≤ T → Slid w.1.col e (plc r α c τ) (tgt r α c τ) b b' l l' f F M H → ¬ Level (plc r α c τ) H) : Dark r α c l' (H - 4) (plc r α c s k).2 k s T := by
  have D := O.duo
  have key : ∀ τ, s ≤ τ → τ ≤ T → Slid w.1.col e (plc r α c τ) (tgt r α c τ) b b' l l' f F M H ∧ plc r α c τ k = plc r α c s k := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, rfl⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨S', h1⟩ := ih (by omega)
      obtain ⟨S'', h2⟩ := S'.next O (by omega) hκ (hL τ hτ (by omega) S')
      exact ⟨S'', (h2 k hk).trans h1⟩
  refine ⟨fun τ h1 h2 => (key τ h1 h2).1.no_home hκ (hL τ h1 h2 (key τ h1 h2).1), fun τ h1 h2 hS => ?_, fun τ h1 h2 i hi => ?_, fun τ h1 h2 => ?_⟩
  · have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead τ) z D.b0 l' hS
    have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' τ) z D.b0' l' hS
    exact (key τ h1 h2).1.blind (SevenLastMono.team_in D z z') D.even hκ (hL τ h1 h2 (key τ h1 h2).1) hS
  · have h3 := ((key τ h1 h2).1.deep i hi).1
    rw [row_val] at h3
    rcases two_ranks hκ (mem_palette w.1.col i) with h4 | h4 <;> rw [h4] at h3 <;> linarith
  · obtain ⟨S', h3⟩ := key τ h1 h2
    exact ⟨by rw [h3], by rw [(S'.mark k hk).2.2.1, h3]⟩

/-- **From a `Slid` state the start is over in time**, if the followers are never all level. -/
theorem Slid.ends (S : Slid w.1.col e (plc r α c s) (tgt r α c s) b b' l l' f F M H) (O : Opn r α c e b b' l l' T) (hκ : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (darkEpochs J N) s T)
    (hL : ∀ τ, s ≤ τ → τ ≤ T → Slid w.1.col e (plc r α c τ) (tgt r α c τ) b b' l l' f F M H → ¬ Level (plc r α c τ) H) : False := by
  have D := O.duo
  obtain ⟨k, hk, -⟩ := S.pair
  obtain ⟨u', hu, h3⟩ := dark_over (F := H - 4) D O.frame hB hN hJ (D.inner 0 (S.mark k hk).2.1) (S.dark O hκ hk hL) (by
    rw [hκ]
    have h5 := S.lane'.start.1
    have h7 := (kept_end S.lane').1
    have h6 := hB.1
    push_cast
    constructor <;> linarith) hE
  exact O.opn u' hu h3

/-! ## 6. The class is over in time -/

/-- **The exceptional state**, a condition on one state: all followers are level at `H - 5/2`, some robot of `F` has the first colour, and all followers outside `F` have the second. -/
def Flat (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (F : Finset (Fin w.1.n)) (H : ℝ) (t : ℕ) : Prop :=
  (∀ j, Fo r α c j → (plc r α c t j).2 = H - 5 / 2) ∧ (∃ f ∈ F, (rk (palette w.1.col) (w.1.col f) : ℝ) = 1) ∧ ∀ g, g ∉ F → Fo r α c g → (rk (palette w.1.col) (w.1.col g) : ℝ) = 2

/-- **A state with wrong old targets on the followers' own rows**, two colours, even `n ≥ |F| + 6`: over in time, or `Flat` is reached. -/
theorem over_or_flat (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (L : Strayed r α c e b b' l l' F H s) (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : (∃ u ≤ T, Over r α c u) ∨ ∃ u, s ≤ u ∧ u ≤ T ∧ Flat r α c F H u := by
  by_contra hO
  push Not at hO
  obtain ⟨hO, hZ⟩ := hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have flat : ∀ τ, s ≤ τ → τ ≤ T → ∀ {b₁ b₂ : ℝ} {l₁ l₂ f : Fin w.1.n} {M : Finset (Fin w.1.n)}, Slid w.1.col e (plc r α c τ) (tgt r α c τ) b₁ b₂ l₁ l₂ f F M H → ¬ Level (plc r α c τ) H :=
    fun τ h1 h2 _ _ _ _ f _ S hL => by
      obtain ⟨a1, a2⟩ := S.level_ranks hκ hL
      exact hZ τ h1 h2 ⟨fun j hj => hL j (D.inner τ hj), ⟨f, S.fF, a1⟩, fun g g1 g2 => a2 g g1 (D.inner τ g2)⟩
  unfold halfWrongEpochs at hE
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ u := h1
  have h2 := epochs_le E₂
  obtain ⟨f₀, hf₀⟩ := L.some
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E f₀
  have key : ∀ τ, s ≤ τ → τ ≤ T → (Strayed r α c e b b' l l' F H τ ∧ ∀ f ∈ F, plc r α c τ f = plc r α c s f) ∨
      ∃ f M, Slid w.1.col e (plc r α c τ) (tgt r α c τ) b b' l l' f F M H ∨ Slid w.1.col e (plc r α c τ) (tgt r α c τ) b' b l' l f F M H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl ⟨L, fun _ _ => rfl⟩
    | succ τ hτ ih =>
      intro h
      rcases ih (by omega) with ⟨L', h3⟩ | ⟨f, M, S | S⟩
      · exact (L'.next D).imp (fun h => ⟨h.1, fun f hf => (h.2 f hf).trans (h3 f hf)⟩) id
      · exact .inr ⟨f, M, .inl (S.next O (by omega) hκ (flat τ hτ (by omega) S)).1⟩
      · exact .inr ⟨f, M, .inr (S.next O.symm (by omega) hκ (flat τ hτ (by omega) S)).1⟩
  rcases key v v1 (by omega) with ⟨-, h3⟩ | ⟨f, M, S | S⟩
  · have h4 := (L.lone f₀ hf₀).aim.2
    rw [← v4, h3 f₀ hf₀, (L.lone f₀ hf₀).row] at h4
    linarith
  · exact S.ends O hκ hB hN hJ (epochs_earlier (by omega) E₂) fun τ h3 h4 S' => flat τ (by omega) h4 S'
  · exact S.ends O.symm hκ hB.symm hN hJ (epochs_earlier (by omega) E₂) fun τ h3 h4 S' => flat τ (by omega) h4 S'

/-- **With `Kin` the start is over in time**, two colours, any even `n ≥ |F| + 6`. -/
theorem over_of_strayed (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (L : Strayed r α c e b b' l l' F H s) (K : Kin r α c F) (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  refine (over_or_flat D hκ hF hB hN hJ L hE).resolve_right ?_
  rintro ⟨u, -, -, -, ⟨f, f1, f2⟩, h3⟩
  rcases K f f1 with h4 | ⟨g, g1, g2, g3⟩
  · rw [h4] at f2; norm_num at f2
  · have h4 := h3 g g1 g2
    rw [g3, f2] at h4; norm_num at h4

/-- **`HalfAway` with only the robots of `F` under way** gives `Strayed`, if each of them is `Lone`. -/
theorem strayed_of_rest (h : HalfAway r α c b b' l l' H t) (D : Duo r α c e b b' l l') (some : F.Nonempty) (few : F.card + 6 ≤ w.1.n) (lone : ∀ f ∈ F, Lone r α c b b' l l' H t f)
    (rest : ∀ j, j ∉ F → tgt r α c t j = plc r α c t j) : Strayed r α c e b b' l l' F H t := by
  obtain ⟨tm, od⟩ := away_ord h D
  have ey : hold F (plc r α c t) (tgt r α c t) = plc r α c t := by
    funext j
    by_cases hj : j ∈ F
    · exact hold_in hj
    · rw [hold_out hj, rest j hj]
  exact ⟨some, few, lone, tm, by rw [ey]; exact ⟨.inl ⟨h.serve, od⟩, SevenSeenService.serve_notLow tm h.serve⟩⟩

theorem Lone.of_stray (h : Stray r α c b b' l l' F H t f) : Lone r α c b b' l l' H t f := ⟨h.ff, h.row, h.aim, h.side⟩

/-- **Exactly two wrong targets**, `n ≥ 8`: the state is `Strayed` for the two. -/
theorem strayed_of_two (h : HalfAway r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h1 : Lone r α c b b' l l' H t f) (h2 : Lone r α c b b' l l' H t f')
    (rest : ∀ j, j ≠ f → j ≠ f' → tgt r α c t j = plc r α c t j) : Strayed r α c e b b' l l' {f, f'} H t := by
  refine strayed_of_rest (F := {f, f'}) h D ⟨f, Finset.mem_insert_self _ _⟩ ?_ (fun j hj => ?_) fun j hj => ?_
  · have : ({f, f'} : Finset (Fin w.1.n)).card ≤ 2 := Finset.card_le_two
    omega
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1
    · rw [Finset.mem_singleton.1 hj]; exact h2
  · exact rest j (fun e' => hj (Finset.mem_insert.2 (.inl e'))) fun e' => hj (Finset.mem_insert.2 (.inr (Finset.mem_singleton.2 e')))

/-- **Exactly two wrong old targets**, each of a follower on its own row: over in time for every even `n ≥ 8`. -/
theorem over_of_two (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfAway r α c b b' l l' H s) (h1 : Stray r α c b b' l l' {f, f'} H s f) (h2 : Stray r α c b b' l l' {f, f'} H s f') (rest : ∀ j, j ≠ f → j ≠ f' → tgt r α c s j = plc r α c s j)
    (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  refine over_of_strayed D hκ hF hB hN hJ (strayed_of_two h D n8 (.of_stray h1) (.of_stray h2) rest) (fun j hj => ?_) hE
  rcases Finset.mem_insert.1 hj with rfl | hj
  · exact h1.kin
  · rw [Finset.mem_singleton.1 hj]; exact h2.kin

/-- **Exactly two wrong old targets on the followers' own rows, whatever their colours**, even `n ≥ 8`: over in time, or `Flat` is reached. -/
theorem over_or_flat_two (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfAway r α c b b' l l' H s) (h1 : Lone r α c b b' l l' H s f) (h2 : Lone r α c b b' l l' H s f') (rest : ∀ j, j ≠ f → j ≠ f' → tgt r α c s j = plc r α c s j)
    (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : (∃ u ≤ T, Over r α c u) ∨ ∃ u, s ≤ u ∧ u ≤ T ∧ Flat r α c {f, f'} H u :=
  over_or_flat D hκ hF hB hN hJ (strayed_of_two h D n8 h1 h2 rest) hE

/-! ## 7. A smaller residual -/

/-- `ManyWrong` of 7962 is `Strayed` with `Kin`. -/
theorem strayed_of_many (L : ManyWrong r α c e b b' l l' F H t) : Strayed r α c e b b' l l' F H t ∧ Kin r α c F :=
  ⟨⟨L.some, by have := L.few; omega, fun f hf => .of_stray (L.stray f hf), L.tm, L.order⟩, fun f hf => (L.stray f hf).kin⟩

/-- **What is left of `HalfWrong`**: no set `F` makes the state `Strayed` with `Kin`.  A condition on one state. -/
structure EightRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  wrong : HalfWrong r α c b b' l l' H t
  none : ¬ ∃ F, Strayed r α c e b b' l l' F H t ∧ Kin r α c F

/-- **`EightRest` is contained in `HalfWrongRest`.** -/
theorem EightRest.old (h : EightRest r α c e b b' l l' H t) : HalfWrongRest r α c e b b' l l' H t :=
  ⟨h.wrong, fun ⟨F, L⟩ => h.none ⟨F, strayed_of_many L⟩⟩

/-- **What `EightRest` takes out of `HalfWrongRest` is over in time**, two colours. -/
theorem over_or_eight (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfWrong r α c b b' l l' H t) (hE : r.EpochsBetween (halfWrongEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ EightRest r α c e b b' l l' H t := by
  by_cases h1 : ∃ F, Strayed r α c e b b' l l' F H t ∧ Kin r α c F
  · obtain ⟨F, L, K⟩ := h1
    exact .inl (over_of_strayed D hκ hF hB hN hJ L K hE)
  · exact .inr ⟨h, h1⟩

/-- `RestStep` with `EightRest` in place of `HalfWrongRest`. -/
def EightStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (EightRest r α c e b b' l l' H σ ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

theorem EightStep.restStep (h : EightStep r α c e b b' l l' s T) : RestStep r α c e b b' l l' s T := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp (fun h => h.old) id⟩

/-- **The residual of case B with both leaders home, two colours**: `HomeHalfWrong`, with `EightStep` for both leaders at every state up to `T₁`. -/
structure HomeEightRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeHalfWrong r α c b b' l l' t T₁ T
  rest : ∀ s ≤ T₁, EightStep r α c e b b' l l' s T ∧ EightStep r α c e b' b l' l s T

/-- **`HomeEightRest` is contained in `HomeHalfRest`.** -/
theorem HomeEightRest.homeHalfRest (h : HomeEightRest r α c e b b' l l' t T₁ T) : HomeHalfRest r α c e b b' l l' t T₁ T :=
  ⟨h.old, fun s hs => ⟨(h.rest s hs).1.restStep, (h.rest s hs).2.restStep⟩⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, two colours: over in time, or `HomeEightRest` for one of the leaders.  The hypotheses and the epochs are those of `SevenLastHomeOutHalfWrongLeft.over_or_homeHalfRest`. -/
theorem over_or_homeEightRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE₃ : r.EpochsBetween (halfWrongEpochs J N) T T') :
    (∃ v ≤ T', Over r α c v) ∨ HomeEightRest r α c e b b' l l' t T₁ T ∨ HomeEightRest r α c e b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T', Over r α c v
  · exact .inl hO
  have le := epochs_le hE₃
  have step : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {s : ℕ}, Duo r α c e b b' l l' → Low r α c B l l' → WrongStep r α c b b' l l' s T → EightStep r α c e b b' l l' s T := fun D hB h H S A => by
    obtain ⟨σ, h1, h2, h3⟩ := h H S A
    exact ⟨σ, h1, h2, h3.imp (fun h => (over_or_eight D hκ hF hB hN hJ h (epochs_earlier h1 hE₃)).resolve_left hO) id⟩
  rcases over_or_homeHalfWrong D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ with ⟨v, h1, h2⟩ | h | h
  · exact .inl ⟨v, h1.trans le, h2⟩
  · exact .inr (.inl ⟨h, fun s hs => ⟨step D hB (h.wrong s hs).1, step D.symm hB.symm (h.wrong s hs).2⟩⟩)
  · exact .inr (.inr ⟨h, fun s hs => ⟨step D.symm hB.symm (h.wrong s hs).1, step D hB (h.wrong s hs).2⟩⟩)

end time

end SevenLastHomeOutHalfWrongEight

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
