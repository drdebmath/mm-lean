module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadOne

@[expose] public section

/-!
# Even teams, `n ≥ 8`, two colours: leaders of different colours at a last step, one colour sinks

Hub task 7912, after 7896 (`SevenLastLeadOne.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: one case of `LeadHues` is closed in full, for both ranks; the rest of `LeadHues` is open.**

`SevenLastLeadOne.LeadHues` is a state at the first last step `t` after a rest at `s₀`: both leaders are on their base columns with their targets, a leader makes the last step from a final view of the level `X`, and the leaders have
different colours.

## Results

1. **The case `Parted` ends the start in time** (`Parted.ends`), two colours, every even `n ≥ 8`.  `Parted` for a colour `a`: every follower of the other colour is on its row under `X`, and every follower of the colour `a` is in `offRows`
   (a target more than `1/4` off its row).  At most `1 + darkEpochs J N` epochs after `t` the start is over.  It is not claimed that this case occurs, and not that it does not occur.
2. **Such a state is not over at `t`** (`Parted.not_over`), so the reduction takes out states that are not over already.
3. **The smaller residual** `LeadLoose`: `LeadHues` in which no colour is `Parted`, a condition on one state, and part of `LeadHues` (`LeadLoose.hues`).  Reductions `over_or_leadLoose`, `over_or_bareLoose`, `start_or_bareLoose`.

## Why

Let `l'` be the leader of the colour `a`, `b'` its base, `l` the other leader and `b` its base.  All followers of the colour `a` have targets more than `1/4` under their row (`Parted.deep`).

**`a` has rank `1`**, row `X - 3/2`; the other colour has row `X - 5/2`.
* The followers of rank `2` rest (`SevenLastLeadOne.One.quiet`), and `l'` is at `X - 3/2` or higher and rests (`lead_up`).  If its half has a follower of the colour `a`, this is `One.high`.  Else a final view leaves `l'` at `X - 3/2` or
  higher, or on the row `X - 5/2` with `l'` as the leader that looks and takes the other colour for its own; but then its look leads it nowhere, against the last step (`LeadStep`).  It rests by `no_dive_two`.
* The only leader of rank `2` is `l`, so only `g`, the follower of rank `2` closest to `b`, may ever leave its row, and by at most `1/4` (`Mix.foll`).  A follower `j` of rank `2` in the half of `l'` never moves.
* While `l'` is high, outside, or under `X - 5/2` (`SevenLastLeadOne.Away`), a good view of a leader is a final view of `X` (`Mix.good`).  Here one needs a third follower of rank `2`, or a follower `k` of the colour `a` not above its row (`Lay.pin`);
  if there is no third one, each half has a follower of the colour `a`, and the final view at `t` gives such a `k` (in `one_ends`).
* After one epoch `k` has reached its target under `X - 7/4`; a final view of `X` is then impossible, and `SevenLastAloneAfter.dark_over` applies to `l'` (`Dim.ends`).

**`a` has rank `2`**, row `X - 5/2`; the other colour has row `X - 3/2`.
* By `SevenLastLeadFew.Two.both`, `.data` and `.called` each half has exactly one follower of the colour `a`, both leaders are strictly between `X - 2` and `X - 3/2`, and all other followers rest.  The follower `m` of the colour `a` in the
  half of `l` is under its row, because the final view needs a call that brings `l` between the rows (in `two_ends`).
* From then on every follower that looks while both leaders are at home stays (`Duet.frozen`): two followers of rank `1` in the half of `l` show a level not under `X`; under such a level `m` calls the base `b`, but `l` has not its colour.
* For the same reason `l'` never has a good view (`Sunk.bright`): only `l` can, by taking the colour `a` for its own.  So `dark_over` applies to `l'` at once (`Sunk.ends`).

## Status table

*Flow* is `F : Flow` of `SevenLastHomeInside.lean`, one half from the rest `s₀` to `t`, in numbers.  *Scene* is `Z : SevenLastLeadThin.Scene`: the run is open up to `T`, `8 ≤ n`, two colours, both `Side`s from the rest `s₀` to `t ≤ T`,
leaders `Indoors`.  *Duo* is `D : Duo`: an admitted run, `n ≥ 5` even, a pair of bases with their leaders; *Open* is `O : Opn`: *Duo*, a frame at the start, and the start is not over up to `T`.  *Bounds*: `hF` (frame), `hH : Low`,
`hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `hJ : H + 8 κ + 10 ≤ J δ/α`, `κ` the number of colours; *Bounds-*: the same without `hF`.  *Two colours*: `card`.  *Stop*: `S : Stop`, `t` is the first last step after the rest at `s₀`.  *Team* is `tm : Team`
at `t`.  *At home*: the leaders are on their base columns at `t`; *Home*: with their targets.  *Final*: a leader has at `t` a final view of the level `X`, seeing itself in some colour of the palette.  *Sink*: `sink : AllSink`, no follower has its
target above its place.  *Hues*: `cl`, `cl'`: `l'` has the colour `a` and `l` has not.  *Present*: the colour of each leader occurs among the followers.  *Mix* is `M : Mix`: `a` has rank `1`, the others rank `2`, *Hues*, the followers `g`,
`j ≠ g` of rank `2` and `k` of the colour `a`, `g` closest to `b` and in its half, `j` in the half of `b'`.  *Duet* is `M : Duet`: `a` has rank `2`, the others rank `1`, *Hues*, the followers `m` of the colour `a` and `u ≠ v` of rank `1` in the
half of `b`.

| Statement | Hypotheses | Status |
|---|---|---|
| `no_dive_two` | *Flow*, `s₀ ≤ t`, `q` of the half, not the nearest one, on `L - 5/2`; `rν` (the nearest one has rank `2`), `M = 2`, `p0`, `p0'` (the leader is home with its target), `high : L - 3/2 ≤ v t` | PROVED, numbers |
| `lead_next` | *Duo*, `Lead` for `l'`, `hH` (no home line), `good` (a look of `l'` with a good view keeps it on its base column and not higher) | PROVED, one event |
| `Mix.gap1`, `.gap2`, `.same` | *Mix*; the colours are, or are not, `a` | PROVED |
| `Mix.lead2`, `.closer`, `.ownj`, `.owng`, `.pres` | *Mix*, *Duo*; `lead2`: a leader of another colour than `a`; `closer`: `i ≠ g` a follower of another colour than `a`; `pres`: a leader | PROVED |
| `Mix.notg` | *Mix*, *Duo*, *Team* | PROVED |
| `Mix.good` | *Mix*, *Duo*, *Team*, *At home*, `Lay`, a leader `p`, `high` (`l'` is not in `[X - 5/2, X - 3/2)`), `hS : Snd` for `p` | PROVED, one state |
| `Mix.look` | *Mix*, *Duo*, *Team*, *At home*, `Lay`, `hW` (no waiting line), *Final*, `hT : Turn` of this leader | PROVED, one look |
| `Mix.foll` | *Mix*, *Duo*, *Team*, *At home*, `Lay`, `i` a follower, `hT : Turn` of `i` | PROVED, one look |
| `Dim.no_home` | `Dim`, *Open*, *Mix*, `t ≤ T` | PROVED |
| `Dim.bright` | `Dim`, *Open*, *Mix*, a leader with a good view | PROVED |
| `Dim.next` | `Dim`, *Open*, *Mix*, `t ≤ T` | PROVED, one event |
| **`Dim.ends`** | `Dim` at `s`, *Open*, *Mix*, *Two colours*, *Bounds-*, `1 + darkEpochs J N` epochs from `s` to `T` | PROVED: the start cannot stay open |
| `row_below`; `rank_other` | none; `rank_other`: *Two colours*, `a` in the palette with rank `x`, `(x, y)` is `(1, 2)` or `(2, 1)` | PROVED |
| `Parted.deep` | `Parted`, *Team*, *Sink*, *Final* (for any colour), `i` a follower of the colour `a` | PROVED, one state |
| `Parted.place` | `Parted`, `i` a follower of another colour than `a` | PROVED |
| `Parted.toOne`, `Parted.toTwo` | `Parted`, *Two colours*, *Team*, *Sink*, *Final* (for any colour), `am`, `ra` (`a` is in the palette, with rank `1`, or `2`) | PROVED, one state |
| `no_homeX` | *At home* | PROVED |
| `lead_up` | *Scene*, `One`, *Hues*, `ra` (rank `1`), *Home*, `few` (at most two followers of the colour `a` in the half of `l'`), `St : LeadStep`, *Final* (for any colour), a follower of the colour `a` and one of another colour | PROVED, over time |
| **`one_ends`** | *Scene*, `One`, *Bounds-*, *Home*, *Hues*, `ra` (rank `1`), `few`, `St : LeadStep`, *Final*, `some` (a follower of the colour `a`), `hm`, `hm'` (each half has a follower of another colour), `1 + darkEpochs J N` epochs from `t` to `T` | PROVED: the start cannot stay open |
| `Duet.gap1`, `.gap2` | *Duet*; the colour of `i` is not, or is, `a` | PROVED |
| `Duet.half` | *Duo*, *Team*, `i` a follower, at time `0` in the half of `b` | PROVED |
| `Duet.frozen` | *Duet*, *Duo*, *Team*, *At home*, `Sunk`, `i` a follower, `hT : Turn` of `i` | PROVED, one look |
| `Sunk.no_home`; `Sunk.bright` | `Sunk`, *Duo*, *Duet*; `bright`: a leader with a good view | PROVED |
| `Sunk.next` | `Sunk`, *Open*, *Duet*, `t ≤ T` | PROVED, one event |
| **`Sunk.ends`** | `Sunk` at `s`, *Open*, *Duet*, *Two colours*, *Bounds-*, `darkEpochs J N` epochs from `s` to `T` | PROVED: the start cannot stay open |
| `two_floor` | *Scene*, `Two`, `g` of the half of `l'` and of the colour `a` | PROVED |
| `two_apart` | *Open*, `t ≤ T`, `Two`, *Stop*, *Home* | PROVED |
| **`two_ends`** | *Scene*, `Two`, *Bounds-*, *Sink*, `two : TwoPending`, `ap` (the conclusion of `two_apart`), *Home*, *Hues*, `ra` (rank `2`), `some`, *Final*, `1 + darkEpochs J N` epochs from `t` to `T` | PROVED: the start cannot stay open |
| `LeadLoose.hues`, `BareLoose.hues` | `LeadLoose`; `BareLoose` | PROVED: they are part of `LeadHues`, `BareHues` |
| `LeadLoose.cases` | `LeadLoose` | PROVED, one state |
| **`Parted.ends`** | *Scene*, `Parted`, *Bounds-*, *Sink*, `two : TwoPending`, `ap` (if `Two`, the conclusion of `two_apart`), *Home*, `St : LeadStep`, *Hues*, `some`, *Final*, `hm`, `hm'` (each half has a follower outside `offRows`), `twoEpochs J N` epochs from `t` to `T` | PROVED: the start cannot stay open |
| **`Parted.not_over`** | `Parted`, *Duo*, `6 ≤ n`, *Team*, *Sink*, *At home*, *Final* (for any colour), `i` a follower of the colour `a` | PROVED, one state |
| **`over_or_leadLoose`** | *Duo*, `8 ≤ n`, *Bounds*, *Two colours*, *Stop*, `two : TwoPending`, *Home*, `St : LeadStep`, `L : LeadHues`, *Present*, `twoEpochs` epochs from `t` to `T` | PROVED, over time; `LeadLoose` is OPEN |
| **`over_or_bareLoose`**, **`start_or_bareLoose`** | *Duo*, `8 ≤ n`, *Bounds*, *Two colours*; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); `looseEpochs` epochs | PROVED, over time; `BareLoose` is OPEN |
| `Mix`, `Lay`, `Dim`, `Parted`, `Duet`, `Sunk`, `LeadLoose`, `BareLoose`, `looseEpochs` | | DEFINED |

All of this is proof; no computer search was used.  `Mix`, `Dim` and their lemmas follow `Men` and `Fade` of `SevenLastLeadOne.lean`; `Parted.toOne` and `Parted.toTwo` follow its `one_of_few` and `SevenLastLeadFew.two_of_few`, which ask for more (`Few`).

**Not covered here.**

* **`LeadLoose`**, two colours, leaders of different colours: for each colour `a`, some follower of the other colour is off its row, or some follower of the colour `a` is not in `offRows` (`LeadLoose.cases`).  `LeadFew` leaves two kinds of
  such states, both open: every resting follower that is exactly on its row and outside `offRows` is `SevenLastPending.First`; or the followers outside `offRows` have only one colour, and some follower of this
  colour, in `offRows` or not, is off its row.  (That these two kinds are all is read off the definitions, not stated as a theorem.)
* Whether `LeadHues`, `Parted` or `LeadLoose` occurs at a first last step after a rest is not known.
* **`LeadBad` with three or more colours**, and **`WithinBad`** (kind (W), three or more colours): nothing new is proved.
* **`OutFar` and `InLess`** (in `HomeSmall`, part of `BareLoose`), as `SevenLastBareJoin.lean` leaves them.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* The numbers of epochs are sums, not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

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

namespace SevenLastLeadHues

open SevenSpan (plc tgt)
open SevenMixed (Duo Turn Snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink)
open SevenLooseHalt (inner_of ne_of one_colour)
open SevenHaltSix (lev_ne only_one)
open SevenLooseHalves (folls mem_folls)
open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastPending (Present)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side side_of)
open SevenLastManyLeader (Sent levels)
open SevenLastTrueLeft (home_down)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastLeadRest (stop_apart)
open SevenLastLeadBad (lead_spot)
open SevenLastLeadFew (Two twoEpochs)
open SevenLastLeadOne (One Away LeadHues BareHues huesEpochs)
open SevenOver (HomeX WaitX)
open SevenLastAloneAfter (Dark darkEpochs)
open SevenLastManyAfter (mix_up mix_dn mix_up' mix_dn')

/-! ## 1. A half without a leader's colour, in numbers -/

section numbers

open SevenLastHomeInside (Flow)
open SevenLastManyStates (sank)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν q : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ} {L : ℝ}

/-- **A leader at home at `L - 3/2` or higher rests**, if the nearest follower has rank `2` and another one, `q`, of rank `2` is on its row under `L`. -/
theorem no_dive_two (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (hq : q ∈ H) (qν : q ≠ ν) (rν : ρ ν = 5 / 2) (yq : y t q = L - 5 / 2) (hM : M = 2)
    (p0 : P t = 0) (p0' : P' t = 0) (high : L - 3 / 2 ≤ v t) : v' t = v t := by
  rcases SevenLastLeadOne.rest_or_dive F st p0 p0' with h | ⟨w₀, w1, w2, up, all, zero⟩
  · exact h
  exfalso
  have hy : ∀ q ∈ H, L - 9 / 4 ≤ y w₀ q := fun q hq => by linarith [all q (F.sub hq)]
  obtain ⟨x, x1, x2, hc, le⟩ := sank F hq w1 w2.le le_rfl (by linarith [hy q hq])
  obtain ⟨Y, k, c1, c2, e1, -, -, near, -, land⟩ := hc
  have k3 : (k : ℝ) ≤ 2 := by rw [hM] at c2; exact_mod_cast c2
  have x3 : x < w₀ := by
    by_contra h
    have := (F.sg.pos q hq k c1 c2).1
    rw [← e1, zero x (not_lt.1 h) x2.le] at this; exact lt_irrefl _ this
  have h1 := near ν F.mem (F.min q hq qν)
  have h2 := F.anti F.mem x1 x3.le w2.le
  linarith [hy ν F.mem]

end numbers

/-! ## 2. The colour of rank `1` sinks: one configuration -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q u v m m' ν ν' : Fin w.1.n} {s₀ s t T N J : ℕ} {H X : ℝ} {a : Fin w.1.m}

/-- The leader `l'` does not go in, off its base, or up in one look, if a good view does not lead it so. -/
theorem lead_next (D : Duo r α c e b b' l l') (L : SevenLastLeadOne.Lead r α c X b' l' t) (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (good : Snd w.1.col (plc r α c t) l' → Turn w.1.col (plc r α c t) l' (δ / α) (tgt r α c (t + 1) l') →
      (plc r α c t l').1 = b' ∧ (tgt r α c (t + 1) l').1 = b' ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2) : SevenLastLeadOne.Lead r α c X b' l' (t + 1) := by
  have out' : 0 ≤ offs b' (tgt r α c t l').1 := (le_min (by norm_num) L.out).trans L.aim
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0']
    have e4 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1, SevenOver.part_snd]
    refine ⟨by rw [e3]; exact mix_up b0 b1 L.out out', ?_, by rw [e2, e4]; exact mix_up b0 b1 L.down le_rfl, by rw [e4]; exact mix_dn b0 b1 L.top (L.down.trans L.top)⟩
    rw [e2, e3]
    rcases min_le_iff.1 L.aim with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (mix_dn b0 b1 h le_rfl)
  · have key : min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · obtain ⟨z0, z1, z2⟩ := good hS hT
        exact ⟨by rw [z1, z0]; exact min_le_right _ _, z2⟩
      · exact D.bad_mono hl ⟨hH, hS⟩
    exact ⟨by rw [e1]; exact L.out, by rw [e1]; exact key.1, by rw [e1]; exact key.2, by rw [e1]; exact L.top⟩

/-- **The team, if the colour `a` that sinks has rank `1`**: `l'` has the colour `a`, `l` has the colour of rank `2`; `g` is the follower of rank `2` closest to the base `b` of `l`, and in its half; `j` is one of
rank `2` in the half of `l'`; `k` has the colour `a`. -/
structure Mix (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (b b' : ℝ) (l l' g j k : Fin w.1.n) : Prop where
  ra : rk (palette w.1.col) a = 1
  rm : ∀ d ∈ palette w.1.col, d ≠ a → rk (palette w.1.col) d = 2
  cl : w.1.col l ≠ a
  cl' : w.1.col l' = a
  hg : Inner w.1.n (plc r α c 0 g).1 ∧ w.1.col g ≠ a
  hj : Inner w.1.n (plc r α c 0 j).1 ∧ w.1.col j ≠ a
  hk : Inner w.1.n (plc r α c 0 k).1 ∧ w.1.col k = a
  gj : j ≠ g
  og : Own b (plc r α c 0 g).1
  oj : Own b' (plc r α c 0 j).1
  near : ∀ i, Inner w.1.n (plc r α c 0 i).1 → w.1.col i ≠ a → i ≠ g → |(plc r α c 0 g).1 - b| < |(plc r α c 0 i).1 - b|

/-- **The places of the followers** under `X`: those of rank `2` are on their row, except perhaps `g`, which is at most `1/4` off; those of the colour `a` are at `X - 5/4` or lower; and there is a third follower of rank `2`, or
`k` is not above its row. -/
structure Lay (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (a : Fin w.1.m) (g j k : Fin w.1.n) (t : ℕ) : Prop where
  mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → i ≠ g → (plc r α c t i).2 = X - 5 / 2
  mg : X - 11 / 4 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ X - 9 / 4
  la : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → (plc r α c t i).2 ≤ X - 5 / 4
  pin : (∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ i ≠ g ∧ i ≠ j) ∨ (plc r α c t k).2 ≤ X - 3 / 2

namespace Mix

theorem gap1 (M : Mix r α c a b b' l l' g j k) {x : Fin w.1.n → ℝ × ℝ} (h : w.1.col i = a) : gap w.1.col x X i = (x i).2 + 3 / 2 - X := by
  rw [SevenLastFalls.gap_eq, h, M.ra]; push_cast; ring

theorem gap2 (M : Mix r α c a b b' l l' g j k) {x : Fin w.1.n → ℝ × ℝ} (h : w.1.col i ≠ a) : gap w.1.col x X i = (x i).2 + 5 / 2 - X := by
  rw [SevenLastFalls.gap_eq, M.rm _ (mem_palette _ _) h]; push_cast; ring

theorem same (M : Mix r α c a b b' l l' g j k) (h : w.1.col i ≠ a) (h' : w.1.col u ≠ a) : w.1.col i = w.1.col u :=
  rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ((M.rm _ (mem_palette _ _) h).trans (M.rm _ (mem_palette _ _) h').symm)

/-- `l` is the only leader of rank `2`. -/
theorem lead2 (M : Mix r α c a b b' l l' g j k) (D : Duo r α c e b b' l l') (h : Leads (plc r α c t) β q) (hc : w.1.col q ≠ a) : β = b := by
  rcases D.third h with ⟨h, -⟩ | ⟨-, h⟩
  · exact h
  · rw [h] at hc; exact absurd M.cl' hc

theorem closer (M : Mix r α c a b b' l l' g j k) (D : Duo r α c e b b' l l') (t : ℕ) (hi : Inner w.1.n (plc r α c t i).1) (hc : w.1.col i ≠ a) (h : i ≠ g) : |(plc r α c t g).1 - b| < |(plc r α c t i).1 - b| := by
  rw [D.column t M.hg.1, D.column t (D.inner 0 hi)]; exact M.near i (D.inner 0 hi) hc h

theorem ownj (M : Mix r α c a b b' l l' g j k) (D : Duo r α c e b b' l l') (t : ℕ) : Own b' (plc r α c t j).1 := by
  rw [D.column t M.hj.1]; exact M.oj

theorem owng (M : Mix r α c a b b' l l' g j k) (D : Duo r α c e b b' l l') (t : ℕ) : Own b (plc r α c t g).1 := by
  rw [D.column t M.hg.1]; exact M.og

theorem notg (M : Mix r α c a b b' l l' g j k) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) : ¬ Own b' (plc r α c t g).1 := fun h =>
  D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (D.inner t M.hg.1).foll) (M.owng D t) h)

/-- Each leader has its colour among the followers. -/
theorem pres (M : Mix r α c a b b' l l' g j k) (D : Duo r α c e b b' l l') (_ : Leads (plc r α c t) β q) : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col q := by
  by_cases hc : w.1.col q = a
  · exact ⟨k, (D.inner t M.hk.1).foll, M.hk.2.trans hc.symm⟩
  · exact ⟨g, (D.inner t M.hg.1).foll, M.same M.hg.2 hc⟩

/-- **A good view of a leader is a final view of `X`**, and no follower of the colour `a` is more than `1/4` under its row. -/
theorem good (M : Mix r α c a b b' l l' g j k) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (S : Lay r α c X a g j k t)
    (hp : Leads (plc r α c t) β p) (high : X - 3 / 2 ≤ (plc r α c t l').2 ∨ (plc r α c t l').2 < X - 5 / 2) (hS : Snd w.1.col (plc r α c t) p) :
    (∃ d ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → X - 7 / 4 ≤ (plc r α c t i).2 := by
  have hj := D.inner t M.hj.1
  have hg := D.inner t M.hg.1
  have hk := D.inner t M.hk.1
  have jy := S.mu j hj M.hj.2 M.gj
  suffices h : ∃ d ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X by
    refine ⟨h, fun i hi hc => ?_⟩
    obtain ⟨d, -, hI⟩ := h
    have h1 := final_near hI hi (ne_of tm hi.foll hp)
    rw [lev_gap, M.gap1 hc] at h1
    linarith [(abs_le.1 h1).1]
  obtain ⟨d, hd, -, Y, hI | hI⟩ := hS
  · have key : ∀ i, Foll w.1.n (plc r α c t i).1 → (plc r α c t i).2 = Y ∨ gap w.1.col (plc r α c t) Y i = 0 := fun i hi =>
      SevenLastMono.service_good tm hp hI hi fun β q hq _ => home β q hq
    have at_ : ∀ {γ q}, Leads (plc r α c t) γ q → plc r α c t q = (γ, Y) := fun hq => SevenLastMono.service_home tm hp hI hq (home _ _ hq)
    have hY : Y = X := by
      have h1 := key j hj.foll
      rw [M.gap2 M.hj.2, jy] at h1
      rw [at_ (D.lead' t)] at high
      have high : X - 3 / 2 ≤ Y ∨ Y < X - 5 / 2 := high
      rcases h1 with h1 | h1 <;> rcases high with h2 | h2 <;> linarith
    subst hY
    have g0 : ∀ i, Foll w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) Y i = 0 := fun i hi => (key i hi).resolve_left fun h => by
      have hi := inner_of tm hi
      by_cases hc : w.1.col i = a
      · linarith [S.la i hi hc]
      · by_cases hig : i = g
        · rw [hig] at h; linarith [S.mg.2]
        · linarith [S.mu i hi hc hig]
    refine ⟨d, hd, fun s hs hf => ?_, fun β' hβ' s hs hw => .inr (.inl ?_)⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
      have hf : Foll w.1.n (plc r α c t j).1 := hf
      have e0 : off (palette w.1.col) Y (plc r α c t j, if j = p then d else w.1.col j) = 0 := by
        rw [ite_eq_right (ne_of tm hf hp), ← g0 j hf]; unfold off gap rowOf row; ring
      rw [e0]
      exact ⟨by norm_num, fun h => absurd rfl h⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
      exact at_ ⟨hβ', hw⟩
  · have off : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → i ≠ g → gap w.1.col (plc r α c t) Y i ≠ 0 →
        (∀ k, k ≠ p → Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col i → |(plc r α c t i).1 - b'| ≤ |(plc r α c t k).1 - b'|) ∧
          ((SevenSeenInside.lev w.1.col (plc r α c t) i < Y ∧ Own b' (plc r α c t i).1) ∨ (Y < SevenSeenInside.lev w.1.col (plc r α c t) i ∧ ¬ Own b' (plc r α c t i).1)) := fun i hi hc hig h0 => by
      obtain ⟨β', q, hq, -, h2, h3⟩ := final_off hI hi (ne_of tm hi.foll hp) (lev_ne h0)
      have e1 : β' = b' := by
        rcases D.third hq with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h] at h2
          exact absurd (h2 g (ne_of tm hg.foll hp) hg (M.same M.hg.2 hc)) (not_le.2 (M.closer D t hi hc hig))
        · exact h
      rw [e1] at h2 h3
      exact ⟨h2, h3⟩
    have h0 : gap w.1.col (plc r α c t) Y j = 0 := by
      by_contra h0
      obtain ⟨c1, c2⟩ := off j hj M.hj.2 M.gj h0
      have lt : X < Y := by
        rcases c2 with ⟨h, -⟩ | ⟨-, h⟩
        · rw [← sub_neg, lev_gap, M.gap2 M.hj.2, jy] at h; linarith
        · exact absurd (M.ownj D t) h
      rcases S.pin with ⟨i, hi, hic, hig, hij⟩ | hky
      · have h1 : gap w.1.col (plc r α c t) Y i ≠ 0 := by
          rw [M.gap2 hic, S.mu i hi hic hig]; intro h; linarith
        obtain ⟨c3, -⟩ := off i hi hic hig h1
        exact hij (only_one tm D.even (D.lead' t).1 hi.foll hj.foll (c3 j (ne_of tm hj.foll hp) hj (M.same M.hj.2 hic)) (c1 i (ne_of tm hi.foll hp) hi (M.same hic M.hj.2)))
      · have h1 : gap w.1.col (plc r α c t) Y k ≠ 0 := by
          rw [M.gap1 M.hk.2]; intro h; linarith
        have h2 := one_colour tm hp hI hk.foll hj.foll (lev_ne h1) (lev_ne h0)
        exact M.hj.2 (h2.trans M.hk.2)
    have hY : Y = X := by
      rw [M.gap2 M.hj.2, jy] at h0; linarith
    exact ⟨d, hd, hY ▸ hI⟩

/-- **A look of a leader in a final view of `X`**, both leaders at home: it stays on its base column and does not go up; and `l'` does not come under `X - 3/2` from above, since `g` calls only `l`. -/
theorem look (M : Mix r α c a b b' l l' g j k) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (S : Lay r α c X a g j k t)
    (hW : ¬ ∃ H, WaitX (plc r α c t) H) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m} (hd : d ∈ palette w.1.col) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) {ρ : ℝ} {z : ℝ × ℝ}
    (hT : Turn w.1.col (plc r α c t) p ρ z) : z.1 = β ∧ z.2 ≤ (plc r α c t p).2 ∧ (β = b' → X - 3 / 2 ≤ (plc r α c t p).2 → X - 3 / 2 ≤ z.2) := by
  have hj := D.inner t M.hj.1
  have hg := D.inner t M.hg.1
  have g2 : ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ a → f ≠ g → gap w.1.col (plc r α c t) X f = 0 := fun f hf hc h => by rw [M.gap2 hc, S.mu f (inner_of tm hf) hc h]; ring
  have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 0 := ⟨j, hj.foll, g2 j hj.foll M.hj.2 M.gj⟩
  obtain ⟨z1, z2⟩ := SevenHaltSix.final_look tm D.even hp home hT hW hd hI hex
  refine ⟨z1, z2 fun β q hq => M.pres D hq, fun hβ hi => ?_⟩
  have hin : ∀ b l, Leads (plc r α c t) b l → ¬ Outside b (plc r α c t l).1 := fun β q hq => by
    rw [home β q hq]; unfold Outside
    rw [ite_eq_right (ne_zero D.n5 D.even hq.1), sub_self, mul_zero]; exact lt_irrefl _
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, -, -, β, q, hq, hne⟩; exact hne (home β q hq)
  obtain ⟨zt, β', b0, b1, rfl, -, hcase⟩ := SevenSeenOver.lead_go tm D.even hp hT hH hW hin hd hI hex
  suffices h : X - 3 / 2 ≤ zt.2 by
    rw [SevenOver.part_snd]; exact mix_up b0 b1 hi h
  rcases hcase with ⟨-, rfl⟩ | ⟨-, -, ⟨f, hf, hF, h⟩ | ⟨-, ⟨rfl, -⟩ | ⟨h, -⟩⟩⟩
  · show X - 3 / 2 ≤ X; linarith
  · by_cases hc : w.1.col f = a
    · rw [h]; unfold rowOf; rw [hc, M.ra]; unfold row; norm_num
    · exfalso
      rw [hβ] at hF
      by_cases hfg : f = g
      · rw [hfg] at hF
        rcases hF with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact M.notg D tm h1
        obtain ⟨γ, q, hq, -, h2, h3⟩ := final_off hI hg (ne_of tm hg.foll hp) (lev_ne (by rw [h1]; norm_num))
        have h4 : ¬ Own γ (plc r α c t g).1 := by
          rcases h3 with ⟨h3, -⟩ | ⟨-, h3⟩
          · rw [← sub_neg, lev_gap, h1] at h3; norm_num at h3
          · exact h3
        rcases D.third hq with ⟨h5, -⟩ | ⟨h5, -⟩
        · rw [h5] at h4; exact h4 (M.owng D t)
        · rw [h5] at h2
          exact absurd (h2 j (ne_of tm hj.foll hp) hj (M.same M.hj.2 M.hg.2)) (not_le.2 (SevenOwnRank.own_closer tm D.even (D.lead' t).1 hj.foll hg.foll (M.ownj D t) (M.notg D tm)))
      · have h0 := g2 f hf hc hfg
        rcases hF with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h0] at h1 <;> norm_num at h1
  · exact hi
  · rw [h]; linarith

/-- **A look of a follower that rests**, both leaders at home: those of rank `2` other than `g` stay, `g` stays at most `1/4` off its row, and one of the colour `a` under `X - 7/4` does not get higher than that, nor under
`X - 5`. -/
theorem foll (M : Mix r α c a b b' l l' g j k) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (S : Lay r α c X a g j k t)
    (hi : Inner w.1.n (plc r α c t i).1) {ρ : ℝ} {z : ℝ × ℝ} (hT : Turn w.1.col (plc r α c t) i ρ z) :
    (w.1.col i ≠ a → i ≠ g → z.2 = X - 5 / 2) ∧ (i = g → X - 11 / 4 ≤ z.2 ∧ z.2 ≤ X - 9 / 4) ∧ (w.1.col i = a → X - 5 ≤ (plc r α c t i).2 → (plc r α c t i).2 < X - 7 / 4 → X - 5 ≤ z.2 ∧ z.2 < X - 7 / 4) := by
  have hj := D.inner t M.hj.1
  have hg := D.inner t M.hg.1
  have jy := S.mu j hj M.hj.2 M.gj
  rcases SevenLastFalls.look_read tm D.even hi.foll hT home with rfl | ⟨d, Y, V, β, s, b0, b1, hz, sb, hs⟩
  · exact ⟨fun h h' => S.mu i hi h h', fun h => by rw [h]; exact S.mg, fun _ h1 h2 => ⟨h1, h2⟩⟩
  have own := abs_le.1 V.own.1
  have sb := abs_le.1 sb
  have r2 : d ≠ a → row Y (rk (palette w.1.col) d) = Y - 5 / 2 := fun h => by rw [M.rm d V.mem h]; unfold row; norm_num
  have r1 : d = a → row Y (rk (palette w.1.col) d) = Y - 3 / 2 := fun h => by rw [h, M.ra]; unfold row; norm_num
  by_cases hrest : w.1.col i ≠ a ∧ i ≠ g
  · obtain ⟨hc, hig⟩ := hrest
    have h1 := S.mu i hi hc hig
    obtain ⟨h2, -⟩ := V.others g (Ne.symm hig) hg.foll
    rw [M.gap2 M.hg.2] at h2
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    have da : d ≠ a := fun h => by rw [r1 h, h1] at own; linarith [own.1, S.mg.1]
    -- `i` is not the closest one to the base of `l`
    have no : ¬ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = d ∧ ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → w.1.col k = d → |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β| := by
      rintro ⟨β, p, hp, hpc, hcl⟩
      have h5 := M.lead2 D hp (by rw [hpc]; exact da)
      rw [h5] at hcl
      have e2 : w.1.col g = d := rk_eq_of_mem (mem_palette _ _) V.mem ((M.rm _ (mem_palette _ _) M.hg.2).trans (M.rm d V.mem da).symm)
      exact absurd (hcl g (Ne.symm hig) hg.foll e2) (not_le.2 (M.closer D t hi hc hig))
    have h5 : (plc r α c t i).2 - row Y (rk (palette w.1.col) d) = 0 := by
      by_contra h
      obtain ⟨β, p, hp, hpc, -, hcl⟩ := V.own.2 h
      exact no ⟨β, p, hp, hpc, hcl⟩
    have h6 : s = 0 := by
      by_contra h; exact no (hs h)
    refine ⟨fun _ _ => ?_, fun h => absurd h hig, fun h => absurd h hc⟩
    rw [hz, h6, sub_eq_zero.1 h5]
    rw [← h1, sub_eq_zero.1 h5]; ring
  · -- `j` is seen on its row
    have hij : j ≠ i := fun h => hrest (h ▸ ⟨M.hj.2, M.gj⟩)
    obtain ⟨-, h⟩ := V.others j hij hj.foll
    have h0 : gap w.1.col (plc r α c t) Y j = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hpc, -, hcl, hcl'⟩ := h h0
      have h5 := M.lead2 D hp (by rw [hpc]; exact M.hj.2)
      rw [h5] at hcl hcl'
      have lt := not_le.2 (M.closer D t hj M.hj.2 M.gj)
      by_cases hig : i = g
      · rw [hig] at hcl' own
        by_cases da : d = a
        · rw [r1 da] at own
          have h7 := (abs_le.1 (V.others j hij hj.foll).1).2
          rw [M.gap2 M.hj.2, jy] at h7
          linarith [own.1, S.mg.2]
        · exact lt (hcl' (rk_eq_of_mem V.mem (mem_palette _ _) ((M.rm d V.mem da).trans (M.rm _ (mem_palette _ _) M.hj.2).symm)))
      · exact lt (hcl g (Ne.symm hig) hg.foll (M.same M.hg.2 M.hj.2))
    have hY : Y = X := by
      rw [M.gap2 M.hj.2, jy] at h0; linarith
    subst hY
    refine ⟨fun h h' => absurd ⟨h, h'⟩ hrest, fun hig => ?_, fun hc h1 h2 => ?_⟩
    · rw [hig] at own hz
      have da : d ≠ a := fun h => by rw [r1 h] at own; linarith [own.1, S.mg.2]
      rw [hz, r2 da]
      exact ⟨mix_up b0 b1 S.mg.1 (by linarith), mix_dn b0 b1 S.mg.2 (by linarith)⟩
    · have da : d ≠ a := fun h => by rw [r1 h] at own; linarith [own.1]
      rw [hz, r2 da]
      exact ⟨mix_up b0 b1 h1 (by linarith), mix_dn' b0 b1 h2 (by linarith)⟩

end Mix

/-! ## 3. The colour of rank `1` sinks: the state after the last step -/

/-- **The state from the last step on**, places and targets, for the level `X`, if the colour `a` that sinks has rank `1`: `Lay` for places and targets; the targets of the followers of the colour `a` are under `X - 7/4`; no leader
goes in or up, and `l'` is `Away` from the row `X - 5/2`. -/
structure Dim (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (a : Fin w.1.m) (b b' : ℝ) (l l' g j k : Fin w.1.n) (t : ℕ) : Prop where
  lay : Lay r α c X a g j k t
  mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → i ≠ g → (tgt r α c t i).2 = X - 5 / 2
  mg : X - 11 / 4 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ X - 9 / 4
  la : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → (X - 5 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 < X - 7 / 4) ∧ X - 5 ≤ (plc r α c t i).2
  lead : SevenLastLeadOne.Lead r α c X b l t
  lead' : SevenLastLeadOne.Lead r α c X b' l' t
  away : Away r α c X b b' l l' t

namespace Dim

/-- **There is no home line.** -/
theorem no_home (S : Dim r α c X a b b' l l' g j k t) (O : Opn r α c e b b' l l' T) (M : Mix r α c a b b' l l' g j k) (ht : t ≤ T) : ¬ ∃ H, HomeX (plc r α c t) H := by
  have D := O.duo
  have hj := D.inner t M.hj.1
  rintro ⟨H, h1, h2, -⟩
  have h3 := h1 j hj
  rw [S.lay.mu j hj M.hj.2 M.gj] at h3
  obtain ⟨⟨a1, a2⟩, a3⟩ := h2 _ _ (D.lead t)
  obtain ⟨⟨c1, c2⟩, c3⟩ := h2 _ _ (D.lead' t)
  rcases S.away with ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, h'⟩
  · linarith
  · linarith
  · linarith
  · have e1 := le_antisymm a2 h
    have e2 := le_antisymm c2 h'
    rw [e1] at a3; rw [e2] at c3
    refine O.no_wait ht ⟨H + 1 / 10, fun β q hq => ?_, fun f hf => by rw [h1 f hf]; linarith⟩
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨e1, by rw [a3]; ring⟩
    · exact ⟨e2, by rw [c3]; ring⟩

/-- **What a good view of a leader gives.** -/
theorem bright (S : Dim r α c X a b b' l l' g j k t) (O : Opn r α c e b b' l l' T) (M : Mix r α c a b b' l l' g j k) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧
      (∃ d ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → X - 7 / 4 ≤ (plc r α c t i).2 := by
  have D := O.duo
  have le : ∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0 := fun β q hq => not_lt.1 fun h => SevenMixed.out_not_snd hq h (ne_zero D.n5 D.even hq.1) p hS
  have tm := team_le D le
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β q hq => by
    refine SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (le β q hq) ?_)
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.lead.out, S.lead'.out]
  have h0 : offs b' (plc r α c t l').1 = 0 := by rw [home _ _ (D.lead' t)]; exact offs_base D.b0'
  have high : X - 3 / 2 ≤ (plc r α c t l').2 ∨ (plc r α c t l').2 < X - 5 / 2 := by
    rcases S.away with ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr h
    · rw [h0] at h; norm_num at h
    · rw [h0] at h; norm_num at h
  exact ⟨tm, home, M.good D tm home S.lay hp high hS⟩

theorem next (S : Dim r α c X a b b' l l' g j k t) (O : Opn r α c e b b' l l' T) (M : Mix r α c a b b' l l' g j k) (ht : t ≤ T) : Dim r α c X a b b' l l' g j k (t + 1) := by
  have D := O.duo
  have hH := S.no_home O M ht
  have hW := O.no_wait ht
  have L := S.lead
  have L' := S.lead'
  have hj := D.inner t M.hj.1
  have jy := S.lay.mu j hj M.hj.2 M.gj
  have good : ∀ {β p}, Leads (plc r α c t) β p → Snd w.1.col (plc r α c t) p → Turn w.1.col (plc r α c t) p (δ / α) (tgt r α c (t + 1) p) →
      (plc r α c t p).1 = β ∧ (tgt r α c (t + 1) p).1 = β ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 ∧ (β = b' → X - 3 / 2 ≤ (plc r α c t p).2 → X - 3 / 2 ≤ (tgt r α c (t + 1) p).2) := fun hp hS hT => by
    obtain ⟨tm, home, ⟨d, hd, hI⟩, -⟩ := S.bright O M hp hS
    exact ⟨home _ _ hp, M.look D tm home S.lay hW hp hd hI hT⟩
  have out : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := fun β q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [L.out, L'.out]
  -- one event of a follower
  have ev : ∀ i, Inner w.1.n (plc r α c t i).1 → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∨
      ((plc r α c (t + 1) i).2 = (plc r α c t i).2 ∧ (tgt r α c t i).2 = (plc r α c t i).2 ∧ ((tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨
        ((w.1.col i ≠ a → i ≠ g → (tgt r α c (t + 1) i).2 = X - 5 / 2) ∧ (i = g → X - 11 / 4 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ X - 9 / 4) ∧
          (w.1.col i = a → X - 5 ≤ (plc r α c t i).2 → (plc r α c t i).2 < X - 7 / 4 → X - 5 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 < X - 7 / 4)))) := fun i hi => by
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · exact .inl ⟨β, b0, b1, by rw [e1, SevenOver.part_snd], by rw [e2]⟩
    refine .inr ⟨by rw [e1], by rw [e0], ?_⟩
    by_cases ho : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, p, hp, h⟩ := ho
      left; rw [SevenLastMono.out_stay O ht hi hT hp h]
    · push Not at ho
      exact .inr (M.foll D (team_le D ho) (fun β q hq => SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (ho β q hq) (out β q hq))) S.lay hi hT)
  have mu : ∀ i, Inner w.1.n (plc r α c (t + 1) i).1 → w.1.col i ≠ a → i ≠ g → (plc r α c (t + 1) i).2 = X - 5 / 2 ∧ (tgt r α c (t + 1) i).2 = X - 5 / 2 := fun i hi hc hig => by
    have hi := D.inner t hi
    have h1 := S.lay.mu i hi hc hig
    have h2 := S.mu i hi hc hig
    rcases ev i hi with ⟨β, -, -, e1, e2⟩ | ⟨e1, -, h | ⟨h, -⟩⟩
    · rw [e1, e2, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [h, e1]; exact ⟨h1, h1⟩
    · rw [e1]; exact ⟨h1, h hc hig⟩
  have mg : (X - 11 / 4 ≤ (plc r α c (t + 1) g).2 ∧ (plc r α c (t + 1) g).2 ≤ X - 9 / 4) ∧ X - 11 / 4 ≤ (tgt r α c (t + 1) g).2 ∧ (tgt r α c (t + 1) g).2 ≤ X - 9 / 4 := by
    obtain ⟨h1, h2⟩ := S.lay.mg
    obtain ⟨h3, h4⟩ := S.mg
    rcases ev g (D.inner t M.hg.1) with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, h | ⟨-, h, -⟩⟩
    · rw [e1, e2]; exact ⟨⟨mix_up b0 b1 h1 h3, mix_dn b0 b1 h2 h4⟩, h3, h4⟩
    · rw [h, e1]; exact ⟨⟨h1, h2⟩, h1, h2⟩
    · rw [e1]; exact ⟨⟨h1, h2⟩, h rfl⟩
  have la : ∀ i, Inner w.1.n (plc r α c (t + 1) i).1 → w.1.col i = a → ((X - 5 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 < X - 7 / 4) ∧ X - 5 ≤ (plc r α c (t + 1) i).2) ∧
      (plc r α c (t + 1) i).2 ≤ X - 5 / 4 ∧ ((plc r α c t i).2 ≤ X - 3 / 2 → (plc r α c (t + 1) i).2 ≤ X - 3 / 2) := fun i hi hc => by
    have hi := D.inner t hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := S.la i hi hc
    have h4 := S.lay.la i hi hc
    rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e0, h | ⟨-, -, h⟩⟩
    · rw [e1, e2]; exact ⟨⟨⟨h1, h2⟩, mix_up b0 b1 h3 h1⟩, mix_dn b0 b1 h4 (by linarith), fun h => mix_dn b0 b1 h (by linarith)⟩
    · rw [h, e1, ← e0]; exact ⟨⟨⟨h1, h2⟩, h1⟩, by linarith, fun _ => by linarith⟩
    · rw [e1]; exact ⟨⟨h hc h3 (by rw [← e0]; exact h2), h3⟩, h4, id⟩
  refine ⟨⟨fun i hi hc h => (mu i hi hc h).1, mg.1, fun i hi hc => (la i hi hc).2.1, ?_⟩, fun i hi hc h => (mu i hi hc h).2, mg.2, fun i hi hc => (la i hi hc).1,
    lead_next D.symm L hH fun hS hT => ⟨(good (D.lead t) hS hT).1, (good (D.lead t) hS hT).2.1, (good (D.lead t) hS hT).2.2.1⟩,
    lead_next D L' hH fun hS hT => ⟨(good (D.lead' t) hS hT).1, (good (D.lead' t) hS hT).2.1, (good (D.lead' t) hS hT).2.2.1⟩, ?_⟩
  · exact S.lay.pin.imp (fun ⟨i, hi, h⟩ => ⟨i, D.inner _ hi, h⟩) (la k (D.inner _ M.hk.1) M.hk.2).2.2
  -- `l'` is still away
  rcases S.away with ⟨z1, z2⟩ | z1 | ⟨z1, z2⟩ | ⟨z1, z2⟩
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · left; rw [e1, e2, SevenOver.part_snd]; exact ⟨mix_up b0 b1 z1 z2, z2⟩
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · left; rw [e1]; exact ⟨z1, (good (D.lead' t) hS hT).2.2.2 rfl z1⟩
    rcases SevenLastDown.high_look (R := X) D.n5 (D.lead' t) D.b0' hT hW hH hS hj jy.le z1 with h | h | ⟨h, β, q, hne, hq, h', -⟩
    · left; rw [e1]; exact ⟨z1, h⟩
    · right; right; left; rw [e1]; exact h
    · right; right; right
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨L.wide D.symm h'.ge, L'.wide D h.ge⟩
      · exact absurd rfl hne
  · right; left
    rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_snd]; exact mix_dn' b0 b1 z1 (L'.down.trans_lt z1)
    · rw [e1]; exact z1
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · right; right; left; rw [e1, e2, SevenOver.part_fst, SevenReturns.offs_mix D.b0']; exact ⟨mix_up' b0 b1 z1 z2, z2⟩
    · rcases SevenLastDown.far_look D.n5 (D.lead' t) D.b0' hT hW hH hj z1 with h | h
      · right; right; left; rw [e1]; exact ⟨z1, h⟩
      · right; left; rw [e1]; linarith
  · right; right; right; exact ⟨L.wide D.symm z1, L'.wide D z2⟩

/-- **From this state the start is over in time**: in one epoch the follower `k` of the colour `a` gets to its target, and from then on no leader has a good view. -/
theorem ends (S : Dim r α c X a b b' l l' g j k s) (O : Opn r α c e b b' l l' T) (M : Mix r α c a b b' l l' g j k) (card : (palette w.1.col).card = 2) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + darkEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨x, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add _ hE
  have h1 : s₁ ≤ x := h1
  have xT := epochs_le E₂
  obtain ⟨y, y1, y2, -, y3, -⟩ := SevenLooseCut.next_look D E k
  have all : ∀ τ, s ≤ τ → τ ≤ T → Dim r α c X a b b' l l' g j k τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O M (by omega)
  have hk := fun τ => D.inner τ M.hk.1
  have dn : ∀ τ, y ≤ τ → τ ≤ T → (plc r α c τ k).2 < X - 7 / 4 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => by rw [y3]; exact (S.la k (hk s) M.hk.2).1.2
    | succ τ hτ ih =>
        intro h
        rcases D.one τ k with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1, SevenOver.part_snd]; exact mix_dn' b0 b1 (ih (by omega)) ((all τ (by omega) (by omega)).la k (hk τ) M.hk.2).1.2
        · rw [e1]; exact ih (by omega)
  have L := (all x (by omega) xT).lead'
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by rw [card]; norm_num
  have h0 := hH.1
  obtain ⟨τ, h2, h3⟩ := SevenLastAloneAfter.dark_over (F := X - 5) (y := X - 5 / 2) (k := j) (s := x) D O.frame hH hN hJ M.hj.1
    ⟨fun τ h1 h2 => (all τ (by omega) h2).no_home O M h2, fun τ h1 h2 hS => absurd (((all τ (by omega) h2).bright O M (D.lead' τ) hS).2.2.2 k (hk τ) M.hk.2) (not_le.2 (dn τ (by omega) h2)),
      fun τ h1 h2 i hi => by
        have A := all τ (by omega) h2
        by_cases hc : w.1.col i = a
        · exact (A.la i hi hc).2
        · by_cases hig : i = g
          · rw [hig]; linarith [A.lay.mg.1]
          · rw [A.lay.mu i hi hc hig]; linarith,
      fun τ h1 h2 => ⟨(all τ (by omega) h2).lay.mu j (D.inner τ M.hj.1) M.hj.2 M.gj, (all τ (by omega) h2).mu j (D.inner τ M.hj.1) M.hj.2 M.gj⟩⟩
    (by rw [hκ]; constructor <;> linarith [L.top, L.down]) E₂
  exact O.opn τ h2 h3

end Dim

/-! ## 4. The colour of rank `1` sinks: the last step gives this state -/

/-- **The followers of one colour sink, all others are on their rows**, one configuration at `t` for the level `X`: every follower of a colour other than `a` is on its row, and every follower of the colour `a` is in `offRows`. -/
structure Parted (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop where
  on : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → gap w.1.col (plc r α c t) X i = 0
  off : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → i ∈ offRows r α c X t

theorem row_below (i : Fin w.1.n) : rowOf w.1.col X i = X - below w.1.col i := by unfold rowOf row below; ring

/-- A follower of the colour `a` has its target more than `1/4` under its row. -/
theorem Parted.deep (h : Parted r α c X a t) (tm : Team (plc r α c t) w.1.col e) (sink : AllSink r α c t) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m}
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (hi : Inner w.1.n (plc r α c t i).1) (hc : w.1.col i = a) :
    X - below w.1.col i - 1 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - below w.1.col i + 1 / 4 ∧ (tgt r α c t i).2 < X - below w.1.col i - 1 / 4 := by
  have h1 := final_near hI hi (ne_of tm hi.foll hp)
  rw [lev_gap] at h1
  have h1 : |(plc r α c t i).2 - rowOf w.1.col X i| ≤ 1 / 4 := h1
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have h4 := (mem_off.1 (h.off i hi hc)).2
  have h5 := sink i hi
  rw [row_below] at h2 h3 h4
  refine ⟨by linarith, by linarith, ?_⟩
  rcases lt_abs.1 h4 with h | h <;> linarith

theorem Parted.place (h : Parted r α c X a t) (hi : Inner w.1.n (plc r α c t i).1) (hc : w.1.col i ≠ a) : (plc r α c t i).2 = X - below w.1.col i := by
  have h1 := h.on i hi hc
  unfold gap at h1
  rw [row_below] at h1; linarith

/-- With two colours, the colours other than one of rank `x` have the other rank. -/
theorem rank_other (card : (palette w.1.col).card = 2) {x y : ℕ} (xy : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) (am : a ∈ palette w.1.col) (ra : rk (palette w.1.col) a = x) : ∀ d ∈ palette w.1.col, d ≠ a → rk (palette w.1.col) d = y := fun d hd h => by
  have h3 := rk_pos hd
  have h4 := rk_le (palette w.1.col) d
  have h5 : rk (palette w.1.col) d ≠ x := fun h' => h (rk_eq_of_mem hd am (h'.trans ra.symm))
  omega

/-- `Parted` for a colour of rank `1` gives `SevenLastLeadOne.One`. -/
theorem Parted.toOne (h : Parted r α c X a t) (card : (palette w.1.col).card = 2) (tm : Team (plc r α c t) w.1.col e) (sink : AllSink r α c t) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m}
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (am : a ∈ palette w.1.col) (ra : rk (palette w.1.col) a = 1) : One r α c X a t := by
  have b2 : ∀ i, w.1.col i ≠ a → below w.1.col i = 5 / 2 := fun i hc => by
    unfold below; rw [rank_other card (.inl ⟨rfl, rfl⟩) am ra _ (mem_palette _ _) hc]; norm_num
  have b1 : ∀ i, w.1.col i = a → below w.1.col i = 3 / 2 := fun i hc => by unfold below; rw [hc, ra]; norm_num
  refine ⟨fun i hi hc => ⟨b2 i hc, by rw [h.place hi hc, b2 i hc]⟩, fun i hi hc => ?_, fun γ i k hγ hi hk own ci ck h1 => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.deep tm sink hp hI hi hc
    rw [b1 i hc] at h1 h2 h3
    exact ⟨b1 i hc, by linarith, by linarith, by linarith⟩
  · have g1 : gap w.1.col (plc r α c t) X i < 0 := by unfold gap; rw [row_below, b1 i ci]; linarith
    obtain ⟨β', q, hq, -, h2, h3⟩ := final_off hI hi (ne_of tm hi.foll hp) (lev_ne g1.ne)
    rw [← sub_neg, ← sub_pos (b := X), lev_gap] at h3
    rcases h3 with ⟨-, h3⟩ | ⟨h3, -⟩
    · rw [own_unique hγ hq.1 (tm.onCol hi.foll) own h3]
      exact h2 k (ne_of tm hk.foll hp) hk (ck.trans ci.symm)
    · linarith

/-- No leader goes home from a base column, and nobody waits. -/
theorem no_homeX (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, -, -, β, q, hq, hne⟩; exact hne (home β q hq)

/-- **The leader `l'` is at `X - 3/2` or higher and rests**: by `One.high`, if its half has a follower of the colour `a`; else because the last step (`LeadStep`) is not a look of a leader on its row, and then by `no_dive_two`. -/
theorem lead_up (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : One r α c X a t) (cl : w.1.col l ≠ a) (cl' : w.1.col l' = a) (ra : rk (palette w.1.col) a = 1)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (few : ∃ i j, ∀ k, Inner w.1.n (plc r α c t k).1 → Own b' (plc r α c t k).1 → w.1.col k = a → k = i ∨ k = j) (St : LeadStep r α c t) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m}
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (hk : Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = a) (hg : Inner w.1.n (plc r α c t g).1 ∧ w.1.col g ≠ a) :
    X - 3 / 2 ≤ (plc r α c t l').2 ∧ (tgt r α c t l').2 = (plc r α c t l').2 := by
  have D := Z.opn.duo
  have tm := Z.team Z.late le_rfl
  have am : a ∈ palette w.1.col := hk.2 ▸ mem_palette _ _
  have rm := rank_other Z.card (.inl ⟨rfl, rfl⟩) am ra
  have h2 := home _ _ (D.lead' t)
  by_cases hex : ∃ g ∈ halfOf (plc r α c s₀) b', w.1.col g = a
  · obtain ⟨g, hg, hc⟩ := hex
    obtain ⟨h3, h4⟩ := S.high Z h2 few hg hc
    exact ⟨by linarith, h4⟩
  push Not at hex
  have g0 : ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ a → gap w.1.col (plc r α c t) X f = 0 := fun f hf hc => by
    obtain ⟨h1, h2⟩ := S.mu f (inner_of tm hf) hc
    unfold gap; rw [row_below, h1, h2]; ring
  suffices high : X - 3 / 2 ≤ (plc r α c t l').2 by
    refine ⟨high, ?_⟩
    obtain ⟨q, hq, qν⟩ := Z.side'.ex
    have F := Z.side'.flow
    exact no_dive_two F Z.late hq qν (S.mu ν' (Z.inner F.mem t) (hex _ F.mem)).1 (S.mu q (Z.inner hq t) (hex _ hq)).2 Z.card (by simp only [h2.1, offs_base D.b0', neg_zero]) (by simp only [h2.2, offs_base D.b0', neg_zero]) high
  obtain ⟨γ, p₀, d₀, X₀, hp₀, -, -, hrest, hd₀, hI₀, hne, -⟩ := St
  obtain rfl : X₀ = X := SevenHaltSix.reads_eq tm (D.cells t) (by have := Z.eight; omega) D.even (SevenHaltSix.reads_of_final tm hp₀ hI₀) (SevenHaltSix.reads_of_final tm hp hI)
  have np : ∀ {f}, Foll w.1.n (plc r α c t f).1 → f ≠ p₀ := fun hf => ne_of tm hf hp₀
  have ra' : row X₀ (rk (palette w.1.col) a) = X₀ - 3 / 2 := by rw [ra]; unfold row; norm_num
  have hpl := SevenSeenOver.home_place tm (fun f hf => np hf) hI₀ (D.lead' t) h2.1
  by_cases hca : (if l' = p₀ then d₀ else w.1.col l') = a
  · rw [hca, ra'] at hpl
    rcases hpl with ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h.ge
    · rw [h]; linarith
    · exact h
    · exact absurd (by rw [ite_eq_right (np hk.1.foll)]; exact hk.2) (h k hk.1.foll)
  by_contra low
  have hlp : l' = p₀ := by_contra fun h => hca (by rw [ite_eq_right h]; exact cl')
  subst hlp
  simp only [ite_true] at hca hpl
  have rd := rm d₀ hd₀ hca
  have same : ∀ {i}, w.1.col i ≠ a → w.1.col i = d₀ := fun h => rk_eq_of_mem (mem_palette _ _) hd₀ ((rm _ (mem_palette _ _) h).trans rd.symm)
  have hy : (plc r α c t l').2 = row X₀ (rk (palette w.1.col) d₀) ∨ (plc r α c t l').2 = X₀ := by
    rcases hpl with ⟨h, -⟩ | h | ⟨-, -, f, hf, hfc, -, h4⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exfalso
      rw [ite_eq_right (np hf)] at hfc h4
      have e0 : off (palette w.1.col) X₀ (plc r α c t f, w.1.col f) = gap w.1.col (plc r α c t) X₀ f := by unfold off gap rowOf row; ring
      rw [e0, g0 f hf (by rw [hfc]; exact hca)] at h4; norm_num at h4
    · exact absurd (by rw [ite_eq_right (np hg.1.foll)]; exact same hg.2) (h g hg.1.foll)
  rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨-, -, -, hT⟩
  · exact hne (e2.trans hrest)
  have hin : ∀ b l, Leads (plc r α c t) b l → ¬ Outside b (plc r α c t l).1 := fun β q hq => by
    rw [(home β q hq).1]; unfold Outside
    rw [ite_eq_right (ne_zero D.n5 D.even hq.1), sub_self, mul_zero]; exact lt_irrefl _
  obtain ⟨zt, β', -, -, hz, -, hcase⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) hT (no_homeX fun β q hq => (home β q hq).1) (Z.opn.no_wait Z.le) hin hd₀ hI₀ ⟨g, hg.1.foll, g0 g hg.1.foll hg.2⟩
  rcases hcase with ⟨h | ⟨b₁, l₁, hl₁, hb₁, h⟩, -⟩ | ⟨-, -, ⟨f, hf, hF, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩⟩
  · exact h h2.1
  · rcases D.third hl₁ with ⟨-, rfl⟩ | ⟨h', -⟩
    · exact h g hg.1.foll ((same hg.2).trans (same cl).symm)
    · exact hb₁ h'
  · have hf' := inner_of tm hf
    rcases hF with ⟨ho, h1⟩ | ⟨ho, h1⟩
    · rw [g0 f hf (hex f (Z.mem hf' ho))] at h1; norm_num at h1
    · have hfa : w.1.col f = a := by_contra fun h => by rw [g0 f hf h] at h1; norm_num at h1
      obtain ⟨β₁, q, hq, h4, -, h5⟩ := final_off hI₀ hf' (np hf) (lev_ne (by rw [h1]; norm_num))
      have h5 : ¬ Own β₁ (plc r α c t f).1 := by
        rcases h5 with ⟨h5, -⟩ | ⟨-, h5⟩
        · rw [← sub_neg, lev_gap, h1] at h5; norm_num at h5
        · exact h5
      rcases D.third hq with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact h5 ((Z.split hf').elim (fun h => Z.own h) fun h => absurd (Z.own h) ho)
      · rw [ite_eq_left rfl, hfa] at h4; exact hca h4
  · refine hne (hz.trans ?_)
    rw [h]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · rcases hy with hy | hy
    · exact h _ (rk_pos hd₀) (rk_le _ _) hy
    · exact low (by rw [hy]; linarith)

/-- **`Parted` with rank `1` at the first last step: the start is over in time**, if the colour that sinks is the one of `l'` only. -/
theorem one_ends (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : One r α c X a t) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (cl : w.1.col l ≠ a) (cl' : w.1.col l' = a) (ra : rk (palette w.1.col) a = 1)
    (few : ∃ i j, ∀ k, Inner w.1.n (plc r α c t k).1 → Own b' (plc r α c t k).1 → w.1.col k = a → k = i ∨ k = j) (St : LeadStep r α c t) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m} (hd : d ∈ palette w.1.col)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (some : ∃ k, Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = a) (hm : ∃ k ∈ halfOf (plc r α c s₀) b, w.1.col k ≠ a)
    (hm' : ∃ k ∈ halfOf (plc r α c s₀) b', w.1.col k ≠ a) (hE : r.EpochsBetween (1 + darkEpochs J N) t T) : False := by
  have D := Z.opn.duo
  have tm := Z.team Z.late le_rfl
  obtain ⟨k₀, hk₀, kc₀⟩ := some
  have am : a ∈ palette w.1.col := kc₀ ▸ mem_palette _ _
  have rm := rank_other Z.card (.inl ⟨rfl, rfl⟩) am ra
  have h1 := home _ _ (D.lead t)
  have h2 := home _ _ (D.lead' t)
  -- `g`, the closest one of rank `2` in the half of `l`
  obtain ⟨g, hg, gmin⟩ := ((halfOf (plc r α c s₀) b).filter fun i => w.1.col i ≠ a).exists_min_image (fun i => |(plc r α c t i).1 - b|) (by
    obtain ⟨k, hk, hc⟩ := hm; exact ⟨k, Finset.mem_filter.2 ⟨hk, hc⟩⟩)
  obtain ⟨hg, gc⟩ := Finset.mem_filter.1 hg
  obtain ⟨j, hj, jc⟩ := hm'
  have hgi := Z.inner hg t
  have hji := Z.inner hj t
  have disj : ∀ {i}, i ∈ halfOf (plc r α c s₀) b → i ∈ halfOf (plc r α c s₀) b' → False := fun {i} h h' =>
    D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (Z.inner h t).foll) (Z.own h) (Z.own h'))
  have nown : ∀ {i}, i ∈ halfOf (plc r α c s₀) b' → ¬ Own b (plc r α c t i).1 := fun {i} h h' => disj (Z.mem (Z.inner h t) h') h
  have jg : j ≠ g := fun h => disj hg (h ▸ hj)
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → i ≠ g → |(plc r α c t g).1 - b| < |(plc r α c t i).1 - b| := fun i hi hc hig => by
    rcases Z.split hi with h | h
    · refine lt_of_le_of_ne (gmin i (Finset.mem_filter.2 ⟨h, hc⟩)) fun h' => hig (only_one tm D.even (D.lead t).1 hi.foll hgi.foll h'.ge h'.le)
    · exact SevenOwnRank.own_closer tm D.even (D.lead t).1 hgi.foll hi.foll (Z.own hg) (nown h)
  -- `k`
  obtain ⟨k, ⟨hk, kc⟩, pin⟩ : ∃ k, (Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = a) ∧ ((∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ i ≠ g ∧ i ≠ j) ∨ (plc r α c t k).2 ≤ X - 3 / 2) := by
    by_cases h3 : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ i ≠ g ∧ i ≠ j
    · exact ⟨k₀, ⟨hk₀, kc₀⟩, .inl h3⟩
    push Not at h3
    obtain ⟨k, hk, kj⟩ : ∃ k ∈ halfOf (plc r α c s₀) b', k ≠ j := by
      obtain ⟨q, hq, h⟩ := Z.side'.ex
      by_cases h' : ν' = j
      · exact ⟨q, hq, h' ▸ h⟩
      · exact ⟨ν', Z.side'.flow.mem, h'⟩
    obtain ⟨k₂, hk₂, kg⟩ : ∃ k ∈ halfOf (plc r α c s₀) b, k ≠ g := by
      obtain ⟨q, hq, h⟩ := Z.side.ex
      by_cases h' : ν = g
      · exact ⟨q, hq, h' ▸ h⟩
      · exact ⟨ν, Z.side.flow.mem, h'⟩
    have hki := Z.inner hk t
    have hki₂ := Z.inner hk₂ t
    have kc : w.1.col k = a := by_contra fun h => kj (h3 k hki h fun h' => disj hg (h' ▸ hk))
    have kc₂ : w.1.col k₂ = a := by_contra fun h => disj hk₂ ((h3 k₂ hki₂ h kg) ▸ hj)
    refine ⟨k, ⟨hki, kc⟩, .inr (not_lt.1 fun hy => ?_)⟩
    have g1 : 0 < gap w.1.col (plc r α c t) X k := by unfold gap; rw [row_below, (S.la k hki kc).1]; linarith
    obtain ⟨β', q, hq, -, h4, h5⟩ := final_off hI hki (ne_of tm hki.foll hp) (lev_ne g1.ne')
    rw [← sub_neg, ← sub_pos (b := X), lev_gap] at h5
    rcases h5 with ⟨h5, -⟩ | ⟨-, h5⟩
    · linarith
    rcases D.third hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd (h4 k₂ (ne_of tm hki₂.foll hp) hki₂ (kc₂.trans kc.symm)) (not_le.2 (SevenOwnRank.own_closer tm D.even (D.lead t).1 hki₂.foll hki.foll (Z.own hk₂) (nown hk)))
    · exact h5 (Z.own hk)
  obtain ⟨high, rest⟩ := lead_up Z S cl cl' ra home few St hp hI ⟨hk, kc⟩ ⟨hgi, gc⟩
  have M : Mix r α c a b b' l l' g j k := ⟨ra, rm, cl, cl', ⟨D.inner 0 hgi, gc⟩, ⟨D.inner 0 hji, jc⟩, ⟨D.inner 0 hk, kc⟩, jg, by rw [← D.column t (D.inner 0 hgi)]; exact Z.own hg,
    by rw [← D.column t (D.inner 0 hji)]; exact Z.own hj, fun i hi hc h => by rw [← D.column t (D.inner 0 hgi), ← D.column t hi]; exact near i (D.inner t hi) hc h⟩
  -- the heights of the leaders
  have top : ∀ β q, Leads (plc r α c t) β q → (plc r α c t q).2 ≤ X := fun β q hq => by
    have rows : ∀ d ∈ palette w.1.col, row X (rk (palette w.1.col) d) ≤ X := fun d _ => by
      have : (0 : ℝ) ≤ rk (palette w.1.col) d := Nat.cast_nonneg _
      unfold row; linarith
    obtain ⟨d', hd', h | h | ⟨-, h, -⟩⟩ := lead_spot tm hp hd hI (fun d hd => by
      by_cases h : d = a
      · exact ⟨k, hk.foll, kc.trans h.symm⟩
      · exact ⟨g, hgi.foll, rk_eq_of_mem (mem_palette _ _) hd ((rm _ (mem_palette _ _) gc).trans (rm d hd h).symm)⟩) hq (home _ _ hq).1
    · rw [h]; exact rows _ hd'
    · exact h.le
    · exact h
  have low : ∀ {β q}, (plc r α c t q).1 = β → (tgt r α c t q).1 = β → β ≠ 0 → (tgt r α c t q).2 ≤ (plc r α c t q).2 → (plc r α c t q).2 ≤ X → SevenLastLeadOne.Lead r α c X β q t := fun {β q} h1 h2 h0 h3 h4 =>
    ⟨by rw [h1, offs_base h0], by rw [h1, h2, offs_base h0]; exact min_le_right _ _, h3, h4⟩
  have dn : (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
    rcases home_down Z.side.flow Z.late (by simp only [h1.1, offs_base D.b0, neg_zero]) (by simp only [h1.2, offs_base D.b0, neg_zero]) with h | h
    exacts [h.le, h.1]
  have mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → (plc r α c t i).2 = X - 5 / 2 ∧ (tgt r α c t i).2 = X - 5 / 2 := fun i hi hic => by
    have h3 := (S.mu i hi hic).2
    have h4 : tgt r α c t i = plc r α c t i := (Z.split hi).elim (fun h => S.quiet Z.symm h1.1 h hic) fun h => S.quiet Z h2.1 h hic
    rw [h4]; exact ⟨h3, h3⟩
  have la := fun i hi hic => S.la i hi hic
  obtain ⟨m1, m2⟩ := mu g hgi gc
  exact Dim.ends (X := X) (g := g) (j := j) (k := k)
    ⟨⟨fun i hi hc _ => (mu i hi hc).1, by rw [m1]; constructor <;> linarith, fun i hi hc => (la i hi hc).2.2.1, pin⟩, fun i hi hc _ => (mu i hi hc).2, by rw [m2]; constructor <;> linarith,
      fun i hi hc => ⟨⟨(Z.split hi).elim (fun h => S.deep Z.symm h hc) fun h => S.deep Z h hc, (la i hi hc).2.2.2⟩, by linarith [(la i hi hc).2.1]⟩,
      low h1.1 h1.2 D.b0 dn (top _ _ (D.lead t)), low h2.1 h2.2 D.b0' rest.le (top _ _ (D.lead' t)), .inl ⟨high, by rw [rest]; exact high⟩⟩ Z.opn M Z.card hH hN hJ hE

/-! ## 5. The colour of rank `2` sinks -/

/-- **The team, if the colour `a` that sinks has rank `2`**: `l'` has the colour `a`, `l` has the colour of rank `1`; in the half of `l` there are a follower `m` of the colour `a` and two, `u` and `v`, of rank `1`. -/
structure Duet (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (b : ℝ) (l l' m u v : Fin w.1.n) : Prop where
  ra : rk (palette w.1.col) a = 2
  rm : ∀ d ∈ palette w.1.col, d ≠ a → rk (palette w.1.col) d = 1
  cl : w.1.col l ≠ a
  cl' : w.1.col l' = a
  hm : Inner w.1.n (plc r α c 0 m).1 ∧ w.1.col m = a ∧ Own b (plc r α c 0 m).1
  hu : Inner w.1.n (plc r α c 0 u).1 ∧ w.1.col u ≠ a ∧ Own b (plc r α c 0 u).1
  hv : Inner w.1.n (plc r α c 0 v).1 ∧ w.1.col v ≠ a ∧ Own b (plc r α c 0 v).1
  uv : u ≠ v

/-- **The state from the last step on**, if the colour `a` that sinks has rank `2`: the followers of rank `1` rest on `X - 3/2`; those of the colour `a` have targets at their places or lower, not under `X - 4`; `m` is under its row; both leaders
are under `X - 3/2` and none goes in or up. -/
structure Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (a : Fin w.1.m) (b b' : ℝ) (l l' m : Fin w.1.n) (t : ℕ) : Prop where
  mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → (plc r α c t i).2 = X - 3 / 2 ∧ (tgt r α c t i).2 = X - 3 / 2
  la : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → X - 4 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 ≤ (plc r α c t i).2
  ml : (plc r α c t m).2 < X - 5 / 2
  lead : SevenLastLeadOne.Lead r α c X b l t
  lead' : SevenLastLeadOne.Lead r α c X b' l' t
  under : (plc r α c t l).2 < X - 3 / 2 ∧ (plc r α c t l').2 < X - 3 / 2

namespace Duet

theorem gap1 (M : Duet r α c a b l l' m u v) {x : Fin w.1.n → ℝ × ℝ} (h : w.1.col i ≠ a) : gap w.1.col x X i = (x i).2 + 3 / 2 - X := by
  rw [SevenLastFalls.gap_eq, M.rm _ (mem_palette _ _) h]; push_cast; ring

theorem gap2 (M : Duet r α c a b l l' m u v) {x : Fin w.1.n → ℝ × ℝ} (h : w.1.col i = a) : gap w.1.col x X i = (x i).2 + 5 / 2 - X := by
  rw [SevenLastFalls.gap_eq, h, M.ra]; push_cast; ring

/-- The follower `m`, `u` or `v` is in the half of `l`, not in the one of `l'`. -/
theorem half (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hi : Inner w.1.n (plc r α c 0 i).1) (ho : Own b (plc r α c 0 i).1) : Own b (plc r α c t i).1 ∧ ¬ Own b' (plc r α c t i).1 := by
  have h : Own b (plc r α c t i).1 := by rw [D.column t hi]; exact ho
  exact ⟨h, fun h' => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (D.inner t hi).foll) h h')⟩

/-- **While both leaders are at home, a follower that looks stays**: `u` or `v` gives a level not under `X`, and then `m` is under its row and calls the base of `l`, but `l` has not its colour. -/
theorem frozen (M : Duet r α c a b l l' m u v) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (S : Sunk r α c X a b b' l l' m t)
    (hi : Inner w.1.n (plc r α c t i).1) {ρ : ℝ} {z : ℝ × ℝ} (hT : Turn w.1.col (plc r α c t) i ρ z) : z.2 = (plc r α c t i).2 := by
  rcases SevenLastFalls.look_read tm D.even hi.foll hT home with rfl | ⟨d, Y, V, -⟩
  · rfl
  exfalso
  have hm := D.inner t M.hm.1
  obtain ⟨om, om'⟩ := half D tm M.hm.1 M.hm.2.2
  have key : ∀ f, f ≠ i → Inner w.1.n (plc r α c 0 f).1 → w.1.col f ≠ a → Own b (plc r α c 0 f).1 → X ≤ Y := fun f hfi hf hc ho => by
    have hf' := D.inner t hf
    by_contra h
    have g0 : 0 < gap w.1.col (plc r α c t) Y f := by rw [M.gap1 hc, (S.mu f hf' hc).1]; linarith
    obtain ⟨β, p, hp, hpc, hto, -⟩ := (V.others f hfi hf'.foll).2 g0.ne'
    rcases hto with ⟨h1, -⟩ | ⟨-, h1⟩
    · linarith
    · rcases D.third hp with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact h1 (half D tm hf ho).1
      · exact hc (hpc.symm.trans M.cl')
  have hY : X ≤ Y := by
    by_cases h : u = i
    · exact key v (fun h' => M.uv (h.trans h'.symm)) M.hv.1 M.hv.2.1 M.hv.2.2
    · exact key u h M.hu.1 M.hu.2.1 M.hu.2.2
  have no : ¬ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ Own β (plc r α c t m).1 := by
    rintro ⟨β, p, hp, hpc, h⟩
    rcases D.third hp with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact M.cl hpc
    · exact om' h
  have ml := S.ml
  by_cases him : m = i
  · subst him
    have own := (abs_le.1 V.own.1).1
    by_cases hda : d = a
    · have r2 : row Y (rk (palette w.1.col) d) = Y - 5 / 2 := by rw [hda, M.ra]; unfold row; norm_num
      have lt : (plc r α c t m).2 - row Y (rk (palette w.1.col) d) < 0 := by rw [r2]; linarith
      obtain ⟨β, p, hp, hpc, hto, -⟩ := V.own.2 lt.ne
      rcases hto with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact no ⟨β, p, hp, hpc.trans hda, h1⟩
      · linarith
    · have r1 : row Y (rk (palette w.1.col) d) = Y - 3 / 2 := by rw [M.rm d V.mem hda]; unfold row; norm_num
      rw [r1] at own; linarith
  · have g0 : gap w.1.col (plc r α c t) Y m < 0 := by rw [M.gap2 M.hm.2.1]; linarith
    obtain ⟨β, p, hp, hpc, hto, -⟩ := (V.others m him hm.foll).2 g0.ne
    rcases hto with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact no ⟨β, p, hp, hpc.trans M.hm.2.1, h1⟩
    · linarith

end Duet

namespace Sunk

theorem no_home (S : Sunk r α c X a b b' l l' m t) (D : Duo r α c e b b' l l') (M : Duet r α c a b l l' m u v) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, -⟩
  have hu := D.inner t M.hu.1
  have h2 := h1 u hu
  rw [(S.mu u hu M.hu.2.1).1] at h2
  linarith [h1 m (D.inner t M.hm.1), S.ml]

/-- **A good view of a leader is one of `l`**, a final view of `X`, and both leaders are at home. -/
theorem bright (S : Sunk r α c X a b b' l l' m t) (D : Duo r α c e b b' l l') (M : Duet r α c a b l l' m u v) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ p = l ∧ ∃ d ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X := by
  have le : ∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0 := fun β q hq => not_lt.1 fun h => SevenMixed.out_not_snd hq h (ne_zero D.n5 D.even hq.1) p hS
  have tm := team_le D le
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β q hq => by
    refine SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (le β q hq) ?_)
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.lead.out, S.lead'.out]
  have hu := D.inner t M.hu.1
  have hv := D.inner t M.hv.1
  have hm := D.inner t M.hm.1
  have uy := (S.mu u hu M.hu.2.1).1
  have vy := (S.mu v hv M.hv.2.1).1
  obtain ⟨d, hd, -, Y, hI | hI⟩ := hS
  · exfalso
    have h1 := SevenLastMono.service_home tm hp hI (D.lead t) (home _ _ (D.lead t))
    have h2 := S.under.1
    rw [h1] at h2
    have h2 : Y < X - 3 / 2 := h2
    rcases SevenLastMono.service_good tm hp hI hu.foll fun β q hq _ => home β q hq with h | h
    · linarith
    · rw [M.gap1 M.hu.2.1] at h; linarith
  · have hY : Y = X := by
      by_contra hne
      have g : ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ a → gap w.1.col (plc r α c t) Y f = X - Y := fun f hf hc => by rw [M.gap1 hc, (S.mu f hf hc).1]; ring
      have ne : X - Y ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      have cuv : w.1.col u = w.1.col v := rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ((M.rm _ (mem_palette _ _) M.hu.2.1).trans (M.rm _ (mem_palette _ _) M.hv.2.1).symm)
      have off : ∀ f, Inner w.1.n (plc r α c 0 f).1 → w.1.col f ≠ a → Own b (plc r α c 0 f).1 → ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f →
          |(plc r α c t f).1 - (if X < Y then b else b')| ≤ |(plc r α c t k).1 - (if X < Y then b else b')| := fun f hf hc ho k hk hkc => by
        have hf' := D.inner t hf
        obtain ⟨o1, o2⟩ := Duet.half D tm hf ho
        obtain ⟨β', q, hq, -, h2, h3⟩ := final_off hI hf' (ne_of tm hf'.foll hp) (lev_ne (by rw [g f hf' hc]; exact ne))
        rw [← sub_neg, ← sub_pos (b := Y), lev_gap, g f hf' hc] at h3
        have h2 := h2 k (ne_of tm hk.foll hp) hk hkc
        split_ifs with h
        · rcases h3 with ⟨-, h3⟩ | ⟨h3, -⟩
          · rcases D.third hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact h2
            · exact absurd h3 o2
          · linarith
        · rcases h3 with ⟨h3, -⟩ | ⟨-, h3⟩
          · exact absurd (by linarith) h
          · rcases D.third hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact absurd o1 h3
            · exact h2
      refine M.uv (only_one tm D.even (β := if X < Y then b else b') (by split_ifs; exacts [(D.lead t).1, (D.lead' t).1]) hu.foll hv.foll (off u M.hu.1 M.hu.2.1 M.hu.2.2 v hv cuv.symm) (off v M.hv.1 M.hv.2.1 M.hv.2.2 u hu cuv))
    subst hY
    refine ⟨tm, home, ?_, d, hd, hI⟩
    have g0 : gap w.1.col (plc r α c t) Y m < 0 := by rw [M.gap2 M.hm.2.1]; linarith [S.ml]
    obtain ⟨β', q, hq, h1, -, h3⟩ := final_off hI hm (ne_of tm hm.foll hp) (lev_ne g0.ne)
    rw [← sub_neg, ← sub_pos (b := Y), lev_gap] at h3
    rcases h3 with ⟨-, h3⟩ | ⟨h3, -⟩
    · rcases D.third hq with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · by_contra h
        rw [ite_eq_right (Ne.symm h), M.hm.2.1] at h1; exact M.cl h1
      · exact absurd h3 (Duet.half D tm M.hm.1 M.hm.2.2).2
    · linarith

theorem next (S : Sunk r α c X a b b' l l' m t) (O : Opn r α c e b b' l l' T) (M : Duet r α c a b l l' m u v) (ht : t ≤ T) : Sunk r α c X a b b' l l' m (t + 1) := by
  have D := O.duo
  have hH := S.no_home D M
  have L := S.lead
  have L' := S.lead'
  have hu := D.inner t M.hu.1
  have hm := D.inner t M.hm.1
  have out : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := fun β q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [L.out, L'.out]
  have ev : ∀ i, Inner w.1.n (plc r α c t i).1 → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∨
      ((plc r α c (t + 1) i).2 = (plc r α c t i).2 ∧ (tgt r α c t i).2 = (plc r α c t i).2 ∧ (tgt r α c (t + 1) i).2 = (plc r α c t i).2) := fun i hi => by
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · exact .inl ⟨β, b0, b1, by rw [e1, SevenOver.part_snd], by rw [e2]⟩
    refine .inr ⟨by rw [e1], by rw [e0], ?_⟩
    by_cases ho : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, p, hp, h⟩ := ho
      rw [SevenLastMono.out_stay O ht hi hT hp h]
    · push Not at ho
      exact M.frozen D (team_le D ho) (fun β q hq => SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (ho β q hq) (out β q hq))) S hi hT
  have fall : ∀ p, (tgt r α c t p).2 ≤ (plc r α c t p).2 → (plc r α c (t + 1) p).2 ≤ (plc r α c t p).2 := fun p h => by
    rcases D.one t p with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_snd]; exact mix_dn b0 b1 le_rfl h
    · rw [e1]
  have mc := S.la m hm M.hm.2.1
  refine ⟨fun i hi hc => ?_, fun i hi hc => ?_, (fall m mc.2).trans_lt S.ml, ?_, ?_, (fall l L.down).trans_lt S.under.1, (fall l' L'.down).trans_lt S.under.2⟩
  · have hi := D.inner t hi
    obtain ⟨h1, h2⟩ := S.mu i hi hc
    rcases ev i hi with ⟨β, -, -, e1, e2⟩ | ⟨e1, -, h⟩
    · rw [e1, e2, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [h, e1]; exact ⟨h1, h1⟩
  · have hi := D.inner t hi
    obtain ⟨h1, h2⟩ := S.la i hi hc
    rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e0, h⟩
    · rw [e1, e2]; exact ⟨h1, mix_up b0 b1 h2 le_rfl⟩
    · rw [h, e1]; exact ⟨by rw [← e0]; exact h1, le_rfl⟩
  · refine lead_next D.symm L hH fun hS hT => ?_
    obtain ⟨tm, home, -, d, hd, hI⟩ := S.bright D M (D.lead t) hS
    obtain ⟨z1, z2⟩ := SevenHaltSix.final_look tm D.even (D.lead t) home hT (O.no_wait ht) hd hI ⟨u, hu.foll, by rw [M.gap1 M.hu.2.1, (S.mu u hu M.hu.2.1).1]; ring⟩
    refine ⟨home _ _ (D.lead t), z1, z2 fun β q hq => ?_⟩
    by_cases hc : w.1.col q = a
    · exact ⟨m, hm.foll, M.hm.2.1.trans hc.symm⟩
    · exact ⟨u, hu.foll, rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ((M.rm _ (mem_palette _ _) M.hu.2.1).trans (M.rm _ (mem_palette _ _) hc).symm)⟩
  · refine lead_next D L' hH fun hS hT => ?_
    have h := (S.bright D M (D.lead' t) hS).2.2.1
    exact absurd (h ▸ M.cl') M.cl

/-- **From this state the start is over in time**: `l'` never has a good view. -/
theorem ends (S : Sunk r α c X a b b' l l' m s) (O : Opn r α c e b b' l l' T) (M : Duet r α c a b l l' m u v) (card : (palette w.1.col).card = 2) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := O.duo
  have all : ∀ τ, s ≤ τ → τ ≤ T → Sunk r α c X a b b' l l' m τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O M (by omega)
  have L := S.lead'
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by rw [card]; norm_num
  have h0 := hH.1
  obtain ⟨τ, h2, h3⟩ := SevenLastAloneAfter.dark_over (F := X - 4) (y := X - 3 / 2) (k := u) (s := s) D O.frame hH hN hJ M.hu.1
    ⟨fun τ h1 h2 => (all τ h1 h2).no_home D M, fun τ h1 h2 hS => absurd (((all τ h1 h2).bright D M (D.lead' τ) hS).2.2.1 ▸ M.cl') M.cl,
      fun τ h1 h2 i hi => by
        have A := all τ h1 h2
        by_cases hc : w.1.col i = a
        · obtain ⟨h3, h4⟩ := A.la i hi hc; linarith
        · rw [(A.mu i hi hc).1]; linarith,
      fun τ h1 h2 => (all τ h1 h2).mu u (D.inner τ M.hu.1) M.hu.2.1⟩
    (by rw [hκ]; constructor <;> linarith [L.top, L.down]) hE
  exact O.opn τ h2 h3

end Sunk

/-- `Parted` for a colour of rank `2` gives `SevenLastLeadFew.Two`. -/
theorem Parted.toTwo (h : Parted r α c X a t) (card : (palette w.1.col).card = 2) (tm : Team (plc r α c t) w.1.col e) (sink : AllSink r α c t) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m}
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (am : a ∈ palette w.1.col) (ra : rk (palette w.1.col) a = 2) : Two r α c X a t := by
  have b1 : ∀ i, w.1.col i ≠ a → below w.1.col i = 3 / 2 := fun i hc => by
    unfold below; rw [rank_other card (.inr ⟨rfl, rfl⟩) am ra _ (mem_palette _ _) hc]; norm_num
  have b2 : ∀ i, w.1.col i = a → below w.1.col i = 5 / 2 := fun i hc => by unfold below; rw [hc, ra]; norm_num
  refine ⟨fun i hi hc => ⟨b1 i hc, by rw [h.place hi hc, b1 i hc]⟩, fun i hi hc => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.deep tm sink hp hI hi hc
  rw [b2 i hc] at h1 h2 h3
  exact ⟨b2 i hc, by linarith, by linarith, by linarith⟩

/-- The target of the follower of the colour `a` in the half of `l'` is not under `X - 4`. -/
theorem two_floor (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : Two r α c X a t) (hg : g ∈ halfOf (plc r α c s₀) b') (hc : w.1.col g = a) : X - 4 ≤ (tgt r α c t g).2 := by
  have D := Z.opn.duo
  obtain ⟨rfl, data⟩ := S.data Z hg hc
  have hi := Z.inner hg t
  obtain ⟨-, g1, -, g2⟩ := S.la g hi hc
  obtain ⟨x, x1, x2, x3, x4⟩ := SevenLastManyStates.pending_call D Z.late Z.still hi (fun h => by rw [h] at g2; linarith)
  obtain ⟨Y, -, -, -, oth, -, land, -⟩ := Z.call_cross x1 x2 hg x3
  obtain ⟨q, hq, qk⟩ := Z.side'.ex
  obtain ⟨d1, d2, d3, d4⟩ := data q hq qk
  have h1 := oth q hq qk
  rw [SevenLastTrueLeft.unsent D Z.side' Z.still (fun v _ _ q hq => Z.inner hq v) hq d1 d2 x1 x2.le, d3, d4] at h1
  rw [x4] at land
  rcases h1 with h | h <;> linarith

/-- **What a `Stop` gives for rank `2`**: if a follower is pending and another one of its half is on `X - 3/2`, the leader of this half is under `X - 3/2` or more than `3/4` above it. -/
theorem two_apart (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (S : Two r α c X a t) (St : Stop r α c b b' l l' s₀ s t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) :
    ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β → tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = X - 3 / 2 →
      (plc r α c t p).2 < X - 3 / 2 ∨ X - 3 / 2 + 3 / 4 < (plc r α c t p).2 := fun β p f k hp hf hfo hk hkf h0 =>
  stop_apart (R := X - 3 / 2) O tT St (St.order fun β p h => by rw [(home β p h).2, offs_base (ne_zero O.duo.n5 O.duo.even h.1)]) (fun i hi => by
    by_cases h : w.1.col i = a
    · obtain ⟨h1, h2, -⟩ := S.la i hi h; rw [h1]; linarith
    · obtain ⟨h1, h2⟩ := S.mu i hi h; rw [h1, h2]; linarith) hp hf hfo hk hkf h0

/-- **`Parted` with rank `2` at the first last step: the start is over in time**, if the colour that sinks is the one of `l'` only. -/
theorem two_ends (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : Two r α c X a t) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (sink : AllSink r α c t) (two : TwoPending r α c t)
    (ap : ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β → tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = X - 3 / 2 →
      (plc r α c t p).2 < X - 3 / 2 ∨ X - 3 / 2 + 3 / 4 < (plc r α c t p).2)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (cl : w.1.col l ≠ a) (cl' : w.1.col l' = a) (ra : rk (palette w.1.col) a = 2)
    (some : ∃ g, Inner w.1.n (plc r α c t g).1 ∧ w.1.col g = a) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m} (hd : d ∈ palette w.1.col)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (hE : r.EpochsBetween (1 + darkEpochs J N) t T) : False := by
  have D := Z.opn.duo
  have tm := Z.team Z.late le_rfl
  have h1 := home _ _ (D.lead t)
  have h2 := home _ _ (D.lead' t)
  obtain ⟨⟨m, hm, mc⟩, m', hm', mc'⟩ : (∃ k ∈ halfOf (plc r α c s₀) b, w.1.col k = a) ∧ ∃ k ∈ halfOf (plc r α c s₀) b', w.1.col k = a := by
    obtain ⟨g, hg, gc⟩ := some
    rcases Z.split hg with h | h
    · exact ⟨⟨g, h, gc⟩, S.both Z.symm ap two home ra hp hd hI h gc⟩
    · exact ⟨S.both Z ap two home ra hp hd hI h gc, ⟨g, h, gc⟩⟩
  have am : a ∈ palette w.1.col := mc ▸ mem_palette _ _
  have rm := rank_other Z.card (.inr ⟨rfl, rfl⟩) am ra
  obtain ⟨em, data⟩ := S.data Z.symm hm mc
  obtain ⟨em', data'⟩ := S.data Z hm' mc'
  have hmi := Z.inner hm t
  have hmi' := Z.inner hm' t
  have pend : ∀ g, Inner w.1.n (plc r α c t g).1 → w.1.col g = a → tgt r α c t g ≠ plc r α c t g := fun g hg gc h => by
    obtain ⟨-, h1, -, h2⟩ := S.la g hg gc
    rw [h] at h2; linarith
  have y := (S.called Z.symm data (em ▸ pend m hmi mc) h1.1).resolve_right fun h => by
    have := h.2; rw [← em] at this; linarith [(S.la m hmi mc).2.2.2]
  have y' := (S.called Z data' (em' ▸ pend m' hmi' mc') h2.1).resolve_right fun h => by
    have := h.2; rw [← em'] at this; linarith [(S.la m' hmi' mc').2.2.2]
  -- two followers of rank `1` in the half of `l`
  obtain ⟨u, hu, uν⟩ := Z.side.ex
  obtain ⟨v, hv, vν, vu⟩ := Z.side.three u hu uν
  have nc : ∀ {i}, i ∈ halfOf (plc r α c s₀) b → i ≠ ν → w.1.col i ≠ a := fun h h' hc => h' (S.data Z.symm h hc).1
  have uc := nc hu uν
  -- `m` is under its row
  have gp : ∀ i, gap w.1.col (plc r α c t) X i = (plc r α c t i).2 + below w.1.col i - X := fun i => by unfold gap; rw [row_below]; ring
  have ml : (plc r α c t m).2 < X - 5 / 2 := by
    obtain ⟨d, hd, h | h | ⟨-, -, f, hf, hfd, h3, h4, h5⟩⟩ := lead_spot tm hp hd hI (fun d hd => by
      by_cases h : d = a
      · exact ⟨m, hmi.foll, mc.trans h.symm⟩
      · exact ⟨u, (Z.inner hu t).foll, rk_eq_of_mem (mem_palette _ _) hd ((rm _ (mem_palette _ _) uc).trans (rm d hd h).symm)⟩) (D.lead t) h1.1
    · exfalso
      by_cases hda : d = a
      · rw [hda, ra] at h; unfold row at h; norm_num at h; linarith
      · rw [rm d hd hda] at h; unfold row at h; norm_num at h; linarith
    · linarith
    · have hfi := inner_of tm hf
      by_cases hda : d = a
      · have fc := hfd.trans hda
        by_cases ho : Own b (plc r α c t f).1
        · have e1 : f = m := (S.data Z.symm (Z.mem hfi ho) fc).1.trans em.symm
          have := h3 ho
          rw [e1, gp, (S.la m hmi mc).1] at this; linarith
        · exact absurd (h5 m hmi.foll (mc.trans hda.symm)) (not_le.2 (SevenOwnRank.own_closer tm D.even (D.lead t).1 hmi.foll hf (Z.own hm) ho))
      · have h0 : gap w.1.col (plc r α c t) X f = 0 := by
          obtain ⟨e1, e2⟩ := S.mu f hfi (by rw [hfd]; exact hda)
          rw [gp, e1, e2]; ring
        by_cases ho : Own b (plc r α c t f).1
        · linarith [h3 ho]
        · linarith [h4 ho]
  have at0 : ∀ {i}, i ∈ halfOf (plc r α c s₀) b → Inner w.1.n (plc r α c 0 i).1 ∧ Own b (plc r α c 0 i).1 := fun {i} h => by
    have hi := D.inner 0 (Z.inner h t)
    exact ⟨hi, by rw [← D.column t hi]; exact Z.own h⟩
  have M : Duet r α c a b l l' m u v := ⟨ra, rm, cl, cl', ⟨(at0 hm).1, mc, (at0 hm).2⟩, ⟨(at0 hu).1, uc, (at0 hu).2⟩, ⟨(at0 hv).1, nc hv vν, (at0 hv).2⟩, Ne.symm vu⟩
  have low : ∀ {β q}, (plc r α c t q).1 = β → (tgt r α c t q).1 = β → β ≠ 0 → (tgt r α c t q).2 ≤ (plc r α c t q).2 → (plc r α c t q).2 ≤ X → SevenLastLeadOne.Lead r α c X β q t := fun {β q} h1 h2 h0 h3 h4 =>
    ⟨by rw [h1, offs_base h0], by rw [h1, h2, offs_base h0]; exact min_le_right _ _, h3, h4⟩
  have dn : (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
    rcases home_down Z.side.flow Z.late (by simp only [h1.1, offs_base D.b0, neg_zero]) (by simp only [h1.2, offs_base D.b0, neg_zero]) with h | h
    exacts [h.le, h.1]
  have dn' : (tgt r α c t l').2 ≤ (plc r α c t l').2 := by
    rcases home_down Z.side'.flow Z.late (by simp only [h2.1, offs_base D.b0', neg_zero]) (by simp only [h2.2, offs_base D.b0', neg_zero]) with h | h
    exacts [h.le, h.1]
  refine Sunk.ends (X := X) (m := m) (u := u) (v := v) ⟨fun i hi hc => ?_, fun i hi hc => ⟨?_, sink i hi⟩, ml, low h1.1 h1.2 D.b0 dn (by linarith [y.2]), low h2.1 h2.2 D.b0' dn' (by linarith [y'.2]), y.2, y'.2⟩
    Z.opn M Z.card hH hN hJ (epochs_fewer hE (by omega))
  · have h3 := (S.mu i hi hc).2
    have h4 : tgt r α c t i = plc r α c t i := (Z.split hi).elim (fun h => (data i h fun h' => hc (by rw [h', ← em]; exact mc)).2.1) fun h => (data' i h fun h' => hc (by rw [h', ← em']; exact mc')).2.1
    rw [h4]; exact ⟨h3, h3⟩
  · exact (Z.split hi).elim (fun h => two_floor Z.symm S h hc) fun h => two_floor Z S h hc

/-! ## 6. The smaller residual -/

/-- **What is left of `LeadHues`**: under the level `X` of a final view of a leader no colour `a` is `Parted`, one configuration. -/
def LeadLoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  LeadHues r α c b b' l l' t ∧ ∀ X, (∃ β p d, Leads (plc r α c t) β p ∧ d ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) →
    ∀ a ∈ palette w.1.col, ¬ Parted r α c X a t

/-- It is part of `LeadHues`. -/
theorem LeadLoose.hues (h : LeadLoose r α c b b' l l' t) : LeadHues r α c b b' l l' t := h.1

/-- **What `LeadLoose` says of the followers**: there is a final view, and under its level each colour `a` has a follower outside `offRows`, or a follower of another colour is off its row. -/
theorem LeadLoose.cases (h : LeadLoose r α c b b' l l' t) : ∃ X, (∃ β p d, Leads (plc r α c t) β p ∧ d ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) ∧
    ∀ a ∈ palette w.1.col, (∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0) ∨ ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i = a ∧ i ∉ offRows r α c X t := by
  obtain ⟨⟨⟨-, X, hv, -⟩, -⟩, h2⟩ := h
  refine ⟨X, hv, fun a ha => by_contra fun hno => ?_⟩
  push Not at hno
  exact h2 X hv a ha ⟨hno.1, hno.2⟩

/-- **`Parted` ends the start in time**, for the colour `a` of `l'`, whatever its rank. -/
theorem Parted.ends (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (P : Parted r α c X a t) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (sink : AllSink r α c t) (two : TwoPending r α c t)
    (ap : Two r α c X a t → ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β → tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = X - 3 / 2 →
      (plc r α c t p).2 < X - 3 / 2 ∨ X - 3 / 2 + 3 / 4 < (plc r α c t p).2)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (St : LeadStep r α c t) (cl : w.1.col l ≠ a) (cl' : w.1.col l' = a) (some : ∃ g, Inner w.1.n (plc r α c t g).1 ∧ w.1.col g = a) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m} (hd : d ∈ palette w.1.col)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (hm : ∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) (hm' : ∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t)
    (hE : r.EpochsBetween (twoEpochs J N) t T) : False := by
  have tm := Z.team Z.late le_rfl
  have am : a ∈ palette w.1.col := cl' ▸ mem_palette _ _
  have ra : rk (palette w.1.col) a = 1 ∨ rk (palette w.1.col) a = 2 := by
    have h1 := rk_pos am
    have h2 := rk_le (palette w.1.col) a
    have := Z.card
    omega
  have conv : ∀ {γ}, (∃ k ∈ halfOf (plc r α c t) γ, k ∉ offRows r α c X t) → ∃ k ∈ halfOf (plc r α c s₀) γ, w.1.col k ≠ a := fun {γ} ⟨k, hk, ho⟩ => by
    obtain ⟨h1, h2⟩ := mem_half.1 hk
    have hi := inner_of tm h1
    exact ⟨k, Z.mem hi h2, fun h => ho (P.off k hi h)⟩
  rcases ra with ra | ra
  · have dips : SevenLastLeadThin.Dips r α c X a t := ⟨fun i hi => by
      by_cases h : w.1.col i = a
      · exact (P.deep tm sink hp hI hi h).1
      · rw [P.place hi h]; linarith, fun i hi h => (P.deep tm sink hp hI hi h).2.2⟩
    exact one_ends Z (P.toOne Z.card tm sink hp hI am ra) hH hN hJ home cl cl' ra (SevenLastLeadThin.Dips.few Z dips fun i h => by unfold below; rw [h, ra]; norm_num) St hp hd hI some (conv hm) (conv hm') hE
  · have W := P.toTwo Z.card tm sink hp hI am ra
    exact two_ends Z W hH hN hJ sink two (ap W) home cl cl' ra some hp hd hI hE

/-- **Such a state is not over**, so the reduction below takes out states that are not over already: both leaders are at home, some follower has the colour `a`, and its target is more than `1/4` under its row. -/
theorem Parted.not_over (P : Parted r α c X a t) (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (sink : AllSink r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hp : Leads (plc r α c t) β p) {d : Fin w.1.m} (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (hi : Inner w.1.n (plc r α c t i).1) (hc : w.1.col i = a) : ¬ Over r α c t := by
  obtain ⟨h1, -, h3⟩ := P.deep tm sink hp hI hi hc
  rintro (h | h | ⟨H, h, -⟩)
  · obtain ⟨-, -, Ξ, ⟨Sv, -⟩ | F, -⟩ := (Service.clean_iff D.n5 D.two w.2.2.2).1 h
    · rcases (Sv.foll i hi.foll).2 with ⟨h4, -⟩ | ⟨-, -, -, β', q, hq, ho, h5, -⟩
      · have h4 : tgt r α c t i = plc r α c t i := h4
        rw [h4] at h3; linarith
      · change plc r α c t q = signalFor w.1.col (plc r α c t) β' Ξ i at h5
        have z := (tm.way_facts (col := w.1.col) (Ξ := Ξ) hq.1 hi.foll ho zero_le_one le_rfl).2.2.2.2.2.1 (by rw [onWay_one, ← h5]; exact home _ _ hq)
        exact one_ne_zero z
    · have R : SevenHaltSix.Reads w.1.col (plc r α c t) Ξ := ⟨fun f hf h0 => by
          obtain ⟨β', q, hq, hq', hto, -⟩ := F.back f hf h0
          exact ⟨β', hq.1, fun k hk hkc => hq'.2.2 k hk (hkc.trans hq'.2.1), hto⟩, fun f g hf hg h1 h2 => (F.order g hg (.inl h2)).1 f hf (.inl h1)⟩
      obtain rfl : Ξ = X := SevenHaltSix.reads_eq tm (D.cells t) n6 D.even R (SevenHaltSix.reads_of_final tm hp hI)
      have h4 : |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4 := (F.foll i hi.foll).2.2
      rw [row_below] at h4
      linarith [(abs_le.1 h4).1]
  · have h4 : offs b (plc r α c t l).1 = 2 / 5 := (h b l (D.lead t)).1.1
    rw [home _ _ (D.lead t), offs_base D.b0] at h4; norm_num at h4
  · exact no_homeX home (SevenMixed.home_x.1 ⟨H, h⟩)

/-- **`LeadHues` with two colours**: the start is over in time, or `LeadLoose` holds. -/
theorem over_or_leadLoose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (two : TwoPending r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (St : LeadStep r α c t) (L : LeadHues r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (twoEpochs J N) t T) : (∃ x ≤ T, Over r α c x) ∨ LeadLoose r α c b b' l l' t := by
  by_cases hno : ∃ x ≤ T, Over r α c x
  · exact .inl hno
  refine .inr ⟨L, fun X ⟨β, p, d, hp, hd, hI⟩ a ha P => ?_⟩
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun x h1 h2 => hno ⟨x, h1, h2⟩⟩
  have st : s₀ ≤ t := S.root.trans S.late
  have JK := S.order fun β p h => by rw [(home β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have E₁ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold twoEpochs darkEpochs; omega)
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN E₁ st S.rest JK S.first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN E₁ st S.rest (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) S.first
  have Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T := ⟨O, n8, card, epochs_le hE, st, S₁, S', fun v h1 h2 => (JK v h1 h2).1, S.rest⟩
  have tm := Z.team st le_rfl
  obtain ⟨⟨-, X', ⟨β', p', d', hp', -, hI'⟩, -, hm, hm', -⟩, hne⟩ := L
  obtain rfl : X' = X := SevenHaltSix.reads_eq tm (D.cells t) (by omega) D.even (SevenHaltSix.reads_of_final tm hp' hI') (SevenHaltSix.reads_of_final tm hp hI)
  have some : ∀ q, q = l ∨ q = l' → w.1.col q = a → ∃ g, Inner w.1.n (plc r α c t g).1 ∧ w.1.col g = a := fun q hq h => by
    obtain ⟨g, hg, hgc⟩ := pres q hq
    exact ⟨g, D.inner t hg, hgc.trans h⟩
  have mem : a = w.1.col l ∨ a = w.1.col l' := by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h3 : ({a, w.1.col l, w.1.col l'} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [ha, mem_palette _ _, mem_palette _ _]
    have h4 := Finset.card_le_card h3
    rw [card, Finset.card_eq_three.2 ⟨a, _, _, h1, h2, hne, rfl⟩] at h4
    omega
  rcases mem with h | h
  · exact P.ends Z.symm hH.symm hN hJ S.loose.sink two (fun W => two_apart O Z.le W S home) home St (fun h' => hne (h.symm.trans h'.symm)) h.symm (some l (.inl rfl) h.symm) hp hd hI hm' hm hE
  · exact P.ends Z hH hN hJ S.loose.sink two (fun W => two_apart O Z.le W S home) home St (fun h' => hne (h'.trans h)) h.symm (some l' (.inr rfl) h.symm) hp hd hI hm hm' hE

/-- **What is left with two colours**: `SevenLastLeadOne.BareHues` with `LeadLoose` in the place of `LeadHues`. -/
def BareLoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (SevenLastBareJoin.HomeSmall r α c b b' l l' t ∨ SevenLastBareJoin.HomeSmall r α c b' b l' l t)) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeadLoose r α c b b' l l' t ∧ Present r α c l l'))

/-- `BareLoose` is part of `BareHues`. -/
theorem BareLoose.hues (h : BareLoose r α c b b' l l' s T) : BareHues r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩ := h
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr ⟨two, quiet, home, St, L.hues, pres⟩⟩]

/-- The epochs of the reductions. -/
def looseEpochs (n κ : ℕ) (d H : ℝ) (J N S : ℕ) : ℕ := huesEpochs n κ d H J N S + twoEpochs J N

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareLoose` at the first last step. -/
theorem over_or_bareLoose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (looseEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ x ≤ T, Over r α c x) ∨ BareLoose r α c b b' l l' s T := by
  have left := fun T' => SevenLastLeadOne.over_or_bareHues (T := T') D n8 hF hH hN hJ card K
  unfold looseEpochs at hE
  generalize huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨x, hx, h⟩ | ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩
  · exact .inl ⟨x, hx.trans T1, h⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, .inl h⟩
  · exact (over_or_leadLoose D n8 hF hH hN hJ card S two home St L pres (epochs_earlier tT hE₂)).imp id fun h => ⟨s₀, t, tT.trans T1, S, .inr ⟨two, quiet, home, St, h, pres⟩⟩

/-- **The same from the start of a run** in a frame with no leader outside at time `0`. -/
theorem start_or_bareLoose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (looseEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ x ≤ T, Over r α c x) ∨ BareLoose r α c b b' l l' 0 T := by
  have left := over_or_bareLoose D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize looseEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE


end run
end SevenLastLeadHues
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
