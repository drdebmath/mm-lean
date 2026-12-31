module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadLoose

@[expose] public section

/-!
# Even teams, two colours: `LeadLoose` is over in time for `n = 8` too, so for every even `n ≥ 8`

Hub task 7954, after 7934 (`SevenLastLeadLoose.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **`LeadEight`, the residual of 7934 for `n = 8`, is closed; with two colours `BareAstray` is what is left of
`start_or_bareEight`.**

`SevenLastLeadLoose.LeadEight` is a state at the first last step `t` after a rest at `s₀`: `LeadLoose`, `n = 8`, and for the level `X` of a final view of a leader kind (A), `Firsts` (every resting follower exactly on its row and outside
`offRows` is `SevenLastPending.First`), or kind (B), `Narrow` (the colour `a` of rank `1` sinks, and in the half of its leader a follower of the other colour is under its row).

## Results

1. **Kind (B)** (`eight_narrow`), every even `n ≥ 8`: one follower of the other colour in the half of the other leader is enough for `SevenLastLeadLoose.Hush`, where 7934 used two.
2. **Kind (A)** (`EightView.ends`), `n = 8`: the state can not be excluded here, but it always has five followers (`EightQuad`) that keep every leader without a good view after one epoch (`EightPin.ends`).
3. So **`LeadLoose` ends the start in time for every even `n ≥ 8`** (`over_of_leadLoose_eight`), and so does `LeadEight` (`over_of_leadEight`).
4. **`start_or_bareAstray`**, every even `n ≥ 8`: over in time, or `BareAstray`.  It is `start_or_bareEight` without the disjunct `LeadEight`, with the same number of epochs.  `BareAstray` is contained in `BareEight` (`BareAstray.eight`).  A state of
   kind (B) at such a `t` is not over at `t` (`SevenLastLeadLoose.Field.not_over`), so the reduction does not only take out states that are over already.  It is not claimed that a run reaches such a state.

## Why

**Kind (B).**  Let `l` have the colour `a`, and let `g`, of the other colour, be under its row `X - 5/2` in the half of `l`.
* That half has a second follower `j` of the other colour: else two others of the half have the colour `a`, are on their rows and pending, and then no follower of the half is under its row (`two_pend`).  `j` is on its row.
* Let `u` be a follower of the other colour in the half of `l'`.  It is closer to `b'` than `g` and `j`, so while the leaders are at home nobody but `u` can see `g` or `j` off its row for the leader `l'`; and `g`, `j` can not both be on their rows, since
  they have one colour and two heights.  If `u` looks, it does not see them off their rows for `l'` if it takes its own colour, and it is too low for the colour `a`.  So no follower that looks moves (`EightBand.frozen`).
* So `l'` never has a good view (`EightHush.bright`), and `SevenLastAloneAfter.dark_over` applies.

**Kind (A), the five followers.**  Rank `1` for `f`, `h`, `g`, `g'` and rank `2` for `m`.  `f` rests on its row; `h` is on its row with a target under it; `m` and its target are within `1/4` of its row; `g` is closer to `b`, and `g'` closer to `b'`, than
both `f` and `h`.  Then `f` and `h` are never seen off their rows as the closest ones, so every reading of the level gives `X`, `f` stays, `m` stays within `1/4` of its row, and `h`, once under its row, does not come back.  From then on no leader has
a good view.

**Kind (A), why they are there.**  Each half has exactly three followers (`half_card_eight`).  Give each one a code: under its row, over it, on it and pending, on it and at rest; and its rank.
* Under its row: the closest one of its colour in its half.  Over its row: its colour does not occur in the other half, and it is the only one in its half.  All followers off their rows have one colour.
* At most one follower of each colour is at rest on its row (`rest_one`), since the leaders have different colours.
* Pending on its row with rank `2`: it is the nearest one of its half (`two_near`).  Two pending ones on their rows: `two_pend`.
* A half with one under its row, one pending on its row and one at rest on its row: the first is the nearest one, and it and the second have rank `1` (`three_kinds`).
* The three followers of a half do not all have rank `2` (`not_all_two`).
These rules leave finitely many pairs of codes, and in each of them the five followers are found (`eight_count`, a finite check by the kernel, `decide +kernel`).  A small script made the same check before; it is not part of the proof.

## Status table

*Scene*, *Duo*, *Open*, *Two colours*, *Stop*, *Team*, *At home*, *Home*, *Final*, *Present*, *Field*, *Rank `x`* are as in `SevenLastLeadLoose.lean`: *Duo* is an admitted run, `n ≥ 5` even, a pair of bases with their leaders; *Open* is *Duo*, a frame at
the start, and the start is not over up to `T`; *Scene* is *Open*, `n ≥ 8`, two colours, both `Side`s from the rest `s₀` to `t ≤ T`, leaders `Indoors`; *Bounds* are `hF` (frame), `hH : Low`, `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`,
`hJ : H + 8 κ + 10 ≤ J δ/α`, `κ` the number of colours; *Bounds-* is the same without `hF`.  *Band* is `EightBand`, *Quad* is `EightQuad`.  *View* is `V : EightView`: *Scene*, no target of a follower above its place, *Home*, *Final*, `Firsts`, leaders of
different colours, *Present*.  *Row* is `EightRow`: the three followers of a half in order.

| Statement | Hypotheses | Status |
|---|---|---|
| `mem_eightHalves`, `eight_count`, `eight_pick`, `eight_zero` | none, or the Boolean conditions on codes | PROVED, finite |
| `eight_closer` | *Duo*, *Team*, a follower of each half | PROVED |
| `EightBand.gap2`, `.same` | *Band*, colours other than `a` | PROVED |
| `EightBand.frozen` | *Band*, *Duo*, *Team*, *At home*, `EightHush`, `i` a follower, `hT : Turn` of `i` | PROVED, one look |
| `EightHush.no_home`, `.bright` | `EightHush`, *Duo*, *Band*; `bright`: a leader with a good view | PROVED |
| `EightHush.next` | `EightHush`, *Open*, *Band*, `t ≤ T` | PROVED, one event |
| `EightHush.ends` | `EightHush` at `s`, *Open*, *Band*, *Two colours*, *Bounds-*, `darkEpochs J N` epochs from `s` to `T` | PROVED: the start cannot stay open |
| **`eight_narrow`** | *Field*, *Rank 1*, *Bounds-*, `l` of the colour `a`, `l'` not, `g` of the half of `b`, not of the colour `a`, under its row; `darkEpochs J N` epochs from `t` to `T` | PROVED: the start cannot stay open |
| `EightQuad.gap1`, `.gap2`, `.guard` | *Quad*; `guard`: *Duo*, a leader | PROVED |
| `EightPin.look` | `EightPin`, *Quad*, *Duo*, *Team*, *At home*, a follower `i` at rest, `hT : Turn` of `i` | PROVED, one look |
| `EightPin.no_home`, `.bright` | `EightPin`, *Duo*, *Quad*; `bright`: a leader with a good view | PROVED |
| `EightPin.next` | `EightPin`, *Open*, *Quad*, `t ≤ T` | PROVED, one event |
| **`EightPin.ends`** | `EightPin` at `s`, *Open*, *Quad*, *Two colours*, *Bounds-*, `twoEpochs J N` epochs from `s` to `T` | PROVED: the start cannot stay open |
| `EightView.symm`, `.tm`, `.near`, `.rank`, `.under`, `.above`, `.above_none`, `.above_one`, `.not_off`, `.rest_one`, `.pend`, `.two_near`, `.stays`, `.range`, `.lead` | *View*; followers of the named halves, off or on their rows as named (`not_off`: no *View*) | PROVED |
| `EightView.three_kinds` | *View*, `u`, `q`, `f` of the half of `b'`, one of them the nearest one; `u` under its row, `q` on its row and pending, `f` on its row and at rest | PROVED |
| `EightView.not_all_two` | *View*, `f`, `q` of the half of `b'`, not the nearest one; `f`, `q` and the nearest one of rank `2`; `f` on its row and at rest, `q` over its row | PROVED: impossible |
| `eightKind_spec`; `half_card_eight` | none; *Duo*, *Team*, `n = 8` | PROVED |
| `EightView.row_ex`, `.same_hue`, `.hue_one`, `.hue_two`, `.hue_off`, `.half_ok`, `.cross_ok` | *View*; `row_ex`: `n = 8`; `half_ok`, `cross_ok`: *Row* | PROVED |
| **`EightView.ends`** | *View*, `n = 8`, *Bounds-*, `twoEpochs J N` epochs from `t` to `T` | PROVED: the start cannot stay open |
| **`over_of_leadLoose_eight`** | *Duo*, `n ≥ 8`, *Bounds*, *Two colours*, *Stop*, `two : TwoPending`, *Home*, `St : LeadStep`, `L : LeadLoose`, *Present*, `twoEpochs J N` epochs from `t` to `T` | PROVED, over time |
| **`over_of_leadEight`** | the same with `L : LeadEight`, which has `n = 8` | PROVED, over time |
| **`over_or_bareAstray`**, **`start_or_bareAstray`** | *Duo*, `n ≥ 8`, *Bounds*, *Two colours*; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); `eightEpochs` epochs | PROVED, over time; `BareAstray` is OPEN |
| `BareAstray.eight` | `BareAstray` | PROVED: containment |
| `EightCode`, `eightHalf`, `eightCross`, `eightPick`, `eightCodes`, `eightHalves`, `EightBand`, `EightHush`, `EightQuad`, `EightPin`, `EightView`, `eightKind`, `eightCodeOf`, `EightRow` | | DEFINED |

`EightBand` and `EightHush` follow `SevenLastLeadLoose.Band` and `Hush`; `EightPin.ends` follows `SevenLastLeadHues.Dim.ends`.

**Not covered here.**

* **`BareAstray`**: `Astray` with `HomeSmall`, so **`OutFar` and `InLess`**, as `SevenLastBareJoin.lean` leaves them, for every even `n ≥ 8`.
* Whether a run reaches a state `LeadEight`, and whether `LeadHues` and `Parted` hold together in a state that a run reaches at such a `t`, is not known.
* **`LeadBad` with three or more colours**, and **`WithinBad`** (kind (W), three or more colours): nothing new is proved.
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

namespace SevenLastLeadEight

/-! ## 0. The finite count for halves of three followers -/

/-- The code of a follower: `0` under its row, `1` over it, `2` on it and pending, `3` on it and at rest; and whether its colour has rank `1`. -/
abbrev EightCode := Fin 4 × Bool

/-- What holds for the codes of a half, from the nearest follower to the farthest one. -/
def eightHalf (h : Fin 3 → EightCode) : Bool := decide
  ((∀ i j, j < i → (h i).1 = 0 → (h j).2 ≠ (h i).2) ∧ (∀ i j, i ≠ j → (h i).1 = 3 → (h j).1 = 3 → (h i).2 ≠ (h j).2) ∧ (∀ i, (h i).1 = 2 → (h i).2 = false → i = 0) ∧
    (∀ i j, (h i).1 = 1 → (h j).1 = 1 → i = j) ∧ (∀ i j, (h i).1 < 2 → (h j).1 < 2 → (h i).2 = (h j).2)) &&
  decide (∀ i j, i ≠ j → (h i).1 = 2 → (h j).1 = 2 → (i = 0 ∨ j = 0) ∧ (h i).2 = true ∧ ∀ u, u ≠ i → u ≠ j → (h u).1 ≠ 0) &&
  decide (∀ u p f, (h u).1 = 0 → (h p).1 = 2 → (h f).1 = 3 → u = 0 ∧ (h u).2 = true ∧ (h p).2 = true) && decide (¬ ∀ i, (h i).2 = false)

/-- What holds for the codes of the two halves together. -/
def eightCross (h k : Fin 3 → EightCode) : Bool := decide
  ((∀ i j, (h i).1 = 1 → (k j).2 ≠ (h i).2) ∧ (∀ i j, (k i).1 = 1 → (h j).2 ≠ (k i).2) ∧ (∀ i j, (h i).1 = 3 → (k j).1 = 3 → (h i).2 ≠ (k j).2) ∧
    (∀ i j, (h i).1 < 2 → (k j).1 < 2 → (h i).2 = (k j).2) ∧ ((∃ i, (h i).2 = false) ∨ ∃ i, (k i).2 = false))

/-- The five followers of `EightQuad`, in codes. -/
def eightPick (h k : Fin 3 → EightCode) : Bool := decide
  (∃ i j, (h i).2 = true ∧ (k j).2 = true ∧ ((∃ u, i < u ∧ h u = (3, true)) ∨ ∃ u, j < u ∧ k u = (3, true)) ∧ ((∃ u, i < u ∧ h u = (2, true)) ∨ ∃ u, j < u ∧ k u = (2, true)) ∧
    ((∃ u, (h u).2 = false ∧ ((h u).1 = 3 ∨ u ≠ 0)) ∨ ∃ u, (k u).2 = false ∧ ((k u).1 = 3 ∨ u ≠ 0)))

/-- All codes of one follower. -/
def eightCodes : List EightCode := [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false), (3, true), (3, false)]

/-- All codes of a half that satisfy `eightHalf`. -/
def eightHalves : List (Fin 3 → EightCode) := (eightCodes.flatMap fun x => eightCodes.flatMap fun y => eightCodes.map fun z => ![x, y, z]).filter eightHalf

theorem mem_eightHalves {h : Fin 3 → EightCode} (hh : eightHalf h = true) : h ∈ eightHalves := by
  have all : ∀ x : EightCode, x ∈ eightCodes := by decide
  have e : h = ![h 0, h 1, h 2] := by ext i <;> fin_cases i <;> rfl
  refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨h 0, all _, List.mem_flatMap.2 ⟨h 1, all _, List.mem_map.2 ⟨h 2, all _, e.symm⟩⟩⟩, hh⟩

theorem eight_count : (eightHalves.all fun h => eightHalves.all fun k => !eightCross h k || eightPick h k) = true := by decide +kernel

/-- **Two halves of three followers in kind (A) contain the five followers of `EightQuad`.** -/
theorem eight_pick {h k : Fin 3 → EightCode} (hh : eightHalf h = true) (hk : eightHalf k = true) (hc : eightCross h k = true) : eightPick h k = true := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 eight_count h (mem_eightHalves hh)) k (mem_eightHalves hk)
  rw [hc] at h1
  simpa using h1

theorem eight_zero : ∀ u q f : Fin 3, u ≠ q → u ≠ f → q ≠ f → 0 = u ∨ 0 = q ∨ 0 = f := by decide

end SevenLastLeadEight

noncomputable section

open scoped Classical

namespace SevenLastLeadEight

open SevenSpan (plc tgt)
open SevenMixed (Duo Turn Snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink)
open SevenLooseHalt (inner_of ne_of)
open SevenHaltSix (lev_ne only_one)
open SevenLooseHalves (folls mem_folls)
open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastPending (Present TwoHues)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side side_of pending_call)
open SevenLastManyLeader (Sent levels)
open SevenLastTrueLeft (home_down unsent)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastLeadRest (stop_apart)
open SevenLastLeadBad (lead_spot)
open SevenLastLeadFew (twoEpochs)
open SevenLastLeadHues (row_below rank_other no_homeX Parted LeadLoose BareLoose looseEpochs)
open SevenOver (HomeX WaitX)
open SevenLastAloneAfter (Dark darkEpochs)
open SevenLastManyAfter (mix_up mix_dn mix_up' mix_dn')
open SevenLastLeadLoose (off_gap gap_below nown closer sent two_pend Firsts Viewed Sinks LeadEight BareAstray BareEight split at_t)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β X H : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g g' h i j k m p q u ν ν' : Fin w.1.n} {s₀ s t T N J : ℕ} {a d : Fin w.1.m}

/-! ## 1. `Narrow`: one follower of the other colour in the half of its leader is enough -/

/-- **The team**: `l` has the colour `a` of rank `1`, `l'` has not; `g` and `j` are in the half of `l`, `u` is in the one of `l'`, all three not of the colour `a`; `k` has the colour `a`.  This is `SevenLastLeadLoose.Band` with
one follower `u` in the place of two. -/
structure EightBand (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (b b' : ℝ) (l l' g j u k : Fin w.1.n) : Prop where
  ra : rk (palette w.1.col) a = 1
  rm : ∀ d ∈ palette w.1.col, d ≠ a → rk (palette w.1.col) d = 2
  cl : w.1.col l = a
  cl' : w.1.col l' ≠ a
  hg : Inner w.1.n (plc r α c 0 g).1 ∧ w.1.col g ≠ a ∧ Own b (plc r α c 0 g).1
  hj : Inner w.1.n (plc r α c 0 j).1 ∧ w.1.col j ≠ a ∧ Own b (plc r α c 0 j).1
  hu : Inner w.1.n (plc r α c 0 u).1 ∧ w.1.col u ≠ a ∧ Own b' (plc r α c 0 u).1
  hk : Inner w.1.n (plc r α c 0 k).1 ∧ w.1.col k = a
  gj : g ≠ j

/-- **The state from the last step on**: `j` rests on its row `X - 5/2`, `g` rests at `h` under it and `u` at `y`, both at most `1/4` off; no place and no target of a follower is under `X - 5`; no leader goes in or up. -/
structure EightHush (r : SepERun (axesAt δ) program w.1 w.junk) (α c X h y : ℝ) (b b' : ℝ) (l l' g j u : Fin w.1.n) (t : ℕ) : Prop where
  mg : (plc r α c t g).2 = h ∧ (tgt r α c t g).2 = h
  mj : (plc r α c t j).2 = X - 5 / 2 ∧ (tgt r α c t j).2 = X - 5 / 2
  mu : (plc r α c t u).2 = y ∧ (tgt r α c t u).2 = y
  low : ∀ i, Inner w.1.n (plc r α c t i).1 → X - 5 ≤ (plc r α c t i).2 ∧ X - 5 ≤ (tgt r α c t i).2
  hh : X - 11 / 4 ≤ h ∧ h < X - 5 / 2
  hy : y ≤ X - 5 / 2
  lead : SevenLastLeadOne.Lead r α c X b l t
  lead' : SevenLastLeadOne.Lead r α c X b' l' t

/-- A follower of the half of `b'` is closer to `b'` than one of the half of `b`. -/
theorem eight_closer (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hi : Inner w.1.n (plc r α c 0 i).1) (ho : Own b' (plc r α c 0 i).1) (hf : Inner w.1.n (plc r α c 0 f).1) (ho' : Own b (plc r α c 0 f).1) :
    |(plc r α c t i).1 - b'| < |(plc r α c t f).1 - b'| :=
  SevenOwnRank.own_closer tm D.even (D.lead' t).1 (D.inner t hi).foll (D.inner t hf).foll (by rw [D.column t hi]; exact ho) fun h =>
    D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (D.inner t hf).foll) (by rw [D.column t hf]; exact ho') h)

namespace EightBand

theorem gap2 (M : EightBand r α c a b b' l l' g j u k) {x : Fin w.1.n → ℝ × ℝ} (h : w.1.col i ≠ a) : gap w.1.col x X i = (x i).2 + 5 / 2 - X := by
  rw [SevenLastFalls.gap_eq, M.rm _ (mem_palette _ _) h]; push_cast; ring

theorem same (M : EightBand r α c a b b' l l' g j u k) (h : w.1.col i ≠ a) (h' : w.1.col p ≠ a) : w.1.col i = w.1.col p :=
  rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ((M.rm _ (mem_palette _ _) h).trans (M.rm _ (mem_palette _ _) h').symm)

/-- **While both leaders are at home, a follower that looks stays.**  For `u` itself: if it takes the other colour for its own, then `g` and `j` are not closer to the base of `l'`; and it is too low for the colour `a`. -/
theorem frozen (M : EightBand r α c a b b' l l' g j u k) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) {h y : ℝ}
    (S : EightHush r α c X h y b b' l l' g j u t) (hi : Inner w.1.n (plc r α c t i).1) {ρ : ℝ} {z : ℝ × ℝ} (hT : Turn w.1.col (plc r α c t) i ρ z) : z.2 = (plc r α c t i).2 := by
  rcases SevenLastFalls.look_read tm D.even hi.foll hT home with rfl | ⟨d, Y, V, -⟩
  · rfl
  exfalso
  obtain ⟨g1, -⟩ := S.mg
  obtain ⟨j1, -⟩ := S.mj
  obtain ⟨u1, -⟩ := S.mu
  obtain ⟨h1, h2⟩ := S.hh
  have hy := S.hy
  have own := abs_le.1 V.own.1
  have r1 : d = a → row Y (rk (palette w.1.col) d) = Y - 3 / 2 := fun h => by rw [h, M.ra]; unfold row; norm_num
  have cg := eight_closer D tm M.hu.1 M.hu.2.2 M.hg.1 M.hg.2.2
  have cj := eight_closer D tm M.hu.1 M.hu.2.2 M.hj.1 M.hj.2.2
  have gu : g ≠ u := fun h => by rw [h] at cg; exact lt_irrefl _ cg
  have ju : j ≠ u := fun h => by rw [h] at cj; exact lt_irrefl _ cj
  by_cases hiu : i = u
  · subst hiu
    by_cases hda : d = a
    · have a1 := (abs_le.1 (V.others g gu (D.inner t M.hg.1).foll).1).2
      have a2 := (abs_le.1 (V.others g gu (D.inner t M.hg.1).foll).1).1
      rw [M.gap2 M.hg.2.1] at a1 a2
      rw [r1 hda] at own
      linarith [own.1]
    · have g0 : ∀ f, f ≠ i → Inner w.1.n (plc r α c 0 f).1 → w.1.col f ≠ a → |(plc r α c t i).1 - b'| < |(plc r α c t f).1 - b'| → (plc r α c t f).2 + 5 / 2 - Y = 0 := fun f hfi hf hc lt => by
        rw [← M.gap2 (x := plc r α c t) hc]
        by_contra h0
        obtain ⟨β, p, hp, hpc, -, -, hcl⟩ := (V.others f hfi (D.inner t hf).foll).2 h0
        have hcl := hcl (rk_eq_of_mem V.mem (mem_palette _ _) ((M.rm d V.mem hda).trans (M.rm _ (mem_palette _ _) hc).symm))
        rcases D.third hp with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · exact hc (hpc.symm.trans M.cl)
        · exact absurd hcl (not_le.2 lt)
      linarith [g0 g gu M.hg.1 M.hg.2.1 cg, g0 j ju M.hj.1 M.hj.2.1 cj]
  have no : ∀ f, |(plc r α c t u).1 - b'| < |(plc r α c t f).1 - b'| → ∀ d, d ∈ palette w.1.col → d ≠ a → ¬ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = d ∧ ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → w.1.col k = d →
      |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β| := by
    rintro f lt d hd hda ⟨β, p, hp, hpc, hcl⟩
    have e : w.1.col u = d := rk_eq_of_mem (mem_palette _ _) hd ((M.rm _ (mem_palette _ _) M.hu.2.1).trans (M.rm d hd hda).symm)
    rcases D.third hp with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hda (hpc.symm.trans M.cl)
    · exact absurd (hcl u (Ne.symm hiu) (D.inner t M.hu.1).foll e) (not_le.2 lt)
  have g0 : ∀ f, f ≠ i → Inner w.1.n (plc r α c 0 f).1 → w.1.col f ≠ a → |(plc r α c t u).1 - b'| < |(plc r α c t f).1 - b'| → (plc r α c t f).2 + 5 / 2 - Y = 0 := fun f hfi hf hc lt => by
    rw [← M.gap2 (x := plc r α c t) hc]
    by_contra h0
    obtain ⟨β, p, hp, hpc, -, hcl, -⟩ := (V.others f hfi (D.inner t hf).foll).2 h0
    exact no f lt _ (mem_palette _ _) hc ⟨β, p, hp, hpc, hcl⟩
  have row0 : d ≠ a → |(plc r α c t u).1 - b'| < |(plc r α c t i).1 - b'| → (plc r α c t i).2 = Y - 5 / 2 := fun hda lt => by
    by_contra h0
    obtain ⟨β, p, hp, hpc, -, hcl⟩ := V.own.2 fun h => h0 (by
      rw [sub_eq_zero.1 h, M.rm d V.mem hda]; unfold row; norm_num)
    exact no i lt d V.mem hda ⟨β, p, hp, hpc, hcl⟩
  by_cases hgi : g = i
  · subst hgi
    have := g0 j M.gj.symm M.hj.1 M.hj.2.1 cj
    by_cases hda : d = a
    · rw [r1 hda] at own; linarith [own.1]
    · linarith [row0 hda cg]
  · have a1 := g0 g hgi M.hg.1 M.hg.2.1 cg
    by_cases hji : j = i
    · subst hji
      by_cases hda : d = a
      · rw [r1 hda] at own; linarith [own.2]
      · linarith [row0 hda cj]
    · linarith [g0 j hji M.hj.1 M.hj.2.1 cj]

end EightBand

namespace EightHush

variable {y₀ h₀ : ℝ}

theorem no_home (S : EightHush r α c X h₀ y₀ b b' l l' g j u t) (D : Duo r α c e b b' l l') (M : EightBand r α c a b b' l l' g j u k) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, -⟩
  linarith [h1 g (D.inner t M.hg.1), h1 j (D.inner t M.hj.1), S.mg.1, S.mj.1, S.hh.2]

/-- **A good view of a leader is a final view of `l`**, both leaders are at home, and `g` or `j` is on its row in it. -/
theorem bright (S : EightHush r α c X h₀ y₀ b b' l l' g j u t) (D : Duo r α c e b b' l l') (M : EightBand r α c a b b' l l' g j u k) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ p = l ∧ ∃ d ∈ palette w.1.col, ∃ Y, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) Y ∧
      ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Y f = 0 := by
  have le : ∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0 := fun β q hq => not_lt.1 fun h => SevenMixed.out_not_snd hq h (ne_zero D.n5 D.even hq.1) p hS
  have tm := team_le D le
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β q hq => by
    refine SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (le β q hq) ?_)
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.lead.out, S.lead'.out]
  have hg := D.inner t M.hg.1
  have hj := D.inner t M.hj.1
  obtain ⟨g1, -⟩ := S.mg
  obtain ⟨j1, -⟩ := S.mj
  obtain ⟨h1, h2⟩ := S.hh
  obtain ⟨d, hd, -, Y, hI | hI⟩ := hS
  · exfalso
    have a1 := SevenLastMono.service_good tm hp hI hg.foll fun β q hq _ => home β q hq
    have a2 := SevenLastMono.service_good tm hp hI hj.foll fun β q hq _ => home β q hq
    rw [M.gap2 M.hg.2.1] at a1
    rw [M.gap2 M.hj.2.1] at a2
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> linarith
  have off : ∀ f, Inner w.1.n (plc r α c 0 f).1 → w.1.col f ≠ a → Own b (plc r α c 0 f).1 → gap w.1.col (plc r α c t) Y f ≠ 0 →
      p = l ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col f → |(plc r α c t f).1 - b| ≤ |(plc r α c t i).1 - b| := fun f hf hc ho h0 => by
    obtain ⟨γ, q, hq, a1, a2, -⟩ := off_gap tm hp hI (D.inner t hf) h0
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact ⟨by_contra fun h => hc (by rw [ite_eq_right (Ne.symm h), M.cl] at a1; exact a1.symm), a2⟩
    · exact absurd (a2 u (D.inner t M.hu.1) (M.same M.hu.2.1 hc)) (not_le.2 (eight_closer D tm M.hu.1 M.hu.2.2 hf ho))
  by_cases a1 : gap w.1.col (plc r α c t) Y g = 0
  · have a2 : gap w.1.col (plc r α c t) Y j ≠ 0 := fun a2 => by
      rw [M.gap2 M.hg.2.1] at a1; rw [M.gap2 M.hj.2.1] at a2; linarith
    exact ⟨tm, home, (off j M.hj.1 M.hj.2.1 M.hj.2.2 a2).1, d, hd, Y, hI, g, hg.foll, a1⟩
  · obtain ⟨pl, c1⟩ := off g M.hg.1 M.hg.2.1 M.hg.2.2 a1
    refine ⟨tm, home, pl, d, hd, Y, hI, j, hj.foll, by_contra fun a2 => ?_⟩
    obtain ⟨-, c2⟩ := off j M.hj.1 M.hj.2.1 M.hj.2.2 a2
    exact M.gj (only_one tm D.even (D.lead t).1 hg.foll hj.foll (c1 j hj (M.same M.hj.2.1 M.hg.2.1)) (c2 g hg (M.same M.hg.2.1 M.hj.2.1)))

theorem next (S : EightHush r α c X h₀ y₀ b b' l l' g j u t) (O : Opn r α c e b b' l l' T) (M : EightBand r α c a b b' l l' g j u k) (ht : t ≤ T) : EightHush r α c X h₀ y₀ b b' l l' g j u (t + 1) := by
  have D := O.duo
  have hH := S.no_home D M
  have L := S.lead
  have L' := S.lead'
  have out : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := fun β q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [L.out, L'.out]
  have ev : ∀ i, Inner w.1.n (plc r α c t i).1 → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∨
      ((plc r α c (t + 1) i).2 = (plc r α c t i).2 ∧ (tgt r α c (t + 1) i).2 = (plc r α c t i).2) := fun i hi => by
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · exact .inl ⟨β, b0, b1, by rw [e1, SevenOver.part_snd], by rw [e2]⟩
    refine .inr ⟨by rw [e1], ?_⟩
    by_cases ho : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, p, hp, h⟩ := ho
      rw [SevenLastMono.out_stay O ht hi hT hp h]
    · push Not at ho
      exact M.frozen D (team_le D ho) (fun β q hq => SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (ho β q hq) (out β q hq))) S hi hT
  have keep : ∀ i y, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = y ∧ (tgt r α c t i).2 = y → (plc r α c (t + 1) i).2 = y ∧ (tgt r α c (t + 1) i).2 = y := fun i y hi ⟨h1, h2⟩ => by
    rcases ev i hi with ⟨β, -, -, e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [e1, e2]; exact ⟨h1, h1⟩
  refine ⟨keep g _ (D.inner t M.hg.1) S.mg, keep j _ (D.inner t M.hj.1) S.mj, keep u _ (D.inner t M.hu.1) S.mu, fun i hi => ?_, S.hh, S.hy, ?_, ?_⟩
  · have hi := D.inner t hi
    obtain ⟨h1, h2⟩ := S.low i hi
    rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact ⟨mix_up b0 b1 h1 h2, h2⟩
    · rw [e1, e2]; exact ⟨h1, h1⟩
  · refine SevenLastLeadHues.lead_next D.symm L hH fun hS hT => ?_
    obtain ⟨tm, home, -, d, hd, Y, hI, hex⟩ := S.bright D M (D.lead t) hS
    obtain ⟨z1, z2⟩ := SevenHaltSix.final_look tm D.even (D.lead t) home hT (O.no_wait ht) hd hI hex
    refine ⟨home _ _ (D.lead t), z1, z2 fun β q hq => ?_⟩
    by_cases hc : w.1.col q = a
    · exact ⟨k, (D.inner t M.hk.1).foll, M.hk.2.trans hc.symm⟩
    · exact ⟨g, (D.inner t M.hg.1).foll, M.same M.hg.2.1 hc⟩
  · refine SevenLastLeadHues.lead_next D L' hH fun hS hT => ?_
    exact absurd ((S.bright D M (D.lead' t) hS).2.2.1 ▸ M.cl) M.cl'

/-- **From this state the start is over in time**: `l'` never has a good view. -/
theorem ends (S : EightHush r α c X h₀ y₀ b b' l l' g j u s) (O : Opn r α c e b b' l l' T) (M : EightBand r α c a b b' l l' g j u k) (card : (palette w.1.col).card = 2) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := O.duo
  have all : ∀ τ, s ≤ τ → τ ≤ T → EightHush r α c X h₀ y₀ b b' l l' g j u τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O M (by omega)
  have L := S.lead'
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by rw [card]; norm_num
  have h0 := hH.1
  obtain ⟨τ, h2, h3⟩ := SevenLastAloneAfter.dark_over (F := X - 5) (y := X - 5 / 2) (k := j) (s := s) D O.frame hH hN hJ M.hj.1
    ⟨fun τ h1 h2 => (all τ h1 h2).no_home D M, fun τ h1 h2 hS => absurd (((all τ h1 h2).bright D M (D.lead' τ) hS).2.2.1 ▸ M.cl) M.cl',
      fun τ h1 h2 i hi => ((all τ h1 h2).low i hi).1, fun τ h1 h2 => (all τ h1 h2).mj⟩
    (by rw [hκ]; constructor <;> linarith [L.top, L.down]) hE
  exact O.opn τ h2 h3

end EightHush

/-- **Rank `1` sinks, and a follower `g` of the other colour is under its row in the half of the leader `l` of the colour that sinks**: over in time, each even `n ≥ 8`.  The half has a second follower of the other colour, since two
pending followers on their rows leave no other one of their half under its row (`two_pend`). -/
theorem eight_narrow (W : SevenLastLeadLoose.Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (cl : w.1.col l = a) (cl' : w.1.col l' ≠ a) (hg : g ∈ halfOf (plc r α c s₀) b) (gc : w.1.col g ≠ a) (low : gap w.1.col (plc r α c t) X g < 0)
    (hE : r.EpochsBetween (darkEpochs J N) t T) : False := by
  have Z := W.Z
  have D := Z.opn.duo
  obtain ⟨b1, b2⟩ := W.below1 ra
  have hgi := Z.inner hg t
  have part : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0 := ⟨g, hgi, gc, low.ne⟩
  obtain ⟨j, hj, jc, gj⟩ : ∃ j ∈ halfOf (plc r α c s₀) b, w.1.col j ≠ a ∧ g ≠ j := by
    by_contra hno
    push Not at hno
    obtain ⟨i, hi, j, hj, ij, ig, jg⟩ : ∃ i ∈ halfOf (plc r α c s₀) b, ∃ j ∈ halfOf (plc r α c s₀) b, i ≠ j ∧ i ≠ g ∧ j ≠ g := by
      by_cases gν : g = ν
      · obtain ⟨q, hq, qν⟩ := Z.side.ex
        obtain ⟨f, hf, fν, fq⟩ := Z.side.three q hq qν
        exact ⟨q, hq, f, hf, Ne.symm fq, gν ▸ qν, gν ▸ fν⟩
      · obtain ⟨f, hf, fν, fg⟩ := Z.side.three g hg gν
        exact ⟨ν, Z.side.flow.mem, f, hf, Ne.symm fν, Ne.symm gν, fg⟩
    have key : ∀ i ∈ halfOf (plc r α c s₀) b, i ≠ g → gap w.1.col (plc r α c t) X i = 0 ∧ tgt r α c t i ≠ plc r α c t i := fun i hi ig => by
      have ic : w.1.col i = a := by_contra fun h => ig (hno i hi h).symm
      have h1 := W.flat part (Z.inner hi t) ic
      have h2 := W.deep (Z.inner hi t) ic
      exact ⟨by rw [gap_below, h1]; ring, fun h => by rw [h, h1] at h2; linarith⟩
    obtain ⟨i1, i2⟩ := key i hi ig
    obtain ⟨j1, j2⟩ := key j hj jg
    exact absurd ((two_pend Z.symm hi hj ij i1 j1 i2 j2).2.2 g hg (Ne.symm ig) (Ne.symm jg)) (not_le.2 low)
  obtain ⟨u, hu, uc⟩ := W.hm'
  obtain ⟨k, hk, kc⟩ := W.some
  have at0 : ∀ {γ i}, i ∈ halfOf (plc r α c s₀) γ → Inner w.1.n (plc r α c 0 i).1 ∧ Own γ (plc r α c 0 i).1 := fun {γ i} hi => by
    have h := Z.inner hi 0
    exact ⟨h, by rw [← D.column t h]; exact Z.own hi⟩
  rw [gap_below, b2 g gc] at low
  have g1 := (W.near hgi).1
  rw [b2 g gc] at g1
  have jy : (plc r α c t j).2 = X - 5 / 2 := by
    rcases W.symm.one_off hg gc hj jc gj with h | h
    · rw [b2 g gc] at h; linarith
    · rw [b2 j jc] at h; exact h
  have uy : (plc r α c t u).2 ≤ X - 5 / 2 := by
    rcases W.under hu uc with h | ⟨h, -⟩ <;> rw [b2 u uc] at h <;> linarith
  exact EightHush.ends (X := X) (h₀ := (plc r α c t g).2) (y₀ := (plc r α c t u).2) (g := g) (j := j) (u := u)
    ⟨⟨rfl, by rw [W.symm.quiet ra hg gc]⟩, ⟨jy, by rw [W.symm.quiet ra hj jc]; exact jy⟩, ⟨rfl, by rw [W.quiet ra hu uc]⟩, fun i hi => W.low ra hi, ⟨by linarith, by linarith⟩, uy, W.symm.lead, W.lead⟩ Z.opn
    (⟨ra, rank_other Z.card (.inl ⟨rfl, rfl⟩) W.am ra, cl, cl', ⟨(at0 hg).1, gc, (at0 hg).2⟩, ⟨(at0 hj).1, jc, (at0 hj).2⟩, ⟨(at0 hu).1, uc, (at0 hu).2⟩, ⟨D.inner 0 hk, kc⟩, gj⟩ : EightBand r α c a b b' l l' g j u k)
    Z.card hH hN hJ hE


/-! ## 2. A state in which no leader has a good view again -/

/-- **The team**: the colour `a` has rank `1`; `f`, `h`, `g`, `g'` have it and `m` has not; `g` is closer to `b`, and `g'` closer to `b'`, than both `f` and `h`. -/
structure EightQuad (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (b b' : ℝ) (g g' f h m : Fin w.1.n) : Prop where
  ra : rk (palette w.1.col) a = 1
  rm : ∀ d ∈ palette w.1.col, d ≠ a → rk (palette w.1.col) d = 2
  hg : Inner w.1.n (plc r α c 0 g).1 ∧ w.1.col g = a
  hg' : Inner w.1.n (plc r α c 0 g').1 ∧ w.1.col g' = a
  hf : Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = a
  hh : Inner w.1.n (plc r α c 0 h).1 ∧ w.1.col h = a
  hm : Inner w.1.n (plc r α c 0 m).1 ∧ w.1.col m ≠ a
  gf : |(plc r α c 0 g).1 - b| < |(plc r α c 0 f).1 - b| ∧ |(plc r α c 0 g').1 - b'| < |(plc r α c 0 f).1 - b'|
  gh : |(plc r α c 0 g).1 - b| < |(plc r α c 0 h).1 - b| ∧ |(plc r α c 0 g').1 - b'| < |(plc r α c 0 h).1 - b'|

/-- **The state from the last step on**, for the level `X`: `f` rests on its row `X - 3/2`; `h` is on this row or under it, with a target under it; `m` is within `1/4` of its row `X - 5/2`; all places and targets of followers are
between `X - 6` and `X - 1`; no leader goes in or up. -/
structure EightPin (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (b b' : ℝ) (l l' f h m : Fin w.1.n) (t : ℕ) : Prop where
  mf : (plc r α c t f).2 = X - 3 / 2 ∧ (tgt r α c t f).2 = X - 3 / 2
  mh : (plc r α c t h).2 ≤ X - 3 / 2 ∧ (tgt r α c t h).2 < X - 3 / 2
  mm : (X - 11 / 4 ≤ (plc r α c t m).2 ∧ (plc r α c t m).2 ≤ X - 9 / 4) ∧ X - 11 / 4 ≤ (tgt r α c t m).2 ∧ (tgt r α c t m).2 ≤ X - 9 / 4
  all : ∀ i, Inner w.1.n (plc r α c t i).1 → (X - 6 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - 1) ∧ X - 6 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 ≤ X - 1
  lead : SevenLastLeadOne.Lead r α c X b l t
  lead' : SevenLastLeadOne.Lead r α c X b' l' t

namespace EightQuad

theorem gap1 (M : EightQuad r α c a b b' g g' f h m) {x : Fin w.1.n → ℝ × ℝ} (hc : w.1.col i = a) : gap w.1.col x X i = (x i).2 + 3 / 2 - X := by
  rw [SevenLastFalls.gap_eq, hc, M.ra]; push_cast; ring

theorem gap2 (M : EightQuad r α c a b b' g g' f h m) {x : Fin w.1.n → ℝ × ℝ} (hc : w.1.col i ≠ a) : gap w.1.col x X i = (x i).2 + 5 / 2 - X := by
  rw [SevenLastFalls.gap_eq, M.rm _ (mem_palette _ _) hc]; push_cast; ring

/-- For each leader some follower of the colour `a` is closer to its base than `f`, and one is closer than `h`; it is not `f` or `h`. -/
theorem guard (M : EightQuad r α c a b b' g g' f h m) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) : ∃ k, Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = a ∧ (k ≠ f ∧ k ≠ h) ∧
    |(plc r α c t k).1 - β| < |(plc r α c t f).1 - β| ∧ |(plc r α c t k).1 - β| < |(plc r α c t h).1 - β| := by
  have cf := D.column t M.hf.1
  have ch := D.column t M.hh.1
  rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · refine ⟨g, D.inner t M.hg.1, M.hg.2, ⟨fun e => ?_, fun e => ?_⟩, ?_, ?_⟩
    · have := M.gf.1; rw [e] at this; exact lt_irrefl _ this
    · have := M.gh.1; rw [e] at this; exact lt_irrefl _ this
    · rw [cf, D.column t M.hg.1]; exact M.gf.1
    · rw [ch, D.column t M.hg.1]; exact M.gh.1
  · refine ⟨g', D.inner t M.hg'.1, M.hg'.2, ⟨fun e => ?_, fun e => ?_⟩, ?_, ?_⟩
    · have := M.gf.2; rw [e] at this; exact lt_irrefl _ this
    · have := M.gh.2; rw [e] at this; exact lt_irrefl _ this
    · rw [cf, D.column t M.hg'.1]; exact M.gf.2
    · rw [ch, D.column t M.hg'.1]; exact M.gh.2

end EightQuad

namespace EightPin

/-- **One look of a follower at rest while both leaders are at home.** -/
theorem look (S : EightPin r α c X b b' l l' f h m t) (M : EightQuad r α c a b b' g g' f h m) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hi : Inner w.1.n (plc r α c t i).1) (rest : tgt r α c t i = plc r α c t i) {ρ : ℝ} {z : ℝ × ℝ} (hT : Turn w.1.col (plc r α c t) i ρ z) :
    (i = f → z.2 = X - 3 / 2) ∧ (i = h → z.2 < X - 3 / 2) ∧ (i = m → X - 11 / 4 ≤ z.2 ∧ z.2 ≤ X - 9 / 4) ∧ X - 6 ≤ z.2 ∧ z.2 ≤ X - 1 := by
  have ai := S.all i hi
  rcases SevenLastFalls.look_read tm D.even hi.foll hT home with rfl | ⟨d, Y, V, β, s, b0, b1, hz, hs, hcl⟩
  · exact ⟨fun h => by rw [h]; exact S.mf.1, fun h => by rw [← rest, h]; exact S.mh.2, fun h => by rw [h]; exact S.mm.1, ai.1⟩
  have If := D.inner t M.hf.1
  have Ih := D.inner t M.hh.1
  have Im := D.inner t M.hm.1
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have own := abs_le.1 V.own.1
  have r1 : d = a → row Y (rk (palette w.1.col) d) = Y - 3 / 2 := fun h => by rw [h, M.ra]; unfold row; norm_num
  have r2 : d ≠ a → row Y (rk (palette w.1.col) d) = Y - 5 / 2 := fun h => by rw [M.rm d V.mem h]; unfold row; norm_num
  have fm : f ≠ m := fun h => M.hm.2 (h ▸ M.hf.2)
  have hm' : h ≠ m := fun h' => M.hm.2 (h' ▸ M.hh.2)
  have fh : f ≠ h := fun h' => by have := S.mh.2; rw [← h', S.mf.2] at this; exact lt_irrefl _ this
  by_cases hif : i = f
  · subst hif
    have a1 := (abs_le.1 (V.others m (Ne.symm fm) Im.foll).1).1
    rw [M.gap2 M.hm.2] at a1
    have yf := S.mf.1
    have hda : d = a := by_contra fun hda => by
      rw [r2 hda] at own
      linarith [own.2, S.mm.1.2]
    have e0 : (plc r α c t i).2 = Y - 3 / 2 := by
      by_contra h0
      obtain ⟨γ, p, hp, -, -, hc⟩ := V.own.2 fun h' => h0 (by rw [r1 hda] at h'; linarith)
      obtain ⟨k, k1, k2, ⟨k3, -⟩, k4, -⟩ := M.guard D hp
      exact absurd (hc k k3 k1.foll (k2.trans hda.symm)) (not_le.2 k4)
    have hs0 : s = 0 := by
      by_contra h0
      obtain ⟨γ, p, hp, -, hc⟩ := hcl h0
      obtain ⟨k, k1, k2, ⟨k3, -⟩, k4, -⟩ := M.guard D hp
      exact absurd (hc k k3 k1.foll (k2.trans hda.symm)) (not_le.2 k4)
    have hz' : z.2 = X - 3 / 2 := by rw [hz, r1 hda, hs0, ← e0, yf]; ring
    exact ⟨fun _ => hz', fun h' => absurd h' fh, fun h' => absurd h' fm, by rw [hz']; constructor <;> linarith⟩
  have af := V.others f (Ne.symm hif) If.foll
  rw [M.gap1 M.hf.2, S.mf.1] at af
  have af1 := abs_le.1 af.1
  have rows : Y - 5 / 2 ≤ row Y (rk (palette w.1.col) d) ∧ row Y (rk (palette w.1.col) d) ≤ Y - 3 / 2 := by
    by_cases hda : d = a
    · rw [r1 hda]; constructor <;> linarith
    · rw [r2 hda]; constructor <;> linarith
  have ex : (∀ k, w.1.col k = a → k ≠ f → k ≠ h → k ≠ i) → Y = X := fun hk => by
    by_contra h0
    obtain ⟨γ, p, hp, -, -, hc, -⟩ := af.2 fun h' => h0 (by linarith)
    obtain ⟨k, k1, k2, ⟨k3, k3'⟩, k4, -⟩ := M.guard D hp
    exact absurd (hc k (hk k k2 k3 k3') k1.foll (k2.trans M.hf.2.symm)) (not_le.2 k4)
  refine ⟨fun h' => absurd h' hif, fun h' => ?_, fun h' => ?_, by rw [hz]; exact ⟨mix_up b0 b1 ai.1.1 (by linarith [rows.1, af1.2]), mix_dn b0 b1 ai.1.2 (by linarith [rows.2, af1.1])⟩⟩
  · subst h'
    have hY := ex fun k _ _ h' => h'
    subst hY
    have yh : (plc r α c t i).2 < Y - 3 / 2 := by rw [← rest]; exact S.mh.2
    have hda : d ≠ a := fun hda => by
      obtain ⟨γ, p, hp, -, -, hc⟩ := V.own.2 fun h' => by rw [r1 hda] at h'; linarith
      obtain ⟨k, k1, k2, ⟨-, k3⟩, -, k4⟩ := M.guard D hp
      exact absurd (hc k k3 k1.foll (k2.trans hda.symm)) (not_le.2 k4)
    rw [hz, r2 hda]
    exact mix_dn' b0 b1 yh (by linarith)
  · subst h'
    have hY := ex fun k hk _ _ h' => M.hm.2 (h' ▸ hk)
    subst hY
    obtain ⟨m1, m2⟩ := S.mm.1
    have hda : d ≠ a := fun hda => by rw [r1 hda] at own; linarith [own.1]
    rw [hz, r2 hda]
    exact ⟨mix_up b0 b1 m1 (by linarith), mix_dn b0 b1 m2 (by linarith)⟩

theorem no_home (S : EightPin r α c X b b' l l' f h m t) (D : Duo r α c e b b' l l') (M : EightQuad r α c a b b' g g' f h m) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, -⟩
  linarith [h1 f (D.inner t M.hf.1), h1 m (D.inner t M.hm.1), S.mf.1, S.mm.1.2]

/-- **A good view of a leader is a final view of the level `X`**, both leaders are at home, and `h` is on its row. -/
theorem bright (S : EightPin r α c X b b' l l' f h m t) (D : Duo r α c e b b' l l') (M : EightQuad r α c a b b' g g' f h m) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ (∃ d ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) ∧
      (plc r α c t h).2 = X - 3 / 2 := by
  have le : ∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0 := fun β q hq => not_lt.1 fun h => SevenMixed.out_not_snd hq h (ne_zero D.n5 D.even hq.1) p hS
  have tm := team_le D le
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β q hq => by
    refine SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (le β q hq) ?_)
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.lead.out, S.lead'.out]
  have If := D.inner t M.hf.1
  have Ih := D.inner t M.hh.1
  have Im := D.inner t M.hm.1
  have yf := S.mf.1
  obtain ⟨m1, m2⟩ := S.mm.1
  obtain ⟨d, hd, -, Y, hI | hI⟩ := hS
  · have key : ∀ i, Foll w.1.n (plc r α c t i).1 → (plc r α c t i).2 = Y ∨ gap w.1.col (plc r α c t) Y i = 0 := fun i hi =>
      SevenLastMono.service_good tm hp hI hi fun β q hq _ => home β q hq
    have at_ : ∀ {γ q}, Leads (plc r α c t) γ q → plc r α c t q = (γ, Y) := fun hq => SevenLastMono.service_home tm hp hI hq (home _ _ hq)
    have hY : Y = X := by
      have h1 := key f If.foll
      have h2 := key m Im.foll
      rw [M.gap1 M.hf.2, yf] at h1
      rw [M.gap2 M.hm.2] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    subst hY
    have g0 : ∀ i, Foll w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) Y i = 0 := fun i hi => (key i hi).resolve_left fun h => by
      linarith [(S.all i (inner_of tm hi)).1.2]
    refine ⟨tm, home, ⟨d, hd, fun s hs hf => ?_, fun β' hβ' s hs hw => .inr (.inl ?_)⟩, ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
      have hf : Foll w.1.n (plc r α c t j).1 := hf
      have e0 : off (palette w.1.col) Y (plc r α c t j, if j = p then d else w.1.col j) = 0 := by
        rw [ite_eq_right (ne_of tm hf hp), ← g0 j hf]; unfold off gap rowOf row; ring
      rw [e0]
      exact ⟨by norm_num, fun h => absurd rfl h⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
      exact at_ ⟨hβ', hw⟩
    · have := g0 h Ih.foll
      rw [M.gap1 M.hh.2] at this; linarith
  · have hY : Y = X := by
      by_contra h0
      obtain ⟨γ, q, hq, -, h2, -⟩ := off_gap tm hp hI If fun h' => h0 (by rw [M.gap1 M.hf.2] at h'; linarith)
      obtain ⟨k, k1, k2, -, k4, -⟩ := M.guard D hq
      exact absurd (h2 k k1 (k2.trans M.hf.2.symm)) (not_le.2 k4)
    subst hY
    refine ⟨tm, home, ⟨d, hd, hI⟩, by_contra fun h0 => ?_⟩
    obtain ⟨γ, q, hq, -, h2, -⟩ := off_gap tm hp hI Ih fun h' => h0 (by rw [M.gap1 M.hh.2] at h'; linarith)
    obtain ⟨k, k1, k2, -, -, k4⟩ := M.guard D hq
    exact absurd (h2 k k1 (k2.trans M.hh.2.symm)) (not_le.2 k4)

theorem next (S : EightPin r α c X b b' l l' f h m t) (O : Opn r α c e b b' l l' T) (M : EightQuad r α c a b b' g g' f h m) (ht : t ≤ T) : EightPin r α c X b b' l l' f h m (t + 1) := by
  have D := O.duo
  have hH := S.no_home D M
  have L := S.lead
  have L' := S.lead'
  have out : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := fun β q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [L.out, L'.out]
  have ev : ∀ i, Inner w.1.n (plc r α c t i).1 → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∨
      ((plc r α c (t + 1) i).2 = (plc r α c t i).2 ∧ (i = f → (tgt r α c (t + 1) i).2 = X - 3 / 2) ∧ (i = h → (tgt r α c (t + 1) i).2 < X - 3 / 2) ∧
        (i = m → X - 11 / 4 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ X - 9 / 4) ∧ X - 6 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ X - 1) := fun i hi => by
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · exact .inl ⟨β, b0, b1, by rw [e1, SevenOver.part_snd], by rw [e2]⟩
    refine .inr ⟨by rw [e1], ?_⟩
    by_cases ho : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, p, hp, h'⟩ := ho
      rw [SevenLastMono.out_stay O ht hi hT hp h']
      exact ⟨fun h => by rw [h]; exact S.mf.1, fun h => by rw [← e0, h]; exact S.mh.2, fun h => by rw [h]; exact S.mm.1, (S.all i hi).1⟩
    · push Not at ho
      exact S.look M D (team_le D ho) (fun β q hq => SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (ho β q hq) (out β q hq))) hi e0 hT
  have pres : ∀ β q, Leads (plc r α c t) β q → ∃ k, Foll w.1.n (plc r α c t k).1 ∧ w.1.col k = w.1.col q := fun β q _ => by
    by_cases hc : w.1.col q = a
    · exact ⟨f, (D.inner t M.hf.1).foll, M.hf.2.trans hc.symm⟩
    · exact ⟨m, (D.inner t M.hm.1).foll, rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ((M.rm _ (mem_palette _ _) M.hm.2).trans (M.rm _ (mem_palette _ _) hc).symm)⟩
  have good : ∀ {β p}, Leads (plc r α c t) β p → Snd w.1.col (plc r α c t) p → Turn w.1.col (plc r α c t) p (δ / α) (tgt r α c (t + 1) p) →
      (plc r α c t p).1 = β ∧ (tgt r α c (t + 1) p).1 = β ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 := fun hp hS hT => by
    obtain ⟨tm, home, ⟨d, hd, hI⟩, -⟩ := S.bright D M hp hS
    obtain ⟨z1, z2⟩ := SevenHaltSix.final_look tm D.even hp home hT (O.no_wait ht) hd hI ⟨f, (D.inner t M.hf.1).foll, by rw [M.gap1 M.hf.2, S.mf.1]; ring⟩
    exact ⟨home _ _ hp, z1, z2 pres⟩
  refine ⟨?_, ?_, ?_, fun i hi => ?_, SevenLastLeadHues.lead_next D.symm L hH fun hS hT => good (D.lead t) hS hT, SevenLastLeadHues.lead_next D L' hH fun hS hT => good (D.lead' t) hS hT⟩
  · obtain ⟨h1, h2⟩ := S.mf
    rcases ev f (D.inner t M.hf.1) with ⟨β, -, -, e1, e2⟩ | ⟨e1, e2, -⟩
    · rw [e1, e2, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [e1]; exact ⟨h1, e2 rfl⟩
  · obtain ⟨h1, h2⟩ := S.mh
    rcases ev h (D.inner t M.hh.1) with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, e2, -⟩
    · rw [e1, e2]; exact ⟨mix_dn b0 b1 h1 h2.le, h2⟩
    · rw [e1]; exact ⟨h1, e2 rfl⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := S.mm
    rcases ev m (D.inner t M.hm.1) with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, e2, -⟩
    · rw [e1, e2]; exact ⟨⟨mix_up b0 b1 h1 h3, mix_dn b0 b1 h2 h4⟩, h3, h4⟩
    · rw [e1]; exact ⟨⟨h1, h2⟩, e2 rfl⟩
  · have hi := D.inner t hi
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := S.all i hi
    rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, -, e2⟩
    · rw [e1, e2]; exact ⟨⟨mix_up b0 b1 h1 h3, mix_dn b0 b1 h2 h4⟩, h3, h4⟩
    · rw [e1]; exact ⟨⟨h1, h2⟩, e2⟩

/-- **From this state the start is over in time**: in one epoch `h` gets under its row, and from then on no leader has a good view. -/
theorem ends (S : EightPin r α c X b b' l l' f h m s) (O : Opn r α c e b b' l l' T) (M : EightQuad r α c a b b' g g' f h m) (card : (palette w.1.col).card = 2) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (twoEpochs J N) s T) : False := by
  have D := O.duo
  unfold twoEpochs at hE
  obtain ⟨x, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add _ hE
  have h1 : s₁ ≤ x := h1
  have xT := epochs_le E₂
  obtain ⟨y, y1, y2, -, y3, -⟩ := SevenLooseCut.next_look D E h
  have all : ∀ τ, s ≤ τ → τ ≤ T → EightPin r α c X b b' l l' f h m τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O M (by omega)
  have dn : ∀ τ, y ≤ τ → τ ≤ T → (plc r α c τ h).2 < X - 3 / 2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => by rw [y3]; exact S.mh.2
    | succ τ hτ ih =>
        intro h'
        rcases D.one τ h with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1, SevenOver.part_snd]; exact mix_dn' b0 b1 (ih (by omega)) (all τ (by omega) (by omega)).mh.2
        · rw [e1]; exact ih (by omega)
  have L := (all x (by omega) xT).lead'
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by rw [card]; norm_num
  have h0 := hH.1
  obtain ⟨τ, h2, h3⟩ := SevenLastAloneAfter.dark_over (F := X - 6) (y := X - 3 / 2) (k := f) (s := x) D O.frame hH hN hJ M.hf.1
    ⟨fun τ h1 h2 => (all τ (by omega) h2).no_home D M, fun τ h1 h2 hS => (dn τ (by omega) h2).ne ((all τ (by omega) h2).bright D M (D.lead' τ) hS).2.2.2,
      fun τ h1 h2 i hi => ((all τ (by omega) h2).all i hi).1.1, fun τ h1 h2 => (all τ (by omega) h2).mf⟩
    (by rw [hκ]; constructor <;> linarith [L.top, L.down]) E₂
  exact O.opn τ h2 h3

end EightPin

/-! ## 3. Kind (A): what holds in one half -/

/-- **What is known at the last step `t` in kind (A)**, for the level `X` of a final view of `p`. -/
structure EightView (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' ν ν' : Fin w.1.n) (s₀ t T : ℕ) (X β : ℝ) (p : Fin w.1.n) (d : Fin w.1.m) : Prop where
  Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T
  sink : AllSink r α c t
  home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β
  hp : Leads (plc r α c t) β p
  hd : d ∈ palette w.1.col
  hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X
  one : Firsts r α c X t
  hue : w.1.col l ≠ w.1.col l'
  pres : Present r α c l l'

namespace EightView

theorem symm (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) : EightView r α c e b' b l' l ν' ν s₀ t T X β p d :=
  ⟨V.Z.symm, V.sink, V.home, V.hp, V.hd, V.hI, V.one, V.hue.symm, fun p h => V.pres p h.symm⟩

theorem tm (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) : Team (plc r α c t) w.1.col e := V.Z.team V.Z.late le_rfl

theorem near (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hi : Inner w.1.n (plc r α c t i).1) : X - below w.1.col i - 1 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - below w.1.col i + 1 / 4 := by
  have h1 := final_near V.hI hi (ne_of V.tm hi.foll V.hp)
  rw [lev_gap, gap_below] at h1
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  constructor <;> linarith

/-- The rank of a colour is `1` or `2`. -/
theorem rank (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (i : Fin w.1.n) : (rk (palette w.1.col) (w.1.col i) = 1 ∧ below w.1.col i = 3 / 2) ∨ (rk (palette w.1.col) (w.1.col i) = 2 ∧ below w.1.col i = 5 / 2) := by
  have h1 := rk_pos (mem_palette w.1.col i)
  have h2 := rk_le (palette w.1.col) (w.1.col i)
  rw [V.Z.card] at h2
  unfold below
  rcases (by omega : rk (palette w.1.col) (w.1.col i) = 1 ∨ rk (palette w.1.col) (w.1.col i) = 2) with h | h
  · left; rw [h]; norm_num
  · right; rw [h]; norm_num

/-- A follower under its row is the closest one of its colour in its half. -/
theorem under (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hi : i ∈ halfOf (plc r α c s₀) b') (h : gap w.1.col (plc r α c t) X i < 0) (hk : k ∈ halfOf (plc r α c s₀) b') (hc : w.1.col k = w.1.col i) :
    far (plc r α c s₀) b' i ≤ far (plc r α c s₀) b' k := by
  have Z := V.Z
  have hin := Z.inner hi t
  obtain ⟨γ, q, hq, -, h2, ⟨-, ho⟩ | ⟨h3, -⟩⟩ := off_gap V.tm V.hp V.hI hin h.ne
  · obtain rfl : γ = b' := own_unique hq.1 (Z.opn.duo.lead' t).1 (V.tm.onCol hin.foll) ho (Z.own hi)
    rw [Z.far_eq hi, Z.far_eq hk]
    exact h2 k (Z.inner hk t) hc
  · exact absurd h3 (not_lt.2 h.le)

/-- A follower over its row is the closest one of its colour to the base of the other half. -/
theorem above (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hi : i ∈ halfOf (plc r α c s₀) b') (h : 0 < gap w.1.col (plc r α c t) X i) (hk : Inner w.1.n (plc r α c t k).1) (hc : w.1.col k = w.1.col i) :
    |(plc r α c t i).1 - b| ≤ |(plc r α c t k).1 - b| := by
  have Z := V.Z
  obtain ⟨γ, q, hq, -, h2, ⟨h3, -⟩ | ⟨-, ho⟩⟩ := off_gap V.tm V.hp V.hI (Z.inner hi t) h.ne'
  · exact absurd h3 (not_lt.2 h.le)
  · rcases Z.opn.duo.third hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h2 k hk hc
    · exact absurd (Z.own hi) ho

/-- Its colour does not occur in the other half. -/
theorem above_none (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hi : i ∈ halfOf (plc r α c s₀) b') (h : 0 < gap w.1.col (plc r α c t) X i) (hk : k ∈ halfOf (plc r α c s₀) b) : w.1.col k ≠ w.1.col i := fun hc =>
  absurd (V.above hi h (V.Z.inner hk t) hc) (not_le.2 (closer V.Z.symm hk hi))

theorem above_one (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hi : i ∈ halfOf (plc r α c s₀) b') (h : 0 < gap w.1.col (plc r α c t) X i) (hj : j ∈ halfOf (plc r α c s₀) b') (h' : 0 < gap w.1.col (plc r α c t) X j) : i = j := by
  have Z := V.Z
  have Ii := Z.inner hi t
  have Ij := Z.inner hj t
  have hc := SevenLooseHalt.one_colour V.tm V.hp V.hI Ii.foll Ij.foll (lev_ne h.ne') (lev_ne h'.ne')
  exact only_one V.tm Z.opn.duo.even (Z.opn.duo.lead t).1 Ii.foll Ij.foll (V.above hi h Ij (by rw [hc])) (V.above hj h' Ii (by rw [hc]))

theorem not_off (h : tgt r α c t i = plc r α c t i) (h0 : gap w.1.col (plc r α c t) X i = 0) : i ∉ offRows r α c X t := fun h' => by
  have h1 := (mem_off.1 h').2
  have h2 : (plc r α c t i).2 - rowOf w.1.col X i = 0 := h0
  rw [h, h2, abs_zero] at h1; linarith

/-- Two followers of one colour are not both at rest exactly on their rows. -/
theorem rest_one (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hi : Inner w.1.n (plc r α c t i).1) (hj : Inner w.1.n (plc r α c t j).1) (ri : tgt r α c t i = plc r α c t i) (rj : tgt r α c t j = plc r α c t j)
    (gi : gap w.1.col (plc r α c t) X i = 0) (gj : gap w.1.col (plc r α c t) X j = 0) (hc : w.1.col i = w.1.col j) : i = j := by
  have D := V.Z.opn.duo
  have oi := not_off ri gi
  have oj := not_off rj gj
  obtain ⟨γ, q, hq, h1, h2⟩ := V.one i oi hi ri gi
  obtain ⟨γ', q', hq', h1', h2'⟩ := V.one j oj hj rj gj
  have hγ : γ = γ' := by
    have e := h1.trans (hc.trans h1'.symm)
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases D.third hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd e V.hue
    · exact absurd e.symm V.hue
    · rfl
  subst hγ
  exact only_one V.tm D.even hq.1 hi.foll hj.foll (h2 j oj hj.foll hc.symm) (h2' i oi hi.foll hc)

theorem pend (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hi : Inner w.1.n (plc r α c t i).1) (old : tgt r α c t i ≠ plc r α c t i) : (tgt r α c t i).2 < (plc r α c t i).2 :=
  lt_of_le_of_ne (V.sink i hi) (SevenLastManyTrue.height_ne V.Z.opn.duo hi old)

/-- **A pending follower of rank `2` on its row is the nearest one of its half**: else all others are under their rows, so they have one colour and one place. -/
theorem two_near (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hk : k ∈ halfOf (plc r α c s₀) b') (h0 : gap w.1.col (plc r α c t) X k = 0) (old : tgt r α c t k ≠ plc r α c t k) (b2 : below w.1.col k = 5 / 2) : k = ν' := by
  have Z := V.Z
  have F := Z.side'.flow
  by_contra kν
  have yk : (plc r α c t k).2 ≤ X - 5 / 2 := by rw [gap_below, b2] at h0; linarith
  have un := SevenLastLeadLoose.all_under F Z.card Z.late hk kν b2 yk (V.pend (Z.inner hk t) old) (L := X) (fun j hj => by
    have := (V.near (Z.inner hj t)).2
    rcases V.rank j with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at this <;> linarith) (V.near (Z.inner F.mem t)).1
  obtain ⟨f, hf, fν, fk⟩ := Z.side'.three k hk kν
  have neg : ∀ {i}, i ∈ halfOf (plc r α c s₀) b' → i ≠ k → gap w.1.col (plc r α c t) X i < 0 := fun {i} hi h => by
    have := un i hi h; rw [gap_below]; linarith
  have n1 := neg hf fk
  have n2 := neg F.mem (Ne.symm kν)
  have e1 := SevenLooseHalt.one_colour V.tm V.hp V.hI (Z.inner hf t).foll (Z.inner F.mem t).foll (lev_ne n1.ne) (lev_ne n2.ne)
  exact fν (F.fan.key f hf ν' F.mem (le_antisymm (V.under hf n1 F.mem (by rw [e1])) (V.under F.mem n2 hf (by rw [e1]))))

/-- **A half with a follower `u` under its row, a pending one `q` on its row and one, `f`, at rest on its row**: `u` is the nearest one, and `u` and `q` have rank `1`. -/
theorem three_kinds (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hu : u ∈ halfOf (plc r α c s₀) b') (hq : q ∈ halfOf (plc r α c s₀) b') (hf : f ∈ halfOf (plc r α c s₀) b') (all : ν' = u ∨ ν' = q ∨ ν' = f)
    (gu : gap w.1.col (plc r α c t) X u < 0) (gq : gap w.1.col (plc r α c t) X q = 0) (oq : tgt r α c t q ≠ plc r α c t q) (gf : gap w.1.col (plc r α c t) X f = 0) (rf : tgt r α c t f = plc r α c t f) :
    u = ν' ∧ below w.1.col u = 3 / 2 ∧ below w.1.col q = 3 / 2 := by
  have Z := V.Z
  have F := Z.side'.flow
  obtain ⟨q₀, lv, -⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
  have uq : u ≠ q := fun h => by rw [h, gq] at gu; exact lt_irrefl _ gu
  have uf : u ≠ f := fun h => by rw [h, gf] at gu; exact lt_irrefl _ gu
  have qf : q ≠ f := fun h => oq (by rw [h]; exact rf)
  have zq := V.pend (Z.inner hq t) oq
  have zu := V.sink u (Z.inner hu t)
  have nu := (V.near (Z.inner hu t)).1
  have yq : (plc r α c t q).2 = X - below w.1.col q := by rw [gap_below] at gq; linarith
  have yf : (plc r α c t f).2 = X - below w.1.col f := by rw [gap_below] at gf; linarith
  have yu : (plc r α c t u).2 < X - below w.1.col u := by rw [gap_below] at gu; linarith
  have rank' : ∀ i, below w.1.col i = 3 / 2 ∨ below w.1.col i = 5 / 2 := fun i => (V.rank i).imp And.right And.right
  have hue : below w.1.col u = 3 / 2 → below w.1.col q = 3 / 2 → w.1.col q = w.1.col u := fun h1 h2 => by
    refine rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ?_
    rcases V.rank u with ⟨h3, -⟩ | ⟨-, h3⟩
    · rcases V.rank q with ⟨h4, -⟩ | ⟨-, h4⟩
      · rw [h3, h4]
      · rw [h2] at h4; norm_num at h4
    · rw [h1] at h3; norm_num at h3
  obtain ⟨Y, L⟩ := lv q hq (sent Z (Z.inner hq t) oq)
  have L1 := L.tgt
  have ou := L.oth u hu uq
  have of' := L.oth f hf (Ne.symm qf)
  rcases all with rfl | rfl | rfl
  · -- `u` is the nearest one
    have qν : q ≠ ν' := Ne.symm uq
    have q1 : below w.1.col q = 3 / 2 := (rank' q).resolve_right fun h => qν (V.two_near hq gq oq h)
    refine ⟨rfl, (rank' ν').resolve_right fun u2 => ?_, q1⟩
    have h1 := L.near ν' hu (F.min q hq qν)
    have h2 := L.top qν
    rcases of' with hs | h | h
    · obtain ⟨Y', L'⟩ := lv f hf hs
      have h3 := L'.near ν' hu (F.min f hf (Ne.symm uf))
      have h4 := L'.top (Ne.symm uf)
      rcases lt_trichotomy (far (plc r α c s₀) b' f) (far (plc r α c s₀) b' q) with h | h | h
      · have := L.near f hf h; linarith
      · exact qf (F.fan.key f hf q hq h).symm
      · have := L'.near q hq h; linarith
    · rcases rank' f with h' | h' <;> linarith
    · linarith
  · -- the pending one is the nearest
    exfalso
    have hs : Sent r α c s₀ t u := by
      by_contra hs
      have ou := ou.resolve_left hs
      rcases of' with hs' | hf'
      · obtain ⟨Y', L'⟩ := lv f hf hs'
        have h3 := L'.near ν' hq (F.min f hf (Ne.symm qf))
        rcases L'.oth u hu uf with h | h | h
        · exact hs h
        · rcases rank' u with h' | h' <;> linarith
        · linarith
      · rcases hf' with h1 | h1 <;> rcases ou with h2 | h2 <;> rcases rank' u with h3 | h3 <;> rcases rank' f with h4 | h4 <;> linarith
    obtain ⟨Y', L'⟩ := lv u hu hs
    have h1 := L'.near ν' hq (F.min u hu uq)
    have h2 := L'.top uq
    have h3 := L'.tgt
    have u1 : below w.1.col u = 3 / 2 := (rank' u).resolve_right fun h => by linarith
    have q1 : below w.1.col ν' = 3 / 2 := (rank' ν').resolve_right fun h => by linarith
    exact absurd (V.under hu gu hq (hue u1 q1)) (not_le.2 (F.min u hu uq))
  · -- the one at rest is the nearest
    exfalso
    have h1 := L.near ν' hf (F.min q hq qf)
    have hq₀ : q = q₀ := by_contra fun h => by have := L.wrong qf h; linarith
    rcases ou with hs | h | h
    · obtain ⟨Y', L'⟩ := lv u hu hs
      have h2 := L'.near ν' hf (F.min u hu uf)
      have := L'.wrong uf fun h => uq (h.trans hq₀.symm)
      linarith
    · rcases rank' u with h' | h' <;> linarith
    · linarith

/-- **A follower of rank `2` that is not the nearest one, or is at rest on its row, is and stays at `X - 11/4` or higher.** -/
theorem stays (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hk : k ∈ halfOf (plc r α c s₀) b') (b2 : below w.1.col k = 5 / 2) (h : k ≠ ν' ∨ tgt r α c t k = plc r α c t k) : X - 11 / 4 ≤ (tgt r α c t k).2 := by
  have Z := V.Z
  have h1 := (V.near (Z.inner hk t)).1
  by_cases old : tgt r α c t k = plc r α c t k
  · rw [old]; linarith
  have kν := h.resolve_right old
  obtain ⟨q₀, lv, -⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
  obtain ⟨Y, L⟩ := lv k hk (sent Z (Z.inner hk t) old)
  have h2 := L.near ν' Z.side'.flow.mem (Z.side'.flow.min k hk kν)
  have h3 := (V.near (Z.inner Z.side'.flow.mem t)).1
  have h4 := L.tgt
  linarith

/-- **Three followers `ν'`, `f`, `q` of one half do not all have rank `2`**, `f` at rest on its row and `q` over its row. -/
theorem not_all_two (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hf : f ∈ halfOf (plc r α c s₀) b') (hq : q ∈ halfOf (plc r α c s₀) b') (fν : f ≠ ν') (qν : q ≠ ν') (b0 : below w.1.col ν' = 5 / 2) (bf : below w.1.col f = 5 / 2)
    (bq : below w.1.col q = 5 / 2) (gf : gap w.1.col (plc r α c t) X f = 0) (rf : tgt r α c t f = plc r α c t f) (gq : 0 < gap w.1.col (plc r α c t) X q) : False := by
  have Z := V.Z
  have D := Z.opn.duo
  have F := Z.side'.flow
  have hν := F.mem
  have same : ∀ {i j}, below w.1.col i = 5 / 2 → below w.1.col j = 5 / 2 → w.1.col i = w.1.col j := fun {i j} h1 h2 => by
    refine rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ?_
    rcases V.rank i with ⟨-, h3⟩ | ⟨h3, -⟩
    · rw [h1] at h3; norm_num at h3
    · rcases V.rank j with ⟨-, h4⟩ | ⟨h4, -⟩
      · rw [h2] at h4; norm_num at h4
      · rw [h3, h4]
  have fq : f ≠ q := fun h => by rw [h] at gf; exact gq.ne' gf
  have oM : ∀ {i}, Inner w.1.n (plc r α c t i).1 → below w.1.col i = 5 / 2 → i ∈ offRows r α c X t → (tgt r α c t i).2 < X - 11 / 4 := fun {i} hi bi h => by
    have h1 := (mem_off.1 h).2
    have h2 := (V.near hi).2
    have h3 := V.sink i hi
    rw [row_below, bi] at h1
    rw [bi] at h2
    rcases lt_abs.1 h1 with h | h <;> linarith
  have If := Z.inner hf t
  have Iq := Z.inner hq t
  have Iν := Z.inner hν t
  have yf : (plc r α c t f).2 = X - 5 / 2 := by rw [gap_below, bf] at gf; linarith
  have yq : X - 5 / 2 < (plc r α c t q).2 := by rw [gap_below, bq] at gq; linarith
  have yq' := (V.near Iq).2
  have nν := (V.near Iν).1
  rw [b0] at nν
  rw [bq] at yq'
  have fM := not_off rf gf
  obtain ⟨γ, p', hp', -, hcl⟩ := V.one f fM If rf gf
  rcases D.third hp' with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · -- `f` is the first one for the other base, so `q` was sent far down
    have qM : q ∈ offRows r α c X t := by_contra fun h =>
      fq (only_one V.tm D.even hp'.1 If.foll Iq.foll (hcl q h Iq.foll (same bq bf)) (V.above hq gq If (same bf bq)))
    exact absurd (V.stays hq bq (.inl qν)) (not_le.2 (oM Iq bq qM))
  · -- `f` is the first one for its own base, so `ν'` was sent far down
    have νM : ν' ∈ offRows r α c X t := by_contra fun h => by
      have h1 := hcl ν' h Iν.foll (same b0 bf)
      have h2 := F.min f hf fν
      rw [Z.far_eq hf, Z.far_eq hν] at h2
      exact absurd h1 (not_le.2 h2)
    have zν := oM Iν b0 νM
    obtain ⟨q₀, lv, -⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
    have no : ∀ {i}, i ∈ halfOf (plc r α c s₀) γ → i ≠ ν' → ¬ Sent r α c s₀ t i := fun {i} hi iν hs => by
      obtain ⟨Y, L⟩ := lv i hi hs
      have h1 := L.near ν' hν (F.min i hi iν)
      have h2 := L.top iν
      rw [b0] at h1; linarith
    obtain ⟨Y, L⟩ := lv ν' hν (sent Z Iν fun h => by rw [h] at zν; linarith)
    have h1 := (L.oth f hf fν).resolve_left (no hf fν)
    have h2 := (L.oth q hq qν).resolve_left (no hq qν)
    rw [bf, yf] at h1
    rw [bq] at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- Places and targets of all followers. -/
theorem range (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hi : i ∈ halfOf (plc r α c s₀) b') : (X - 6 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - 1) ∧ X - 6 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 ≤ X - 1 := by
  have Z := V.Z
  have F := Z.side'.flow
  have hin := Z.inner hi t
  obtain ⟨h1, h2⟩ := V.near hin
  have h3 := V.sink i hin
  have h4 : X - 11 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - 5 / 4 := by
    rcases V.rank i with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h1 h2 <;> constructor <;> linarith
  refine ⟨⟨by linarith, by linarith⟩, ?_, by linarith⟩
  by_cases old : tgt r α c t i = plc r α c t i
  · rw [old]; linarith
  obtain ⟨x, x1, x2, ⟨Y, m, c1, c2, -, -, -, -, le, land⟩, -⟩ := F.last hi Z.late le_rfl (V.pend hin old)
  have m3 : (m : ℝ) ≤ 2 := by rw [Z.card] at c2; exact_mod_cast c2
  have h5 := F.anti hi x1 x2.le le_rfl
  linarith

/-- The leader `l'` at the last step. -/
theorem lead (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) : SevenLastLeadOne.Lead r α c X b' l' t := by
  have Z := V.Z
  have D := Z.opn.duo
  obtain ⟨h1, h2⟩ := V.home _ _ (D.lead' t)
  have all : ∀ d ∈ palette w.1.col, ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = d := fun d hd => by
    obtain ⟨f, hf, hc⟩ := V.pres l (.inl rfl)
    obtain ⟨f', hf', hc'⟩ := V.pres l' (.inr rfl)
    by_cases h : d = w.1.col l
    · exact ⟨f, (D.inner t hf).foll, hc.trans h.symm⟩
    · refine ⟨f', (D.inner t hf').foll, hc'.trans ?_⟩
      have h1 : ((palette w.1.col).erase (w.1.col l)).card ≤ 1 := by rw [Finset.card_erase_of_mem (mem_palette _ _), Z.card]
      exact Finset.card_le_one.1 h1 _ (Finset.mem_erase.2 ⟨V.hue.symm, mem_palette _ _⟩) _ (Finset.mem_erase.2 ⟨h, hd⟩)
  refine ⟨by rw [h1, offs_base D.b0'], by rw [h1, h2, offs_base D.b0']; exact min_le_right _ _, ?_, ?_⟩
  · rcases home_down Z.side'.flow Z.late (by simp only [h1, offs_base D.b0', neg_zero]) (by simp only [h2, offs_base D.b0', neg_zero]) with h | h
    exacts [h.le, h.1]
  · obtain ⟨d, -, h | h | ⟨-, h, -⟩⟩ := lead_spot V.tm V.hp V.hd V.hI all (D.lead' t) h1
    · have : (0 : ℝ) ≤ rk (palette w.1.col) d := Nat.cast_nonneg _
      rw [h]; unfold row; linarith
    · exact h.le
    · exact h

end EightView

/-! ## 4. Kind (A) with `n = 8` gives the state of section 2 -/

/-- The kind of a follower in a code. -/
def eightKind (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) (i : Fin w.1.n) : Fin 4 :=
  if gap w.1.col (plc r α c t) X i < 0 then 0 else if 0 < gap w.1.col (plc r α c t) X i then 1 else if tgt r α c t i = plc r α c t i then 3 else 2

theorem eightKind_spec (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) (i : Fin w.1.n) : (eightKind r α c X t i = 0 → gap w.1.col (plc r α c t) X i < 0) ∧ (eightKind r α c X t i = 1 → 0 < gap w.1.col (plc r α c t) X i) ∧
    (eightKind r α c X t i = 2 → gap w.1.col (plc r α c t) X i = 0 ∧ tgt r α c t i ≠ plc r α c t i) ∧ (eightKind r α c X t i = 3 → gap w.1.col (plc r α c t) X i = 0 ∧ tgt r α c t i = plc r α c t i) := by
  unfold eightKind
  split_ifs with h1 h2 h3
  · exact ⟨fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨le_antisymm (not_lt.1 h2) (not_lt.1 h1), h3⟩⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨le_antisymm (not_lt.1 h2) (not_lt.1 h1), h3⟩, fun h => absurd h (by decide)⟩

/-- The code of a follower at `t` under the level `X`. -/
def eightCodeOf (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) (i : Fin w.1.n) : EightCode := (eightKind r α c X t i, decide (rk (palette w.1.col) (w.1.col i) = 1))

/-- The three followers of a half, from the nearest one to the farthest one. -/
structure EightRow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (ν' : Fin w.1.n) (s₀ : ℕ) (v : Fin 3 → Fin w.1.n) : Prop where
  zero : v 0 = ν'
  mem : ∀ i, v i ∈ halfOf (plc r α c s₀) b'
  mono : ∀ i j, i < j → far (plc r α c s₀) b' (v i) < far (plc r α c s₀) b' (v j)
  cover : ∀ k ∈ halfOf (plc r α c s₀) b', ∃ i, v i = k

/-- **For `n = 8` each half has exactly three followers.** -/
theorem half_card_eight (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : w.1.n = 8) : (halfOf (plc r α c t) b').card = 3 := by
  have h3 := SevenLateSignals.half_three tm D.even n8.ge (D.lead t).1
  have h3' := SevenLateSignals.half_three tm D.even n8.ge (D.lead' t).1
  have dis : Disjoint (halfOf (plc r α c t) b) (halfOf (plc r α c t) b') := Finset.disjoint_left.2 fun i h h' =>
    D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 h).1) (mem_half.1 h).2 (mem_half.1 h').2)
  have nl : ∀ {β p}, Leads (plc r α c t) β p → p ∉ halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b' := fun hp h => by
    rcases Finset.mem_union.1 h with h | h
    · exact tm.not_foll hp (mem_half.1 h).1
    · exact tm.not_foll hp (mem_half.1 h).1
  have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (h ▸ (D.lead' t).2))
  have h5 := Finset.card_le_univ (insert l (insert l' (halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b')))
  rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨ll, nl (D.lead t)⟩), Finset.card_insert_of_notMem (nl (D.lead' t)), Finset.card_union_of_disjoint dis, Fintype.card_fin] at h5
  omega

namespace EightView

/-- The followers of a half in order. -/
theorem row_ex (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (n8 : w.1.n = 8) : ∃ v, EightRow r α c b' ν' s₀ v := by
  have Z := V.Z
  have F := Z.side'.flow
  obtain ⟨q, hq, qν⟩ := Z.side'.ex
  obtain ⟨f, hf, fν, fq⟩ := Z.side'.three q hq qν
  have hc := half_card_eight Z.opn.duo (Z.team le_rfl Z.late) n8 (t := s₀)
  have main : ∀ {q f}, q ∈ halfOf (plc r α c s₀) b' → f ∈ halfOf (plc r α c s₀) b' → q ≠ ν' → f ≠ ν' → far (plc r α c s₀) b' q < far (plc r α c s₀) b' f → ∃ v, EightRow r α c b' ν' s₀ v := fun {q f} hq hf qν fν lt => by
    have qf : q ≠ f := fun h => by rw [h] at lt; exact lt_irrefl _ lt
    have m1 := F.min q hq qν
    have m2 := F.min f hf fν
    have e1 : ({ν', q, f} : Finset (Fin w.1.n)) = halfOf (plc r α c s₀) b' := by
      refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
      · rcases Finset.mem_insert.1 hk with rfl | hk
        · exact F.mem
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact hq
        · rw [Finset.mem_singleton.1 hk]; exact hf
      · rw [hc, Finset.card_eq_three.2 ⟨ν', q, f, qν.symm, fν.symm, qf, rfl⟩]
    refine ⟨![ν', q, f], rfl, fun i => ?_, fun i j ij => ?_, fun k hk => ?_⟩
    · fin_cases i
      exacts [F.mem, hq, hf]
    · fin_cases i <;> fin_cases j <;> first | exact absurd ij (by decide) | exact m1 | exact m2 | exact lt
    · rw [← e1] at hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact ⟨0, rfl⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact ⟨1, rfl⟩
      · exact ⟨2, (Finset.mem_singleton.1 hk).symm⟩
  rcases lt_trichotomy (far (plc r α c s₀) b' q) (far (plc r α c s₀) b' f) with h | h | h
  · exact main hq hf qν fν h
  · exact absurd (F.fan.key q hq f hf h).symm fq
  · exact main hf hq fν qν h

theorem same_hue (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (h : (eightCodeOf r α c X t i).2 = (eightCodeOf r α c X t j).2) : w.1.col i = w.1.col j := by
  have h : (rk (palette w.1.col) (w.1.col i) = 1) ↔ (rk (palette w.1.col) (w.1.col j) = 1) := decide_eq_decide.1 h
  refine rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ?_
  rcases V.rank i with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases V.rank j with ⟨h2, -⟩ | ⟨h2, -⟩ <;> omega

theorem hue_one (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (h : below w.1.col i = 3 / 2) : (eightCodeOf r α c X t i).2 = true := by
  rcases V.rank i with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact decide_eq_true h1
  · rw [h] at h1; norm_num at h1

theorem hue_two (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (h : (eightCodeOf r α c X t i).2 = false) : below w.1.col i = 5 / 2 := by
  have h := of_decide_eq_false h
  exact ((V.rank i).resolve_left fun h' => h h'.1).2

theorem hue_off (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (hi : Inner w.1.n (plc r α c t i).1) (hj : Inner w.1.n (plc r α c t j).1) (h : (eightCodeOf r α c X t i).1 < 2) (h' : (eightCodeOf r α c X t j).1 < 2) :
    (eightCodeOf r α c X t i).2 = (eightCodeOf r α c X t j).2 := by
  have key : ∀ {i}, (eightCodeOf r α c X t i).1 < 2 → gap w.1.col (plc r α c t) X i ≠ 0 := fun {i} h => by
    have S := eightKind_spec r α c X t i
    rcases (by revert h; generalize (eightCodeOf r α c X t i).1 = k; revert k; decide : (eightCodeOf r α c X t i).1 = 0 ∨ (eightCodeOf r α c X t i).1 = 1) with h | h
    exacts [(S.1 h).ne, (S.2.1 h).ne']
  have := SevenLooseHalt.one_colour V.tm V.hp V.hI hi.foll hj.foll (lev_ne (key h)) (lev_ne (key h'))
  unfold eightCodeOf
  simp only [this]

/-- The codes of one half satisfy `eightHalf`. -/
theorem half_ok (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) {v : Fin 3 → Fin w.1.n} (R : EightRow r α c b' ν' s₀ v) : eightHalf (fun i => eightCodeOf r α c X t (v i)) = true := by
  have Z := V.Z
  have I := fun i => Z.inner (R.mem i) t
  have S := fun i => eightKind_spec r α c X t (v i)
  have inj : ∀ {i j}, v i = v j → i = j := fun {i j} h => by
    rcases lt_trichotomy i j with h1 | h1 | h1
    · have := R.mono i j h1; rw [h] at this; exact absurd this (lt_irrefl _)
    · exact h1
    · have := R.mono j i h1; rw [h] at this; exact absurd this (lt_irrefl _)
  have near0 : ∀ {i}, v i = ν' → i = 0 := fun h => inj (h.trans R.zero.symm)
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨fun i j ij h1 h2 => ?_, fun i j ij h1 h2 h3 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 => ?_, fun i j h1 h2 => V.hue_off (I i) (I j) h1 h2⟩, decide_eq_true fun i j ij h1 h2 => ?_⟩, decide_eq_true fun u q f h1 h2 h3 => ?_⟩, decide_eq_true fun h => ?_⟩
  · exact absurd (V.under (R.mem i) ((S i).1 h1) (R.mem j) (V.same_hue h2)) (not_le.2 (R.mono j i ij))
  · obtain ⟨a1, a2⟩ := (S i).2.2.2 h1
    obtain ⟨c1, c2⟩ := (S j).2.2.2 h2
    exact ij (inj (V.rest_one (I i) (I j) a2 c2 a1 c1 (V.same_hue h3)))
  · obtain ⟨a1, a2⟩ := (S i).2.2.1 h1
    exact near0 (V.two_near (R.mem i) a1 a2 (V.hue_two h2))
  · exact inj (V.above_one (R.mem i) ((S i).2.1 h1) (R.mem j) ((S j).2.1 h2))
  · obtain ⟨a1, a2⟩ := (S i).2.2.1 h1
    obtain ⟨c1, c2⟩ := (S j).2.2.1 h2
    obtain ⟨h0, h3, h4⟩ := two_pend Z (R.mem i) (R.mem j) (fun h => ij (inj h)) a1 c1 a2 c2
    exact ⟨h0.imp near0 near0, decide_eq_true h3, fun u ui uj h5 => absurd (h4 (v u) (R.mem u) (fun h => ui (inj h)) fun h => uj (inj h)) (not_le.2 ((S u).1 h5))⟩
  · have a0 := (S u).1 h1
    obtain ⟨a1, a2⟩ := (S q).2.2.1 h2
    obtain ⟨c1, c2⟩ := (S f).2.2.2 h3
    have uq : u ≠ q := fun h => by rw [h] at a0; exact a0.ne a1
    have uf : u ≠ f := fun h => by rw [h] at a0; exact a0.ne c1
    have qf : q ≠ f := fun h => by rw [h] at a2; exact a2 c2
    have all : ν' = v u ∨ ν' = v q ∨ ν' = v f := by
      rw [← R.zero]
      rcases eight_zero u q f uq uf qf with h | h | h
      exacts [.inl (by rw [h]), .inr (.inl (by rw [h])), .inr (.inr (by rw [h]))]
    obtain ⟨h4, h5, h6⟩ := V.three_kinds (R.mem u) (R.mem q) (R.mem f) all a0 a1 a2 c1 c2
    exact ⟨near0 h4, V.hue_one h5, V.hue_one h6⟩
  · -- not all of rank `2`
    have h : ∀ i, (eightCodeOf r α c X t (v i)).2 = false := h
    have kind : ∀ i, i ≠ 0 → (eightCodeOf r α c X t (v i)).1 = 1 ∨ (eightCodeOf r α c X t (v i)).1 = 3 := fun i hi => by
      rcases (by generalize (eightCodeOf r α c X t (v i)).1 = k; revert k; decide : (eightCodeOf r α c X t (v i)).1 = 0 ∨ (eightCodeOf r α c X t (v i)).1 = 1 ∨ (eightCodeOf r α c X t (v i)).1 = 2 ∨ (eightCodeOf r α c X t (v i)).1 = 3) with h1 | h1 | h1 | h1
      · exact absurd (V.under (R.mem i) ((S i).1 h1) (R.mem 0) (V.same_hue ((h 0).trans (h i).symm))) (not_le.2 (R.mono 0 i (Fin.pos_iff_ne_zero.2 hi)))
      · exact .inl h1
      · obtain ⟨a1, a2⟩ := (S i).2.2.1 h1
        exact absurd (near0 (V.two_near (R.mem i) a1 a2 (V.hue_two (h i)))) hi
      · exact .inr h1
    have fin : ∀ i j, i ≠ 0 → j ≠ 0 → (eightCodeOf r α c X t (v i)).1 = 3 → (eightCodeOf r α c X t (v j)).1 = 1 → False := fun i j hi hj h1 h2 => by
      obtain ⟨a1, a2⟩ := (S i).2.2.2 h1
      have b0 := V.hue_two (h 0)
      rw [R.zero] at b0
      exact V.not_all_two (R.mem i) (R.mem j) (fun h => hi (near0 h)) (fun h => hj (near0 h)) b0 (V.hue_two (h i)) (V.hue_two (h j)) a1 a2 ((S j).2.1 h2)
    rcases kind 1 (by decide) with h1 | h1 <;> rcases kind 2 (by decide) with h2 | h2
    · exact absurd (inj (V.above_one (R.mem 1) ((S 1).2.1 h1) (R.mem 2) ((S 2).2.1 h2))) (by decide)
    · exact fin 2 1 (by decide) (by decide) h2 h1
    · exact fin 1 2 (by decide) (by decide) h1 h2
    · obtain ⟨a1, a2⟩ := (S 1).2.2.2 h1
      obtain ⟨c1, c2⟩ := (S 2).2.2.2 h2
      exact absurd (inj (V.rest_one (I 1) (I 2) a2 c2 a1 c1 (V.same_hue ((h 1).trans (h 2).symm)))) (by decide)

/-- The codes of both halves satisfy `eightCross`. -/
theorem cross_ok (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) {v v' : Fin 3 → Fin w.1.n} (R : EightRow r α c b ν s₀ v) (R' : EightRow r α c b' ν' s₀ v') :
    eightCross (fun i => eightCodeOf r α c X t (v i)) (fun i => eightCodeOf r α c X t (v' i)) = true := by
  have Z := V.Z
  have D := Z.opn.duo
  have S := fun i => eightKind_spec r α c X t i
  refine decide_eq_true ⟨fun i j h1 h2 => ?_, fun i j h1 h2 => ?_, fun i j h1 h2 h3 => ?_, fun i j h1 h2 => V.hue_off (Z.inner (R.mem i) t) (Z.inner (R'.mem j) t) h1 h2, ?_⟩
  · exact V.symm.above_none (R.mem i) ((S _).2.1 h1) (R'.mem j) (V.same_hue h2)
  · exact V.above_none (R'.mem i) ((S _).2.1 h1) (R.mem j) (V.same_hue h2)
  · obtain ⟨a1, a2⟩ := (S _).2.2.2 h1
    obtain ⟨c1, c2⟩ := (S _).2.2.2 h2
    have := V.rest_one (Z.inner (R.mem i) t) (Z.inner (R'.mem j) t) a2 c2 a1 c1 (V.same_hue h3)
    exact nown Z (R.mem i) (by rw [this]; exact Z.own (R'.mem j))
  · -- the colour of rank `2` occurs
    obtain ⟨k, hk, k2⟩ : ∃ k, Inner w.1.n (plc r α c t k).1 ∧ (eightCodeOf r α c X t k).2 = false := by
      by_contra hno
      push Not at hno
      obtain ⟨f, hf, hc⟩ := V.pres l (.inl rfl)
      obtain ⟨f', hf', hc'⟩ := V.pres l' (.inr rfl)
      have h1 := Bool.eq_true_of_not_eq_false (hno f (D.inner t hf))
      have h2 := Bool.eq_true_of_not_eq_false (hno f' (D.inner t hf'))
      exact V.hue (hc.symm.trans ((V.same_hue (h1.trans h2.symm)).trans hc'))
    rcases Z.split hk with h | h
    · obtain ⟨i, rfl⟩ := R.cover k h
      exact .inl ⟨i, k2⟩
    · obtain ⟨i, rfl⟩ := R'.cover k h
      exact .inr ⟨i, k2⟩

/-- **Kind (A) with `n = 8` ends the start in time.** -/
theorem ends (V : EightView r α c e b b' l l' ν ν' s₀ t T X β p d) (n8 : w.1.n = 8) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (twoEpochs J N) t T) : False := by
  have Z := V.Z
  have D := Z.opn.duo
  obtain ⟨v, R⟩ := V.symm.row_ex n8
  obtain ⟨v', R'⟩ := V.row_ex n8
  obtain ⟨i, j, hi, hj, hf, hh, hm⟩ := of_decide_eq_true (eight_pick (V.symm.half_ok R) (V.half_ok R') (V.cross_ok R R'))
  have hi : rk (palette w.1.col) (w.1.col (v i)) = 1 := of_decide_eq_true hi
  have hj : rk (palette w.1.col) (w.1.col (v' j)) = 1 := of_decide_eq_true hj
  have In : ∀ {γ k}, k ∈ halfOf (plc r α c s₀) γ → Inner w.1.n (plc r α c 0 k).1 := fun hk => Z.inner hk 0
  have co : ∀ {γ k}, k ∈ halfOf (plc r α c s₀) γ → (plc r α c t k).1 = (plc r α c 0 k).1 := fun hk => D.column t (In hk)
  have gd : ∀ {u}, i < u → |(plc r α c t (v i)).1 - b| < |(plc r α c t (v u)).1 - b| ∧ |(plc r α c t (v' j)).1 - b'| < |(plc r α c t (v u)).1 - b'| := fun {u} h =>
    ⟨by have := R.mono i u h; rwa [Z.far_eq (R.mem i), Z.far_eq (R.mem u)] at this, closer Z (R'.mem j) (R.mem u)⟩
  have gd' : ∀ {u}, j < u → |(plc r α c t (v i)).1 - b| < |(plc r α c t (v' u)).1 - b| ∧ |(plc r α c t (v' j)).1 - b'| < |(plc r α c t (v' u)).1 - b'| := fun {u} h =>
    ⟨closer Z.symm (R.mem i) (R'.mem u), by have := R'.mono j u h; rwa [Z.far_eq (R'.mem j), Z.far_eq (R'.mem u)] at this⟩
  have pick : ∀ {k : Fin 4}, ((∃ u, i < u ∧ eightCodeOf r α c X t (v u) = (k, true)) ∨ ∃ u, j < u ∧ eightCodeOf r α c X t (v' u) = (k, true)) → ∃ f, (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c t f).1) ∧ eightKind r α c X t f = k ∧
      rk (palette w.1.col) (w.1.col f) = 1 ∧ |(plc r α c 0 (v i)).1 - b| < |(plc r α c 0 f).1 - b| ∧ |(plc r α c 0 (v' j)).1 - b'| < |(plc r α c 0 f).1 - b'| := fun {k} h => by
    rw [← co (R.mem i), ← co (R'.mem j)]
    rcases h with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
    · exact ⟨v u, ⟨In (R.mem u), Z.inner (R.mem u) t⟩, congrArg Prod.fst h2, of_decide_eq_true (congrArg Prod.snd h2), by rw [← co (R.mem u)]; exact gd h1⟩
    · exact ⟨v' u, ⟨In (R'.mem u), Z.inner (R'.mem u) t⟩, congrArg Prod.fst h2, of_decide_eq_true (congrArg Prod.snd h2), by rw [← co (R'.mem u)]; exact gd' h1⟩
  obtain ⟨f, ⟨f0, ft⟩, fk, f1, gf⟩ := pick hf
  obtain ⟨h, ⟨h0, ht⟩, hk, h1, gh⟩ := pick hh
  obtain ⟨m, m0, mt, m1, ms⟩ : ∃ m, Inner w.1.n (plc r α c 0 m).1 ∧ Inner w.1.n (plc r α c t m).1 ∧ below w.1.col m = 5 / 2 ∧ X - 11 / 4 ≤ (tgt r α c t m).2 := by
    rcases hm with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
    · refine ⟨v u, In (R.mem u), Z.inner (R.mem u) t, V.hue_two h1, V.symm.stays (R.mem u) (V.hue_two h1) ?_⟩
      rcases h2 with h2 | h2
      · exact .inr ((eightKind_spec r α c X t (v u)).2.2.2 h2).2
      · refine .inl fun h => ?_
        have := R.mono 0 u (Fin.pos_iff_ne_zero.2 h2)
        rw [h, R.zero] at this; exact lt_irrefl _ this
    · refine ⟨v' u, In (R'.mem u), Z.inner (R'.mem u) t, V.hue_two h1, V.stays (R'.mem u) (V.hue_two h1) ?_⟩
      rcases h2 with h2 | h2
      · exact .inr ((eightKind_spec r α c X t (v' u)).2.2.2 h2).2
      · refine .inl fun h => ?_
        have := R'.mono 0 u (Fin.pos_iff_ne_zero.2 h2)
        rw [h, R'.zero] at this; exact lt_irrefl _ this
  have eq : ∀ {k}, rk (palette w.1.col) (w.1.col k) = 1 → w.1.col k = w.1.col (v i) := fun hk => rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (hk.trans hi.symm)
  have b1 : ∀ {k}, rk (palette w.1.col) (w.1.col k) = 1 → below w.1.col k = 3 / 2 := fun {k} hk => by
    rcases V.rank k with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  have M : EightQuad r α c (w.1.col (v i)) b b' (v i) (v' j) f h m := ⟨hi, rank_other Z.card (.inl ⟨rfl, rfl⟩) (mem_palette _ _) hi, ⟨In (R.mem i), rfl⟩, ⟨In (R'.mem j), eq hj⟩, ⟨f0, eq f1⟩, ⟨h0, eq h1⟩,
    ⟨m0, fun hc => by have := b1 (k := m) (by rw [hc]; exact hi); rw [m1] at this; norm_num at this⟩, gf, gh⟩
  obtain ⟨f2, f3⟩ := (eightKind_spec r α c X t f).2.2.2 fk
  obtain ⟨h2, h3⟩ := (eightKind_spec r α c X t h).2.2.1 hk
  have h4 := V.pend ht h3
  rw [gap_below, b1 f1] at f2
  rw [gap_below, b1 h1] at h2
  have m2 := V.near mt
  rw [m1] at m2
  have m3 := V.sink m mt
  exact EightPin.ends (s := t) (X := X) ⟨⟨by linarith, by rw [f3]; linarith⟩, ⟨by linarith, by linarith⟩, ⟨⟨by linarith [m2.1], by linarith [m2.2]⟩, ms, by linarith [m2.2]⟩,
    fun k hk => (Z.split hk).elim (fun h => V.symm.range h) fun h => V.range h, V.symm.lead, V.lead⟩ Z.opn M Z.card hH hN hJ hE

end EightView

/-! ## 5. The reductions -/

/-- **`LeadLoose` ends the start in time for every even `n ≥ 8`**: at a `Stop` with both leaders at home, two colours. -/
theorem over_of_leadLoose_eight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (two : TwoPending r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (St : LeadStep r α c t) (L : LeadLoose r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (twoEpochs J N) t T) : ∃ x ≤ T, Over r α c x := by
  by_contra hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun x h1 h2 => hno ⟨x, h1, h2⟩⟩
  have st : s₀ ≤ t := S.root.trans S.late
  have JK := S.order fun β p h => by rw [(home β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have E₁ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold twoEpochs darkEpochs; omega)
  have E₂ : r.EpochsBetween (darkEpochs J N) t T := epochs_fewer hE (by unfold twoEpochs; omega)
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN E₁ st S.rest JK S.first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN E₁ st S.rest (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) S.first
  have Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T := ⟨O, n8, card, epochs_le hE, st, S₁, S', fun v h1 h2 => (JK v h1 h2).1, S.rest⟩
  have tm := Z.team st le_rfl
  have hne := L.1.2
  obtain ⟨X, hv, hm, hm', A | ⟨a, B⟩⟩ := split L tm
  · by_cases n10 : 10 ≤ w.1.n
    · exact A.none Z n10 hv
    have n8' : w.1.n = 8 := by
      have := D.even
      rw [Nat.odd_iff] at this; omega
    obtain ⟨β, p, d, hp, hd, hI⟩ := hv
    exact (⟨Z, S.loose.sink, home, hp, hd, hI, A, hne, pres⟩ : EightView r α c e b b' l l' ν ν' s₀ t T X β p d).ends n8' hH hN hJ hE
  obtain ⟨β, p, d, hp, hd, hI⟩ := hv
  have am : a ∈ palette w.1.col := by rcases B.ld with rfl | rfl <;> exact mem_palette _ _
  have some : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i = a := by
    rcases B.ld with h | h
    · obtain ⟨g, hg, hgc⟩ := pres l (.inl rfl)
      exact ⟨g, D.inner t hg, hgc.trans h.symm⟩
    · obtain ⟨g, hg, hgc⟩ := pres l' (.inr rfl)
      exact ⟨g, D.inner t hg, hgc.trans h.symm⟩
  have conv : ∀ {γ}, (∃ k ∈ halfOf (plc r α c t) γ, k ∉ offRows r α c X t) → ∃ k ∈ halfOf (plc r α c s₀) γ, w.1.col k ≠ a := fun {γ} ⟨k, hk, ho⟩ =>
    ⟨k, (same_half (Z.team le_rfl st) tm).2 (mem_half.1 hk), fun h => ho (B.off k (inner_of tm (mem_half.1 hk).1) h)⟩
  have W : SevenLastLeadLoose.Field r α c e b b' l l' ν ν' s₀ t T X β p d a :=
    ⟨Z, S.loose.sink, two, home, fun R reach β p f k hp hf old hk kf k0 => stop_apart O Z.le S JK reach hp hf old hk kf k0, hp, hd, hI, am, B.off, some, conv hm, conv hm'⟩
  have ra : rk (palette w.1.col) a = 1 := by
    have h1 := rk_pos am
    have h2 := rk_le (palette w.1.col) a
    rw [card] at h2
    by_contra h
    have ra : rk (palette w.1.col) a = 2 := by omega
    obtain ⟨g, hg, hc⟩ := some
    rcases Z.split hg with h | h
    · exact W.symm.no_two ra B.part h hc
    · exact W.no_two ra B.part h hc
  rcases B.ld with h | h
  · have cl' : w.1.col l' ≠ a := fun h' => hne (h.symm.trans h'.symm)
    obtain ⟨⟨g, hg, gc, g0⟩, -⟩ := W.symm.left ra B.part St hH.symm hN hJ cl' h.symm hE
    exact eight_narrow W ra hH hN hJ h.symm cl' hg gc g0 E₂
  · have cl : w.1.col l ≠ a := fun h' => hne (h'.trans h)
    obtain ⟨⟨g, hg, gc, g0⟩, -⟩ := W.left ra B.part St hH hN hJ cl h.symm hE
    exact eight_narrow W.symm ra hH.symm hN hJ h.symm cl hg gc g0 E₂

/-- **`LeadEight` ends the start in time.** -/
theorem over_of_leadEight (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (two : TwoPending r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (St : LeadStep r α c t) (L : LeadEight r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (twoEpochs J N) t T) : ∃ x ≤ T, Over r α c x :=
  over_of_leadLoose_eight D L.2.1.ge hF hH hN hJ card S two home St L.loose pres hE

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or the first last step is `Astray` with a small half.  The number of epochs is the one of `over_or_bareEight`. -/
theorem over_or_bareAstray (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (SevenLastLeadLoose.eightEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ x ≤ T, Over r α c x) ∨ BareAstray r α c b b' l l' s T := by
  have left := fun T' => SevenLastLeadHues.over_or_bareLoose (T := T') D n8 hF hH hN hJ card K
  unfold SevenLastLeadLoose.eightEpochs at hE
  generalize looseEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨x, hx, h⟩ | ⟨s₀, t, tT, S, h | ⟨two, -, home, St, L, pres⟩⟩
  · exact .inl ⟨x, hx.trans T1, h⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, h⟩
  · exact .inl (over_of_leadLoose_eight D n8 hF hH hN hJ card S two home St L pres (epochs_earlier tT hE₂))

/-- **The same from the start of a run** in a frame with no leader outside at time `0`: `start_or_bareEight` without `LeadEight`, and `start_or_astray` for `n = 8` too. -/
theorem start_or_bareAstray (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (SevenLastLeadLoose.eightEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ x ≤ T, Over r α c x) ∨ BareAstray r α c b b' l l' 0 T := by
  have left := over_or_bareAstray D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize SevenLastLeadLoose.eightEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

/-- `BareAstray` is part of `BareEight`: the residual here is contained in the one before. -/
theorem BareAstray.eight (h : BareAstray r α c b b' l l' s T) : BareEight r α c b b' l l' s T := .inl h

end SevenLastLeadEight
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
