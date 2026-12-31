module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsHueTwo

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `CutsHueTwo` is cut to `CutsHueSink`

Hub task 8082, after 8064 (`SevenLastHomeOutCutsHueTwo.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says
that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (2) of the task is closed for the residual that is reached from `Rising`; item (3) is cut to two cases; item (1) is answered only for the states that are taken out; item (4) is open.

## Results

In 1 to 3, `l'` is exactly at its end `(b', H)`, and its old target is outside, level with `H`.  A follower is *shielded* from `l` if another follower with the colour of `l` is nearer to the base of `l` (`CutsRestShield`).  Its *row* is the height `H - (k + 1/2)` for the rank `k` of its colour.

1. **`CutsHueSink`**, a condition on one state (and the fixed columns and colours): `CutsHueTwo` (a field, so the containment holds by definition), and `row`: some follower of the half of `l'` is on its row; and if a follower of this half is on its row, all followers of the half that are nearer to `b'` are
   on their rows too.
2. **Two colours** (item (2), `CutsHueSink.two`): with exactly two colours `CutsHueSink` has no such state: if `l'` is at its end, its target is not outside.
3. **Any colours** (`CutsHueSink.left`): there are three or more colours; no follower of the half of `l` has the colour of `l`; the follower `f` of the half of `l'` that is nearest to `b'` is on its row; and either no follower but `f` has the colour of `l`, or `f` is the only follower of its half
   that is shielded from `l`.
4. **`cutsHueSink_rising`, `cutsHueSink_rising_two`**: from `Rising`, over in time, or a `Reunion` or `CutsHueSink`; with exactly two colours only `CutsHueSink`, with the target of `l'` not outside if `l'` is at its end.
5. **The residual** (`cutsHueSink_over_or_home`): `cutsHueTwo_over_or_home` with `CutsHueSink` in place of `CutsHueTwo`, and other numbers of epochs.  It is contained in the old one (`CutsHueSinkHome.older`).

**What is smaller, and what is not shown.**  The states taken out are those of `CutsHueTwo` with `l'` at its end and its target outside in which `row` fails or 3 fails; with exactly two colours these are all states of this kind.  They do not occur at the time `u` that is chosen after `Rising`: the first `Spoiled` (if the half
of `l` is `Mixed`), else the first `Lifts` or `Spoils`, or the first `Spoils` after a `Plunge`.  This uses the run from `Rising` up to `u`.  It is **not** shown that a run through such a state is over in time without this history, so there is no theorem from the bare state `CutsHueTwo` to `CutsHueSink`.

## Why

* **`l'` goes out only if some follower is far below** (`cutsHueSink_out`).  On its course, `l'` gets a target outside only by a bad look: a good look or a homecoming does not send it out.  If the target is level with `H`, then `l'` is at the height `H`, or the look lowers it straight down, which is not out.  The rule sends `l'` out if all followers are
  `2κ + 2` or more above it, which fails as a follower rests on `H`, or if the lowest one is more than `3/4` below it.  A follower that is more than `1/4` below `H` stays so.  At `Rising` the target of `l'` is its place.
* **A call fixes the level** (`cutsHueSink_level`).  If a follower of the half of `l'` gets a new target by a call, its view is a service or a final phase.  A follower of the half of `l` is on `H`, and `l'` is not above `H`: so the level is `H`, and `l`, on its base column, is exactly at `(b, H)`.  The accepted
  `cutsDown_call` had this place as a hypothesis; now it applies to the calls of `l'` too: the nearer followers are exactly on their rows under `H`.
* **The followers sink in order** (`CutsHueSinkOrder`).  In the half of `l'` a follower goes below `H - 1/4` only by a call: in a final view it reads the height `H` for its own row (`Stays`), or there is no final view (`Kept` with a `Mixed` half of `l`).  So the nearer ones are below already.
* **At `u`** the half of `l` is within `1/4` of `H`, so the follower that is far below is in the half of `l'`; there each follower is on `H` or on its row (`cutsRest_place`).  So the nearest one, `f`, is on its row.  By `CutsHueTwo` two shielded followers are both on `H`; so `f` and another one are not both shielded.  With exactly two
  colours `f` is shielded and another one too (`cutsHue_near`, `cutsHue_partner`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where it is named.  *Eight* is `n8 : 8 ≤ n`.  *Hues* is `hu : Hues` (two followers have different colours).
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* is `hE`, the number of epochs that is named in the last column.  *Off* is `p`, `o` (`l'` is at `(b', H)`, and its target is outside).
All rows are of our own revision of the program of pp. 186-189.

| Lean | hypotheses | status |
|---|---|---|
| **`cutsHueSink_over_or_home`** | Duo, Eight, `hF : IsFrame`, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders exactly on their base columns at `t`), `off` (the target of a leader is off its base column), Epochs | PROVED: over in time, or `CutsHueSinkHome` for one of the two leaders; `cutsHueSinkHomeEpochs` |
| `CutsHueSinkHome.older`, `CutsHueSinkBack.older`, `CutsHueSinkLeaves.older` | `h`, the new residual | PROVED: contained in `CutsHueTwoHome`, `CutsHueTwoBack`, `CutsHueTwoLeaves` |
| `cutsHueSinkBack_of`, `cutsHueSinkLeaves_of` | `h : OutLast` (`Left`) up to `T₁`, Open (no `ht`), Eight, Low, Epochs from `T₁` | PROVED: `CutsHueSinkBack` (`CutsHueSinkLeaves`); `cutsHueSinkLeaveEpochs` |
| **`cutsHueSink_rising_two`** | Open (no `ht`), Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, Epochs | PROVED: at some `u`, `CutsHueSink`, and the target of `l'` is not outside if `l'` is at its end; `cutsHueSinkRisingEpochs` |
| **`cutsHueSink_rising`** | Open (no `ht`), Eight, Low, `h : Rising` at `s`, Epochs | PROVED: `Reunion` or `CutsHueSink` at some `u`; `cutsHueSinkRisingEpochs` |
| **`CutsHueSink.left`** | `h : CutsHueSink` at `t`, Duo, Eight, Off | PROVED, one state |
| **`CutsHueSink.two`** | `h : CutsHueSink` at `t`, Duo, Eight, `h2` (exactly two colours), `p` (`l'` is at `(b', H)`) | PROVED, one state |
| `CutsHueSink.hue` | `h : CutsHueSink` at `t`, Duo, Eight, Off, `hj` (`j` is in the half of `l`) | PROVED, one state |
| `CutsHueSink.alone` | `h : CutsHueSink` at `t`, Off, `hf`, `ef`, `sf` (`f` is in the half of `l'`, on its row, shielded from `l`), `hg`, `gf` (`g` is another one of this half) | PROVED, one state |
| `CutsHueSink.nearest` | `h : CutsHueSink` at `t`, Duo, Eight, Off | PROVED, one state |
| **`cutsHueSink_of`** | `h : Cuts` at `t`, `S` (`CutsHueSinkOrder` at `t`, if `l'` is at its end with its target outside), Open (no `ht`), Eight, Hues, Low, Epochs | PROVED: `CutsHueSink` at `t`; `1 + (1 + goneEpochs)` |
| **`cutsHueSink_cuts`** | Open (no `ht`), Eight, Low, `h : Rising` at `s`, `hE₁` (epochs from `s` to `T₁`), `hE₂` (epochs from `T₁` to `T`) | PROVED: `Reunion`, or `Cuts` with the order at some `u` |
| `cutsHueSink_plunge` | `P : Plunge` at `t`, Open (no `ht`), Eight, Hues, Low, `hE₁` (`plungeEpochs` from `t` to `T₁`), `hE₂` (`cutEpochs` from `T₁` to `T`) | PROVED: `Reunion`, or `Cuts` at some `u ≤ T₁`, with the target of `l'` not outside if `l'` is at its end |
| `cutsHueSink_run` | `S : CutsHueSinkOrder` at `s`, Open (no `ht`), Eight, `su : s ≤ u`, `uT : u ≤ T`, `K` (`CutsHueSinkBase` from `s` to `u`) | PROVED: the order at `u` |
| `cutsHueSink_start` | `h : Rising` at `s`, Duo | PROVED: the order at `s` |
| **`CutsHueSinkOrder.next`** | `S : CutsHueSinkOrder` at `t`, `K : CutsHueSinkBase` at `t`, Open, Eight | PROVED, one event |
| `cutsHueSink_kept` | `K : Kept` at `t`, Duo, Eight, Hues, `M` (the half of `l` is `Mixed`), `hg`, `og`, `tg` (`g` is a follower of the half of `l`, with others of two colours beside it), `o` (`l` is not strictly inside), `k : Course` | PROVED: `CutsHueSinkBase` |
| `cutsHueSink_mixed` | `K : Kept` at `t`, Duo, Eight, Hues, `M`, `tm : Team`, `home`, `home'` (both leaders on their base columns), `hi`, `hl`, `hz` (the follower `i` looks and gets a new target), `V : Views` | PROVED: contradiction, one state |
| `cutsHueSink_stays` | `S : Stays` at `t`, `C : Crew`, Duo, `k : Course` | PROVED: `CutsHueSinkBase` |
| **`cutsHueSink_out`** | Open, `hl` (`l'` looks), `hg`, `gH` (a follower is on `H`), `k : Course`, `o`, `q` (the new target is outside, at the height `H`) | PROVED, one look: `Sunk` |
| **`cutsHueSink_look`** | Open, Eight, `hg`, `gH` (a follower of the half of `l` is on `H`), `side` (`l` is not strictly inside), `low` (`l'` is not above `H`), `hi`, `hl` (a follower `i` of the half of `l'` looks) | PROVED, one look |
| **`cutsHueSink_level`** | places: `h : Team`, `hc : Cells`, `ho` (`n` even), `n6 : 6 ≤ n`, `hl`, `hl'` (the leaders), `home` (`l'` is on its base column), `low` (`l` is not above `H`), `hg`, `og`, `gH` (a follower of the half of `l'` is on `H`), `hi`, `own` (`i` is a follower of the half of `l`), `k1`, `k2`, `hs` (`l` is on a signal point for `i` under `Ξ`), `others` (the other followers of this half are on `Ξ` or on their rows under it), `hT`, `hz` (`i` looks and gets a new target) | PROVED, one look: `l'` is at `(b', H)`.  Here `l` is the leader that calls |
| `CutsHueSinkBase`, `CutsHueSinkOrder`, `CutsHueSink`, `CutsHueSinkLeaves`, `CutsHueSinkBack`, `CutsHueSinkHome`, `cutsHueSinkRisingEpochs`, `cutsHueSinkLeaveEpochs`, `cutsHueSinkHomeEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  `cutsHueSink_level` begins as `cutsDown_call`; `cutsHueSink_look` follows the cases of `Stays.look_foll`; `cutsHueSink_cuts` follows `rising_cuts`, which does not give the run up to its state; section 6 follows the last section of `SevenLastHomeOutCuts.lean` and section 6 of
`SevenLastHomeOutCutsHueTwo.lean` with the new state.  The files before this one are accepted and were not changed.

**Not covered here.**

* **`CutsHueSink`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  In `CutsHueSink` there are left:
  - three or more colours, `l'` at its end with an old target `o` outside, `0 < o ≤ 2/5`, in the two cases of `CutsHueSink.left` (the rest of item (3)): no follower but `f` has the colour of `l`, so none of the half of `l'` is shielded; or `f` is the only shielded one of this half;
  - `l'` at its end with an old target inside, or straight down, while its half does not hold `H` (item (4)), also with two colours;
  - `l'` at rest at its end, and an old target of a follower that does not fit, also with two colours;
  - `l'` strictly inside, with any target at most `2/5` outside, or not outside, also with two colours.

  If the half of `l` is not `Mixed`, the look may still be one of `l'` with a follower more than `1/4` below `H` (`Sunk`); it is closed only together with the cases of 2 and 3.
* **A run that reaches `CutsBare`, `CutsHue`, `CutsHueTwo` or `CutsHueSink`** (item (1)), or a proof that none does: neither is given, but for the states taken out here.
* **The bare state `CutsHueTwo`**, without the run from `Rising`: see above.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task.
* **`Inside`**: taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `CutsHueSinkBack` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `CutsHueSinkHome` is stated for one only.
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

namespace SevenLastHomeOutCutsHueSink

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_inj)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues Two)
open SevenLastHomeOutBack (Falsely goneEpochs look_home)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutFalse (Mixed half_two hue_of_reads)
open SevenLastHomeOutHalfway (InHalf Apart Crew crew_of)
open SevenLastHomeOutArrived (Rising Inside Left breaks_at good_in)
open SevenLastHomeOutRising (Kept Stalled Spoiled Sunk home_stay kept_of_rising)
open SevenLastHomeOutHalf (Reunion)
open SevenLastHomeOutSpoiled
open SevenLastHomeOutCuts
open SevenLastHomeOutPlunge
open SevenLastHomeOutCutsEnd
open SevenLastHomeOutCutsLast
open SevenLastHomeOutCutsRest
open SevenLastHomeOutCutsWay
open SevenLastHomeOutCutsDown
open SevenLastHomeOutCutsBare
open SevenLastHomeOutCutsHue
open SevenLastHomeOutCutsHueTwo

/-! ## 1. A call fixes the level -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ H b b' Ξ : ℝ} {i l l' g : Fin n} {k : ℕ} {z : ℝ × ℝ}

/-- **A call fixes the place of the other leader.**  `l` is strictly inside and not above `H`, exactly on a signal point under `Ξ` for the follower `i` of its half; `i` gets a new target; `l'` is on its base column; and a follower `g` of the half of `l'` is on `H`.  Then
`l'` is exactly at `(b', H)`.  `cutsDown_call` has this as a hypothesis. -/
theorem cutsHueSink_level (h : Team x col e) (hc : Settle.Cells x e) (ho : ¬ Odd n) (n6 : 6 ≤ n) (hl : Leads x b l) (hl' : Leads x b' l') (home : (x l').1 = b') (low : (x l).2 ≤ H)
    (hg : Foll n (x g).1) (gH : (x g).2 = H) (hi : Foll n (x i).1) (own : Own b (x i).1) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hs : x l = sig n (palette col).card b Ξ (x i).1 k)
    (others : ∀ g, Foll n (x g).1 → Own b (x g).1 → g ≠ i → (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g) (hT : Turn col x i ρ z) (hz : z ≠ x i) (og : Own b' (x g).1) : x l' = (b', H) := by
  have n5 := h.n5
  have fol : ∀ {j}, Foll n (x j).1 → SevenRowGroups.Fol e j := fun hj => (SevenRowGroups.fol_iff n5 hc).2 (inner_of h hj)
  have at' : ∀ {j}, Foll n (x j).1 → (x j).1 = SevenRowGroups.colOf e j := fun hj => SevenRowGroups.at_col n5 hc (fol hj)
  have C : SevenPoor.Called e col x b i Ξ k := by
    refine ⟨hl.1, ⟨fol hi, by rw [← at' hi]; exact own⟩, k1, k2, ⟨l, hl, by rw [hs, at' hi]⟩, fun g gi hg => ?_⟩
    have hg' := (SevenRowGroups.fol_iff n5 hc).1 hg.1
    exact others g hg'.foll (by rw [at' hg'.foll]; exact hg.2) gi
  obtain ⟨S, Y, hV, hP, hX⟩ := SevenLooseOver.gate_of_move n5 ho hc C hT hz
  have hY := SevenPoor.one_height n6 ho hc C hV hP hX
  have s3 := (SevenRowGroups.sig_point (Ξ := Ξ) n5 ho hl.1 (h.onCol hi) own hi k1 k2).2.2.1
  rw [← hs] at s3
  obtain ⟨a, haS, -⟩ := hV.all g
  have a1 : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos (hP _ haS)
  rcases hX with hX | hX
  swap
  · exfalso
    have q := (abs_le.1 (hX.1 _ haS hg).1).2
    have q : (x g).2 - (x i).2 - (Y - ((rk (palette col) a : ℝ) + 1 / 2)) ≤ 1 / 4 := q
    linarith
  -- `l'` is exactly at `(b', Ξ)`
  have eq : (x l').2 = Ξ := by
    obtain ⟨c, hcS, -⟩ := hV.all l'
    rcases hX.2.2 b' hl'.1 _ hcS hl'.2 with q | ⟨q, hq, hqf, hqo, ⟨s, -, -, q1, q2⟩, -⟩
    · have q : (x l').2 - (x i).2 = Y := congrArg Prod.snd q
      linarith
    · obtain ⟨j, ej, -⟩ := hV.back q hq
      have on : OnCol n q.1.1 := by rw [ej]; exact h.onCol (by rw [ej] at hqf; exact hqf)
      have no : (sigOf n (palette col) b' Y q).1 ≠ b' := SevenMixed.sig_off hl'.1 on hqo hqf (rk_pos (hP q hq)) (rk_le _ _)
      have q1 : (x l').1 - b' = s * ((sigOf n (palette col) b' Y q).1 - b') := q1
      rw [home, sub_self] at q1
      have s0 : s = 0 := (mul_eq_zero.1 q1.symm).resolve_right (sub_ne_zero.2 no)
      have q2 : (x l').2 - (x i).2 - Y = s * ((sigOf n (palette col) b' Y q).2 - Y) := q2
      rw [s0] at q2
      linarith
  refine Prod.ext home (eq.trans ?_)
  rcases hX.2.1 _ haS hg with (q | q) | ⟨β, hβ, o, -, p, hp, hw, hq⟩
  · have q : (x g).2 - (x i).2 = Y := q
    linarith
  · exfalso
    have q : (x g).2 - (x i).2 = Y - ((rk (palette col) a : ℝ) + 1 / 2) := q
    linarith
  · exfalso
    have o : Own β (x g).1 := o
    obtain rfl := own_unique hβ hl'.1 (h.onCol hg) o og
    obtain ⟨j, ej, -⟩ := hV.back p hp
    have hj : Wide (x j).1 β := by rw [ej] at hw; exact hw
    obtain rfl : j = l' := SevenSpan.lead_one n5 hc ⟨hβ, hj⟩ hl'
    refine SevenMixed.sig_off hβ (h.onCol hg) og hg (rk_pos (hP _ haS)) (rk_le _ _) ((congrArg Prod.fst hq).symm.trans ?_)
    rw [ej]; exact home

end places

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g g' i j k : Fin w.1.n}
  {s t u T T₁ N J : ℕ} {H B X Z : ℝ}

/-! ## 2. One look -/

/-- **One look of a follower of the half of `l'`**, while a follower `g` of the half of `l` is on `H`, `l` is not strictly inside, and `l'` is not above `H`: it stays; or both leaders are on their base columns, and it goes towards a row that it reads; or it is called, and then all followers that are
nearer to `b'` are exactly on their rows under `H`. -/
theorem cutsHueSink_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hg : InHalf r α c b g) (gH : (plc r α c t g).2 = H) (side : 0 ≤ offs b (plc r α c t l).1) (low : (plc r α c t l').2 ≤ H)
    (hi : InHalf r α c b' i) (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i ∨
      (Team (plc r α c t) w.1.col e ∧ ((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b') ∧ ∃ a Z γ s, Views w.1.col (plc r α c t) i a Z ∧ 0 ≤ γ ∧ γ ≤ 1 ∧
        (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + γ * (row Z (rk (palette w.1.col) a) + s - (plc r α c t i).2) ∧ |s| ≤ 1 / 4) ∨
      ∀ k, InHalf r α c b' k → |(plc r α c 0 k).1 - b'| < |(plc r α c 0 i).1 - b'| → (plc r α c t k).2 = rowOf w.1.col H k := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi.1
  by_cases hz : tgt r α c (t + 1) i = plc r α c t i
  · exact .inl hz
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact .inl (home_stay hi' hT hH.choose_spec)
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  right
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, others, -, -, -⟩
  · exact absurd h hz
  · left
    rcases SevenLastFalls.look_read tm D.even hi'.foll hT h with h' | ⟨a, Z, V, γ, s, g0, g1, ez, hs, -⟩
    · exact absurd h' hz
    · exact ⟨tm, ⟨h b l (D.lead t), h b' l' (D.lead' t)⟩, a, Z, γ, s, V, g0, g1, ez, hs⟩
  · right
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd side (not_le.2 sg)
    have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z side).trans (offs_base D.b0).symm)
    have fg := (D.inner t hg.1).foll
    have og : Own b (plc r α c t g).1 := by rw [D.column t hg.1]; exact hg.2
    have pl := cutsHueSink_level tm (D.cells t) D.even (by omega) hp (D.lead t) home low fg gH hi'.foll own k1 k2 hs others hT hz og
    intro k hk near
    exact cutsDown_call tm (D.cells t) D.even (by omega) hp (D.lead t) pl low fg (by rw [gH]; linarith) hi'.foll own k1 k2 hs others hT hz k (D.inner t hk.1).foll (by rw [D.column t hk.1]; exact hk.2)
      (by rw [D.column t hk.1, D.column t hi.1]; exact near)

/-- **A look of `l'` on its course that sends it out, level with `H`**: some follower is more than `3/4` below `H`. -/
theorem cutsHueSink_out (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (k : Course r α c b' l' H t)
    (o : 0 < offs b' (tgt r α c (t + 1) l').1) (q : (tgt r α c (t + 1) l').2 = H) : Sunk r α c H t := by
  have D := O.duo
  have p := (k.place D).1
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨X, hX⟩ := hH
    exact absurd ((look_home D hl hX).2.trans p) (not_le.2 o)
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · exact absurd (good_in O ht hl hH hS) (not_le.2 o)
  obtain ⟨W, ⟨v, hv, ev⟩, hW, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O ht hl hH hS
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have wg := hW g (D.inner t hg)
  rcases hA with ⟨⟨k, -⟩, -⟩ | ⟨k, -⟩ | ⟨k1, k2, k3⟩ | ⟨⟨-, k1⟩, k2, k3⟩ | ⟨-, k1, k2, k3⟩
  · linarith
  · linarith
  · rw [k3] at q2
    linarith
  · rw [k3] at q2
    refine ⟨v, D.inner 0 hv, ?_⟩
    rw [ev]; linarith
  · rw [k2] at q1
    linarith

/-! ## 3. The order in which the followers sink -/

/-- What one event needs, common to `Stays` and `Kept` of the files before: a follower of the half of `l` is on `H`; `l` is not strictly inside; `l'` is on its course; a follower more than `1/4` below `H` has its target there too; and a follower of the half of `l'` that is not so low and has a final view
reads the height `H` for its own row. -/
structure CutsHueSinkBase (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  rest : ∃ g, InHalf r α c b g ∧ (plc r α c t g).2 = H
  side : 0 ≤ offs b (plc r α c t l).1
  course : Course r α c b' l' H t
  sunk : ∀ j, Fo r α c j → (plc r α c t j).2 < H - 1 / 4 → (tgt r α c t j).2 < H - 1 / 4
  view : ∀ i a Z, InHalf r α c b' i → Team (plc r α c t) w.1.col e → (plc r α c t l).1 = b → (plc r α c t l').1 = b' → r.Looks t i → tgt r α c (t + 1) i ≠ plc r α c t i →
    Views w.1.col (plc r α c t) i a Z → H - 1 / 4 ≤ (plc r α c t i).2 → row Z (rk (palette w.1.col) a) = H

/-- **The order**: if the target of `l'` is outside, level with `H`, then some follower is more than `1/4` below `H`; and the followers of the half of `l'` go below `H - 1/4` one after the other, the one nearest to `b'` first. -/
structure CutsHueSinkOrder (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  out : 0 < offs b' (tgt r α c t l').1 → (tgt r α c t l').2 = H → Sunk r α c H t
  row : ∀ i k, InHalf r α c b' i → InHalf r α c b' k → |(plc r α c 0 k).1 - b'| < |(plc r α c 0 i).1 - b'| → (plc r α c t i).2 < H - 1 / 4 ∨ (tgt r α c t i).2 < H - 1 / 4 → (plc r α c t k).2 < H - 1 / 4

/-- `Stays` on the course of `l'` is enough. -/
theorem cutsHueSink_stays (S : Stays r α c b b' l l' g g' H t) (C : Crew r α c b g g') (D : Duo r α c e b b' l l') (k : Course r α c b' l' H t) : CutsHueSinkBase r α c b b' e l l' H t := by
  refine ⟨⟨g, C.mg, (S.rest g (.inl rfl)).1⟩, S.side, k, S.sunk, fun i a Z hi tm _ _ _ _ V lo => ?_⟩
  obtain ⟨hr, -, -⟩ := S.toCore.read D C tm V
  have up := (S.low i hi.1).1
  have own := V.own.1
  unfold rowOf at hr
  have e' : rk (palette w.1.col) a = rk (palette w.1.col) (w.1.col g) := by
    unfold row at own hr
    obtain ⟨o1, o2⟩ := abs_le.1 own
    rcases lt_trichotomy (rk (palette w.1.col) a) (rk (palette w.1.col) (w.1.col g)) with h | h | h
    · have h : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h
      linarith
    · exact h
    · have h : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
      linarith
  rw [e']; exact hr

/-- **With a `Mixed` half of `l` no follower has a final view** beside `Kept`. -/
theorem cutsHueSink_mixed (K : Kept r α c b' l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (M : Mixed r α c b) (tm : Team (plc r α c t) w.1.col e) (home : (plc r α c t l).1 = b)
    (home' : (plc r α c t l').1 = b') (hi : Fo r α c i) (hl : r.Looks t i) (hz : tgt r α c (t + 1) i ≠ plc r α c t i) {a : Fin w.1.m} (V : Views w.1.col (plc r α c t) i a Z) : False := by
  have no : ¬ Stalled r α c b b' l l' H t := fun h => h.not_mixed D n8 M
  have R : Reads r α c t Z := .inl ⟨i, a, ⟨D.inner t hi, hl, hz⟩, V⟩
  obtain ⟨g, gi, hg, og, tg⟩ := half_two D n8 hu tm i
  obtain ⟨-, hc⟩ := hue_of_reads D n8 hu home home' R (fun j hj => K.spot home home' R no hj) hg (K.rest D hg og tg).1 (V.others g gi (D.inner t hg).foll).1
  obtain ⟨f, f', h1, h2, ⟨h3, -⟩, ⟨h4, -⟩, hne⟩ := M i
  exact hne ((hc f h3 (V.others f h1 (D.inner t h3).foll).1).trans (hc f' h4 (V.others f' h2 (D.inner t h4).foll).1).symm)

/-- `Kept` on the course of `l'`, with a `Mixed` half of `l`, is enough. -/
theorem cutsHueSink_kept (K : Kept r α c b' l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (M : Mixed r α c b) (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g)
    (o : 0 ≤ offs b (plc r α c t l).1) (k : Course r α c b' l' H t) : CutsHueSinkBase r α c b b' e l l' H t := by
  refine ⟨⟨g, ⟨hg, og⟩, (K.rest D hg og tg).1⟩, o, k, fun j hj h => ?_, fun i a Z hi tm h h' hl hz V _ => (cutsHueSink_mixed K D n8 hu M tm h h' hi.1 hl hz V).elim⟩
  rcases K.1 j hj with q | ⟨-, q, -⟩
  · linarith [(abs_le.1 q.1.1).1]
  · linarith

/-- **One event keeps the order.** -/
theorem CutsHueSinkOrder.next (S : CutsHueSinkOrder r α c b' l' H t) (K : CutsHueSinkBase r α c b b' e l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) : CutsHueSinkOrder r α c b' l' H (t + 1) := by
  have D := O.duo
  obtain ⟨g, hg, gH⟩ := K.rest
  have stay : ∀ {j}, Fo r α c j → (plc r α c t j).2 < H - 1 / 4 → (plc r α c (t + 1) j).2 < H - 1 / 4 := fun {j} hj h => by
    rcases D.one t j with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1]; exact SevenLastBadInside.mix_lt b0 b1 h (K.sunk j hj h)
    · rw [e1]; exact h
  have sunk : Sunk r α c H t → Sunk r α c H (t + 1) := fun ⟨q, hq, h⟩ => ⟨q, hq, stay hq h⟩
  refine ⟨fun o q => sunk ?_, fun i k hi hk near h => stay hk.1 ?_⟩
  · rcases D.one t l' with ⟨β, -, -, -, e2⟩ | ⟨hl, -⟩
    · rw [e2] at o q; exact S.out o q
    · exact cutsHueSink_out O ht hl hg.1 gH K.course o q
  by_cases lo : (plc r α c t i).2 < H - 1 / 4
  · exact S.row i k hi hk near (.inl lo)
  have lo' := not_lt.1 lo
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · refine S.row i k hi hk near (.inr ?_)
    rcases h with h | h
    · by_contra h'
      have h' := not_lt.1 h'
      have e1 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 lo')]
    · rwa [e2] at h
  rw [e1] at h
  have h := h.resolve_left lo
  rcases cutsHueSink_look O ht n8 hg gH K.side (K.course.place D).2 hi hl with q | ⟨tm, ⟨h1, h2⟩, a, Z, γ, s, V, g0, g1, ez, hs⟩ | q
  · rw [q] at h; exact absurd h lo
  · exfalso
    have hz : tgt r α c (t + 1) i ≠ plc r α c t i := fun q => by rw [q] at h; exact lo h
    rw [K.view i a Z hi tm h1 h2 hl hz V lo'] at ez
    have s1 := (abs_le.1 hs).1
    nlinarith [mul_nonneg g0 (by linarith : 0 ≤ H + s - (H - 1 / 4)), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 lo')]
  · rw [q k hk near]
    linarith [row_under (w := w) H k]

/-- At `Rising` all followers are on `H`, with their targets within `1/4`, and `l'` rests at its end. -/
theorem cutsHueSink_start (h : Rising r α c b b' l l' H s) (D : Duo r α c e b b' l l') : CutsHueSinkOrder r α c b' l' H s := by
  refine ⟨fun o _ => ?_, fun i k hi _ _ q => ?_⟩
  · rw [(D.look h.look.1).1, h.ends.2, offs_base D.b0'] at o
    exact absurd o (lt_irrefl _)
  · exfalso
    obtain ⟨p, k⟩ := h.foll i hi.1
    rcases q with q | q
    · linarith
    · rcases k with k | ⟨-, -, k, -⟩
      · linarith
      · linarith [(abs_le.1 k).1]

/-- **The order lasts** as long as `CutsHueSinkBase` does. -/
theorem cutsHueSink_run (S : CutsHueSinkOrder r α c b' l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (su : s ≤ u) (uT : u ≤ T) (K : ∀ τ, s ≤ τ → τ ≤ u → CutsHueSinkBase r α c b b' e l l' H τ) :
    CutsHueSinkOrder r α c b' l' H u := by
  have run : ∀ τ, s ≤ τ → τ ≤ u → CutsHueSinkOrder r α c b' l' H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next (K τ hτ (by omega)) O (by omega) n8
  exact run u su le_rfl

/-! ## 4. `Cuts` with the order -/

/-- **From a `Plunge` to `Cuts` with `l'` not on its way out**: `plunge_on`, stopped at the first `Spoils`. -/
theorem cutsHueSink_plunge (P : Plunge r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE₁ : r.EpochsBetween (plungeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (cutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ X v, t ≤ v ∧ v ≤ T ∧ Reunion r α c b b' l l' X v) ∨
      ∃ u, t ≤ u ∧ u ≤ T₁ ∧ Cuts r α c b b' l l' H u ∧ (plc r α c u l' = (b', H) → ¬ 0 < offs b' (tgt r α c u l').1) := by
  have D := O.duo
  have h0 := epochs_le hE₂
  by_cases noR : ∃ X v, t ≤ v ∧ v ≤ T ∧ Reunion r α c b b' l l' X v
  · exact .inl noR
  right
  have A := P.lifts.apart
  obtain ⟨g, g', C, K₀⟩ := P.state
  obtain ⟨v, v1, v2, ⟨X, v3⟩ | v3⟩ := plunge_on P (O.mono h0) n8 hu hB hN hJ hE₁
  · exact absurd ⟨X, v, v1, v2.trans h0, v3⟩ noR
  have ex : ∃ u, t ≤ u ∧ Spoils r α c b b' l l' H u := ⟨v, v1, v3.spoilt.toSpoils⟩
  have uT : Nat.find ex ≤ T₁ := (Nat.find_min' ex ⟨v1, v3.spoilt.toSpoils⟩).trans v2
  obtain ⟨u1, L⟩ := Nat.find_spec ex
  have mn : ∀ τ, t ≤ τ → τ < Nat.find ex → ¬ Spoils r α c b b' l l' H τ := fun τ h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = u at uT u1 L mn
  have run : ∀ τ, t ≤ τ → τ ≤ u → Dive r α c b b' l l' g g' H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => dive_of P D hu C K₀
    | succ τ hτ ih =>
      intro h
      have E := epochs_earlier (show τ + 1 ≤ T₁ by omega) hE₂
      unfold cutEpochs at E
      exact ((ih (by omega)).next O n8 A C hB hN hJ (fun X v a1 a2 a3 => noR ⟨X, v, hτ.trans a1, a2, a3⟩) (mn τ hτ (by omega)) (epochs_fewer E (by omega)) (epochs_fewer E (by omega))).1
  have S := run u u1 le_rfl
  rcases cuts_of L S.course (fun M => absurd M (not_mixed P)) (fun _ => ⟨g, g', C, S.stays⟩) O n8 hB hN hJ (epochs_earlier uT hE₂) with ⟨X, x, h3, h4, h5⟩ | h
  · exact absurd ⟨X, x, u1.trans h3, h4, h5⟩ noR
  refine ⟨u, u1, uT, h, fun p o => ?_⟩
  rcases S.inn with ⟨-, q⟩ | q
  · exact lt_asymm o q
  · rw [p, offs_base D.b0'] at q; exact lt_irrefl _ q

/-- **From `Rising`: over in time, or a `Reunion`, or `Cuts` with the order**, if the target of `l'` is outside while `l'` is at its end.  This is `rising_bare`; the state is the first `Spoiled`, `Lifts` or `Spoils`, so that `kept_run` or `stays_run` holds up to it. -/
theorem cutsHueSink_cuts (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE₁ : r.EpochsBetween (SevenLastHomeOutRising.risingEpochs J N + (1 + staysEpochs J N (SevenStartEnds.size δ w.1))) s T₁)
    (hE₂ : r.EpochsBetween (plungeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) + (cutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) + (1 + (1 + goneEpochs J N)))) T₁ T) :
    (∃ X v, s ≤ v ∧ v ≤ T ∧ Reunion r α c b b' l l' X v) ∨
      ∃ u, s ≤ u ∧ r.EpochsBetween (1 + (1 + goneEpochs J N)) u T ∧ Cuts r α c b b' l l' H u ∧ (plc r α c u l' = (b', H) → 0 < offs b' (tgt r α c u l').1 → CutsHueSinkOrder r α c b' l' H u) := by
  have D := O.duo
  have O₁ := O.mono (epochs_le hE₂)
  obtain ⟨p, p'⟩ := h.ends
  have z : offs b (plc r α c s l).1 = 0 := by rw [p, offs_base D.b0]
  have z' : offs b' (plc r α c s l').1 = 0 := by rw [p', offs_base D.b0']
  have a : offs b (tgt r α c s l).1 = 0 := by rw [h.up.1, offs_base D.b0]
  have e0 := (D.look h.look.1).1
  have k : Course r α c b' l' H s := .inr ⟨z'.le, by rw [p'], by rw [e0], by rw [e0], .inl (by rw [e0])⟩
  have tm := SevenLastMono.team_in D z.le z'.le
  have S₀ := cutsHueSink_start h D
  have Eg : ∀ {u}, u ≤ T₁ → r.EpochsBetween (goneEpochs J N) u T := fun h => epochs_fewer (epochs_earlier h hE₂) (by omega)
  have Ec : ∀ {u}, u ≤ T₁ → r.EpochsBetween (cutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) u T := fun h => epochs_fewer (epochs_earlier h hE₂) (by omega)
  have Ee : ∀ {u}, u ≤ T₁ → r.EpochsBetween (1 + (1 + goneEpochs J N)) u T := fun h => epochs_fewer (epochs_earlier h hE₂) (by omega)
  by_cases hM : Mixed r α c b
  · obtain ⟨u₀, h1, h2, h3⟩ := SevenLastHomeOutRising.rising_mixed O₁ n8 hM hB hN hJ h (epochs_fewer hE₁ (Nat.le_add_right _ _))
    have ex : ∃ u, s ≤ u ∧ Spoiled r α c b b' l l' H u := ⟨u₀, h1, h3⟩
    have uT : Nat.find ex ≤ T₁ := (Nat.find_min' ex ⟨h1, h3⟩).trans h2
    obtain ⟨u1, L⟩ := Nat.find_spec ex
    have mn : ∀ τ, s ≤ τ → τ < Nat.find ex → ¬ Spoiled r α c b b' l l' H τ := fun τ h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
    generalize Nat.find ex = u at uT u1 L mn
    obtain ⟨g, -, hg, og, tg⟩ := half_two D n8 h.hues tm l
    have run := kept_run O n8 h.hues hM hg og tg hB hN hJ (kept_of_rising h D) z.ge a.ge k mn (Eg uT)
    have S := cutsHueSink_run S₀ O n8 u1 (uT.trans (epochs_le hE₂)) fun τ h1 h2 => by
      obtain ⟨K, ⟨o, -⟩, q⟩ := run τ h1 h2
      exact cutsHueSink_kept K D n8 h.hues hM hg og tg o q
    rcases cuts_of (spoils_of_spoiled L D) (run u u1 le_rfl).2.2 (fun _ => L) (fun n => absurd hM n) O n8 hB hN hJ (Ec uT) with ⟨X, v, h1, h2, h3⟩ | R
    · exact .inl ⟨X, v, u1.trans h1, h2, h3⟩
    · exact .inr ⟨u, u1, Ee uT, R, fun _ _ => S⟩
  obtain ⟨g, g', C⟩ := crew_of D n8 tm (by
    unfold Mixed at hM
    push Not at hM
    exact hM.imp fun i hi f f' h1 h2 h3 h4 h5 h6 => hi f f' h1 h2 ⟨h3, h5⟩ ⟨h4, h6⟩)
  have K := stays_of_kept (kept_of_rising h D) D h.hues C z.ge (by rw [z']; exact fun h => absurd h (lt_irrefl _))
  obtain ⟨u₀, h1, h2, h3⟩ := rising_spoils O₁ n8 hB hN hJ h hE₁
  have ex : ∃ u, s ≤ u ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := ⟨u₀, h1, h3⟩
  have uT : Nat.find ex ≤ T₁ := (Nat.find_min' ex ⟨h1, h3⟩).trans h2
  obtain ⟨u1, L⟩ := Nat.find_spec ex
  have mn : ∀ τ, s ≤ τ → τ < Nat.find ex → ¬ (Lifts r α c b b' l l' H τ ∨ Spoils r α c b b' l l' H τ) := fun τ h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = u at uT u1 L mn
  have run := stays_run O C hB hN hJ K a.ge k mn (Eg uT)
  obtain ⟨K', a', k'⟩ := run u u1 le_rfl
  rcases L with L | L
  · have E := Ec uT
    unfold cutEpochs at E
    rcases lifts_out L ⟨g, g', C, K'⟩ a' k' O n8 hB hN hJ (epochs_fewer E (by omega)) with ⟨X, v, h1, h2, h3⟩ | R
    · exact .inl ⟨X, v, u1.trans h1, h2, h3⟩
    obtain ⟨T₂, hE₃, hE₄⟩ := epochs_add _ (epochs_earlier uT hE₂)
    rcases cutsHueSink_plunge R O n8 h.hues hB hN hJ hE₃ (epochs_fewer hE₄ (by omega)) with ⟨X, v, h1, h2, h3⟩ | ⟨v, v1, v2, v3, v4⟩
    · exact .inl ⟨X, v, u1.trans h1, h2, h3⟩
    · exact .inr ⟨v, u1.trans v1, epochs_fewer (epochs_earlier v2 hE₄) (by omega), v3, fun p o => absurd o (v4 p)⟩
  · have S := cutsHueSink_run S₀ O n8 u1 (uT.trans (epochs_le hE₂)) fun τ h1 h2 => cutsHueSink_stays (run τ h1 h2).1 C D (run τ h1 h2).2.2
    rcases cuts_of L k' (fun h => absurd h hM) (fun _ => ⟨g, g', C, K'⟩) O n8 hB hN hJ (Ec uT) with ⟨X, v, h1, h2, h3⟩ | R
    · exact .inl ⟨X, v, u1.trans h1, h2, h3⟩
    · exact .inr ⟨u, u1, Ee uT, R, fun _ _ => S⟩

/-! ## 5. The smaller residual -/

/-- **The residual, a condition on one state**: `CutsHueTwo`, and `row`: if `l'` is at its end with its target outside, then some follower of its half is on its own row under `H`, and with a follower on its row all followers of this half that are nearer to `b'` are on their rows. -/
structure CutsHueSink (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  old : CutsHueTwo r α c b b' l l' H t
  row : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → (∃ i, InHalf r α c b' i ∧ (plc r α c t i).2 = rowOf w.1.col H i) ∧
    ∀ i k, InHalf r α c b' i → InHalf r α c b' k → |(plc r α c 0 k).1 - b'| < |(plc r α c 0 i).1 - b'| → (plc r α c t i).2 = rowOf w.1.col H i → (plc r α c t k).2 = rowOf w.1.col H k

/-- **`Cuts` with the order is over in time, or it is `CutsHueSink`** at the same time. -/
theorem cutsHueSink_of (h : Cuts r α c b b' l l' H t) (S : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → CutsHueSinkOrder r α c b' l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) t T) :
    CutsHueSink r α c b b' l l' H t := by
  have D := O.duo
  have E := epochs_fewer hE (show 1 + goneEpochs J N ≤ _ by omega)
  have L := cutsLast_of (cutsEnd_of h O hu hB hN hJ E) O hB hN hJ E
  refine ⟨cutsHueTwo_of (cutsHue_of (cutsBare_of (cutsDown_of (cutsWay_of (cutsRest_of L O n8 hB hN hJ hE) O n8 hB hN hJ E) O n8 hB hN hJ hE) O n8 hB hN hJ hE) O n8 hB hN hJ hE) O n8 hB hN hJ hE, fun p o => ?_⟩
  have S := S p o
  have low : ∀ {j}, InHalf r α c b' j → (plc r α c t j).2 < H - 1 / 4 → (plc r α c t j).2 = rowOf w.1.col H j := fun hj h => (cutsRest_place L D n8 p hj).resolve_left fun h' => by linarith
  refine ⟨?_, fun i k hi hk near hr => low hk (S.row i k hi hk near (.inl ?_))⟩
  · obtain ⟨q, hq, h1⟩ := S.out o (course_level h.course D p o)
    rcases cutsHue_half D hq with h2 | h2
    · linarith [(abs_le.1 (h.spoilt.toSpoils.half q h2).1).1]
    · exact ⟨q, h2, low h2 h1⟩
  · rw [hr]; linarith [row_under (w := w) H i]

/-- **The follower of the half of `l'` that is nearest to `b'` is on its row** under `H`, if `l'` is at its end with its target outside. -/
theorem CutsHueSink.nearest (h : CutsHueSink r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) :
    ∃ f, InHalf r α c b' f ∧ (plc r α c t f).2 = rowOf w.1.col H f ∧ ∀ g, InHalf r α c b' g → g ≠ f → |(plc r α c 0 f).1 - b'| < |(plc r α c 0 g).1 - b'| := by
  obtain ⟨tm, -⟩ := cutsBare_ready h.old.old.bare.down.way D n8 p o
  obtain ⟨⟨i, hi, ei⟩, near⟩ := h.row p o
  obtain ⟨f, hf, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun j => InHalf r α c b' j) (fun j => |(plc r α c 0 j).1 - b'|) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hf := (Finset.mem_filter.1 hf).2
  have lt : ∀ g, InHalf r α c b' g → g ≠ f → |(plc r α c 0 f).1 - b'| < |(plc r α c 0 g).1 - b'| := fun g hg gf =>
    (cutsDown_dist D.symm tm hg hf gf).resolve_left (not_lt.2 (hm g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)))
  refine ⟨f, hf, ?_, lt⟩
  by_cases fi : i = f
  · rw [← fi]; exact ei
  · exact near i f hi hf (lt i hi fi) ei

/-- **A follower on its row that is shielded from `l` is the only shielded one** of its half, if `l'` is at its end with its target outside. -/
theorem CutsHueSink.alone (h : CutsHueSink r α c b b' l l' H t) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) (hf : InHalf r α c b' f) (ef : (plc r α c t f).2 = rowOf w.1.col H f)
    (sf : CutsRestShield r α c b l f) (hg : InHalf r α c b' g) (gf : g ≠ f) : ¬ CutsRestShield r α c b l g := fun sg => by
  have h1 := (h.old.sink p o f g hf hg gf.symm sf sg).1
  linarith [row_under (w := w) H f]

/-- **No follower of the half of `l` has the colour of `l`**, if `l'` is at its end with its target outside. -/
theorem CutsHueSink.hue (h : CutsHueSink r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) (hj : InHalf r α c b j) :
    w.1.col j ≠ w.1.col l := fun cj => by
  obtain ⟨f, hf, ef, -⟩ := h.nearest D n8 p o
  have := (h.old.half_sinks D n8 p o hj cj hf).1
  linarith [row_under (w := w) H f]

/-- **With exactly two colours the target of `l'` is not outside**, if `l'` is at its end. -/
theorem CutsHueSink.two (h : CutsHueSink r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (p : plc r α c t l' = (b', H)) : ¬ 0 < offs b' (tgt r α c t l').1 := fun o => by
  obtain ⟨f, hf, ef, near⟩ := h.nearest D n8 p o
  have B := h.old.old.bare
  obtain ⟨g, hg, fg, sg⟩ := cutsHue_partner B D n8 h2 p o f
  exact h.alone p o hf ef (cutsHue_near B D n8 h2 p o hf hg (near g hg fg.symm)) hg fg.symm sg

/-- **What is left with `l'` at its end and its target outside**: three or more colours; no follower of the half of `l` has the colour of `l`; the follower `f` of the half of `l'` that is nearest to `b'` is on its row under `H`; and either no follower but `f` has the colour of `l`, or `f` is
the only follower of its half that is shielded from `l`. -/
theorem CutsHueSink.left (h : CutsHueSink r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) :
    3 ≤ (palette w.1.col).card ∧ (∀ j, InHalf r α c b j → w.1.col j ≠ w.1.col l) ∧
      ∃ f, InHalf r α c b' f ∧ (plc r α c t f).2 = rowOf w.1.col H f ∧ (∀ g, InHalf r α c b' g → g ≠ f → |(plc r α c 0 f).1 - b'| < |(plc r α c 0 g).1 - b'|) ∧
        ((∀ j, Fo r α c j → j ≠ f → w.1.col j ≠ w.1.col l) ∨ (CutsRestShield r α c b l f ∧ ∀ g, InHalf r α c b' g → g ≠ f → ¬ CutsRestShield r α c b l g)) := by
  obtain ⟨-, -, ⟨u, v, -, -, ne⟩, -, -⟩ := cutsBare_ready h.old.old.bare.down.way D n8 p o
  have c2 : 1 < (palette w.1.col).card := Finset.one_lt_card.2 ⟨_, mem_palette w.1.col u, _, mem_palette w.1.col v, ne⟩
  have c3 : (palette w.1.col).card ≠ 2 := fun h2 => h.two D n8 h2 p o
  have hue : ∀ j, InHalf r α c b j → w.1.col j ≠ w.1.col l := fun j hj => h.hue D n8 p o hj
  obtain ⟨f, hf, ef, near⟩ := h.nearest D n8 p o
  refine ⟨by omega, hue, f, hf, ef, near, ?_⟩
  by_cases sf : CutsRestShield r α c b l f
  · exact .inr ⟨sf, fun g hg gf => h.alone p o hf ef sf hg gf⟩
  · refine .inl fun j hj jf cj => sf ⟨j, jf, hj, cj, ?_⟩
    rcases cutsHue_half D hj with q | q
    · exact absurd cj (hue j q)
    · exact cutsBare_turn D.symm hf.1 hj (near j q jf)

/-- The epochs of `cutsHueSink_rising`. -/
@[irreducible] def cutsHueSinkRisingEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ :=
  (SevenLastHomeOutRising.risingEpochs J N + (1 + staysEpochs J N S)) + (plungeEpochs n κ ρ B J N S + (cutEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))))

/-- **From `Rising`: over in time, or a `Reunion`, or `CutsHueSink`.** -/
theorem cutsHueSink_rising (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsHueSinkRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ CutsHueSink r α c b b' l l' H u) := by
  unfold cutsHueSinkRisingEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases cutsHueSink_cuts O n8 hB hN hJ h hE₁ hE₂ with ⟨X, v, h1, h2, h3⟩ | ⟨u, h1, E, h2, h3⟩
  · exact ⟨v, h1, h2, .inl ⟨X, h3⟩⟩
  · exact ⟨u, h1, epochs_le E, .inr (cutsHueSink_of h2 h3 O n8 h.hues hB hN hJ E)⟩

/-- **With exactly two colours**: `CutsHueSink`, and if `l'` is at its end, its target is not outside. -/
theorem cutsHueSink_rising_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsHueSinkRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ CutsHueSink r α c b b' l l' H u ∧ (plc r α c u l' = (b', H) → ¬ 0 < offs b' (tgt r α c u l').1) := by
  obtain ⟨u, h1, h3, ⟨X, h4⟩ | h4⟩ := cutsHueSink_rising O n8 hB hN hJ h hE
  · have := h4.apart.three h.hues
    omega
  · exact ⟨u, h1, h3, h4, h4.two O.duo n8 h2⟩

/-! ## 6. The residual of case B with both leaders home -/

/-- **`CutsHueTwoLeaves` with `CutsHueSink` in place of `CutsHueTwo`.** -/
def CutsHueSinkLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ CutsHueSink r α c b b' l l' H τ)))

/-- `CutsHueSinkLeaves` is contained in `CutsHueTwoLeaves`. -/
theorem CutsHueSinkLeaves.older (h : CutsHueSinkLeaves r α c b b' l l' H s T) : CutsHueTwoLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => k.old⟩⟩

/-- The epochs of `cutsHueSinkLeaves_of`. -/
@[irreducible] def cutsHueSinkLeaveEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsHueSinkRisingEpochs n κ ρ B J N S + SevenLastHomeOutHalfway.dropEpochs J N S

/-- `Left` up to `T₁`, and `cutsHueSinkLeaveEpochs` more: `CutsHueSinkLeaves`. -/
theorem cutsHueSinkLeaves_of (h : Left r α c b b' l l' H s T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (cutsHueSinkLeaveEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) :
    CutsHueSinkLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3 | a3⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · obtain ⟨u, v1, v2, v3⟩ := cutsHueSink_rising O n8 hB hN hJ a3 (epochs_earlier a2 (epochs_fewer hE (by unfold cutsHueSinkLeaveEpochs; omega)))
    exact .inr ⟨u, a1.trans v1, v2, .inr ⟨a3.hues, v3⟩⟩
  · exact .inr ⟨τ, a1, a2.trans h0, .inl a3⟩

/-- **`CutsHueTwoBack` with `CutsHueSinkLeaves` in place of `CutsHueTwoLeaves`.** -/
structure CutsHueSinkBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CutsHueSinkLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `CutsHueSinkBack` is contained in `CutsHueTwoBack`. -/
theorem CutsHueSinkBack.older (h : CutsHueSinkBack r α c b b' l l' X t T) : CutsHueTwoBack r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.older⟩⟩, k'⟩) id⟩

/-- `OutLast` up to `T₁`, and `cutsHueSinkLeaveEpochs` more: `CutsHueSinkBack`. -/
theorem cutsHueSinkBack_of (h : SevenLastHomeOutArrived.OutLast r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (cutsHueSinkLeaveEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : CutsHueSinkBack r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | h5
  · exact .inl ⟨⟨H, h5.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, cutsHueSinkLeaves_of a3 O n8 hB hN hJ hE⟩⟩, h6⟩
  · obtain ⟨k1, _, _, _, _, _, _, _, k2⟩ := SevenLastHomeOutHalfway.falsely_or_lift O n8 hB hN hJ h5 (epochs_earlier h3 (epochs_fewer hE (by unfold cutsHueSinkLeaveEpochs; omega)))
    obtain ⟨H, h5, h6, τ, h7, h8, h9⟩ := h5
    exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2.apart, k1⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `CutsHueSinkBack`, or `InLess` as it is. -/
def CutsHueSinkHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (CutsHueSinkBack r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`CutsHueSinkHome` is contained in `CutsHueTwoHome`**, the residual of task 8064. -/
theorem CutsHueSinkHome.older (h : CutsHueSinkHome r α c b b' l l' t T) : CutsHueTwoHome r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp CutsHueSinkBack.older id⟩

/-- The epochs of `cutsHueSink_over_or_home`. -/
def cutsHueSinkHomeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutArrived.lastEpochs n κ ρ B J N S + cutsHueSinkLeaveEpochs n κ ρ B J N S

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `CutsHueSinkHome` for one of the leaders.  This is `cutsHueTwo_over_or_home` with `CutsHueSink` in place of `CutsHueTwo`. -/
theorem cutsHueSink_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (cutsHueSinkHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ CutsHueSinkHome r α c b b' l l' t T ∨ CutsHueSinkHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold cutsHueSinkHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutArrived.over_or_homeLast D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => cutsHueSinkBack_of h O n8 hB hN hJ hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => cutsHueSinkBack_of h O.symm n8 hB.symm hN hJ hE₂) id⟩)

end time
end SevenLastHomeOutCutsHueSink
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
