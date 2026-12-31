module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFlatFirst

@[expose] public section

/-!
# Even teams, case B with both leaders home: followers pending downwards on a home line, up to the last calls

Hub task 8155, after 8137 (`SevenLastHomeOutFlatFirst.lean`) and 8122 (`SevenLastHomeOutFlatRank.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.**  There is no counterexample.

**The question.**  At a `Homeline` all followers are level at `Z = H - 5/2`.  A robot is *pending* if it is not at its target.  In 8137 only the follower `f` was pending, downwards, both leaders rested on their bases, and the run was followed up to the call of another follower.  What comes after that call?
A follower *rests on `Z`* if place and target have this height.  A **pair** is: two followers of the second colour, in one half, that rest on `Z` (`FlatCalledPair`).

## Results

1. **As long as there is a pair the run goes on to its end** (`FlatCalledDown.ends`, `flatCalled_many`): once some follower is below `Z`, the start is over in time if at every time some pair rests on `Z`.  Nothing is asked of the other followers but that they are between `Z` and `Z - 5/2` with targets not above their places.
   So any number of them may be pending, and any number may be called, for the right or for **a wrong rank**.
2. **The last pair is lost only when the service on `Z` is nearly done** (`flatCalled_served`): from a `FlatCalledStart` the start is over in time, or a state `FlatCalledServed` comes.  This is **a condition on one state**: every follower is on `Z`, exactly on its own row, or between them with its leader exactly at its signal point;
   a follower `k` of the second colour is on `Z` and called, and all nearer followers of its half are exactly on their rows; no leader is outside or above `Z`; in each half at most one follower of the second colour still rests on `Z`.
3. **Item (1)** (`flatCalled_first`, `flatCalled_only`): this holds from the state `FlatFirstStart` of 8137, whatever comes after the first call.
4. **Item (3), leaders at rest on the home line but off their bases**: `FlatCalledStart` allows each leader anywhere on the home line, at rest or on its way home.  So result 2 holds there as it does on the bases.
5. **Item (5), a part**: any number of followers may be pending downwards if a pair rests.  With both leaders at rest and no target above `Z` what is left has more than `n - 5` robots that are in `F` or do not rest (`FlatCalledLeft.many`).
6. **Item (2), the residual** (`over_or_flatCalledLeft`): from a `Strayed` state the start is over in time, or one of two conditions on one later state holds: `FlatCalledLeft`, which is `FlatRankLeft` without the states of results 3 to 5, or `FlatCalledServed`.
   `FlatCalledLeft` is contained in `FlatRankLeft` (the field `rank`).  **But what it takes out is not always proved to be over**: it is over, or it comes to a `FlatCalledServed` state.  So this trades a part of the old residual for a later state that is much closer to the end; it is not a residual all of whose removed part is over.

## Why

* **The level is `Z`** (`flatCalled_level`).  No leader is above `Z`, so the level of a service that is read is at most `1/3` above it.  Were it higher than `Z`, both robots of the pair would have to be called by one leader, which stands at one signal point only.
* **No final phase** (`FlatCalledPair.no_pat`).  Besides the reader a follower of rank 1 is not above `Z`, and one of rank 2 is on it.  So a look sends a follower nowhere or down to a row under `Z` (`flatCalled_look`).
* **The count** (`FlatCalledRun.ends`).  The argument of 8137 with `chain_lt` (7577) needs only the two robots of the pair, not that the others rest.  Every `2 N + 29` epochs a leader has a good and then a bad look, and each leader has fewer than `n/2` such pairs of looks.
* **The pair changes fewer than `n` times.**  A follower that stops resting on `Z` never rests there again (`FlatCalledDown.back`).
* **Leaders off their bases.**  While a leader is outside nobody is called, and it goes home (`FlatCalledWait.homing`).  If it still goes out when a follower has left `Z`, the start is over (`SevenLastSent.parted_ends`); if its target is the base, it arrives within an epoch (`flatCalled_inside`).
* **What the last call shows.**  The called follower `k` reads a service on `Z`, so all others are at the places of one (`flatFirst_spot`, 8137).

## By hand (NOT a proof, no Lean statement)

* The end is not always the state of `flatRank_sunk`.  In one epoch the scheduler can let all other followers be served while `f` is held on `Z` or exactly on its own row.  Then nobody rests on `Z` when `f` moves on.
* At a `FlatCalledServed` state only the targets can be out of order: an old target of `f`, a target for a wrong rank, or old targets of the leaders.  If they are in order, all is a service on `Z` in order.

## Status

*Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, that is `Duo`, *Frame* (`hF`) and not over up to `T`; with *`ht`*, `t ≤ T`.  *Eight*: `n8`, `n ≥ 8`; *Six*: `n6`, `n ≥ 6`.  *Two*: `hκ`, exactly two colours.  *Low*: `hB`.  *Sizes*: `hN`; *Size'*: `hJ`; *Size0*: `hN : 20 + 2 δ/α ≤ N δ/α`.
*Crew*: `C : FlatCrew` for `F`, a condition on the start (exactly two colours, `|F| + 6 ≤ n`, all followers outside `F` of the second colour, followers of both colours and in both halves besides each robot).  *In*: `fF : f ∈ F`.  *Pair*: `P`, a pair at `t`.  *Epochs*: `hE`, from the state to `T`; *Left*: `hE`, `N + 2` epochs from `t + 1` to `T`.
"PROVED: a later state" means: the conclusion holds for every run that is not over up to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`flatCalled_served`** | Open, Eight, Crew, Low, Sizes, Epochs (`flatCalledEpochs`); `G : FlatCalledStart` at `u` | PROVED: a later state, `FlatCalledServed` |
| **`flatCalled_first`** | Open, Eight, Crew, In, Low, Sizes, Epochs (`flatCalledEpochs`); `G : FlatFirstStart` at `u` | PROVED: a later state, `FlatCalledServed` |
| **`FlatCalledDown.ends`** | `G : FlatCalledDown` at `s`, Open, Eight, Crew, Low, Sizes; `hE`: `1 + n · flatCalledUnit` epochs from `s` to `T₁`; `hE'`: `N + 2` epochs from `T₁` to `T`; `P`: a pair at every time from `s` to `T₁` | PROVED: contradiction with Open, so over by `T` |
| **`over_or_flatCalledLeft`** | Duo, Eight, Two, Frame, Low, Sizes, Size', Epochs (`flatRankEpochs + flatCalledEpochs`); `A : HalfAway` at `s`; `L : Strayed` for `F` at `s` | PROVED: over by `T`, or `FlatCalledLeft` at some `u`, where all robots of `F` but `f` have their old targets, or `FlatCalledServed` at some `σ`, both from `s` to `T` |
| **`flatCalled_only`** | Duo; `h : FlatRankLeft` at `u`; `rest`: all robots but `f` are at their targets; `aim`: the target of `f` is below the line | PROVED, one state: it is taken out (`FlatCalledAim`) |
| `flatCalled_left` | Open, Eight, Low, Sizes, Epochs (`flatCalledEpochs`); `h : FlatRankLeft` and `A : FlatCalledAim` at `u` | PROVED: a later state, `FlatCalledServed` |
| **`FlatCalledLeft.many`** | `h : FlatCalledLeft` at `u`, Duo; `still`: both leaders are at rest; `top`: no follower's target is above the line; `some`: one is below it | PROVED, one state: more than `n - 5` robots are in `F` or are followers with the target off the line |
| `flatCalled_lost` | as for `flatCalled_served` | PROVED: a later event at which the last pair is lost |
| `flatCalled_after` | Open, `ht`, Crew, Pair; `S`: `FlatCalledWait` or `FlatCalledDown` at `t`; `P'`: no pair at `t + 1` | PROVED, one event: `FlatCalledServed` at `t + 1` |
| `FlatCalledServed.one` | `G : FlatCalledServed`; `hβ`, `oi`, `oj`: `i`, `j` in one half; `hi`, `hj`: both of the second colour, at rest on `Z` | PROVED, one state: `i = j` |
| `flatCalled_pair` | Duo, Crew; `sub`: `F ⊆ G`; `few`: `|G| + 5 ≤ n`; `rest`: all followers outside `G` rest on `Z` | PROVED, one state: a pair |
| `flatCalled_many` | Open, Eight, Crew, Size0; for `m`, `s`: at most `m` followers of the second colour rest on `Z` at `s`; `m · flatCalledUnit` epochs from `s` to `T`; at every time from `s` to `T` `FlatCalledDown`, a pair and both leaders inside | PROVED: contradiction with Open |
| **`FlatCalledRun.ends`** | `W : FlatCalledRun` from `s` to `T`, Open, Crew, Six, Size0; `hE`: `flatCalledUnit` epochs | PROVED: contradiction with Open |
| `FlatCalledRun.bad_in` | `W`, Open, Crew, Six; `hE`: 26 epochs | PROVED: some leader has a bad look |
| `FlatCalledRun.held`; `FlatCalledRun.falls` | `W`, Open, Crew; `W`, Duo, `h1`, `h2`: `t` from `s` to `T` | PROVED: the stretch is `Held`; the leader `l'` and its half only fall |
| `FlatCalledRun.symm`, `FlatCalledRun.mono`, `FlatCalledRun.pair` | `W`; `h`, `h'`: a shorter stretch; `h1`, `h2` | PROVED: helpers |
| `flatCalled_look` | Open, `ht`, Crew, Pair; `top`: no follower is above `Z`; `low`: if no leader is outside, none is above `Z`; `hi`, `fi`: the follower `i` looks | PROVED, one look: it stays, or it is called and reads a service on `Z` |
| `flatCalled_aim` | Crew; `h : FlatFirstCall` | PROVED: bounds of the new target |
| `FlatCalledDown.next`; `FlatCalledDown.led` | `G : FlatCalledDown`, Pair, Open, Crew, Low, Sizes, Left | PROVED, one event: the state is kept; the same for the leader `l'` |
| `FlatCalledDown.back`; `flatCalled_kept` | `G : FlatCalledDown`, Duo, `h`: `k` rests at `t + 1`; or `h`: `k` rests at `t`, `hl`: it does not look, Duo | PROVED, one event: `k` rests at `t`; at `t + 1` |
| `FlatCalledDown.good` | `G : FlatCalledDown`, Pair, Duo, Crew; `hp`, `hl`, `hS`: a leader looks with a good view | PROVED, one look: the target is near the base, at most `1/3` below `Z` and not above |
| `FlatCalledDown.no_home`; `FlatCalledDown.low`; `FlatCalledDown.top`, `FlatCalledDown.symm`; `FlatCalledLead.inside` | `G`; with Duo and Pair; with Duo and `z`, `z'`: no leader is outside; nothing more; `h`: this leader is not outside | PROVED, one state: no homecoming; no leader above `Z`; helpers |
| `flatCalled_floor` | Open, `ht`, Crew; `lo`: no follower is more than `5/2` below `Z`; `hH`: no homecoming; `hb`: a bad look of `l'`; `z`: `l'` is not outside; `h`: it is at most `17/2` below `Z` | PROVED, one look: so is its target |
| `flatCalled_parted` | Open, Low, Sizes; `hE`: `N + 2` epochs from `t`; `g1`, `g2`: the follower `g` is below `Z`, place and target; `hk`: `k` rests on `Z`; `h`: `l'` is outside | PROVED: its target is not outside |
| `flatCalled_inside` | Open; `E`, `uT`: an epoch from `s` to `u ≤ T₁`; `K`: `FlatCalledLead` for `l'` from `s` to `T₁`; `K'`: once inside it stays inside | PROVED: it is inside from `u` to `T₁` |
| `FlatCalledWait.next` | `G : FlatCalledWait`, Pair, Open, Eight, Crew, Low, Sizes, Left | PROVED, one event: the state is kept, or `FlatCalledDown` |
| `FlatCalledWait.homing` | `G : FlatCalledWait`, Duo; `h`, `h'`: both leaders are `FlatCalledHome`; `out`: one is outside; `hp`, `hl`, `L`: the leader `p` looks | PROVED, one look: `p` is `FlatCalledHome` after it |
| `FlatCalledWait.serve`; `FlatCalledWait.low` | `G : FlatCalledWait`, Duo, Crew, `z`, `z'`: no leader is outside; for the first also Eight | PROVED, one state: a service in order; no leader above `Z` |
| `flatCalled_lane` | Duo, Crew; `on`: all followers are on `Z`; `tm`, `od`: a service in order; `hp`: a leader | PROVED, one state: it is in its lane |
| `FlatCalledHome.base` | `h : FlatCalledHome`; `hb`: the base is not `0`; `z`: not outside | PROVED, one state: place and target are the base |
| `FlatCalledPair.no_pat`, `FlatCalledPair.apart`, `FlatCalledPair.other` | Pair; Crew and `top` for the first two; Duo and `hU` (all followers but `i` are in `U`) for the first | PROVED, one state: no final phase; two followers that fit to none; a robot of the pair that is not `i` |
| `flatCalled_level` | Team `h`; `hb`; `low`: no leader above `Z`; two followers `f ≠ g` of this half on `Z`; `hI`: a service is read; `cf`, `cg`: the right colour is shown, or a leader is at a signal point | PROVED, one view: the level is `Z` |
| `FlatCalledRest`, `FlatCalledPair`, `FlatCalledIn`, `FlatCalledBack`, `FlatCalledLead`, `FlatCalledDown`, `FlatCalledRun`, `FlatCalledHome`, `flatCalledAims`, `FlatCalledWait`, `FlatCalledStart`, `FlatCalledServed`, `FlatCalledAim`, `FlatCalledLeft`, `flatCalledUnit`, `flatCalledEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.

**Not covered here**, neither proved nor refuted:

* **`FlatCalledServed` keeps less than its proof has**: `inside` says only that no leader is outside or above `Z`; the bounds of `FlatCalledLead` for the places and targets of the leaders are not kept, and `few` counts only followers at rest on `Z`, not those on `Z` with an old target.  A continuation can start from `flatCalled_after`.
* **What follows a `FlatCalledServed` state**: whether the start then ends.  Open there: a follower on its row, on `Z` or between them with an old target or one for a wrong rank; the leaders' old targets from bad looks; the last signals while such a target is pending.  It is not proved that the state of `flatRank_sunk` is reached.
* **The rest of item (5)**: followers pending downwards when no half has two followers of the second colour at rest (`FlatCalledLeft.many` says how many robots this takes).
* **What else is in `FlatCalledLeft`**: a follower pending upwards, as far as `FlatRankLeft.what` has it; a pending leader, also one with its target on the home line; a `Homeline` with no follower pending downwards.
* **Item (4)**: no admitted run that reaches `FlatFirstStart` is given, and it is not proved that there is none.  So it is also not known whether `FlatCalledStart`, `FlatCalledAim`, `FlatCalledServed` or `FlatCalledLeft` occurs in an admitted run, or whether `FlatCalledLeft` is strictly smaller than `FlatRankLeft` there.
* **The residuals of case B** (`FlatRankRest`, `HomeFlatRankRest`): the two states of result 6 are not put into them.
* **All that 8137 and 8122 list as open** and that is not named above, taken over; three or more colours too.  So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutFlatCalled

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastBadInside (Shown gate svc_foll)
open SevenRowGroups (Fol fol_iff offs_base)
open SevenGoodViews (Half)
open SevenLastInside
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutHalfAway
open SevenLastHomeOutHalfWrong
open SevenLastHomeOutHalfWrongEight
open SevenLastHomeOutEightFlat
open SevenLastHomeOutFlatDeep
open SevenLastHomeOutFlatPending
open SevenLastHomeOutFlatLow
open SevenLastHomeOutFlatLowStill
open SevenLastHomeOutFlatRank
open SevenLastHomeOutFlatFirst

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Z v X β : ℝ} {f g : Fin n} {c : Fin n → Fin m}

/-- **The level of a service with two followers `f`, `g` of one half on `Z`** and no leader above `Z` is `Z`: for a higher level both would have to be called by the same leader.  Of `f` and `g` the reader shows the right colour, or their leader is at a signal point for them. -/
theorem flatCalled_level (h : Team x col e) (hb : Base n β) (low : ∀ γ p, Leads x γ p → (x p).2 ≤ Z) (ne : f ≠ g) (ff : Foll n (x f).1) (of : Own β (x f).1) (zf : (x f).2 = Z)
    (fg : Foll n (x g).1) (og : Own β (x g).1) (zg : (x g).2 = Z) (hI : InService n (palette col) (Shown x c v) X)
    (cf : c f = col f ∨ ∃ p q, Leads x β p ∧ (1 ≤ q ∧ q ≤ (palette col).card) ∧ x p = sig n (palette col).card β (X + v) (x f).1 q)
    (cg : c g = col g ∨ ∃ p q, Leads x β p ∧ (1 ≤ q ∧ q ≤ (palette col).card) ∧ x p = sig n (palette col).card β (X + v) (x g).1 q) : X + v = Z := by
  have lev := flatRank_top ff hI
  rw [zf] at lev
  by_contra hne
  have lt : Z < X + v := lt_of_le_of_ne lev (Ne.symm hne)
  obtain ⟨p, hp⟩ := h.lead_ex hb
  have top : X - 1 / 3 ≤ (x p).2 - v := SevenLastBadInside.reach_ge (hI.2.2 β hp.1 _ (SevenLastBadInside.Shown.mem p) hp.2)
  have lp := low β p hp
  have call : ∀ j, Foll n (x j).1 → Own β (x j).1 → (x j).2 = Z → (c j = col j ∨ ∃ p q, Leads x β p ∧ (1 ≤ q ∧ q ≤ (palette col).card) ∧ x p = sig n (palette col).card β (X + v) (x j).1 q) →
      ∃ q, (1 ≤ q ∧ q ≤ (palette col).card) ∧ x p = sig n (palette col).card β (X + v) (x j).1 q := by
    intro j fj oj zj hj
    rcases hj with cj | ⟨p', q, hp', hq, hs⟩
    · have rj := rowOf_le col (X + v) j
      rcases svc_foll cj fj hI with h1 | h1 | ⟨γ, p', hp', o', h1, -⟩
      · linarith
      · linarith
      · obtain rfl := own_unique hp'.1 hb (h.onCol fj) o' oj
        rw [h.lead_one hp hp']
        exact ⟨_, ⟨rk_pos (mem_palette col j), rk_le _ _⟩, h1⟩
    · rw [h.lead_one hp hp']; exact ⟨q, hq, hs⟩
  obtain ⟨q, q1, h1⟩ := call f ff of zf cf
  obtain ⟨q', q2, h2⟩ := call g fg og zg cg
  exact ne (h.foll_inj ff fg (SevenLowWide.sig_tells hb (h.onCol ff) of ff q1.1 q1.2 (h.onCol fg) og fg q2.1 q2.2 (congrArg Prod.fst (h1.symm.trans h2))).1)

end static

/-! ## 2. Two followers of one half that rest on the home line -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p k₀ k₁ : Fin w.1.n}
  {s t u T T' T₁ N J : ℕ} {H B Z β γ₀ : ℝ} {F : Finset (Fin w.1.n)}

/-- The follower `k` of the second colour **rests on `Z`**: place and target have the height `Z`. -/
def FlatCalledRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (k : Fin w.1.n) (t : ℕ) : Prop :=
  (Fo r α c k ∧ (rk (palette w.1.col) (w.1.col k) : ℝ) = 2) ∧ (plc r α c t k).2 = Z ∧ (tgt r α c t k).2 = Z

/-- **Some half has two followers of the second colour that rest on `Z`.** -/
def FlatCalledPair (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (t : ℕ) : Prop :=
  ∃ γ k₀ k₁, (Base w.1.n γ ∧ k₀ ≠ k₁) ∧ (Own γ (plc r α c 0 k₀).1 ∧ Own γ (plc r α c 0 k₁).1) ∧ FlatCalledRest r α c Z k₀ t ∧ FlatCalledRest r α c Z k₁ t

/-- One of the two is not `i`. -/
theorem FlatCalledPair.other (P : FlatCalledPair r α c Z t) (i : Fin w.1.n) : ∃ k, k ≠ i ∧ FlatCalledRest r α c Z k t := by
  obtain ⟨-, k₀, k₁, ⟨-, ne⟩, -, h0, h1⟩ := P
  by_cases h : k₀ = i
  · exact ⟨k₁, fun h' => ne (h.trans h'.symm), h1⟩
  · exact ⟨k₀, h, h0⟩

/-- **Nobody reads a final phase** while there is such a pair. -/
theorem FlatCalledPair.no_pat (P : FlatCalledPair r α c Z t) (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) (top : ∀ j, Fo r α c j → (plc r α c t j).2 ≤ Z) {d : Fin w.1.n → Fin w.1.m} {X : ℝ} {U : Fin w.1.n → Prop}
    (hU : ∀ j, j ≠ i → Foll w.1.n (plc r α c t j).1 → U j) : ¬ Pat w.1.col (plc r α c t) U d X := fun h => by
  obtain ⟨a, a1, a2, a3⟩ := C.one i
  obtain ⟨q, q1, ⟨q2, q3⟩, q4, -⟩ := P.other i
  have fa := (D.inner t a2).foll
  have fq := (D.inner t q2).foll
  linarith [flatStill_pat h (hU a a1 fa) fa a3 (hU q q1 fq) fq q3, top a a2]

/-- Two followers other than `i` that do not fit to one final phase. -/
theorem FlatCalledPair.apart (P : FlatCalledPair r α c Z t) (C : FlatCrew r α c b b' F) (top : ∀ j, Fo r α c j → (plc r α c t j).2 ≤ Z) (i : Fin w.1.n) :
    ∃ j k, j ≠ i ∧ k ≠ i ∧ Fo r α c j ∧ Fo r α c k ∧ 1 / 2 < |gap w.1.col (plc r α c t) Z j - gap w.1.col (plc r α c t) Z k| := by
  obtain ⟨a, a1, a2, a3⟩ := C.one i
  obtain ⟨q, q1, ⟨q2, q3⟩, q4, -⟩ := P.other i
  refine ⟨a, q, a1, q1, a2, q2, lt_abs.2 (.inr ?_)⟩
  unfold gap
  rw [row_val, row_val, a3, q3]
  linarith [top a a2]

/-- **One look of a follower `i` while a pair rests on `Z`**: it stays, or no leader is outside, `i` is called and reads a service on `Z`.  Nothing is asked of the other followers but that they are from `Z` down to `Z - 5/2`: any number may be pending. -/
theorem flatCalled_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) (top : ∀ j, Fo r α c j → (plc r α c t j).2 ≤ Z)
    (low : offs b (plc r α c t l).1 ≤ 0 → offs b' (plc r α c t l').1 ≤ 0 → ∀ γ p, Leads (plc r α c t) γ p → (plc r α c t p).2 ≤ Z) (P : FlatCalledPair r α c Z t) (hi : r.Looks t i) (fi : Fo r α c i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ (offs b (plc r α c t l).1 ≤ 0 ∧ offs b' (plc r α c t l').1 ≤ 0) ∧ FlatFirstCall r α c Z i t ∧ FlatFirstView r α c Z i t := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hi
  have ii := D.inner t fi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hH := SevenLastMono.no_home_in D z z'
  rcases gate tm (O.no_wait ht) hH ii.foll hT with h | ⟨d, hc, hd, X, hI | hF⟩
  · exact .inl h
  swap
  · exact (P.no_pat D C top (i := i) (fun _ h h' => ⟨h, h'⟩) (pat_of_final (V := fun j => j ≠ i ∧ Foll w.1.n (plc r α c t j).1) hF fun j hj => hd j hj.1 hj.2)).elim
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH ii.foll hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, hs, good, -, h2, h3⟩
  · exact .inl h
  · rcases look_pat tm D.even ii.foll hT home with h | ⟨a, X, -, P', -⟩
    · exact .inl h
    · exact (P.no_pat D C top (i := i) (fun _ h _ => h) P').elim
  obtain ⟨j, ji, j1, j2⟩ : ∃ j, j ≠ i ∧ Fo r α c j ∧ Own β (plc r α c 0 j).1 := by
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact C.half i
    · exact C.half' i
  obtain ⟨e1, near⟩ := flatLow_call tm D.even hc hd (flatPending_nz D hp) hp ii.foll o q1 q2 hs good ji (D.inner t j1).foll (by rwa [D.column t j1]) hI
  obtain ⟨γ, k₀, k₁, ⟨hγ, ne⟩, ⟨o0, o1⟩, ⟨⟨a0, -⟩, z0, -⟩, ⟨a1, -⟩, z1, -⟩ := P
  have key : ∀ k, Fo r α c k → Own γ (plc r α c 0 k).1 → d k = w.1.col k ∨ ∃ p q, Leads (plc r α c t) γ p ∧ (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧
      plc r α c t p = sig w.1.n (palette w.1.col).card γ (X + (plc r α c t i).2) (plc r α c t k).1 q := fun k hk ok => by
    by_cases h : k = i
    · subst h
      obtain rfl := own_unique hp.1 hγ (tm.onCol ii.foll) o (by rwa [D.column t hk])
      exact .inr ⟨p, q, hp, ⟨q1, q2⟩, by rw [← e1]; exact hs⟩
    · exact .inl (hd k h (D.inner t hk).foll)
  have e2 := flatCalled_level tm hγ (low z z') ne (D.inner t a0).foll (by rwa [D.column t a0]) z0 (D.inner t a1).foll (by rwa [D.column t a1]) z1 hI (key k₀ a0 o0) (key k₁ a1 o1)
  have e3 : Ξ = Z := e1.trans e2
  subst e3
  refine .inr ⟨⟨z, z'⟩, ⟨β, p, q, ⟨hp, by rwa [D.column t fi] at o⟩, ⟨q1, q2⟩, hs, fun g g1 g2 g3 => ?_, h2, h3⟩, d, _, X, hd, e2, hI⟩
  rw [near g (D.inner t g1).foll (by rwa [D.column t g1]) (fun h => lt_irrefl _ (h ▸ g3)) (by rw [D.column t g1, D.column t fi]; exact g3.le), ← e1]

/-- A called follower gets a target from its place down to `Z - 5/2`. -/
theorem flatCalled_aim (C : FlatCrew r α c b b' F) (h : FlatFirstCall r α c Z i t) : Z - 5 / 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 := by
  obtain ⟨-, -, q, -, q1, -, -, h2, h3⟩ := h
  exact ⟨(flatFirst_row C q1.2).trans h2, h3⟩

/-! ## 3. Some follower has left the home line -/

/-- The leader `p` is **not outside**, and neither its place nor its target is above `Z`. -/
def FlatCalledIn (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop :=
  offs β (plc r α c t p).1 ≤ 0 ∧ (plc r α c t p).2 ≤ Z ∧ (tgt r α c t p).2 ≤ Z

/-- The leader `p` is **still outside, on its way home** along the home line, with its base for its target. -/
def FlatCalledBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop :=
  0 < offs β (plc r α c t p).1 ∧ SevenMixed.Line β Z (plc r α c t p) ∧ tgt r α c t p = (β, Z)

/-- Where a leader is after some follower has left `Z`. -/
def FlatCalledLead (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop :=
  (Z - 17 / 2 ≤ (plc r α c t p).2 ∧ Z - 17 / 2 ≤ (tgt r α c t p).2) ∧ (FlatCalledIn r α c β p Z t ∨ FlatCalledBack r α c β p Z t)

/-- **Some follower is below `Z`**; every follower is from `Z` down to `Z - 5/2`, and so is its target, which is not above its place.  Any number of followers may be pending. -/
structure FlatCalledDown (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → (Z - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2) ∧ (plc r α c t j).2 ≤ Z
  some : ∃ g, Fo r α c g ∧ (plc r α c t g).2 < Z
  lead : FlatCalledLead r α c b l Z t
  lead' : FlatCalledLead r α c b' l' Z t

theorem FlatCalledDown.symm (G : FlatCalledDown r α c b b' l l' Z t) : FlatCalledDown r α c b' b l' l Z t := ⟨G.foll, G.some, G.lead', G.lead⟩

theorem FlatCalledDown.top (G : FlatCalledDown r α c b b' l l' Z t) : ∀ j, Fo r α c j → (plc r α c t j).2 ≤ Z := fun j hj => (G.foll j hj).2

theorem FlatCalledLead.inside (G : FlatCalledLead r α c β p Z t) (h : offs β (plc r α c t p).1 ≤ 0) : FlatCalledIn r α c β p Z t :=
  G.2.resolve_right fun h' => absurd h'.1 (not_lt.2 h)

theorem FlatCalledDown.low (G : FlatCalledDown r α c b b' l l' Z t) (D : Duo r α c e b b' l l') (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    ∀ γ p, Leads (plc r α c t) γ p → (plc r α c t p).2 ≤ Z := fun γ p hp => by
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact (G.lead.inside z).2.1
  · exact (G.lead'.inside z').2.1

theorem FlatCalledDown.no_home (G : FlatCalledDown r α c b b' l l' Z t) (D : Duo r α c e b b' l l') (P : FlatCalledPair r α c Z t) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, h, -⟩
  obtain ⟨g, g1, g2⟩ := G.some
  obtain ⟨k, -, ⟨k1, -⟩, k2, -⟩ := P.other g
  linarith [h k (D.inner t k1), h g (D.inner t g1)]

/-- **A good view of a leader is a service on `Z`**: it goes along a ray to a signal point. -/
theorem FlatCalledDown.good (G : FlatCalledDown r α c b b' l l' Z t) (P : FlatCalledPair r α c Z t) (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p)
    (hS : Snd w.1.col (plc r α c t) p) : |(tgt r α c (t + 1) p).1 - β| < 1 / 3 ∧ (tgt r α c (t + 1) p).2 ≤ Z ∧ Z - 1 / 3 ≤ (tgt r α c (t + 1) p).2 := by
  have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 p hS
  have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' p hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨i, j, -, -, hi, hj, ap⟩ := P.apart C G.top l
  obtain ⟨γ, k₀, k₁, ⟨hγ, ne⟩, ⟨o0, o1⟩, ⟨⟨h0, -⟩, z0, -⟩, ⟨h1, -⟩, z1, -⟩ := P
  have I := good_service tm hp (G.low D z z' β p hp) hγ (D.inner t h0).foll (D.inner t h1).foll (by rwa [D.column t h0]) (by rwa [D.column t h1]) ne z0 z1
    (D.inner t hi).foll (D.inner t hj).foll ap hS
  obtain ⟨q, hq, v, v', -, v0', -, e2, -, -, v1', -⟩ := good_ray D.n5 (D.cells t) tm hp I (D.inner t h0).foll z0 (D.look hl).2.2
  obtain ⟨i1, i2, -⟩ := of_half D.n5 (D.cells t) hq
  have w1 := tm.way_facts (col := w.1.col) (Ξ := Z) hp.1 i1.foll i2 v0' v1'
  rw [sg_eq D.n5 (D.cells t) hq.1] at w1
  rw [e2]
  exact ⟨w1.1, w1.2.2.1, w1.2.2.2.1.le⟩

/-- **A bad look of a leader leads not more than `17/2` below `Z`**, whether the other leader is outside or not. -/
theorem flatCalled_floor (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) (lo : ∀ j, Fo r α c j → Z - 5 / 2 ≤ (plc r α c t j).2) (hH : ¬ ∃ X, HomeX (plc r α c t) X) (hb : BadAt r α c l' t)
    (z : offs b' (plc r α c t l').1 ≤ 0) (h : Z - 17 / 2 ≤ (plc r α c t l').2) : Z - 17 / 2 ≤ (tgt r α c (t + 1) l').2 := by
  have D := O.duo
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast C.card
  obtain ⟨L, ⟨g₀, i0, e0⟩, -, o₁, h₁, γ, b0, b1, hA, e1, e2, hd⟩ := O.bad_look ht hb.1 hH hb.2
  have hL := lo g₀ (D.inner 0 ((fol_iff D.n5 (D.cells t)).1 ((fol_iff D.n5 (D.cells t)).2 i0)))
  rw [e0] at hL
  rw [hκ] at hA
  have h1 : Z - 17 / 2 ≤ h₁ := by
    rcases hA with ⟨h3, -⟩ | ⟨-, -, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, -, h3⟩ <;> linarith
  rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]

/-- A resting follower stays at rest in a move. -/
theorem flatCalled_kept (h : FlatCalledRest r α c Z k t) (hl : ¬ r.Looks t k) (D : Duo r α c e b b' l l') : FlatCalledRest r α c Z k (t + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases D.one t k with ⟨γ, -, -, e1, e2⟩ | ⟨h, -⟩
  · refine ⟨h1, ?_, by rw [e2]; exact h3⟩
    rw [e1]
    show (plc r α c t k).2 + γ * ((tgt r α c t k).2 - (plc r α c t k).2) = Z
    rw [h2, h3]; ring
  · exact (hl h).elim

/-- **An outside leader ends the start** once a follower has left `Z` and another one rests there. -/
theorem flatCalled_parted (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2) t T)
    (g1 : Fo r α c g) (g2 : (plc r α c t g).2 < Z ∧ (tgt r α c t g).2 < Z) (hk : FlatCalledRest r α c Z k t) (h : 0 < offs b' (plc r α c t l').1) : ¬ 0 < offs b' (tgt r α c t l').1 := fun h' => by
  have D := O.duo
  obtain ⟨q, q1, q2⟩ := exists_between (max_lt g2.1 g2.2)
  exact SevenLastSent.parted_ends O hB hN ⟨h, h'⟩ (D.inner t g1) (D.inner t hk.1.1) ⟨(le_max_left _ _).trans_lt q1, (le_max_right _ _).trans_lt q1⟩ ⟨by rw [hk.2.1]; exact q2, by rw [hk.2.2]; exact q2⟩ hE

/-- **One event of a leader**: it goes home or stays inside, not above `Z` and not more than `17/2` below it. -/
theorem FlatCalledDown.led (G : FlatCalledDown r α c b b' l l' Z t) (P : FlatCalledPair r α c Z t) (O : Opn r α c e b b' l l' T) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2) (t + 1) T) :
    FlatCalledLead r α c b' l' Z (t + 1) ∧ (FlatCalledIn r α c b' l' Z t → FlatCalledIn r α c b' l' Z (t + 1)) := by
  have D := O.duo
  have tT := epochs_le hE
  obtain ⟨⟨f1, f2⟩, L⟩ := G.lead'
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, -⟩ := D.look hi
    by_cases h : i = l'
    · subst h
      have I : FlatCalledIn r α c b' i Z t := L.resolve_right fun h => by
        have h1 := h.1
        rw [← idle, h.2.2, offs_base D.b0'] at h1
        exact lt_irrefl _ h1
      obtain ⟨a1, a2, a3⟩ := I
      have key : Z - 17 / 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ Z := by
        by_cases hS : Snd w.1.col (plc r α c t) i
        · obtain ⟨-, h1, h2⟩ := G.good P D C (D.lead' t) hi hS
          exact ⟨by linarith, h1⟩
        · have hH := G.no_home D P
          exact ⟨flatCalled_floor O (by omega) C (fun j hj => (G.foll j hj).1.1.trans (G.foll j hj).1.2) hH ⟨hi, hS⟩ a1 f1, (D.bad_mono hi ⟨hH, hS⟩).2.trans a2⟩
      have J : FlatCalledIn r α c b' i Z (t + 1) := ⟨by rw [eP]; exact a1, by rw [eP]; exact a2, key.2⟩
      exact ⟨⟨⟨by rw [eP]; exact f1, key.1⟩, .inl J⟩, fun _ => J⟩
    · unfold FlatCalledLead FlatCalledIn FlatCalledBack
      rw [eP, tgt_keep D hi (Ne.symm h)]
      exact ⟨⟨⟨f1, f2⟩, L⟩, id⟩
  obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
  obtain ⟨g0, g1⟩ := hγ l'
  have hh : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ l' * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [h1]; rfl
  have fl : Z - 17 / 2 ≤ (plc r α c (t + 1) l').2 ∧ Z - 17 / 2 ≤ (tgt r α c (t + 1) l').2 := by rw [h2, hh]; exact ⟨mix_ge g0 g1 f1 f2, f2⟩
  have key : FlatCalledIn r α c b' l' Z t → FlatCalledIn r α c b' l' Z (t + 1) := fun ⟨a1, a2, a3⟩ => by
    refine ⟨not_lt.1 fun h => ?_, by rw [hh]; exact mix_le g0 g1 a2 a3, by rw [h2]; exact a3⟩
    obtain ⟨g, g1', g2⟩ := G.some
    obtain ⟨k, -, hk⟩ := P.other g
    have g3 := (G.foll g g1').1.2
    refine flatCalled_parted O hB hN hE (Z := Z) (g := g) g1' ⟨?_, by rw [h2]; linarith⟩ (flatCalled_kept hk (fun h => hl ⟨_, h⟩) D) h ?_
    · rw [h1]
      show (plc r α c t g).2 + γ g * ((tgt r α c t g).2 - (plc r α c t g).2) < Z
      nlinarith [mul_nonneg (hγ g).1 (sub_nonneg.2 g3)]
    · rw [h2]
      rw [h1] at h
      have h : 0 < offs b' ((plc r α c t l').1 + γ l' * ((tgt r α c t l').1 - (plc r α c t l').1)) := h
      rw [SevenReturns.offs_mix D.b0'] at h
      by_contra hn
      exact absurd (mix_le g0 g1 a1 (not_lt.1 hn)) (not_le.2 h)
  refine ⟨⟨fl, ?_⟩, key⟩
  rcases L with I | ⟨a1, a2, a3⟩
  · exact .inl (key I)
  have L' : SevenMixed.Line b' Z (plc r α c (t + 1) l') := by rw [h1, a3]; exact SevenMixed.Line.mix D.b0' a2 (SevenMixed.Line.base _ _) g0 g1
  rcases lt_or_ge 0 (offs b' (plc r α c (t + 1) l').1) with h | h
  · exact .inr ⟨h, L', by rw [h2]; exact a3⟩
  · exact .inl ⟨h, by have := L'.2; linarith, by rw [h2, a3]⟩

/-- **One event** while a pair rests on `Z`: the state is kept, and a leader that is inside stays inside. -/
theorem FlatCalledDown.next (G : FlatCalledDown r α c b b' l l' Z t) (P : FlatCalledPair r α c Z t) (O : Opn r α c e b b' l l' T) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2) (t + 1) T) :
    FlatCalledDown r α c b b' l l' Z (t + 1) ∧ (FlatCalledIn r α c b l Z t → FlatCalledIn r α c b l Z (t + 1)) ∧ (FlatCalledIn r α c b' l' Z t → FlatCalledIn r α c b' l' Z (t + 1)) := by
  have D := O.duo
  have tT := epochs_le hE
  obtain ⟨L1, L2⟩ := G.symm.led P O.symm C.symm hB.symm hN hE
  obtain ⟨L3, L4⟩ := G.led P O C hB hN hE
  have key : ∀ j, Fo r α c j → ((Z - 5 / 2 ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2) ∧ (plc r α c (t + 1) j).2 ≤ Z) ∧ (plc r α c (t + 1) j).2 ≤ (plc r α c t j).2 := by
    intro j hj
    obtain ⟨⟨a1, a2⟩, a3⟩ := G.foll j hj
    rcases D.one t j with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, -, eP, -⟩
    · have hh : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [h1]; rfl
      have h3 : (plc r α c (t + 1) j).2 ≤ (plc r α c t j).2 := by rw [hh]; exact mix_le g0 g1 le_rfl a2
      exact ⟨⟨by rw [h2, hh]; exact ⟨a1, mix_ge g0 g1 a2 le_rfl⟩, h3.trans a3⟩, h3⟩
    · rw [eP]
      refine ⟨⟨?_, a3⟩, le_rfl⟩
      rcases flatCalled_look O (by omega) C G.top (G.low D) P hl hj with h | ⟨-, h, -⟩
      · rw [h]; exact ⟨a1.trans a2, le_rfl⟩
      · exact flatCalled_aim C h
  obtain ⟨g, g1, g2⟩ := G.some
  exact ⟨⟨fun j hj => (key j hj).1, ⟨g, g1, (key g g1).2.trans_lt g2⟩, L1, L3⟩, L2, L4⟩

/-- **Who rests on `Z` rested there before**: a follower that has stopped resting never rests on `Z` again. -/
theorem FlatCalledDown.back (G : FlatCalledDown r α c b b' l l' Z t) (D : Duo r α c e b b' l l') (h : FlatCalledRest r α c Z k (t + 1)) : FlatCalledRest r α c Z k t := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨⟨-, a2⟩, a3⟩ := G.foll k h1.1
  rcases D.one t k with ⟨γ, -, -, -, e2⟩ | ⟨-, idle, eP, -⟩
  · rw [e2] at h3
    exact ⟨h1, by linarith, h3⟩
  · rw [eP] at h2
    exact ⟨h1, h2, by rw [idle]; exact h2⟩

/-! ## 4. The count while one pair rests -/

/-- **A stretch in which the same two followers `k₀`, `k₁` of the half of `γ₀` rest on `Z`**, some follower is below `Z`, and no leader is outside. -/
structure FlatCalledRun (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (γ₀ : ℝ) (k₀ k₁ : Fin w.1.n) (Z : ℝ) (s T : ℕ) : Prop where
  down : ∀ t, s ≤ t → t ≤ T → FlatCalledDown r α c b b' l l' Z t
  inl : ∀ t, s ≤ t → t ≤ T → offs b (plc r α c t l).1 ≤ 0
  inr : ∀ t, s ≤ t → t ≤ T → offs b' (plc r α c t l').1 ≤ 0
  base : Base w.1.n γ₀ ∧ k₀ ≠ k₁
  own : Own γ₀ (plc r α c 0 k₀).1 ∧ Own γ₀ (plc r α c 0 k₁).1
  fo : Fo r α c k₀ ∧ Fo r α c k₁
  rest : ∀ t, s ≤ t → t ≤ T → FlatCalledRest r α c Z k₀ t ∧ FlatCalledRest r α c Z k₁ t

namespace FlatCalledRun

variable (W : FlatCalledRun r α c b b' l l' γ₀ k₀ k₁ Z s T) (O : Opn r α c e b b' l l' T) (C : FlatCrew r α c b b' F)

theorem symm (W : FlatCalledRun r α c b b' l l' γ₀ k₀ k₁ Z s T) : FlatCalledRun r α c b' b l' l γ₀ k₀ k₁ Z s T := ⟨fun t h1 h2 => (W.down t h1 h2).symm, W.inr, W.inl, W.base, W.own, W.fo, W.rest⟩

theorem mono (W : FlatCalledRun r α c b b' l l' γ₀ k₀ k₁ Z s T) (h : s ≤ u) (h' : T' ≤ T) : FlatCalledRun r α c b b' l l' γ₀ k₀ k₁ Z u T' :=
  ⟨fun t h1 h2 => W.down t (h.trans h1) (h2.trans h'), fun t h1 h2 => W.inl t (h.trans h1) (h2.trans h'), fun t h1 h2 => W.inr t (h.trans h1) (h2.trans h'), W.base, W.own, W.fo, fun t h1 h2 => W.rest t (h.trans h1) (h2.trans h')⟩

theorem pair (W : FlatCalledRun r α c b b' l l' γ₀ k₀ k₁ Z s T) (h1 : s ≤ t) (h2 : t ≤ T) : FlatCalledPair r α c Z t := ⟨γ₀, k₀, k₁, W.base, W.own, W.rest t h1 h2⟩

theorem falls (W : FlatCalledRun r α c b b' l l' γ₀ k₀ k₁ Z s T) (D : Duo r α c e b b' l l') (h1 : s ≤ t) (h2 : t ≤ T) : Falls r α c b' e l' Z t := by
  have G := W.down t h1 h2
  exact ⟨(G.lead'.inside (W.inr t h1 h2)).2, fun g hg => .inl (G.foll g (D.inner 0 (of_half D.n5 (D.cells t) hg).1)).1.2⟩

include W O C

/-- The stretch is `Held` (7577) for the leader `l'`. -/
theorem held : Held r α c b b' γ₀ l l' k₀ k₁ Z s T := by
  have D := O.duo
  refine ⟨W.inl, W.inr, W.base.1, fun t => D.inner t W.fo.1, fun t => D.inner t W.fo.2, fun t => by rw [D.column t W.fo.1]; exact W.own.1, fun t => by rw [D.column t W.fo.2]; exact W.own.2, W.base.2,
    fun t a a' => (W.rest t a a').1.2.1, fun t a a' => (W.rest t a a').2.2.1, fun t a a' => ?_, fun t a a' i hi _ hl => .inl ?_⟩
  · obtain ⟨j, k, -, -, hj, hk, ap⟩ := (W.pair a a').apart C (W.down t a a').top l
    exact ⟨j, k, D.inner t hj, D.inner t hk, ap⟩
  · obtain ⟨j, k, ji, ki, hj, hk, ap⟩ := (W.pair a a').apart C (W.down t a a').top i
    exact fall_of O a' (W.inl t a a') (W.inr t a a') hi hl ji ki (D.inner t hj) (D.inner t hk) ap

/-- **In every 26 epochs a leader has a bad look**, also while followers are called.  Otherwise all is a service without last signals, which ends in 25 epochs. -/
theorem bad_in (n6 : 6 ≤ w.1.n) (hE : r.EpochsBetween (1 + 25) s T) : ∃ q p, s ≤ q ∧ q ≤ T ∧ (p = l ∨ p = l') ∧ BadAt r α c p q := by
  by_contra hno
  have D := O.duo
  have snd : ∀ t, s ≤ t → t ≤ T → ∀ p, p = l ∨ p = l' → r.Looks t p → Snd w.1.col (plc r α c t) p := fun t h1 h2 p hp hl => by_contra fun hb => hno ⟨t, p, h1, h2, hp, hl, hb⟩
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add _ hE
  have E : r.Epoch s u' := E
  have uu : u' ≤ u := hu
  have uT := epochs_le hE
  have near : ∀ t, u ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p → |(tgt r α c t p).1 - β| < 1 / 3 := by
    intro t h1 h2 β p hp
    have pl : p = l ∨ p = l' := (D.third hp).imp And.right And.right
    obtain ⟨v, v1, v2, hl⟩ := SevenSeenService.Sys.look_in E p
    have : ∀ t, v + 1 ≤ t → t ≤ T → |(tgt r α c t p).1 - β| < 1 / 3 := by
      intro t ht
      have one : ∀ q, s ≤ q → q ≤ T → r.Looks q p → |(tgt r α c (q + 1) p).1 - β| < 1 / 3 := fun q a a' hq =>
        ((W.down q a a').good (W.pair a a') D C (flatPending_at D hp q) hq (snd q a a' p pl hq)).1
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => one v v1 (by omega) hl
      | succ q hq ih =>
        intro h
        rcases D.one q p with ⟨-, -, -, -, e2⟩ | ⟨hl', -⟩
        · rw [e2]; exact ih (by omega)
        · exact one q (by omega) (by omega) hl'
    exact this t (by omega) h2
  have su : s ≤ u := E.1.trans uu
  have Bs : SevenSeenService.Busy r α c e b b' l l' u T := by
    refine ⟨D, by omega, fun t h1 h2 β p hp => ?_, fun t h1 h2 => ⟨O.no_wait h2, (W.down t (su.trans h1) h2).no_home D (W.pair (su.trans h1) h2)⟩, fun t h1 h2 β p hp hl => ?_, fun t h1 h2 i => ?_⟩
    · have tm := SevenLastMono.team_in D (W.inl t (su.trans h1) h2) (W.inr t (su.trans h1) h2)
      refine ⟨⟨tm.lead_near hp, near t h1 h2 β p hp⟩, fun h4 => ?_⟩
      have out : ∀ {β v : ℝ}, β ≠ 0 → offs β v ≤ 0 → ¬ Outside β v := fun {β v} h0 h3 h4 => by
        unfold Outside at h4
        unfold offs at h3
        rw [ite_eq_right h0] at h3 h4
        linarith
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact out D.b0 (W.inl t (su.trans h1) h2) h4
      · exact out D.b0' (W.inr t (su.trans h1) h2) h4
    · have tm := SevenLastMono.team_in D (W.inl t (su.trans h1) h2.le) (W.inr t (su.trans h1) h2.le)
      obtain ⟨i, j, -, -, hi, hj, ap⟩ := (W.pair (su.trans h1) h2.le).apart C (W.down t (su.trans h1) h2.le).top l
      have no := no_final tm hp (D.inner t hi).foll (D.inner t hj).foll ap
      refine ⟨?_, no⟩
      obtain ⟨a, ha, -, Ξ, hI | hF⟩ := snd t (su.trans h1) h2.le p ((D.third hp).imp And.right And.right) hl
      · exact ⟨a, Ξ, hI⟩
      · exact absurd ⟨a, ha, Ξ, hF⟩ no
    · rintro ⟨hi, ⟨hl, hne⟩, home⟩
      have tm := SevenLastMono.team_in D (W.inl t (su.trans h1) h2.le) (W.inr t (su.trans h1) h2.le)
      rcases look_pat tm D.even hi (D.look hl).2.2 home with h | ⟨a, X, -, P, -⟩
      · exact hne h
      · exact (W.pair (su.trans h1) h2.le).no_pat D C (W.down t (su.trans h1) h2.le).top (i := i) (fun _ h _ => h) P
  obtain ⟨t, h1, h2⟩ := Bs.clean le_rfl hE
  exact O.opn t h1 (.inl h2)

/-- **Such a stretch ends in time**, whatever the other followers do: every `2 N + 29` epochs a leader has a good and then a bad look, and each leader has fewer than `n / 2` such pairs (`chain_lt`, 7577). -/
theorem ends (n6 : 6 ≤ w.1.n) (hN : 20 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (w.1.n * ((N + (N + 2) + 1) + (1 + 25))) s T) : False := by
  have D := O.duo
  have κ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast C.card
  have band : ∀ t, s ≤ t → t ≤ T → (∀ g, Fol e g → Z - 5 / 2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ Z - 5 / 2 + (palette w.1.col).card + 1) ∧ ∀ i, |(plc r α c t i).2 - (Z - 5 / 2)| ≤ 6 := by
    intro t h1 h2
    have G := W.down t h1 h2
    refine ⟨fun g hg => ?_, fun i => ?_⟩
    · have := G.foll g (D.inner 0 ((fol_iff D.n5 (D.cells t)).1 hg))
      rw [κ]; constructor <;> linarith [this.1.1, this.1.2, this.2]
    · rw [abs_le]
      rcases flatDeep_kinds D i with h | rfl | rfl
      · have := G.foll i h
        constructor <;> linarith [this.1.1, this.1.2, this.2]
      · have h3 := G.lead.1.1
        have h4 := (G.lead.inside (W.inl t h1 h2)).2.1
        constructor <;> linarith
      · have h3 := G.lead'.1.1
        have h4 := (G.lead'.inside (W.inr t h1 h2)).2.1
        constructor <;> linarith
  have good : ∀ u u' β p, s ≤ u → u' ≤ T → Leads (plc r α c u) β p → r.EpochsBetween (N + (N + 2) + 1) u u' → ∃ t, u ≤ t ∧ t < u' ∧ GoodAt r α c p t := by
    intro u u' β p h1 h2 hp hE
    have Dv : SevenCalls.Even r α c e := ⟨D.pos, D.adm, D.n5, D.two, D.even, D.stay⟩
    have hg : ∃ g, Fol e g := ⟨k₀, (fol_iff D.n5 (D.cells 0)).2 W.fo.1⟩
    rcases SevenRowsReach.look_or_over Dv O.frame hg (fun t a a' => (band t (h1.trans a) (a'.trans h2)).1) (fun t a a' => (band t (h1.trans a) (a'.trans h2)).2) (by rw [κ]; linarith) hE hp with
      ⟨t, a, h⟩ | ⟨t, a, a', h⟩ | ⟨t, a, a', h3, h4⟩
    · exact (O.opn t (a.trans h2) h).elim
    · exact ((W.down t (h1.trans a) (a'.trans h2)).no_home D (W.pair (h1.trans a) (a'.trans h2)) h).elim
    · exact ⟨t, a, a', h3, h4⟩
  have key : ∀ k t, r.EpochsBetween (k * ((N + (N + 2) + 1) + (1 + 25))) s t → t ≤ T → ∃ m m', m + m' = k ∧ Chain r α c l s m t ∧ Chain r α c l' s m' t := by
    intro k
    induction k with
    | zero =>
      intro t _ _
      exact ⟨0, 0, rfl, ⟨fun _ => s, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩, ⟨fun _ => s, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩⟩
    | succ k ih =>
      intro t hE ht
      rw [Nat.succ_mul] at hE
      obtain ⟨u, E₁, hE⟩ := epochs_add _ hE
      obtain ⟨u', E₂, E₃⟩ := epochs_add _ hE
      have l1 := epochs_le E₁
      have l2 := epochs_le E₂
      have l3 := epochs_le E₃
      obtain ⟨m, m', hm, h, h'⟩ := ih u E₁ (by omega)
      obtain ⟨q, p, q1, q2, hp, hbad⟩ := (W.mono (by omega : s ≤ u') ht).bad_in (opn_mono O ht) C n6 E₃
      rcases hp with hp | hp
      · rw [hp] at hbad
        obtain ⟨v, v1, v2, hG⟩ := good u u' b l l1 (by omega) (D.lead u) E₂
        exact ⟨m + 1, m', by omega, h.snoc l1 v1 hG (by omega) q2 hbad, h'.mono (by omega)⟩
      · rw [hp] at hbad
        obtain ⟨v, v1, v2, hG⟩ := good u u' b' l' l1 (by omega) (D.lead' u) E₂
        exact ⟨m, m' + 1, by omega, h.mono (by omega), h'.snoc l1 v1 hG (by omega) q2 hbad⟩
  obtain ⟨m, m', hm, h, h'⟩ := key _ T hE le_rfl
  have sT := epochs_le hE
  have a1 := chain_lt h (W.symm.falls D.symm le_rfl sT) (W.symm.held O.symm C.symm) O.symm n6
  have a2 := chain_lt h' (W.falls D le_rfl sT) (W.held O C) O n6
  omega

end FlatCalledRun

/-! ## 5. The pair may change -/

/-- Epochs in which a run with one resting pair ends. -/
def flatCalledUnit (n N : ℕ) : ℕ := n * ((N + (N + 2) + 1) + (1 + 25))

/-- **While always some pair rests on `Z`** the start is over in time: a follower that has stopped resting never rests on `Z` again, so the pair changes fewer than `n` times. -/
theorem flatCalled_many (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (hN : 20 + 2 * (δ / α) ≤ N * (δ / α)) :
    ∀ m s, (Finset.univ.filter fun k => FlatCalledRest r α c Z k s).card ≤ m → r.EpochsBetween (m * flatCalledUnit w.1.n N) s T →
      (∀ t, s ≤ t → t ≤ T → (FlatCalledDown r α c b b' l l' Z t ∧ FlatCalledPair r α c Z t) ∧ FlatCalledIn r α c b l Z t ∧ FlatCalledIn r α c b' l' Z t) → False := by
  have D := O.duo
  intro m
  induction m with
  | zero =>
    intro s h hE K
    obtain ⟨-, k₀, -, -, -, h0, -⟩ := (K s le_rfl (epochs_le hE)).1.2
    have h1 : 0 < (Finset.univ.filter fun k => FlatCalledRest r α c Z k s).card := Finset.card_pos.2 ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
    omega
  | succ m ih =>
    intro s h hE K
    rw [Nat.succ_mul, Nat.add_comm] at hE
    obtain ⟨s', E₁, E₂⟩ := epochs_add _ hE
    have l1 := epochs_le E₁
    have l2 := epochs_le E₂
    have back : ∀ k t, s ≤ t → t ≤ s' → FlatCalledRest r α c Z k s' → FlatCalledRest r α c Z k t := by
      intro k t h1 h2 h3
      induction h2 using Nat.decreasingInduction with
      | self => exact h3
      | of_succ q hq ih' => exact (K q h1 (by omega)).1.1.back D (ih' (by omega))
    obtain ⟨γ, k₀, k₁, hb, ho, h0, h1⟩ := (K s le_rfl (l1.trans l2)).1.2
    by_cases hr : FlatCalledRest r α c Z k₀ s' ∧ FlatCalledRest r α c Z k₁ s'
    · have W : FlatCalledRun r α c b b' l l' γ k₀ k₁ Z s s' := ⟨fun t a a' => (K t a (a'.trans l2)).1.1, fun t a a' => (K t a (a'.trans l2)).2.1.1, fun t a a' => (K t a (a'.trans l2)).2.2.1, hb, ho, ⟨h0.1.1, h1.1.1⟩,
        fun t a a' => ⟨back k₀ t a a' hr.1, back k₁ t a a' hr.2⟩⟩
      exact W.ends (opn_mono O l2) C (by omega) hN E₁
    · refine ih s' ?_ E₂ fun t a a' => K t (l1.trans a) a'
      have sub : (Finset.univ.filter fun k => FlatCalledRest r α c Z k s') ⊂ Finset.univ.filter fun k => FlatCalledRest r α c Z k s := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun k hk => ?_, fun h' => hr ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, back k s le_rfl l1 (Finset.mem_filter.1 hk).2⟩
        · have a0 : k₀ ∈ Finset.univ.filter fun k => FlatCalledRest r α c Z k s := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
          have a1 : k₁ ∈ Finset.univ.filter fun k => FlatCalledRest r α c Z k s := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
          rw [← h'] at a0 a1
          exact ⟨(Finset.mem_filter.1 a0).2, (Finset.mem_filter.1 a1).2⟩
      have := Finset.card_lt_card sub
      omega

/-- Within one epoch the leader `l'` is inside, and it stays inside. -/
theorem flatCalled_inside (O : Opn r α c e b b' l l' T) (E : r.Epoch s u) (uT : u ≤ T₁)
    (K : ∀ t, s ≤ t → t ≤ T₁ → FlatCalledLead r α c b' l' Z t) (K' : ∀ t, s ≤ t → t < T₁ → FlatCalledIn r α c b' l' Z t → FlatCalledIn r α c b' l' Z (t + 1)) :
    ∀ t, u ≤ t → t ≤ T₁ → FlatCalledIn r α c b' l' Z t := by
  have D := O.duo
  obtain ⟨v, v1, v2, hl⟩ := SevenSeenService.Sys.look_in E l'
  have I : FlatCalledIn r α c b' l' Z v := (K v v1 (by omega)).2.resolve_right fun h => by
    have h1 := h.1
    rw [← (D.look hl).1, h.2.2, offs_base D.b0'] at h1
    exact lt_irrefl _ h1
  have : ∀ t, v ≤ t → t ≤ T₁ → FlatCalledIn r α c b' l' Z t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => I
    | succ q hq ih => exact fun h => K' q (by omega) (by omega) (ih (by omega))
  exact fun t a a' => this t (by omega) a'

/-- **Once a follower has left `Z`** and as long as a pair rests there, the start is over in time. -/
theorem FlatCalledDown.ends (G : FlatCalledDown r α c b b' l l' Z s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (1 + w.1.n * flatCalledUnit w.1.n N) s T₁) (hE' : r.EpochsBetween (N + 2) T₁ T)
    (P : ∀ t, s ≤ t → t ≤ T₁ → FlatCalledPair r α c Z t) : False := by
  have D := O.duo
  obtain ⟨v, ⟨u, E, hu⟩, hE⟩ := epochs_add 1 hE
  have E : r.Epoch s u := E
  have hu : u ≤ v := hu
  have l1 := epochs_le hE
  have l2 := epochs_le hE'
  have K : ∀ t, s ≤ t → t ≤ T₁ → FlatCalledDown r α c b b' l l' Z t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => G
    | succ q hq ih => exact fun h => ((ih (by omega)).next (P q hq (by omega)) O C hB hN (epochs_earlier h hE')).1
  have K' := fun t (h1 : s ≤ t) (h2 : t < T₁) => ((K t h1 h2.le).next (P t h1 h2.le) O C hB hN (epochs_earlier h2 hE')).2
  have I' := flatCalled_inside O E (hu.trans l1) (fun t a a' => (K t a a').lead') fun t a a' => (K' t a a').2
  have I := flatCalled_inside O.symm E (hu.trans l1) (fun t a a' => (K t a a').lead) fun t a a' => (K' t a a').1
  refine flatCalled_many (opn_mono O l2) n8 C (N := N) ?_ w.1.n v ((Finset.card_le_univ _).trans (Fintype.card_fin _).le) hE fun t a a' =>
    ⟨⟨K t (E.1.trans (hu.trans a)) a', P t (E.1.trans (hu.trans a)) a'⟩, I t (hu.trans a) a', I' t (hu.trans a) a'⟩
  rw [C.card] at hN
  have := hB.1
  push_cast at hN
  linarith

/-! ## 6. All followers are still on the home line -/

/-- The leader `p` is **on the home line with its target on it, not further out**: at rest anywhere on the home line, or on its way home. -/
def FlatCalledHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop :=
  SevenMixed.Line β Z (plc r α c t p) ∧ SevenMixed.Line β Z (tgt r α c t p) ∧ offs β (tgt r α c t p).1 ≤ offs β (plc r α c t p).1

/-- The targets, but the places for the followers. -/
def flatCalledAims (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (j : Fin w.1.n) : ℝ × ℝ := if Fo r α c j then plc r α c t j else tgt r α c t j

/-- **No follower has left `Z`**, any number is pending, not upwards; the leaders are on the home line and do not go out, or all is a service on `Z` in order when the places of the followers are taken for their targets. -/
structure FlatCalledWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → (plc r α c t j).2 = Z ∧ Z - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ Z
  lead : (FlatCalledHome r α c b l Z t ∧ FlatCalledHome r α c b' l' Z t) ∨ Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (flatCalledAims r α c t) Z

/-- On the home line and not outside: at the base, place and target. -/
theorem FlatCalledHome.base (h : FlatCalledHome r α c β p Z t) (hb : β ≠ 0) (z : offs β (plc r α c t p).1 ≤ 0) : plc r α c t p = (β, Z) ∧ tgt r α c t p = (β, Z) := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ {y : ℝ × ℝ}, SevenMixed.Line β Z y → offs β y.1 ≤ 0 → y = (β, Z) := fun {y} hy h => by
    have h4 : offs β y.1 = 0 := le_antisymm h hy.1.1
    refine flatDeep_end hb hy (SevenReturns.offs_inj hb (h4.trans (offs_base hb).symm))
  exact ⟨key h1 z, key h2 (h3.trans z)⟩

/-- In such a service a leader is in its lane, place and target. -/
theorem flatCalled_lane (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) (on : ∀ j, Fo r α c j → (plc r α c t j).2 = Z) (tm : Team (plc r α c t) w.1.col e)
    (od : Service.InOrder w.1.col (plc r α c t) (flatCalledAims r α c t) Z) (hp : Leads (plc r α c t) β p) :
    (offs β (plc r α c t p).1 ≤ 0 ∧ offs β (tgt r α c t p).1 ≤ 0) ∧ (Z - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ Z) ∧ Z - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ Z := by
  obtain ⟨a, -, a1, a2⟩ := C.one l
  have h := flatFirst_lane tm od (D.inner t a1).foll (on a a1) a2 hp (flatPending_nz D hp)
  have np : ¬ Fo r α c p := fun h => D.inner t h β hp.1 hp.2
  unfold flatCalledAims at h
  rwa [ite_eq_right np] at h

theorem FlatCalledWait.low (G : FlatCalledWait r α c b b' e l l' Z t) (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    ∀ γ p, Leads (plc r α c t) γ p → (plc r α c t p).2 ≤ Z := fun γ p hp => by
  rcases G.lead with ⟨h, h'⟩ | ⟨tm, od⟩
  · rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [(h.base D.b0 z).1]
    · rw [(h'.base D.b0' z').1]
  · exact (flatCalled_lane D C (fun j hj => (G.foll j hj).1) tm od hp).2.1.2

/-- When no leader is outside all is a service in order. -/
theorem FlatCalledWait.serve (G : FlatCalledWait r α c b b' e l l' Z t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (flatCalledAims r α c t) Z := by
  rcases G.lead with ⟨h, h'⟩ | h
  swap
  · exact h
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨e1, e2⟩ := h.base D.b0 z
  obtain ⟨e3, e4⟩ := h'.base D.b0' z'
  have ey : flatCalledAims r α c t = plc r α c t := by
    funext j
    unfold flatCalledAims
    rcases flatDeep_kinds D j with h1 | rfl | rfl
    · rw [ite_eq_left h1]
    · rw [e1, e2, ite_self]
    · rw [e3, e4, ite_self]
  refine ⟨tm, ?_⟩
  rw [ey]
  refine flatDeep_start tm D.even n8 (fun j hj => (G.foll j (D.inner 0 (inner_of tm hj))).1) (fun β p hp => ?_) ?_
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e1
    · exact e3
  obtain ⟨a, -, a1, a2⟩ := C.one l
  obtain ⟨d, -, d1, d2⟩ := C.two l
  exact ⟨a, d, (D.inner t a1).foll, (D.inner t d1).foll, fun h => by rw [h, d2] at a2; norm_num at a2⟩

/-- **One look of a leader on the home line while a leader is outside**: it goes home, or stays. -/
theorem FlatCalledWait.homing (G : FlatCalledWait r α c b b' e l l' Z t) (D : Duo r α c e b b' l l') (h : FlatCalledHome r α c b l Z t) (h' : FlatCalledHome r α c b' l' Z t)
    (out : 0 < offs b (plc r α c t l).1 ∨ 0 < offs b' (plc r α c t l').1) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (L : FlatCalledHome r α c β p Z t) : FlatCalledHome r α c β p Z (t + 1) := by
  have hb := flatPending_nz D hp
  obtain ⟨-, eP, hT⟩ := D.look hl
  have hH : HomeX (plc r α c t) Z := by
    refine ⟨fun j hj => (G.foll j ?_).1, fun β p hp => ?_, ?_⟩
    · rcases flatDeep_kinds D j with h1 | rfl | rfl
      · exact h1
      · exact (hj b (D.lead t).1 (D.lead t).2).elim
      · exact (hj b' (D.lead' t).1 (D.lead' t).2).elim
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.1
      · exact h'.1
    · rcases out with o | o
      · exact ⟨b, l, D.lead t, fun h => by rw [h, offs_base D.b0] at o; exact lt_irrefl _ o⟩
      · exact ⟨b', l', D.lead' t, fun h => by rw [h, offs_base D.b0'] at o; exact lt_irrefl _ o⟩
  obtain ⟨X, hX, s, s0, s1, e1⟩ := SevenLastMono.home_look D.n5 hp hH hT
  obtain ⟨g, g1⟩ : ∃ g, Fo r α c g := by
    by_contra hno
    push Not at hno
    have h3 : (Finset.univ : Finset (Fin w.1.n)) ⊆ {l, l'} := fun j _ => by
      rcases flatDeep_kinds D j with h1 | rfl | rfl
      · exact (hno j h1).elim
      · simp
      · simp
    have h4 := (Finset.card_le_card h3).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at h4
    have := D.n5
    omega
  obtain rfl : X = Z := (hX.1 g (D.inner t g1)).symm.trans (G.foll g g1).1
  unfold FlatCalledHome
  rw [eP, e1]
  refine ⟨L.1, SevenMixed.Line.mix hb L.1 (SevenMixed.Line.base _ _) s0 s1, ?_⟩
  show offs β ((plc r α c t p).1 + s * (β - (plc r α c t p).1)) ≤ _
  rw [SevenReturns.offs_mix hb, offs_base hb]
  exact mix_le s0 s1 le_rfl L.1.1.1

/-- **One event while all followers are on `Z`** and a pair rests there: the state is kept, or some follower has left. -/
theorem FlatCalledWait.next (G : FlatCalledWait r α c b b' e l l' Z t) (P : FlatCalledPair r α c Z t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2) (t + 1) T) :
    FlatCalledWait r α c b b' e l l' Z (t + 1) ∨ FlatCalledDown r α c b b' l l' Z (t + 1) := by
  have D := O.duo
  have tT := epochs_le hE
  have on : ∀ j, Fo r α c j → (plc r α c t j).2 = Z := fun j hj => (G.foll j hj).1
  by_cases hl : ∃ i, r.Looks t i
  · left
    obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have fo : ∀ j, Fo r α c j → (plc r α c (t + 1) j).2 = Z ∧ Z - 5 / 2 ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ Z := fun j hj => by
      rw [eP]
      refine ⟨on j hj, ?_⟩
      by_cases ji : j = i
      · subst ji
        rcases flatCalled_look O (by omega) C (fun j hj => (on j hj).le) (G.low D C) P hi hj with h | ⟨-, h, -⟩
        · rw [h, on j hj]; constructor <;> linarith
        · have := flatCalled_aim C h
          rw [on j hj] at this; exact this
      · rw [tgt_keep D hi ji]; exact (G.foll j hj).2
    refine ⟨fo, ?_⟩
    have serve : Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (flatCalledAims r α c t) Z → Team (plc r α c (t + 1)) w.1.col e ∧ Service.InOrder w.1.col (plc r α c (t + 1)) (flatCalledAims r α c (t + 1)) Z := fun ⟨tm, od⟩ => by
      rw [eP]
      refine ⟨tm, ?_⟩
      by_cases fi : Fo r α c i
      · have : flatCalledAims r α c (t + 1) = flatCalledAims r α c t := by
          funext j
          unfold flatCalledAims
          rw [eP]
          by_cases ji : j = i
          · subst ji; rw [ite_eq_left fi, ite_eq_left fi]
          · rw [tgt_keep D hi ji]
        rw [this]; exact od
      · have h1 := order_look tm od (i := i) (by unfold flatCalledAims; rw [ite_eq_right fi]; exact idle) hT
        convert h1 using 1
        funext j
        by_cases ji : j = i
        · subst ji; rw [Function.update_self]; unfold flatCalledAims; rw [ite_eq_right fi]
        · rw [Function.update_of_ne ji]; unfold flatCalledAims; rw [eP, tgt_keep D hi ji]
    rcases G.lead with ⟨h, h'⟩ | h
    swap
    · exact .inr (serve h)
    by_cases out : 0 < offs b (plc r α c t l).1 ∨ 0 < offs b' (plc r α c t l').1
    · left
      have keep : ∀ {β p}, Leads (plc r α c t) β p → FlatCalledHome r α c β p Z t → FlatCalledHome r α c β p Z (t + 1) := fun {β p} hp L => by
        by_cases hpi : p = i
        · exact G.homing D h h' out hp (hpi ▸ hi) L
        · unfold FlatCalledHome
          rw [eP, tgt_keep D hi hpi]; exact L
      exact ⟨keep (D.lead t) h, keep (D.lead' t) h'⟩
    · rw [not_or, not_lt, not_lt] at out
      exact .inr (serve (G.serve D n8 C out.1 out.2))
  obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
  have hh : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [h1]; rfl
  have fo : ∀ j, Fo r α c j → (Z - 5 / 2 ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2) ∧ (plc r α c (t + 1) j).2 ≤ Z := fun j hj => by
    obtain ⟨a1, a2, a3⟩ := G.foll j hj
    rw [h2, hh]
    exact ⟨⟨a2, mix_ge (hγ j).1 (hγ j).2 (by rw [a1]; exact a3) le_rfl⟩, mix_le (hγ j).1 (hγ j).2 a1.le a3⟩
  by_cases hs : ∀ j, Fo r α c j → (plc r α c (t + 1) j).2 = Z
  · left
    refine ⟨fun j hj => ⟨hs j hj, (fo j hj).1.1, (fo j hj).1.2.trans (fo j hj).2⟩, ?_⟩
    rcases G.lead with ⟨h, h'⟩ | ⟨tm, od⟩
    · left
      have keep : ∀ {β p}, β ≠ 0 → FlatCalledHome r α c β p Z t → FlatCalledHome r α c β p Z (t + 1) := fun {β p} hb ⟨a1, a2, a3⟩ => by
        unfold FlatCalledHome
        rw [h2, h1]
        refine ⟨SevenMixed.Line.mix hb a1 a2 (hγ p).1 (hγ p).2, a2, ?_⟩
        show _ ≤ offs β ((plc r α c t p).1 + γ p * ((tgt r α c t p).1 - (plc r α c t p).1))
        rw [SevenReturns.offs_mix hb]
        exact mix_ge (hγ p).1 (hγ p).2 a3 le_rfl
      exact ⟨keep D.b0 h, keep D.b0' h'⟩
    · right
      obtain ⟨tm', od'⟩ := Service.inOrder_stop tm od hγ
      have same : ∀ j, Fo r α c j → plc r α c (t + 1) j = plc r α c t j := fun j hj => Prod.ext (by rw [D.column (t + 1) hj, D.column t hj]) (by rw [hs j hj, on j hj])
      have ex : (fun j => partWay (plc r α c t j) (flatCalledAims r α c t j) (γ j)) = plc r α c (t + 1) := by
        funext j
        unfold flatCalledAims
        by_cases hj : Fo r α c j
        · rw [ite_eq_left hj, mix_self, same j hj]
        · rw [ite_eq_right hj, h1]
      have ey : flatCalledAims r α c (t + 1) = flatCalledAims r α c t := by
        funext j
        unfold flatCalledAims
        by_cases hj : Fo r α c j
        · rw [ite_eq_left hj, ite_eq_left hj, same j hj]
        · rw [ite_eq_right hj, ite_eq_right hj, h2]
      rw [ex] at tm' od'
      rw [ey]; exact ⟨tm', od'⟩
  right
  push Not at hs
  obtain ⟨g, g1, g2⟩ := hs
  have g3 := lt_of_le_of_ne (fo g g1).2 g2
  obtain ⟨k, -, hk⟩ := P.other g
  have hk := flatCalled_kept hk (fun h => hl ⟨_, h⟩) D
  have led : ∀ {β β' : ℝ} {p p' : Fin w.1.n}, Opn r α c e β β' p p' T → Low r α c B p p' → (FlatCalledHome r α c β' p' Z t ∨ Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (flatCalledAims r α c t) Z) →
      FlatCalledLead r α c β' p' Z (t + 1) := fun {β β' p p'} O' hB' h => by
    have D' := O'.duo
    obtain ⟨g0, g1'⟩ := hγ p'
    rcases h with ⟨a1, a2, a3⟩ | ⟨tm, od⟩
    · have L : SevenMixed.Line β' Z (plc r α c (t + 1) p') := by rw [h1]; exact SevenMixed.Line.mix D'.b0' a1 a2 g0 g1'
      have L2 : SevenMixed.Line β' Z (tgt r α c (t + 1) p') := by rw [h2]; exact a2
      have a4 : offs β' (tgt r α c (t + 1) p').1 ≤ offs β' (plc r α c (t + 1) p').1 := by
        rw [h2, h1]
        show _ ≤ offs β' ((plc r α c t p').1 + γ p' * ((tgt r α c t p').1 - (plc r α c t p').1))
        rw [SevenReturns.offs_mix D'.b0']
        exact mix_ge g0 g1' a3 le_rfl
      refine ⟨⟨by linarith [L.2, L.1.1], by linarith [L2.2, L2.1.1]⟩, ?_⟩
      rcases lt_or_ge 0 (offs β' (plc r α c (t + 1) p').1) with z | z
      · have h5 := flatCalled_parted O' hB' hN hE g1 ⟨g3, (fo g g1).1.2.trans_lt g3⟩ hk z
        refine .inr ⟨z, L, flatDeep_end D'.b0' L2 (SevenReturns.offs_inj D'.b0' ((le_antisymm (not_lt.1 h5) L2.1.1).trans (offs_base D'.b0').symm))⟩
      · obtain ⟨e1, e2⟩ := FlatCalledHome.base ⟨L, L2, a4⟩ D'.b0' z
        exact .inl ⟨z, by rw [e1], by rw [e2]⟩
    · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := flatCalled_lane D C on tm od (D'.lead' t)
      refine ⟨⟨by rw [hh]; exact mix_ge g0 g1' (by linarith) (by linarith), by rw [h2]; linarith⟩, .inl ⟨?_, by rw [hh]; exact mix_le g0 g1' a4 a6, by rw [h2]; exact a6⟩⟩
      rw [h1]
      show offs β' ((plc r α c t p').1 + γ p' * ((tgt r α c t p').1 - (plc r α c t p').1)) ≤ 0
      rw [SevenReturns.offs_mix D'.b0']
      exact mix_le g0 g1' a1 a2
  exact ⟨fo, ⟨g, g1, g3⟩, led O.symm hB.symm (G.lead.imp And.left id), led O hB (G.lead.imp And.right id)⟩

/-! ## 7. From a home line with a follower pending downwards -/

/-- **The start of this file**, a condition on the state at `u`: all followers are on `Z`, their targets are on `Z` or up to `5/2` below it, that of `f` is below it; each leader is on the home line with its target on it, not further out (so it may be at rest there, on its base or off it); and some half has two followers of the
second colour at rest. -/
structure FlatCalledStart (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (Z : ℝ) (u : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → (plc r α c u j).2 = Z ∧ Z - 5 / 2 ≤ (tgt r α c u j).2 ∧ (tgt r α c u j).2 ≤ Z
  one : Fo r α c f ∧ (tgt r α c u f).2 < Z
  lead : FlatCalledHome r α c b l Z u
  lead' : FlatCalledHome r α c b' l' Z u
  pair : FlatCalledPair r α c Z u

/-- Epochs in which the start is over or the last pair is lost. -/
def flatCalledEpochs (n N : ℕ) : ℕ := 1 + (1 + n * flatCalledUnit n N) + (N + 2)

/-- **The last pair is lost in time**, or the start is over. -/
theorem flatCalled_lost (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (flatCalledEpochs w.1.n N) u T) (G : FlatCalledStart r α c b b' l l' f Z u) :
    ∃ τ, (u ≤ τ ∧ τ < T) ∧ (FlatCalledWait r α c b b' e l l' Z τ ∨ FlatCalledDown r α c b b' l l' Z τ) ∧ FlatCalledPair r α c Z τ ∧ ¬ FlatCalledPair r α c Z (τ + 1) := by
  have D := O.duo
  obtain ⟨T₁, hE, hE'⟩ := epochs_add _ hE
  have l2 := epochs_le hE'
  by_contra hno
  have key : ∀ t, u ≤ t → t ≤ T₁ → (FlatCalledWait r α c b b' e l l' Z t ∨ FlatCalledDown r α c b b' l l' Z t) ∧ FlatCalledPair r α c Z t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨.inl ⟨G.foll, .inl ⟨G.lead, G.lead'⟩⟩, G.pair⟩
    | succ q hq ih =>
      intro h
      obtain ⟨S, P⟩ := ih (by omega)
      have E := epochs_earlier h hE'
      refine ⟨?_, by_contra fun h' => hno ⟨q, ⟨hq, by omega⟩, S, P, h'⟩⟩
      rcases S with S | S
      · exact S.next P O n8 C hB hN E
      · exact .inr (S.next P O C hB hN E).1
  obtain ⟨v, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have E : r.Epoch u u' := E
  have hu : u' ≤ v := hu
  have l1 := epochs_le hE
  obtain ⟨q, q1, q2, hl⟩ := SevenSeenService.Sys.look_in E f
  obtain ⟨s, s1, s2, S⟩ : ∃ s, u ≤ s ∧ s ≤ q ∧ FlatCalledDown r α c b b' l l' Z s := by
    by_contra hn
    have W : ∀ t, u ≤ t → t ≤ q → FlatCalledWait r α c b b' e l l' Z t := fun t a a' => (key t a (by omega)).1.resolve_right fun h => hn ⟨t, a, a', h⟩
    have aim : ∀ t, u ≤ t → t ≤ q → (tgt r α c t f).2 < Z := fun t ht => by
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => G.one.2
      | succ v hv ih =>
        intro h
        have ih := ih (by omega)
        rcases D.one v f with ⟨-, -, -, -, e2⟩ | ⟨-, idle, -⟩
        · rw [e2]; exact ih
        · rw [idle, ((W v hv (by omega)).foll f G.one.1).1] at ih; exact (lt_irrefl _ ih).elim
    have h := aim q q1 le_rfl
    rw [(D.look hl).1, ((W q q1 le_rfl).foll f G.one.1).1] at h
    exact lt_irrefl _ h
  exact S.ends O n8 C hB hN (epochs_earlier (by omega) hE) hE' fun t a a' => (key t (s1.trans a) a').2

/-- **What is left: the service on `Z` is nearly done**, a condition on the state at `t` alone.  Every follower is on `Z`, exactly on its own row, or between them with its leader exactly at its signal point (`spot`), and every target is from the place down to `Z - 5/2` (`band`).  The follower `k` of the second colour is on `Z`
with its target below, its leader is exactly at a signal point of `k` for some rank `q`, all followers of its half that are nearer to the base are exactly on their rows, and its target is not below the row of rank `q` (`call`).  No leader is outside or above `Z` (`inside`).  In each half at most one follower of the second
colour still rests on `Z` (`few`). -/
structure FlatCalledServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' k : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  band : ∀ j, Fo r α c j → (Z - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2) ∧ (plc r α c t j).2 ≤ Z
  spot : ∀ j, Fo r α c j → FlatFirstSpot r α c Z j t
  foll : (Fo r α c k ∧ (rk (palette w.1.col) (w.1.col k) : ℝ) = 2) ∧ (plc r α c t k).2 = Z ∧ (tgt r α c t k).2 < Z
  call : ∃ β p q, (Leads (plc r α c t) β p ∧ Own β (plc r α c 0 k).1) ∧ (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ plc r α c t p = sig w.1.n (palette w.1.col).card β Z (plc r α c t k).1 q ∧
    (∀ g, Fo r α c g → Own β (plc r α c 0 g).1 → |(plc r α c 0 g).1 - β| < |(plc r α c 0 k).1 - β| → (plc r α c t g).2 = rowOf w.1.col Z g) ∧ row Z q ≤ (tgt r α c t k).2
  inside : (offs b (plc r α c t l).1 ≤ 0 ∧ (plc r α c t l).2 ≤ Z) ∧ offs b' (plc r α c t l').1 ≤ 0 ∧ (plc r α c t l').2 ≤ Z
  few : ¬ FlatCalledPair r α c Z t

/-- In each half at most one follower of the second colour still rests on `Z`. -/
theorem FlatCalledServed.one (G : FlatCalledServed r α c b b' l l' k Z t) (hβ : Base w.1.n β) (hi : FlatCalledRest r α c Z i t) (oi : Own β (plc r α c 0 i).1) (hj : FlatCalledRest r α c Z j t)
    (oj : Own β (plc r α c 0 j).1) : i = j := by_contra fun h => G.few ⟨β, i, j, ⟨hβ, h⟩, ⟨oi, oj⟩, hi, hj⟩

/-- **When the last pair is lost** all places are a service on `Z`: the state after this event is `FlatCalledServed`. -/
theorem flatCalled_after (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) (S : FlatCalledWait r α c b b' e l l' Z t ∨ FlatCalledDown r α c b b' l l' Z t)
    (P : FlatCalledPair r α c Z t) (P' : ¬ FlatCalledPair r α c Z (t + 1)) : ∃ k, FlatCalledServed r α c b b' l l' k Z (t + 1) := by
  have D := O.duo
  have band : ∀ j, Fo r α c j → (Z - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2) ∧ (plc r α c t j).2 ≤ Z := fun j hj => by
    rcases S with S | S
    · obtain ⟨h1, h2, h3⟩ := S.foll j hj
      rw [h1]; exact ⟨⟨h2, h3⟩, le_rfl⟩
    · exact S.foll j hj
  have low : offs b (plc r α c t l).1 ≤ 0 → offs b' (plc r α c t l').1 ≤ 0 → ∀ γ p, Leads (plc r α c t) γ p → (plc r α c t p).2 ≤ Z := by
    rcases S with S | S
    · exact S.low D C
    · exact S.low D
  have look := fun {i} (hi : r.Looks t i) (fi : Fo r α c i) => flatCalled_look O ht C (fun j hj => (band j hj).2) low P hi fi
  obtain ⟨k, hk, hk'⟩ : ∃ k, FlatCalledRest r α c Z k t ∧ ¬ FlatCalledRest r α c Z k (t + 1) := by
    by_contra hno
    push Not at hno
    obtain ⟨γ, k₀, k₁, h1, h2, h3, h4⟩ := P
    exact P' ⟨γ, k₀, k₁, h1, h2, hno _ h3, hno _ h4⟩
  have hl : r.Looks t k := by_contra fun h => hk' (flatCalled_kept hk h D)
  obtain ⟨-, eP, -⟩ := D.look hl
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hk
  obtain ⟨⟨z, z'⟩, hc, V⟩ := (look hl k1).resolve_left fun h => hk' ⟨⟨k1, k2⟩, by rw [eP]; exact k3, by rw [h]; exact k3⟩
  have aim := flatCalled_aim C hc
  have lt : (tgt r α c (t + 1) k).2 < Z := lt_of_le_of_ne (aim.2.trans k3.le) fun h => hk' ⟨⟨k1, k2⟩, by rw [eP]; exact k3, h⟩
  refine ⟨k, fun j hj => ?_, fun j hj => ?_, ⟨⟨k1, k2⟩, by rw [eP]; exact k3, lt⟩, ?_, ?_, P'⟩
  · rw [eP]
    by_cases jk : j = k
    · subst jk; exact ⟨aim, k3.le⟩
    · rw [tgt_keep D hl jk]; exact band j hj
  · unfold FlatFirstSpot
    rw [eP]
    by_cases jk : j = k
    · subst jk; exact .inl k3
    · exact flatFirst_spot D V (Ne.symm jk) hj
  · obtain ⟨β, p, q, h1, h2, h3, h4, h5, -⟩ := hc
    rw [eP]
    exact ⟨β, p, q, h1, h2, h3, h4, h5⟩
  · rw [eP]
    exact ⟨⟨z, low z z' b l (D.lead t)⟩, z', low z z' b' l' (D.lead' t)⟩

/-- **From a home line with some follower pending downwards the start is over in time, or the service on `Z` gets nearly done**: some later state is `FlatCalledServed`.  Any number of followers may be pending downwards, they may be called with the right or a wrong rank, and the leaders may rest off their bases. -/
theorem flatCalled_served (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (flatCalledEpochs w.1.n N) u T) (G : FlatCalledStart r α c b b' l l' f Z u) : ∃ σ k, (u < σ ∧ σ ≤ T) ∧ FlatCalledServed r α c b b' l l' k Z σ := by
  obtain ⟨τ, ⟨h1, h2⟩, S, P, P'⟩ := flatCalled_lost O n8 C hB hN hE G
  obtain ⟨k, h⟩ := flatCalled_after O h2.le C S P P'
  exact ⟨τ + 1, k, ⟨by omega, h2⟩, h⟩

/-! ## 8. Item (1), leaders off their bases, and the residual -/

/-- **A pair by counting**: if all followers outside `G ⊇ F` rest on `Z` and `|G| + 5 ≤ n`, three followers of the second colour rest there, so two of them are in one half. -/
theorem flatCalled_pair (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) {G : Finset (Fin w.1.n)} (sub : F ⊆ G) (few : G.card + 5 ≤ w.1.n)
    (rest : ∀ j, Fo r α c j → j ∉ G → (plc r α c u j).2 = Z ∧ (tgt r α c u j).2 = Z) : FlatCalledPair r α c Z u := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin w.1.n), A = Finset.univ \ insert l (insert l' G) := ⟨_, rfl⟩
  have memA : ∀ j ∈ A, FlatCalledRest r α c Z j u := fun j hj => by
    rw [hA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, not_or, not_or] at hj
    obtain ⟨-, h1, h2, h3⟩ := hj
    have fj := (flatDeep_kinds D j).resolve_right fun h => h.elim h1 h2
    exact ⟨⟨fj, C.out j (fun h => h3 (sub h)) fj⟩, rest j fj h3⟩
  have card : 2 < A.card := by
    have h1 := Finset.le_card_sdiff (insert l (insert l' G)) (Finset.univ : Finset (Fin w.1.n))
    rw [← hA, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_insert_le l (insert l' G)
    have h3 := Finset.card_insert_le l' G
    omega
  obtain ⟨i, hi, j, hj, ne, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := A) (t := (Finset.univ : Finset Bool)) (f := fun j => decide (Own b (plc r α c 0 j).1)) (by rw [Finset.card_univ, Fintype.card_bool]; exact card)
    fun _ _ => Finset.mem_univ _
  have h : (Own b (plc r α c 0 i).1) ↔ Own b (plc r α c 0 j).1 := by simpa using h
  by_cases o : Own b (plc r α c 0 i).1
  · exact ⟨b, i, j, ⟨(D.lead 0).1, ne⟩, ⟨o, h.1 o⟩, memA i hi, memA j hj⟩
  · exact ⟨b', i, j, ⟨(D.lead' 0).1, ne⟩, ⟨flatPending_other D o, flatPending_other D fun h' => o (h.2 h')⟩, memA i hi, memA j hj⟩

/-- **Item (1) from a `FlatFirstStart`** (8137): over in time, or a `FlatCalledServed` state. -/
theorem flatCalled_first (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (flatCalledEpochs w.1.n N) u T) (G : FlatFirstStart r α c b b' l l' f Z u) : ∃ σ k, (u < σ ∧ σ ≤ T) ∧ FlatCalledServed r α c b b' l l' k Z σ := by
  have D := O.duo
  have few := C.few
  refine flatCalled_served O n8 C hB hN hE (f := f) ⟨fun j hj => ⟨(G.foll j hj).1, ?_⟩, ⟨G.one.1, G.one.2.2⟩, ?_, ?_, flatCalled_pair D C subset_rfl (by omega) fun j hj h => ?_⟩
  · by_cases jf : j = f
    · rw [jf]; constructor <;> linarith [G.one.2.1, G.one.2.2]
    · rw [(G.foll j hj).2 jf, (G.foll j hj).1]; constructor <;> linarith
  · unfold FlatCalledHome; rw [G.lead.2, G.lead.1]; exact ⟨SevenMixed.Line.base _ _, SevenMixed.Line.base _ _, le_rfl⟩
  · unfold FlatCalledHome; rw [G.lead'.2, G.lead'.1]; exact ⟨SevenMixed.Line.base _ _, SevenMixed.Line.base _ _, le_rfl⟩
  · have jf : j ≠ f := fun h' => h (h' ▸ fF)
    exact ⟨(G.foll j hj).1, by rw [(G.foll j hj).2 jf]; exact (G.foll j hj).1⟩

/-- **The states taken out**, a condition on the state at `u`: both leaders are at rest, no follower is pending upwards, some follower is pending downwards, and some half has two followers of the second colour at rest. -/
structure FlatCalledAim (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (Z : ℝ) (u : ℕ) : Prop where
  still : tgt r α c u l = plc r α c u l ∧ tgt r α c u l' = plc r α c u l'
  top : ∀ j, Fo r α c j → (tgt r α c u j).2 ≤ Z
  some : ∃ g, Fo r α c g ∧ (tgt r α c u g).2 < Z
  pair : FlatCalledPair r α c Z u

/-- **Only `f` is pending, downwards, and both leaders are at rest** (item (1), and item (3): on or off their bases): such a `FlatRankLeft` state is taken out. -/
theorem flatCalled_only (D : Duo r α c e b b' l l') (h : FlatRankLeft r α c e b b' l l' F H f u) (rest : ∀ j, j ≠ f → tgt r α c u j = plc r α c u j) (aim : (tgt r α c u f).2 < H - 5 / 2) :
    FlatCalledAim r α c l l' (H - 5 / 2) u := by
  have L := h.still.still.low
  obtain ⟨fF, f1⟩ : f ∈ F ∧ Fo r α c f := by
    obtain ⟨M, S | S⟩ := L.slid
    · exact ⟨S.fF, D.inner 0 S.ff⟩
    · exact ⟨S.fF, D.inner 0 S.ff⟩
  have few := L.crew.few
  have on : ∀ j, Fo r α c j → (plc r α c u j).2 = H - 5 / 2 := fun j hj => L.line.1 j (D.inner u hj)
  refine ⟨⟨rest l (flatDeep_ne D f1).1.symm, rest l' (flatDeep_ne D f1).2.symm⟩, fun j hj => ?_, ⟨f, f1, aim⟩, flatCalled_pair D L.crew subset_rfl (by omega) fun j hj hF => ?_⟩
  · by_cases jf : j = f
    · rw [jf]; exact aim.le
    · rw [rest j jf, on j hj]
  · have jf : j ≠ f := fun h => hF (h ▸ fF)
    exact ⟨on j hj, by rw [rest j jf]; exact on j hj⟩

/-- **What is left of `FlatRankLeft`**, a condition on the state at `u` alone: the same state, and not one of those taken out here. -/
structure FlatCalledLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) (H : ℝ) (f : Fin w.1.n) (u : ℕ) : Prop where
  rank : FlatRankLeft r α c e b b' l l' F H f u
  not : ¬ FlatCalledAim r α c l l' (H - 5 / 2) u

/-- **The rest of item (5)**: in a state that is left, with both leaders at rest, no follower pending upwards and some follower pending downwards, the robots of `F` and the followers that do not rest on the line are more than `n - 5`. -/
theorem FlatCalledLeft.many (h : FlatCalledLeft r α c e b b' l l' F H f u) (D : Duo r α c e b b' l l') (still : tgt r α c u l = plc r α c u l ∧ tgt r α c u l' = plc r α c u l')
    (top : ∀ j, Fo r α c j → (tgt r α c u j).2 ≤ H - 5 / 2) (some : ∃ g, Fo r α c g ∧ (tgt r α c u g).2 < H - 5 / 2) :
    w.1.n < (F ∪ Finset.univ.filter fun j => Fo r α c j ∧ (tgt r α c u j).2 ≠ H - 5 / 2).card + 5 := by
  by_contra hno
  have L := h.rank.still.still.low
  refine h.not ⟨still, top, some, flatCalled_pair D L.crew Finset.subset_union_left (not_lt.1 hno) fun j hj hG => ⟨L.line.1 j (D.inner u hj), ?_⟩⟩
  by_contra h'
  exact hG (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, h'⟩))

/-- **What is taken out of `FlatRankLeft`** is over in time, or comes to a `FlatCalledServed` state. -/
theorem flatCalled_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (flatCalledEpochs w.1.n N) u T) (h : FlatRankLeft r α c e b b' l l' F H f u) (A : FlatCalledAim r α c l l' (H - 5 / 2) u) :
    ∃ σ k, (u < σ ∧ σ ≤ T) ∧ FlatCalledServed r α c b b' l l' k (H - 5 / 2) σ := by
  have D := O.duo
  have L := h.still.still.low
  obtain ⟨g, g1, g2⟩ := A.some
  refine flatCalled_served O n8 L.crew hB hN hE (f := g) ⟨fun j hj => ⟨L.line.1 j (D.inner u hj), by linarith [(L.band j hj).1], A.top j hj⟩, ⟨g1, g2⟩, ?_, ?_, A.pair⟩
  · unfold FlatCalledHome; rw [A.still.1]; exact ⟨L.line.2.1, L.line.2.1, le_rfl⟩
  · unfold FlatCalledHome; rw [A.still.2]; exact ⟨L.line.2.2, L.line.2.2, le_rfl⟩

/-- **A `Strayed` state at a `HalfAway`**, even `n ≥ 8`, two colours: over in time, or one of two conditions on one later state: `FlatCalledLeft`, contained in `FlatRankLeft`, or `FlatCalledServed`. -/
theorem over_or_flatCalledLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (A : HalfAway r α c b b' l l' H s) (L : Strayed r α c e b b' l l' F H s) (hE : r.EpochsBetween (flatRankEpochs J N + flatCalledEpochs w.1.n N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ (∃ u f, s ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c s g) ∧ FlatCalledLeft r α c e b b' l l' F H f u) ∨
      ∃ σ k, s ≤ σ ∧ σ ≤ T ∧ FlatCalledServed r α c b b' l l' k (H - 5 / 2) σ := by
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have l2 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u h h' => hO ⟨u, h, h'⟩⟩
  obtain ⟨u, f, h1, h2, h3, h4, h5⟩ := (over_or_flatRankLeft D hκ hF hB hN hJ A L hE₁).resolve_left fun ⟨u, h1, h2⟩ => hO ⟨u, h1.trans l2, h2⟩
  by_cases h : FlatCalledAim r α c l l' (H - 5 / 2) u
  · obtain ⟨σ, k, ⟨a1, a2⟩, a3⟩ := flatCalled_left O n8 hB hN (epochs_earlier h2 hE₂) h5 h
    exact .inr (.inr ⟨σ, k, by omega, a2, a3⟩)
  · exact .inr (.inl ⟨u, f, h1, h2.trans l2, h3, h4, h5, h⟩)

end time

end SevenLastHomeOutFlatCalled

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
