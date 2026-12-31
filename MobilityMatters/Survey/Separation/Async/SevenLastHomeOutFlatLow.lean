module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFlatPending

@[expose] public section

/-!
# Even teams, case B with both leaders home: a home line on which a leader has an old target is over in time

Hub task 8088, after 8069 (`SevenLastHomeOutFlatPending.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `FlatLow`: items (1) and (2) of the brief are cut to a smaller condition on one state, neither is done in full; item (3) is not touched; there is no counterexample.

**The question.**  At a `Homeline` all followers are level at `Z = H - 5/2` and both leaders are on the home line to this height.  A follower or a leader is *pending* if it is not at its target.  8069 left `FlatLow`: more than `n - 7` followers are pending, or one has its target below `Z` while the leader of its
half is at its own target.  The other leader was not used there.

## Results

1. **A pending leader ends the start** (`flatLowLoose_settled`): the start is over in time if some leader is pending, two followers of **its** half are at rest and three followers of the second colour are at rest (`FlatLowLoose`).  Nothing is asked of the other leader, of the side of the targets, or of the number of
   pending followers.  By `flatLowLoose_of` this holds if at most one follower of the half of this leader, and at most one follower of the second colour, are pending.
2. **The smaller residual** (`over_or_flatLowStill`): from a `Strayed` state the start is over in time or reaches a `FlatLowStill` state: a condition on one state, `FlatLow` without `FlatLowLoose` for either leader.  It is contained in `FlatLow` (the field `low`), and what it takes out is over in time (`flatLow_still`).
3. **What is left of the natural case** (`FlatLowStill.natural`): if only `f` is pending, its target is below `Z` and **both** leaders are at their targets.  In 8069 this was known only for the leader of the half of `f`.
4. **What is left if a leader is pending** (`FlatLowStill.crowd`, and `FlatLowStill.symm` for the other leader): two followers of its half, or two followers of the second colour, are pending.
5. `over_or_flatLowStillRest` and `over_or_homeFlatLowStillRest` put `FlatLowStill` into the residuals `FlatLowRest` and `HomeFlatLowRest` of 8069.  As there, `FlatLowStillRest` is not a condition on the state at `t` alone: it asks for a later state, up to `T`, that is `FlatLowStill`.

## Why

Let `l'` be the pending leader.  Its target is below the home line, and it cannot look before it has moved.
* **Before it moves** it stands on the home line.  If it is at its end `(b', Z)`, a service can only be read on the level `Z` (`flatLow_level`), so no follower of its half is called and the followers at rest there stay.  In the other half a follower can be called, also for a wrong rank.  But a called follower sees all
  others of this half that are closer to the base on their rows (`flatLow_call`).  So of the second colour at most one follower is under way at any time, and besides each robot one is on `Z` or on its row (`FlatLowDrift.spare`): nobody reads a final phase.
* **It moves within one epoch**, and is then below the home line for good.  Two followers of its half are still on `Z`, so nobody reads a service, a final phase or a homecoming; `l'` never has a good view again, and this ends the start (`dark_over`, 7857).

## Status

*Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, `Duo`, Frame and not over up to `T`; with *`ht`*, `t ≤ T`.  *Two*: `hκ`, exactly two colours.  *Frame*: `hF`.  *Low*: `hB`.  *Sizes*: `hN`, `hJ`.  *Epochs*: `hE`, from the state to `T`.
*Eight*: `n8`, `n ≥ 8`.  *Team*: `h` or `tm`.  *Crew*: `C : FlatCrew` for `F`, a condition on the start (exactly two colours, `|F| + 6 ≤ n`, all followers outside `F` of the second colour, followers of both colours and in both halves besides each robot).
*Shown*: `hc`, the colours shown are colours of the team; *True*: `ht`, those of all followers but the robot `i` that looks are right.

| Statement | Hypotheses | Status |
|---|---|---|
| **`flatLowLoose_settled`** | Open, Crew, Low, Sizes, Epochs (`halfWrongEpochs`); `L : Homeline` at `u`; `P'`: the leader `l'` is `FlatPosed` at `u`; `band`: every target of a follower is more than `Z - 1/2` and at most `Z + 1/2`; `A : FlatLowLoose` for `l'` at `u` | PROVED: contradiction with Open, so over by `T` |
| **`over_or_flatLowStill`** | Duo, Two, Frame, Low, Sizes, Epochs (`flatLowEpochs`); `A : HalfAway` at `s`; `L : Strayed` for `F` at `s` | PROVED: over by `T`, or `FlatLowStill` at some `u` from `s` to `T`, where all robots of `F` but `f` have their old targets |
| `flatLow_still` | Open, Low, Sizes, Epochs (`halfWrongEpochs`); `h : FlatLow` at `u` | PROVED: `FlatLowStill` at `u` |
| **`FlatLowStill.natural`** | `FlatLowStill` at `u`, Duo, Eight; `only`: every follower but `f` is at its target | PROVED: the target of `f` is below `Z`, and both leaders are at their targets |
| `FlatLowStill.crowd` | `FlatLowStill` at `u`, Duo, Eight; `ne`: the leader `l` is pending | PROVED: two pending followers in its half, or two of the second colour |
| `flatLowLoose_of` | Duo, Eight, Crew; `hβ`: `β` is a base; `ne`: the robot `p` is pending; `half`, `second`: at most one pending follower in the half of `β`, and at most one of the second colour | PROVED: `FlatLowLoose` |
| `over_or_flatLowStillRest` | Duo, Two, Frame, Low, Sizes, Epochs (`flatLowEpochs`); `h : HalfWrong` at `t` | PROVED: over by `T`, or `FlatLowStillRest` at `t` up to `T` |
| `over_or_homeFlatLowStillRest` | Duo, Eight, Two, Frame, Low, Sizes; `K : RestRooted` at `s`; `st : s ≤ t`; `first`: no last step from `s` on before `t`; `St : LastStep` at `t`; `home`, `home'`: both leaders on their base columns; `off`: the target of one of them is off its base column; `hE₁`, `hE₂`, `hE₃` (epochs from `t` to `T₁`, `T`, `T'`) | PROVED: over by `T'`, or `HomeFlatLowStillRest` for one of the leaders |
| `FlatLowStillStep.flatLowStep`; `HomeFlatLowStillRest.homeFlatLowRest` | the smaller residual | PROVED: containment |
| `FlatLowDrift.ends` | `G : FlatLowDrift` at `u`, Open, Crew, Low, Sizes, Epochs (`halfWrongEpochs`) | PROVED: contradiction with Open |
| `FlatLowDrift.next` | `FlatLowDrift` at `t`, Open, `ht`, Crew | PROVED, one event: `FlatLowDrift`; the robots of `K` keep their places; a leader `l'` below the home line stays below |
| `FlatLowDrift.look` | `FlatLowDrift` at `t`, Open, `ht`, Crew; `hi`: `i` looks; `fi`: it is a follower | PROVED, one look: it stays, or it is called downwards in the half of `b` and the others there that are not further from the base are on their rows |
| `FlatLowDrift.no_home`, `FlatLowDrift.blind`, `FlatLowDrift.no_service` | `FlatLowDrift` at `t`, Duo; `L`: `l'` is below the home line; for `blind` also Crew; for `no_service` also Team, Shown, True and `z`: `l'` is not outside | PROVED, one state: no homecoming; no good view of `l'`; no service |
| `FlatLowDrift.no_pat` | `FlatLowDrift` at `t`, Duo, Crew; `hU`: all followers but `i` are in `U` | PROVED, one view: no final phase |
| `FlatLowDrift.spare`, `FlatLowDrift.mate` | `FlatLowDrift` at `t` | PROVED, one state |
| `flatLow_call` | Team, Shown, True; `ho`: `n` even; `b0`: `b ≠ 0`; `hp`: `p` leads `b`; `fi`, `oi`: `i` is a follower of the half of `b`; `q1`, `q2`, `hs`: `p` is at the signal point of `i` for the rank `q` under `Ξ`; `good`: the others of this half are on `Ξ` or on their rows under `Ξ`; `ji`, `fj`, `oj`: one of them is `j`; `hI`: a service is read | PROVED, one view |
| `flatLow_level` | Team, Shown; `hp`: `p` leads `β`; `o`: it is on its base column; `hI`: a service is read | PROVED, one view: the level is the height of `p` |
| `flatLow_pat` | Two; `P`: a pattern of a final phase for the followers `V`; `vk`, `fk`, `zk`: one of them on `Z`; `va`, `fa`, `ra`, `za`: one of the first colour at most at `Z + 1/2`; `vd`, `fd`, `rd`, `zd`: one of the second colour on `Z` or on its row | PROVED, one view: contradiction |
| `flatLow_three` | Duo, Eight; `hβ`: `β` is a base | PROVED: three followers or more in the half |
| `flatLow_rest`; `FlatLowStill.symm` | `one`: at most one pending follower with the property `P`; `FlatLowStill` | PROVED: helpers |
| `FlatLowDrift`, `FlatLowLoose`, `FlatLowStill`, `FlatLowStillRest`, `FlatLowStillStep`, `HomeFlatLowStillRest`, `flatLowEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.

**Not covered here**, neither proved nor refuted:

* **The rest of item (1)**: only `f` is pending, its target is below `Z`, and **both** leaders are at their targets.  By hand an endless run looks unlikely when some follower is more than `3/4` below the leaders: a bad look then moves a leader sideways, only onto steeper rays.  This is no proof.
  Two parts were not worked out even by hand: a leader that goes straight down and is stopped at the signal point of `f` for the wrong rank, and the last signals while a leader still has an old target.
* **The rest of item (2)**: more than `n - 7` pending followers (two or more for `n = 8`), or one with its target below `Z` whose leader is at its target next to other pending followers, **if** both leaders are at their targets, or beside each pending leader fewer than two followers of its half or fewer than three of
  the second colour are at rest.
* **Item (3)**: a `Homeline` with all followers at rest and a leader that is not `FlatPosed`.
* **Whether `FlatLow` or `FlatLowStill` occurs in an admitted run, and whether `FlatLowStill` is strictly smaller there**: no run is given; only the containment is proved, and that the difference is over in time.
* **All that 8069 and 8048 list as open outside `FlatLow`**, taken over: more than `n - 6` wrong targets; a wrong target of a follower that is not on its own row; another depth (a target above the place, less than `1/2` below it, or `3/2` or more below it); a leader of its half with its colour; the leader `l` with
  a wrong target; which of these cases and which `Strayed` states occur; whether any of it occurs after a first last step of case B (7932); three or more colours; `HalfStuck`, the other alternative of `FlatLowStillStep`; and what 7940, 7962, 7988, 8011, 8032 and the files before them list.  So the correctness
  of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutFlatLow

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastBadInside (Shown gate svc_foll)
open SevenLastAloneAfter (Dark darkEpochs dark_over snd_shown)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_inj)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutFoll (AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (fullEpochs)
open SevenLastHomeOutHalf (halfEpochs steepMoves)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutHalfAway
open SevenLastHomeOutHalfWrong
open SevenLastHomeOutHalfWrongEight
open SevenLastHomeOutEightFlat
open SevenLastHomeOutFlatRest
open SevenLastHomeOutFlatDeep
open SevenLastHomeOutFlatPending

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Z Ξ v X β : ℝ} {a d i j k p : Fin n}
  {c : Fin n → Fin m} {V : Fin n → Prop}

/-- **No final phase is read** if of the followers `V` one, `k`, is on `Z`, one of the first colour is at most `1/2` above `Z`, and one of the second colour is on `Z` or on its row under `Z`. -/
theorem flatLow_pat (hκ : (palette col).card = 2) (P : Pat col x V c X) (vk : V k) (fk : Foll n (x k).1) (zk : (x k).2 = Z) (va : V a) (fa : Foll n (x a).1) (ra : (rk (palette col) (col a) : ℝ) = 1)
    (za : (x a).2 ≤ Z + 1 / 2) (vd : V d) (fd : Foll n (x d).1) (rd : (rk (palette col) (col d) : ℝ) = 2) (zd : (x d).2 = Z ∨ (x d).2 = Z - 5 / 2) : False := by
  have h1 := abs_le.1 (P.near k vk fk)
  have h2 := abs_le.1 (P.near a va fa)
  have h3 := abs_le.1 (P.near d vd fd)
  have o := P.one k a vk va fk fa
  unfold gap at h1 h2 h3 o
  rw [row_val] at h1 h2 h3
  rw [row_val, row_val] at o
  rw [ra] at h2 o
  rw [rd] at h3
  rcases two_ranks hκ (mem_palette col k) with q | q
  · rw [q] at h1
    rcases zd with zd | zd <;> linarith [h1.1, h1.2, h3.1, h3.2]
  · rw [q] at h1 o
    have e1 := o (fun h => by linarith [h1.1, h1.2, h2.1, h2.2]) (fun h => by linarith [h1.1, h1.2, h2.1, h2.2])
    rw [e1, ra] at q; norm_num at q

/-- **A leader on its base column shows the level of a service.** -/
theorem flatLow_level (h : Team x col e) (hc : ∀ j, Foll n (x j).1 → c j ∈ palette col) (hp : Leads x β p) (o : (x p).1 = β) (hI : InService n (palette col) (Shown x c v) X) : X + v = (x p).2 := by
  rcases hI.2.2 β hp.1 _ (Shown.mem p) hp.2 with h1 | ⟨q', hq, hf, hw, ⟨s, s0, s1, h1, h2⟩, -⟩
  · have h1 : (x p).2 - v = X := congrArg Prod.snd h1
    linarith
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    have hf : Foll n (x j).1 := hf
    obtain ⟨σ, a, d, hσ, ha, hd, -, -, he⟩ := sig_form hp.1 (h.onCol hf) hw hf (rk_pos (hc j hf)) (rk_le (palette col) (c j))
    have h1 : (x p).1 - β = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).1 - β) := h1
    have h2 : (x p).2 - v - X = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).2 - X) := h2
    rw [he X] at h1 h2
    simp only at h1 h2
    have : s = 0 := by
      rw [o, sub_self] at h1
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · rcases hσ with rfl | rfl <;> linarith
    rw [this] at h2; linarith

/-- **What a call tells in a service view.**  The follower `i` looks, reads a service under `Y = X + v`, and its leader stands at the signal point of `i` under `Ξ` for some rank `q`; the other followers of this half, at least one, are on `Ξ` or on their rows under `Ξ`.
Then `Ξ = Y`, and every other follower of the half that is not further from the base than `i` is on its row under `Y`. -/
theorem flatLow_call (h : Team x col e) (ho : ¬ Odd n) (hc : ∀ j, c j ∈ palette col) (ht : ∀ j, j ≠ i → Foll n (x j).1 → c j = col j) (b0 : b ≠ 0) (hp : Leads x b p)
    (fi : Foll n (x i).1) (oi : Own b (x i).1) {q : ℕ} (q1 : 1 ≤ q) (q2 : q ≤ (palette col).card) (hs : x p = sig n (palette col).card b Ξ (x i).1 q)
    (good : ∀ g, Foll n (x g).1 → Own b (x g).1 → g ≠ i → (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g) (ji : j ≠ i) (fj : Foll n (x j).1) (oj : Own b (x j).1)
    (hI : InService n (palette col) (Shown x c v) X) :
    Ξ = X + v ∧ ∀ g, Foll n (x g).1 → Own b (x g).1 → g ≠ i → |(x g).1 - b| ≤ |(x i).1 - b| → (x g).2 = rowOf col (X + v) g := by
  obtain ⟨σ, a, d, hσ, a0, d0, had, -, he⟩ := sig_form hp.1 (h.onCol fi) oi fi q1 q2
  have hs' := hs
  rw [he Ξ] at hs'
  have p1 : (x p).1 = b + σ * a := by rw [hs']
  have p2 : (x p).2 = Ξ - d := by rw [hs']
  have d3 : d ≤ 1 / 3 := by nlinarith
  have R := hI.2.2 b hp.1 _ (Shown.mem p) hp.2
  have r1 : X - 1 / 3 ≤ (x p).2 - v := SevenLastBadInside.reach_ge R
  have r2 : (x p).2 - v ≤ X := reach_le h hc hp.1 R
  have e1 : Ξ = X + v := by
    have g1 := good j fj oj ji
    have l1 := rowOf_le col Ξ j
    have l2 := rowOf_le col (X + v) j
    rcases svc_foll (ht j ji fj) fj hI with h1 | h1 | ⟨β, p', hp', op', h1, -⟩
    · rcases g1 with g1 | g1
      · exact g1.symm.trans h1
      · exfalso; rw [h1] at g1; linarith
    · rcases g1 with g1 | g1
      · exfalso; rw [h1] at g1; linarith
      · have g2 := g1.symm.trans h1
        rw [row_val, row_val] at g2; linarith
    · exfalso
      obtain rfl := own_unique hp'.1 hp.1 (h.onCol fj) op' oj
      obtain rfl := h.lead_one hp' hp
      exact ji (h.foll_inj fj fi (SevenLowWide.sig_tells hp.1 (h.onCol fj) oj fj (rk_pos (mem_palette col j)) (rk_le _ _) (h.onCol fi) oi fi q1 q2 (congrArg Prod.fst (h1.symm.trans hs))).1)
  refine ⟨e1, fun g fg og gi hg => ?_⟩
  rcases R with h1 | ⟨q', hq, hf, hw, ⟨s, s0, s1, h1, h2⟩, near⟩
  · exfalso
    have h1 : (x p).1 = b := congrArg Prod.fst h1
    rcases hσ with rfl | rfl <;> linarith
  obtain ⟨k, rfl⟩ := Shown.ex hq
  have hf : Foll n (x k).1 := hf
  have hw : Own b (x k).1 := hw
  obtain ⟨σ', a', d', hσ', a0', d0', had', -, he'⟩ := sig_form hp.1 (h.onCol hf) hw hf (rk_pos (hc k)) (rk_le (palette col) (c k))
  have h1 : (x p).1 - b = s * ((sig n (palette col).card b X (x k).1 (rk (palette col) (c k))).1 - b) := h1
  have h2 : (x p).2 - v - X = s * ((sig n (palette col).card b X (x k).1 (rk (palette col) (c k))).2 - X) := h2
  rw [he' X] at h1 h2
  simp only at h1 h2
  have h3 : σ * a = s * (σ' * a') := by linarith
  have h4 : d = s * d' := by linarith
  have h5 : a ^ 2 = s ^ 2 * a' ^ 2 := by
    have : (σ * a) ^ 2 = (s * (σ' * a')) ^ 2 := by rw [h3]
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> linarith
  have h6 : s ^ 2 = 1 := by
    have : a ^ 2 + d ^ 2 = s ^ 2 * (a' ^ 2 + d' ^ 2) := by rw [h5, h4]; ring
    rw [had, had'] at this; linarith
  have h7 : s = 1 := by nlinarith
  have ki : (x k).1 = (x i).1 := by
    refine (SevenLowWide.sig_tells (Ξ := X) (Ξ' := Ξ) hp.1 (h.onCol hf) hw hf (rk_pos (hc k)) (rk_le _ _) (h.onCol fi) oi fi q1 q2 ?_).1
    rw [he' X, he Ξ]
    show b + σ' * a' = b + σ * a
    rw [h3, h7]; ring
  have lt : |(x g).1 - b| < |(x k).1 - b| := by
    rw [ki]
    exact lt_of_le_of_ne hg fun h' => gi (h.foll_inj fg fi (dist_one ho hp.1 (h.onCol fg) (h.onCol fi) h'))
  have h8 : (x g).2 - v = X - ((rk (palette col) (c g) : ℝ) + 1 / 2) := near _ (Shown.mem g) fg og lt
  rw [ht g gi fg] at h8
  rw [row_val]; linarith

end static

/-! ## 2. A leader with a target below the home line, and two followers of its half at rest on `Z` -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p : Fin w.1.n}
  {s t u T T' T₁ N J : ℕ} {H B Z : ℝ} {F K V : Finset (Fin w.1.n)}

/-- **The state while the leader `l'` has a target below the home line**, before and after its first move.  Two followers `K` or more of its half rest on `Z`.  Three followers `V` or more of the second colour are on `Z` or on their rows under `Z`, or on their way down between them; one of `V` that is
not at rest on `Z` nor on its row is in the half of `b`, and all others of `V` in this half that are not further from the base are on their rows.  All followers and their targets are from `3` below to `1/2` above `Z`.  Nothing is said of `l`. -/
structure FlatLowDrift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l' : Fin w.1.n) (Z : ℝ) (K V : Finset (Fin w.1.n)) (t : ℕ) : Prop where
  two : 2 ≤ K.card
  pair : ∀ k ∈ K, Fo r α c k ∧ Own b' (plc r α c 0 k).1 ∧ (plc r α c t k).2 = Z ∧ tgt r α c t k = plc r α c t k
  three : 3 ≤ V.card
  deep : ∀ j ∈ V, Fo r α c j ∧ (rk (palette w.1.col) (w.1.col j) : ℝ) = 2 ∧ Z - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ Z
  turn : ∀ j ∈ V, ((plc r α c t j).2 = Z ∧ tgt r α c t j = plc r α c t j) ∨ (plc r α c t j).2 = Z - 5 / 2 ∨
    (Own b (plc r α c 0 j).1 ∧ ∀ g ∈ V, g ≠ j → Own b (plc r α c 0 g).1 → |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 j).1 - b| → (plc r α c t g).2 = Z - 5 / 2)
  band : ∀ j, Fo r α c j → (Z - 3 ≤ (plc r α c t j).2 ∧ Z - 3 ≤ (tgt r α c t j).2) ∧ (plc r α c t j).2 ≤ Z + 1 / 2 ∧ (tgt r α c t j).2 ≤ Z + 1 / 2
  lead : FlatBelow b' Z (tgt r α c t l') ∧ (SevenMixed.Line b' Z (plc r α c t l') ∨ FlatBelow b' Z (plc r α c t l'))

/-- Besides any robot some follower of the second colour is on `Z` or on its row. -/
theorem FlatLowDrift.spare (G : FlatLowDrift r α c b b' l' Z K V t) (i : Fin w.1.n) : ∃ d ∈ V, d ≠ i ∧ ((plc r α c t d).2 = Z ∨ (plc r α c t d).2 = Z - 5 / 2) := by
  have h1 : 1 < (V.erase i).card := by have := Finset.pred_card_le_card_erase (s := V) (a := i); have := G.three; omega
  obtain ⟨d, hd, d', hd', ne⟩ := Finset.one_lt_card.1 h1
  obtain ⟨di, dV⟩ := Finset.mem_erase.1 hd
  obtain ⟨di', dV'⟩ := Finset.mem_erase.1 hd'
  rcases G.turn d dV with h | h | ⟨o, h⟩
  · exact ⟨d, dV, di, .inl h.1⟩
  · exact ⟨d, dV, di, .inr h⟩
  rcases G.turn d' dV' with h' | h' | ⟨o', h'⟩
  · exact ⟨d', dV', di', .inl h'.1⟩
  · exact ⟨d', dV', di', .inr h'⟩
  rcases le_total |(plc r α c 0 d).1 - b| |(plc r α c 0 d').1 - b| with le | le
  · exact ⟨d, dV, di, .inr (h' d dV ne o le)⟩
  · exact ⟨d', dV', di', .inr (h d' dV' ne.symm o' le)⟩

theorem FlatLowDrift.mate (G : FlatLowDrift r α c b b' l' Z K V t) (i : Fin w.1.n) : ∃ k ∈ K, k ≠ i :=
  Finset.exists_mem_ne (by have := G.two; omega) i

/-- **No final phase is read by the robot `i`.** -/
theorem FlatLowDrift.no_pat (G : FlatLowDrift r α c b b' l' Z K V t) (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) {d : Fin w.1.n → Fin w.1.m} {X : ℝ} {U : Fin w.1.n → Prop}
    (hU : ∀ j, j ≠ i → Foll w.1.n (plc r α c t j).1 → U j) : ¬ Pat w.1.col (plc r α c t) U d X := fun P => by
  obtain ⟨k, hk, ki⟩ := G.mate i
  obtain ⟨a, ai, a1, a2⟩ := C.one i
  obtain ⟨q, hq, qi, q2⟩ := G.spare i
  have fk := (D.inner t (G.pair k hk).1).foll
  have fa := (D.inner t a1).foll
  have fq := (D.inner t (G.deep q hq).1).foll
  exact flatLow_pat C.card P (hU k ki fk) fk (G.pair k hk).2.2.1 (hU a ai fa) fa a2 (G.band a a1).2.1 (hU q qi fq) fq (G.deep q hq).2.1 q2

/-- **After the leader has left the home line** there is no homecoming. -/
theorem FlatLowDrift.no_home (G : FlatLowDrift r α c b b' l' Z K V t) (D : Duo r α c e b b' l l') (L : FlatBelow b' Z (plc r α c t l')) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, h1, h2, -⟩
  obtain ⟨k, hk, -⟩ := G.mate l'
  obtain rfl : Z = X := (G.pair k hk).2.2.1.symm.trans (h1 k (D.inner t (G.pair k hk).1))
  exact flatDeep_line (h2 b' l' (D.lead' t)) L

/-- **After the leader has left the home line** nobody reads a service. -/
theorem FlatLowDrift.no_service (G : FlatLowDrift r α c b b' l' Z K V t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (L : FlatBelow b' Z (plc r α c t l'))
    (z : offs b' (plc r α c t l').1 ≤ 0) {d : Fin w.1.n → Fin w.1.m} {v X : ℝ} (hc : ∀ j, Foll w.1.n (plc r α c t j).1 → d j ∈ palette w.1.col)
    (ht : ∀ j, j ≠ i → Foll w.1.n (plc r α c t j).1 → d j = w.1.col j) : ¬ InService w.1.n (palette w.1.col) (Shown (plc r α c t) d v) X := by
  obtain ⟨k, hk, ki⟩ := G.mate i
  have fk := (D.inner t (G.pair k hk).1).foll
  exact flatDeep_service tm hc (D.lead' t) D.b0' (le_antisymm z L.1.1) L fk (ht k ki fk) (G.pair k hk).2.2.1

/-- **After the leader has left the home line** it has no good view. -/
theorem FlatLowDrift.blind (G : FlatLowDrift r α c b b' l' Z K V t) (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) (L : FlatBelow b' Z (plc r α c t l')) : ¬ Snd w.1.col (plc r α c t) l' := by
  intro hS
  have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l' hS
  have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l' hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨d, hd, X, hX⟩ := snd_shown hS
  have hd' : ∀ j, Foll w.1.n (plc r α c t j).1 → d j = w.1.col j := fun j hj => hd j fun e' => tm.not_foll (D.lead' t) (e' ▸ hj)
  rcases hX with hI | hF
  · exact G.no_service D tm L z' (i := l') (v := 0) (X := X) (fun j hj => by rw [hd' j hj]; exact mem_palette _ _) (fun j _ hj => hd' j hj) hI
  · exact G.no_pat D C (i := l') (fun _ h _ => h) (pat_of_final (V := (· ≠ l')) hF fun j hj => hd j hj)

/-- **One look of a follower `i`**: it stays, or it is in the half of `b`, not above `Z`, its new target is from its place down to `Z - 5/2`, and the other followers of this half that are not further from the base are on their rows. -/
theorem FlatLowDrift.look (G : FlatLowDrift r α c b b' l' Z K V t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) (hi : r.Looks t i) (fi : Fo r α c i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ (Own b (plc r α c 0 i).1 ∧ (plc r α c t i).2 ≤ Z ∧ Z - 5 / 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧
      ∀ g, Fo r α c g → g ≠ i → Own b (plc r α c 0 g).1 → |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 i).1 - b| → (plc r α c t g).2 = rowOf w.1.col Z g) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hi
  have ii := D.inner t fi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  by_cases hH : ∃ X, HomeX (plc r α c t) X
  · obtain ⟨X, hX⟩ := hH
    exact .inl (flatDeep_stay ii hT hX)
  have oz : 0 ≤ offs b' (plc r α c t l').1 := G.lead.2.elim (fun h => h.1.1) fun h => h.1.1
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH ii.foll hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, hs, good, h1, h2, h3⟩
  · exact .inl h
  · rcases look_pat tm D.even ii.foll hT home with h | ⟨a, X, -, P, -⟩
    · exact .inl h
    · exact (G.no_pat D C (i := i) (fun _ h _ => h) P).elim
  obtain ⟨β0, pl⟩ : β = b ∧ p = l := (D.third hp).resolve_right fun ⟨h4, h5⟩ => by
    subst h4 h5
    exact absurd (sig_inside D.b0' hp.1 tm ii.foll o q1 q2 hs).1 (not_lt.2 oz)
  subst β0 pl
  rcases gate tm (O.no_wait ht) hH ii.foll hT with h | ⟨d, hc, hd, X, hI | hF⟩
  · exact .inl h
  swap
  · exact (G.no_pat D C (i := i) (fun _ h h' => ⟨h, h'⟩) (pat_of_final (V := fun j => j ≠ i ∧ Foll w.1.n (plc r α c t j).1) hF fun j hj => hd j hj.1 hj.2)).elim
  rcases G.lead.2 with L | L
  swap
  · exact absurd hI (G.no_service D tm L z' (fun j _ => hc j) hd)
  have at' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' oz).trans (offs_base D.b0').symm)
  have lev := flatLow_level tm (fun j _ => hc j) (D.lead' t) at' hI
  rw [flatDeep_end D.b0' L at'] at lev
  have lev : X + (plc r α c t i).2 = Z := lev
  obtain ⟨j, ji, j1, j2⟩ := C.half i
  obtain ⟨e1, near⟩ := flatLow_call tm D.even hc hd D.b0 hp ii.foll o q1 q2 hs good ji (D.inner t j1).foll (by rw [D.column t j1]; exact j2) hI
  rw [lev] at e1 near
  subst e1
  refine .inr ⟨by rwa [D.column t fi] at o, h1, ?_, h3, fun g fg gi og hg => ?_⟩
  · have : (q : ℝ) ≤ 2 := by rw [C.card] at q2; exact_mod_cast q2
    unfold row at h2; linarith
  · exact near g (D.inner t fg).foll (by rw [D.column t fg]; exact og) gi (by rw [D.column t fg, D.column t fi]; exact hg)

/-- **One event keeps this state**, the resting followers `K` keep their places, and a leader below the home line stays below. -/
theorem FlatLowDrift.next (G : FlatLowDrift r α c b b' l' Z K V t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) :
    FlatLowDrift r α c b b' l' Z K V (t + 1) ∧ (∀ k ∈ K, plc r α c (t + 1) k = plc r α c t k) ∧ (FlatBelow b' Z (plc r α c t l') → FlatBelow b' Z (plc r α c (t + 1) l')) := by
  have D := O.duo
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, -⟩ := D.look hi
    have keep : ∀ {j}, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun h => tgt_keep D hi h
    have L := fun fi => G.look O ht C hi fi
    refine ⟨⟨G.two, fun k hk => ?_, G.three, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩, fun k _ => by rw [eP], fun h => by rw [eP]; exact h⟩
    · obtain ⟨k1, k2, k3, k4⟩ := G.pair k hk
      rw [eP]
      refine ⟨k1, k2, k3, ?_⟩
      by_cases h : k = i
      · subst h
        refine (L k1).resolve_right fun h => D.ne ?_
        have oc := (D.cells 0)
        exact own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e k, (e k).isLt, Settle.inner_at D.n5 oc k1⟩ h.1 k2
      · rw [keep h]; exact k4
    · obtain ⟨j1, j2, j3, j4, j5⟩ := G.deep j hj
      rw [eP]
      refine ⟨j1, j2, ?_⟩
      by_cases h : j = i
      · subst h
        rw [idle] at j3
        rcases L j1 with h | ⟨-, -, h1, h2, -⟩
        · rw [h]; exact ⟨j3, le_rfl, j5⟩
        · exact ⟨h1, h2, j5⟩
      · rw [keep h]; exact ⟨j3, j4, j5⟩
    · rw [eP]
      by_cases h : j = i
      · subst h
        rcases L (G.deep j hj).1 with h | ⟨h1, -, -, -, h2⟩
        · rcases G.turn j hj with h' | h' | h'
          · exact .inl ⟨h'.1, h⟩
          · exact .inr (.inl h')
          · exact .inr (.inr h')
        · refine .inr (.inr ⟨h1, fun g hg gj og le => ?_⟩)
          obtain ⟨g1, g2, -⟩ := G.deep g hg
          rw [h2 g g1 gj og le, row_val, g2]; ring
      · rw [keep h]; exact G.turn j hj
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := G.band j hj
      rw [eP]
      by_cases h : j = i
      · subst h
        rcases L hj with h | ⟨-, h0, h1, h2, -⟩
        · rw [h]; exact ⟨⟨a1, a1⟩, a3, a3⟩
        · exact ⟨⟨a1, by linarith⟩, a3, by linarith⟩
      · rw [keep h]; exact ⟨⟨a1, a2⟩, a3, a4⟩
    · rw [eP]
      refine ⟨?_, G.lead.2⟩
      by_cases h : l' = i
      · subst h
        have B := G.lead.1
        rw [idle] at B
        obtain ⟨k, hk, -⟩ := G.mate l'
        exact flatDeep_fall O ht hi (G.no_home D B) (G.blind D C B) (G.pair k hk).1 (G.pair k hk).2.2.1 B
      · rw [keep h]; exact G.lead.1
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    have hgt : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [h1 j]; rfl
    have rest : ∀ j, tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j := fun j hj => by rw [h1 j, hj, mix_self]
    have down : ∀ j ∈ V, (plc r α c t j).2 = Z - 5 / 2 → (plc r α c (t + 1) j).2 = Z - 5 / 2 := fun j hj h => by
      obtain ⟨-, -, j3, j4, -⟩ := G.deep j hj
      rw [hgt j, show (tgt r α c t j).2 = (plc r α c t j).2 by linarith, h]; ring
    refine ⟨⟨G.two, fun k hk => ?_, G.three, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩, fun k hk => rest k (G.pair k hk).2.2.2, fun h => ?_⟩
    · obtain ⟨k1, k2, k3, k4⟩ := G.pair k hk
      rw [h2 k, rest k k4]; exact ⟨k1, k2, k3, k4⟩
    · obtain ⟨j1, j2, j3, j4, j5⟩ := G.deep j hj
      rw [h2 j, hgt j]
      exact ⟨j1, j2, j3, mix_ge (hγ j).1 (hγ j).2 j4 le_rfl, SevenLastInside.mix_le (hγ j).1 (hγ j).2 j5 (j4.trans j5)⟩
    · rcases G.turn j hj with ⟨a1, a2⟩ | h | ⟨h, h'⟩
      · left; rw [h2 j, rest j a2]; exact ⟨a1, a2⟩
      · exact .inr (.inl (down j hj h))
      · exact .inr (.inr ⟨h, fun g hg gj og le => down g hg (h' g hg gj og le)⟩)
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := G.band j hj
      rw [h2 j, hgt j]
      exact ⟨⟨mix_ge (hγ j).1 (hγ j).2 a1 a2, a2⟩, SevenLastInside.mix_le (hγ j).1 (hγ j).2 a3 a4, a4⟩
    · rw [h2 l', h1 l']
      refine ⟨G.lead.1, ?_⟩
      rcases G.lead.2 with L | L
      · rcases flatDeep_leave D.b0' L G.lead.1 (hγ l').1 (hγ l').2 with m | m
        · left; rw [m]; exact L
        · exact .inr m
      · exact .inr (flatDeep_mix D.b0' L G.lead.1 (hγ l').1 (hγ l').2)
    · rw [h1 l']; exact flatDeep_mix D.b0' h G.lead.1 (hγ l').1 (hγ l').2

/-- **From such a state the start is over in time.** -/
theorem FlatLowDrift.ends (G : FlatLowDrift r α c b b' l' Z K V u) (O : Opn r α c e b b' l l' T) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T) : False := by
  have D := O.duo
  unfold halfWrongEpochs at hE
  obtain ⟨T₂, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ T₂ := h1
  have h2 := epochs_le E₂
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨k, hk, -⟩ := G.mate l'
  have key : ∀ τ, u ≤ τ → τ ≤ T → FlatLowDrift r α c b b' l' Z K V τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ hτ ih => exact fun h => ((ih (by omega)).next O (by omega) C).1
  have Bv : FlatBelow b' Z (plc r α c v l') := by
    have := (key v v1 (by omega)).lead.1
    rwa [v5, ← v4] at this
  have late : ∀ τ, v ≤ τ → τ ≤ T → FlatBelow b' Z (plc r α c τ l') ∧ plc r α c τ k = plc r α c v k := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨Bv, rfl⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨a1, a2⟩ := ih (by omega)
      obtain ⟨-, b1, b2⟩ := (key τ (by omega) (by omega)).next O (by omega) C
      exact ⟨b2 a1, (b1 k hk).trans a2⟩
  have dk : Dark r α c l' (Z - 3) (plc r α c v k).2 k v T :=
    ⟨fun τ h3 h4 => (key τ (by omega) h4).no_home D (late τ h3 h4).1, fun τ h3 h4 => (key τ (by omega) h4).blind D C (late τ h3 h4).1,
      fun τ h3 h4 i hi => ((key τ (by omega) h4).band i (D.inner 0 hi)).1.1,
      fun τ h3 h4 => ⟨by rw [(late τ h3 h4).2], by rw [((key τ (by omega) h4).pair k hk).2.2.2, (late τ h3 h4).2]⟩⟩
  obtain ⟨u', hu, h3⟩ := dark_over D O.frame hB hN hJ (G.pair k hk).1 dk (by
    rw [C.card]
    have h5 := Bv.2
    have h7 := (key v v1 (by omega)).lead.1.2
    have h6 := hB.1
    push_cast
    constructor <;> linarith) (epochs_earlier (by omega) E₂)
  exact O.opn u' hu h3

/-! ## 3. A home line on which a leader is not at its target -/

/-- **Enough followers are at rest beside a leader `p` with an old target**, a condition on one state: the leader with base `β` is not at its target, two followers of its half are at their targets, and three followers of the second colour are at their targets. -/
def FlatLowLoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (u : ℕ) : Prop :=
  tgt r α c u p ≠ plc r α c u p ∧ 2 ≤ (Finset.univ.filter fun j => Fo r α c j ∧ Own β (plc r α c 0 j).1 ∧ tgt r α c u j = plc r α c u j).card ∧
    3 ≤ (Finset.univ.filter fun j => Fo r α c j ∧ (rk (palette w.1.col) (w.1.col j) : ℝ) = 2 ∧ tgt r α c u j = plc r α c u j).card

/-- **A `Homeline` with `FlatLowLoose` for the leader `l'`**, which is `FlatPosed`: over in time, wherever the targets of the pending followers are, up to `1/2` from the level. -/
theorem flatLowLoose_settled (O : Opn r α c e b b' l l' T) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T)
    (L : Homeline (plc r α c u) b b' l l' H) (P' : FlatPosed b' (H - 5 / 2) (plc r α c u l') (tgt r α c u l'))
    (band : ∀ j, Fo r α c j → H - 5 / 2 - 1 / 2 < (tgt r α c u j).2 ∧ (tgt r α c u j).2 ≤ H - 5 / 2 + 1 / 2) (A : FlatLowLoose r α c b' l' u) : False := by
  have D := O.duo
  obtain ⟨h1, -, h3⟩ := L
  obtain ⟨ne, a2, a3⟩ := A
  have on : ∀ {j}, Fo r α c j → (plc r α c u j).2 = H - 5 / 2 := fun {j} hj => h1 j (D.inner u hj)
  refine FlatLowDrift.ends (Z := H - 5 / 2) ⟨a2, fun k hk => ?_, a3, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩ O C hB hN hJ hE
  · obtain ⟨-, k1, k2, k3⟩ := Finset.mem_filter.1 hk
    exact ⟨k1, k2, on k1, k3⟩
  · obtain ⟨-, j1, j2, j3⟩ := Finset.mem_filter.1 hj
    rw [j3, on j1]
    exact ⟨j1, j2, by linarith, le_rfl, le_rfl⟩
  · obtain ⟨-, j1, -, j3⟩ := Finset.mem_filter.1 hj
    exact .inl ⟨on j1, j3⟩
  · have := band j hj
    rw [on hj]
    exact ⟨⟨by linarith, by linarith [this.1]⟩, by linarith, this.2⟩
  · refine ⟨(flatDeep_aim D.b0' h3 (P'.resolve_left fun h => ?_)).resolve_left ne, .inl h3⟩
    linarith [h.1, h3.1.2, h3.2]

/-! ## 4. A smaller residual -/

/-- **What is left of `FlatLow`, a condition on the state at `u`**: beside no leader that is not at its target are enough followers at rest. -/
structure FlatLowStill (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) (H : ℝ) (f : Fin w.1.n) (u : ℕ) : Prop where
  low : FlatLow r α c e b b' l l' F H f u
  tight : ¬ FlatLowLoose r α c b l u
  tight' : ¬ FlatLowLoose r α c b' l' u

/-- **What `FlatLowStill` takes out of `FlatLow` is over in time.** -/
theorem flatLow_still (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T) (h : FlatLow r α c e b b' l l' F H f u) : FlatLowStill r α c e b b' l l' F H f u :=
  ⟨h, fun A => flatLowLoose_settled O.symm h.crew.symm hB.symm hN hJ hE h.line.symm h.posed h.band A, fun A => flatLowLoose_settled O h.crew hB hN hJ hE h.line h.posed' h.band A⟩

/-- **Each half has three followers or more**, `n ≥ 8` even. -/
theorem flatLow_three (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) {β : ℝ} (hβ : Base w.1.n β) : 3 ≤ (Finset.univ.filter fun j => Fo r α c j ∧ Own β (plc r α c 0 j).1).card := by
  have col0 : ∀ j, Near (((e j : ℕ) : ℝ) - half w.1.n) (((e j : ℕ) : ℝ) - half w.1.n) := fun j => by unfold Near; rw [sub_self, abs_zero]; norm_num
  have tm : Team (fun j => (((e j : ℕ) : ℝ) - half w.1.n, (0 : ℝ))) w.1.col e := ⟨D.n5, fun j => by
    by_cases h : Base w.1.n (((e j : ℕ) : ℝ) - half w.1.n)
    · exact .inl ⟨h, col0 j⟩
    · exact .inr ⟨h, rfl⟩, D.two, w.2.2.2⟩
  have hc : Settle.Cells (fun j => (((e j : ℕ) : ℝ) - half w.1.n, (0 : ℝ))) e := fun j => by
    by_cases h : Base w.1.n (((e j : ℕ) : ℝ) - half w.1.n)
    · exact .inl ⟨h, wide_of_near (col0 j)⟩
    · exact .inr ⟨h, rfl⟩
  refine (SevenLateSignals.half_three tm D.even n8 hβ).trans (Finset.card_le_card fun j hj => ?_)
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
  obtain ⟨h3, h4, -⟩ := SevenLastInside.of_half D.n5 (D.cells 0) (SevenLastInside.half_of D.n5 hc tm h1 h2)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ j, h3, h4⟩

/-- Of a set of followers with at most one pending, all but one are at their targets. -/
theorem flatLow_rest (P : Fin w.1.n → Prop) (one : (Finset.univ.filter fun j => (Fo r α c j ∧ P j) ∧ tgt r α c u j ≠ plc r α c u j).card ≤ 1) :
    (Finset.univ.filter fun j => Fo r α c j ∧ P j).card ≤ (Finset.univ.filter fun j => Fo r α c j ∧ P j ∧ tgt r α c u j = plc r α c u j).card + 1 := by
  refine (Finset.card_le_card (t := (Finset.univ.filter fun j => Fo r α c j ∧ P j ∧ tgt r α c u j = plc r α c u j) ∪ Finset.univ.filter fun j => (Fo r α c j ∧ P j) ∧ tgt r α c u j ≠ plc r α c u j) fun j hj => ?_).trans
    ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
  by_cases h : tgt r α c u j = plc r α c u j
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, h1, h2, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, ⟨h1, h2⟩, h⟩)

/-- **Enough followers are at rest** beside a leader `p` that is not at its target if at most one follower of its half and at most one of the second colour are pending. -/
theorem flatLowLoose_of (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) {β : ℝ} (hβ : Base w.1.n β) (ne : tgt r α c u p ≠ plc r α c u p)
    (half : (Finset.univ.filter fun j => (Fo r α c j ∧ Own β (plc r α c 0 j).1) ∧ tgt r α c u j ≠ plc r α c u j).card ≤ 1)
    (second : (Finset.univ.filter fun j => (Fo r α c j ∧ (rk (palette w.1.col) (w.1.col j) : ℝ) = 2) ∧ tgt r α c u j ≠ plc r α c u j).card ≤ 1) : FlatLowLoose r α c β p u := by
  have a1 := flatLow_three D n8 hβ
  have a2 := flatLow_rest (fun j => Own β (plc r α c 0 j).1) half
  have a3 := flatLow_rest (fun j => (rk (palette w.1.col) (w.1.col j) : ℝ) = 2) second
  refine ⟨ne, by omega, ?_⟩
  have h1 : (Finset.univ : Finset (Fin w.1.n)) \ ({l, l'} ∪ F) ⊆ Finset.univ.filter fun j => Fo r α c j ∧ (rk (palette w.1.col) (w.1.col j) : ℝ) = 2 := fun j hj => by
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
    have fj : Fo r α c j := by have := flatDeep_kinds D j; tauto
    exact Finset.mem_filter.2 ⟨Finset.mem_univ j, fj, C.out j (by tauto) fj⟩
  have h2 := Finset.card_le_card h1
  have h3 := Finset.le_card_sdiff ({l, l'} ∪ F) (Finset.univ : Finset (Fin w.1.n))
  have h4 := Finset.card_union_le ({l, l'} : Finset (Fin w.1.n)) F
  have h5 : ({l, l'} : Finset (Fin w.1.n)).card ≤ 2 := Finset.card_le_two
  have h6 := C.few
  rw [Finset.card_univ, Fintype.card_fin] at h3
  omega

theorem FlatLowStill.symm (h : FlatLowStill r α c e b b' l l' F H f u) : FlatLowStill r α c e b' b l' l F H f u := ⟨h.low.symm, h.tight', h.tight⟩

/-- **A leader with an old target in the residual**: two followers of its half, or two of the second colour, are pending. -/
theorem FlatLowStill.crowd (h : FlatLowStill r α c e b b' l l' F H f u) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (ne : tgt r α c u l ≠ plc r α c u l) :
    2 ≤ (Finset.univ.filter fun j => (Fo r α c j ∧ Own b (plc r α c 0 j).1) ∧ tgt r α c u j ≠ plc r α c u j).card ∨
      2 ≤ (Finset.univ.filter fun j => (Fo r α c j ∧ (rk (palette w.1.col) (w.1.col j) : ℝ) = 2) ∧ tgt r α c u j ≠ plc r α c u j).card := by
  by_contra hno
  rw [not_or] at hno
  exact h.tight (flatLowLoose_of D n8 h.low.crew (D.lead 0).1 ne (by omega) (by omega))

/-- **What is left of the natural case**, nobody but `f` pending: the target of `f` is below the level, and **both** leaders are at their targets. -/
theorem FlatLowStill.natural (h : FlatLowStill r α c e b b' l l' F H f u) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (only : ∀ j, Fo r α c j → j ≠ f → tgt r α c u j = plc r α c u j) :
    (tgt r α c u f).2 < H - 5 / 2 ∧ tgt r α c u l = plc r α c u l ∧ tgt r α c u l' = plc r α c u l' := by
  have one : ∀ P : Fin w.1.n → Prop, ¬ 2 ≤ (Finset.univ.filter fun j => (Fo r α c j ∧ P j) ∧ tgt r α c u j ≠ plc r α c u j).card := fun P h' => by
    have h2 : (Finset.univ.filter fun j => (Fo r α c j ∧ P j) ∧ tgt r α c u j ≠ plc r α c u j) ⊆ {f} := fun j hj => by
      obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_singleton.2 (by_contra fun ne => a2 (only j a1.1 ne))
    have h3 := Finset.card_le_card h2
    rw [Finset.card_singleton] at h3
    omega
  exact ⟨(h.low.natural D n8 only).1, by_contra fun ne => (h.crowd D n8 ne).elim (one _) (one _), by_contra fun ne => (h.symm.crowd D.symm n8 ne).elim (one _) (one _)⟩

/-- Epochs from a `Strayed` state to the end of the start, or to a `FlatLowStill` state. -/
def flatLowEpochs (J N : ℕ) : ℕ := flatDeepEpochs J N + halfWrongEpochs J N

/-- **A `Strayed` state at a `HalfAway`**, two colours: over in time, or `FlatLowStill` at some later state, at which all robots of `F` but the fallen one `f` still have their old targets. -/
theorem over_or_flatLowStill (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (A : HalfAway r α c b b' l l' H s) (L : Strayed r α c e b b' l l' F H s) (hE : r.EpochsBetween (flatLowEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ u f, s ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c s g) ∧ FlatLowStill r α c e b b' l l' F H f u := by
  unfold flatLowEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have l2 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u h h' => hO ⟨u, h, h'⟩⟩
  obtain ⟨u, f, h1, h2, h3, h4, h5⟩ := (over_or_flatLow D hκ hF hB hN hJ A L hE₁).resolve_left fun ⟨u, h1, h2⟩ => hO ⟨u, h1.trans l2, h2⟩
  exact .inr ⟨u, f, h1, h2.trans l2, h3, h4, flatLow_still O hB hN hJ (epochs_earlier h2 hE₂) h5⟩

/-- **What is left of `FlatLowRest`**: every `Strayed` state at `t` leads to a `FlatLowStill` state up to `T`. -/
structure FlatLowStillRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  old : FlatLowRest r α c e b b' l l' H t T
  left : ∀ F, Strayed r α c e b b' l l' F H t → ∃ u f, t ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c t g) ∧ FlatLowStill r α c e b b' l l' F H f u

/-- **What `FlatLowStillRest` takes out of `FlatLowRest` is over in time**, two colours. -/
theorem over_or_flatLowStillRest (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfWrong r α c b b' l l' H t) (hE : r.EpochsBetween (flatLowEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ FlatLowStillRest r α c e b b' l l' H t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  exact .inr ⟨(over_or_flatLowRest D hκ hF hB hN hJ h (epochs_fewer hE (Nat.le_add_right _ _))).resolve_left hO, fun F L => (over_or_flatLowStill D hκ hF hB hN hJ h.away L hE).resolve_left hO⟩

/-- `FlatLowStep` with `FlatLowStillRest` in place of `FlatLowRest`. -/
def FlatLowStillStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T T' : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (FlatLowStillRest r α c e b b' l l' H σ T' ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

theorem FlatLowStillStep.flatLowStep (h : FlatLowStillStep r α c e b b' l l' s T T') : FlatLowStep r α c e b b' l l' s T T' := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp (fun h => h.old) id⟩

/-- **The residual of case B with both leaders home, two colours**: `HomeHalfWrong`, with `FlatLowStillStep` for both leaders at every state up to `T₁`. -/
structure HomeFlatLowStillRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T T' : ℕ) : Prop where
  old : HomeHalfWrong r α c b b' l l' t T₁ T
  rest : ∀ s ≤ T₁, FlatLowStillStep r α c e b b' l l' s T T' ∧ FlatLowStillStep r α c e b' b l' l s T T'

/-- **`HomeFlatLowStillRest` is contained in `HomeFlatLowRest`.** -/
theorem HomeFlatLowStillRest.homeFlatLowRest (h : HomeFlatLowStillRest r α c e b b' l l' t T₁ T T') : HomeFlatLowRest r α c e b b' l l' t T₁ T T' :=
  ⟨h.old, fun s hs => ⟨(h.rest s hs).1.flatLowStep, (h.rest s hs).2.flatLowStep⟩⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, two colours: over in time, or `HomeFlatLowStillRest` for one of the leaders.  The hypotheses are those of `SevenLastHomeOutFlatPending.over_or_homeFlatLowRest`, with `flatLowEpochs` for the last epochs. -/
theorem over_or_homeFlatLowStillRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE₃ : r.EpochsBetween (flatLowEpochs J N) T T') :
    (∃ v ≤ T', Over r α c v) ∨ HomeFlatLowStillRest r α c e b b' l l' t T₁ T T' ∨ HomeFlatLowStillRest r α c e b' b l' l t T₁ T T' := by
  by_cases hO : ∃ v ≤ T', Over r α c v
  · exact .inl hO
  have step : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {s : ℕ}, Duo r α c e b b' l l' → Low r α c B l l' → FlatLowStep r α c e b b' l l' s T T' → FlatLowStillStep r α c e b b' l l' s T T' := fun D hB h H S A => by
    obtain ⟨σ, h1, h2, h3⟩ := h H S A
    exact ⟨σ, h1, h2, h3.imp (fun h => (over_or_flatLowStillRest D hκ hF hB hN hJ h.old.old.old.wrong (epochs_earlier h1 hE₃)).resolve_left hO) id⟩
  rcases (over_or_homeFlatLowRest D n8 hκ hF hB hN hJ K st first St home home' off hE₁ hE₂ (epochs_fewer hE₃ (Nat.le_add_right _ _))).resolve_left hO with h | h
  · exact .inr (.inl ⟨h.old, fun s hs => ⟨step D hB (h.rest s hs).1, step D.symm hB.symm (h.rest s hs).2⟩⟩)
  · exact .inr (.inr ⟨h.old, fun s hs => ⟨step D.symm hB.symm (h.rest s hs).1, step D hB (h.rest s hs).2⟩⟩)

end time

end SevenLastHomeOutFlatLow

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
