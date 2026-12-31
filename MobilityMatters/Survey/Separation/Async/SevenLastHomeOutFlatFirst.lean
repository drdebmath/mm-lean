module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFlatRank

@[expose] public section

/-!
# Even teams, case B with both leaders home: only one follower is pending, downwards; the first steps

Hub task 8137, after 8122 (`SevenLastHomeOutFlatRank.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on item (1) of the brief; items (2), (3) and (4) are not touched.  There is no counterexample.

**The question.**  At a `Homeline` all followers are level at `Z = H - 5/2`.  A robot is *pending* if it is not at its target.  Item (1): only the follower `f` is pending, its target is below `Z` (by less than `1/2`), and both leaders are at their targets.  The brief asks for a proof that the start is over, or reaches the state of `flatRank_sunk`
(8122): `f` strictly below its own row while another follower rests on `Z`.  This is **not proved**.  What is proved is what must happen first.

## Results

1. **Another follower is called** (`flatFirst_called`): from the state of item (1) with both leaders **on their bases**, the start is over within `flatFirstEpochs` epochs, or in this time some follower `k` other than `f` is called: its leader is exactly at a signal point of `k` under `Z`, and all nearer followers of its half are exactly on their
   rows.  Up to then all followers but `f` rest on `Z`.  At the call `f` is still on `Z`, or exactly on its own row, or between the two with its leader exactly at its true signal point.  So `f` cannot lie below `Z` for long without effect.
2. **`f` is not the nearest follower of its half** (`flatFirst_far`): then only the first case is left, the call comes while `f` has not yet left `Z`.  In other words: if `f` gets off `Z` before anybody else is called, the start is over in time.
3. **The wrong rank** (`flatFirst_wrong`): once `f` is off `Z` and has a target strictly below its own row, another follower is called within one epoch, or the state of `flatRank_sunk` is reached and the start is over in time.
4. **The residual** (`over_or_flatFirstLeft`): `FlatFirstLeft` is `FlatRankLeft` together with result 1 in the case of item (1).  It is contained in `FlatRankLeft` (the field `rank`), and what it takes out is over in time (`flatFirst_left`).  **It is not a condition on one state**: its second field asks for a later state, the first call.
   So it is not the smaller residual that the brief asks for.

## Why

* **`f` on `Z`** (`FlatFirstWait`).  With the place of `f` for its target all is a service on `Z` in order, and this is kept until `f` moves, within one epoch.
* **`f` below `Z`, the others at rest on `Z`** (`FlatFirstOff`).  The followers are not level, so there is no homecoming.  A final phase needs a follower of rank 1 at least `3/4` above one of rank 2, and nobody reads that.  So a good view is a service, and its level is `Z`.  A look
  sends no follower upwards, and `f` stays between `Z` and `Z - 5/2`.
* **The count** (`FlatFirstRun.ends`).  Followers at two heights keep the leaders from going outside (`SevenLastInside.no_outside`).  If every look of a leader in 26 epochs has a good view, all is a service without last signals, and this ends.  So a leader has bad looks again and again; but a bad look takes it down or outwards, across the ray that it
  was on, and it comes back to a good view fewer than `n/2` times (`SevenLastInside.chain_lt`).  That count needs no condition on colours; `Steady.ends` there, which uses it, does.
* **Result 2.**  A follower that is not nearest is called only when the nearer ones are on their rows, and a leader is at its signal point in a service only then (`flatFirst_reach`).  The nearer ones are on `Z`.

## By hand (NOT a proof, no Lean statement)

* **Why item (1) does not simply end in `flatRank_sunk`.**  The scheduler can hold `f` exactly on its own row `Z - 3/2` on its way to `Z - 5/2`.  There it is no obstacle for a service on `Z`, and others can be served.  It can also hold `f` on `Z` for an epoch, while another follower is called in good order.  Whether an admitted run from the
  beginning gets there is not known.
* After the first call with `f` on its row or at the signal, all places can be a service on `Z`; but the leaders can still have old targets from bad looks.  This is item (2), the last signals included.

## Status

*Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, that is `Duo`, *Frame* (`hF`) and not over up to `T`; with *`ht`*, `t ≤ T`.  *Two*: `hκ`, exactly two colours.  *Low*: `hB`.  *Sizes*: `hN`; *Size'*: `hJ`.  *Epochs*: `hE`, from the state to `T`.  *Eight*: `n8`, `n ≥ 8`.
*Team*: `h`.  *Crew*: `C : FlatCrew` for `F`, a condition on the start (exactly two colours, `|F| + 6 ≤ n`, all followers outside `F` of the second colour, followers of both colours and in both halves besides each robot).  *In*: `fF : f ∈ F`.  "PROVED: a call" means: the conclusion holds for every run that is not over up to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`flatFirst_called`** | Open, Eight, Crew, In, Low, Sizes, Epochs (`flatFirstEpochs`); `G : FlatFirstStart` at `u` | PROVED: a call, result 1 |
| **`flatFirst_far`** | the same; `hβ`, `of`: `f` is in the half of `β`; `g1`, `g2`, `lt`: the follower `g` of this half is nearer to the base | PROVED: a call, with `f` on `Z` all the time up to it |
| **`flatFirst_wrong`** | Open, Eight, Crew, In, Low, Sizes, Size'; `E`: an epoch from `s` to `u`; Epochs (`darkEpochs`, from `u` to `T`); `G : FlatFirstOff` at `s`; `wrong`: the target of `f` is strictly below its own row | PROVED: a call before `u` |
| **`flatFirst_off`** | Open, Eight, Crew, In, Low, Sizes, Epochs (`flatFirstOffEpochs`); `G : FlatFirstOff` at `s`; `z`, `z'`: no leader is outside at `s`; `h0`, `h0'`: place and target of the leaders are at most `17/2` below `Z` at `s` | PROVED: a call; `f` is off `Z` up to it |
| **`over_or_flatFirstLeft`** | Duo, Eight, Two, Frame, Low, Sizes, Size', Epochs (`flatRankEpochs + flatFirstEpochs`); `A : HalfAway` at `s`; `L : Strayed` for `F` at `s` | PROVED: over by `T`, or `FlatFirstLeft` at some `u` from `s` to `T`, where all robots of `F` but `f` have their old targets |
| `flatFirst_left` | Open, Eight, Low, Sizes, Epochs (`flatFirstEpochs`); `h : FlatRankLeft` at `u` | PROVED: `FlatFirstLeft` at `u` |
| `flatFirst_start` | Duo; `h : FlatRankLeft`, `h' : FlatFirstOnly` at `u` | PROVED: `f ∈ F`, and `FlatFirstStart` at `u` |
| `FlatFirstRun.ends` | `W : FlatFirstRun` from `s` to `T`, Open, Eight, Crew, In; `h0`, `h0'` as above; `hN : 20 + 2 δ/α ≤ N δ/α`; `hE`: `n (2 N + 29)` epochs | PROVED: contradiction with Open |
| `FlatFirstRun.bad_in` | `W`, Open, Eight, Crew, In; `hE`: 26 epochs | PROVED: some leader has a bad look |
| `FlatFirstRun.floor`; `FlatFirstRun.held` | `W`, Open, Eight, Crew, In; for the first `h0` (as `h0'` above) and `h1`, `h2`: `t` from `s` to `T` | PROVED: `l'` is at most `17/2` below `Z`; the stretch is `Held` |
| `FlatFirstRun.falls`; `FlatFirstRun.symm`, `FlatFirstRun.mono` | `W`; Open and `h1`, `h2` for the first; `h`, `h'` (a shorter stretch) for the last | PROVED: helpers |
| `FlatFirstWait.next`; `FlatFirstWait.leaves` | `G : FlatFirstWait`, Open, Eight, Crew, In; `ht`; or `E`, `uT`: an epoch from `s` to `u ≤ T` | PROVED, one event: it goes on, or a call, or `f` has left; PROVED: one of the last two within the epoch |
| `FlatFirstWait.lane`, `FlatFirstWait.base`; `FlatFirstStart.wait` | the state, Duo, Crew; `hp`: a leader, for the first; Eight for the last | PROVED: the leaders are not outside and at most `1/3` below `Z`; `FlatFirstBase`; `FlatFirstWait` |
| `FlatFirstOff.next`; `FlatFirstOff.until` | `G : FlatFirstOff`, Open, Eight, Crew, In; `ht`; or `sT`, `hT`: `s ≤ T' ≤ T` | PROVED, one event: it goes on, or a call; PROVED: it goes on up to `T'`, or up to a call |
| `FlatFirstOff.good`, `FlatFirstOff.led` | `G`, Duo, Eight, Crew, In; `hp`, `hl`, `hS`: a leader looks with a good view; or `D'`, `h`: a leader with place and target not above `Z` | PROVED, one look: the target is near the base, at most `1/3` below `Z` and not above; one event: not above `Z` |
| `FlatFirstOff.no_home` | `G`, Duo, Eight | PROVED, one state: no homecoming |
| `FlatFirstBase.look` | `G : FlatFirstBase`, Open, `ht`, Eight, Crew, In; `hH`: no homecoming; `hi`, `fi`: the follower `i` looks | PROVED, one look: it stays, or it is called and reads a service on `Z` |
| `FlatFirstBase.no_pat`, `FlatFirstBase.apart`, `FlatFirstBase.low`, `FlatFirstBase.top` | `G`; Duo (not for `top`); Crew and In for the first two; `hU`: all followers but `i` are in `U`; `hj`: a follower | PROVED, one state: no final phase; two followers that fit to none; no leader and no follower above `Z` |
| `flatFirst_spot` | Duo; `V`: `k` reads a service on `Z`; `kf : k ≠ f`; `hf`: `f` is a follower | PROVED, one view: `FlatFirstSpot` |
| `flatFirst_reach` | Team; `hp`: a leader; `cr`: the colours of its half are shown right; `ff`, `of`, `hs`: it is at the signal point of the follower `f` of its half; `fg`, `og`, `lt`: `g` is nearer; `hI`: a service is read | PROVED, one view: `g` is on its row |
| `flatFirst_lane` | Team; `od`: an orderly state; `fa`, `za`, `ra`: a follower of rank 1 on the level; `hp`, `hb`: a leader with base not `0` | PROVED, one state: where it is |
| `flatFirst_second`; `flatFirst_third`; `flatFirst_half`; `flatFirst_row` | Duo, Crew, In; Duo, Eight, `hβ`; Duo, `h1`, `h2`, `hj`, `o`, `o'`: one follower in two halves; Crew, `h`: a rank | PROVED: helpers |
| `FlatFirstBase`, `FlatFirstCall`, `FlatFirstView`, `FlatFirstSpot`, `FlatFirstCalled`, `FlatFirstOff`, `FlatFirstRun`, `FlatFirstWait`, `FlatFirstStart`, `FlatFirstOnly`, `FlatFirstLeft`, `flatFirstOffEpochs`, `flatFirstEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.

**Not covered here**, neither proved nor refuted:

* **Item (1), what follows the first call**: `f` still on `Z`, or exactly on its own row, or called at its signal point, while others are served; so whether the start then ends or reaches `flatRank_sunk`.  Also the wrong rank for the follower `k` of the first call (its signal point may be that of a wrong rank).
* **Item (1) with a leader at rest on the home line but off its base** (up to `2/5` outside): `FlatFirstOnly` asks for both leaders on their bases.
* **Item (2)**: the last signals while a leader still has an old target.
* **Item (3)**: no admitted run that reaches `FlatStillLeft` is given, and it is not proved that there is none.  So it is also not known whether `FlatFirstStart`, `FlatFirstCalled` or the states taken out here occur in an admitted run.
* **Item (4)**: more than `n - 7` pending followers, all with targets below `Z`; and any state with two or more pending followers, or with a pending leader, as far as `FlatRankLeft` has it (`FlatRankLeft.what`, `FlatStillLeft.what`).
* **The residuals of case B** (`FlatRankRest`, `HomeFlatRankRest`): `FlatFirstLeft` is not put into them.
* **All that 8122 lists as open**, taken over; three or more colours too.  So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutFlatFirst

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastBadInside (Shown gate svc_foll low_bad)
open SevenLastAloneAfter (darkEpochs)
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

/-! ## 1. One state in order -/

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Z v X β : ℝ} {a f g p : Fin n} {c : Fin n → Fin m}

/-- **Where a leader is in an orderly state in which a follower of rank 1 is on the level**, place and target: not outside, less than `1/3` off its base and at most `1/3` below the level. -/
theorem flatFirst_lane (h : Team x col e) (od : Service.InOrder col x y Z) (fa : Foll n (x a).1) (za : (x a).2 = Z)
    (ra : (rk (palette col) (col a) : ℝ) = 1) (hp : Leads x β p) (hb : β ≠ 0) :
    (offs β (x p).1 ≤ 0 ∧ offs β (y p).1 ≤ 0) ∧ (Z - 1 / 3 ≤ (x p).2 ∧ (x p).2 ≤ Z) ∧ Z - 1 / 3 ≤ (y p).2 ∧ (y p).2 ≤ Z := by
  have out : ∀ {u : ℝ}, ¬ Outside β u → offs β u ≤ 0 := fun {u} ho => not_lt.1 fun h' => ho (SevenStretch.outside_of_offs hb h')
  rcases od.1 with ⟨S, -⟩ | F
  · obtain ⟨q, fq, oq, s, s', s0, s1, s0', s1', e1, e2, -⟩ := S.lead β p hp
    obtain ⟨-, a2, a3, a4, -⟩ := h.way_facts (col := col) (Ξ := Z) hp.1 fq oq s0 s1
    obtain ⟨-, b2, b3, b4, -⟩ := h.way_facts (col := col) (Ξ := Z) hp.1 fq oq s0' s1'
    rw [e1, e2]
    exact ⟨⟨out a2, out b2⟩, ⟨a4.le, a3⟩, b4.le, b3⟩
  · exfalso
    have h1 := (abs_le.1 (F.foll a fa).2.1).2
    unfold gap at h1
    rw [row_val, za, ra] at h1
    linarith

/-- **A leader at the signal point of `f` reads out that all nearer followers of the half are on their rows**, if the colours of the half are shown right. -/
theorem flatFirst_reach (h : Team x col e) (hp : Leads x β p) (cr : ∀ j, Foll n (x j).1 → Own β (x j).1 → c j = col j) (ff : Foll n (x f).1) (of : Own β (x f).1)
    (hs : x p = signalFor col x β (X + v) f) (fg : Foll n (x g).1) (og : Own β (x g).1) (lt : |(x g).1 - β| < |(x f).1 - β|) (hI : InService n (palette col) (Shown x c v) X) :
    (x g).2 = rowOf col (X + v) g := by
  have one : x p = onWay β (X + v) (signalFor col x β (X + v) f) 1 := by
    rw [hs]; unfold onWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  rcases hI.2.2 β hp.1 _ (Shown.mem p) hp.2 with h1 | ⟨q, hq, fq, oq, ⟨s, s0, s1, e1, e2⟩, near⟩
  · exfalso
    have e1 : x p = onWay β (X + v) (signalFor col x β (X + v) f) 0 := by
      have a1 : (x p).1 = β := congrArg Prod.fst h1
      have a2 : (x p).2 - v = X := congrArg Prod.snd h1
      unfold onWay; refine Prod.ext ?_ ?_ <;> simp only <;> linarith
    exact one_ne_zero (ray_one h hp.1 ff of ff of zero_lt_one le_rfl le_rfl zero_le_one (one.symm.trans e1)).1
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    have cj := cr j fq oq
    have e3 : x p = onWay β (X + v) (signalFor col x β (X + v) j) s := by
      have a1 : (x p).1 - β = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).1 - β) := e1
      have a2 : (x p).2 - v - X = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).2 - X) := e2
      rw [cj] at a1 a2
      have b1 : (signalFor col x β (X + v) j).1 = (sig n (palette col).card β X (x j).1 (rk (palette col) (col j))).1 := rfl
      have b2 : (signalFor col x β (X + v) j).2 = (sig n (palette col).card β X (x j).1 (rk (palette col) (col j))).2 + v := by
        unfold signalFor sig; simp only; ring
      unfold onWay; rw [b1, b2]
      refine Prod.ext ?_ ?_ <;> simp only <;> linarith
    obtain ⟨-, rfl⟩ := ray_one h hp.1 ff of fq oq zero_lt_one le_rfl s0 s1 (one.symm.trans e3)
    have h2 : (x g).2 - v = X - ((rk (palette col) (c g) : ℝ) + 1 / 2) := near _ (Shown.mem g) fg og lt
    rw [cr g fg og] at h2
    rw [row_val]; linarith

end static

/-! ## 2. Only `f` is off the home line -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p : Fin w.1.n}
  {s t u T T' N J : ℕ} {H B Z β : ℝ} {F : Finset (Fin w.1.n)}

/-- Besides any robot there is a follower of the second colour that is not `f`. -/
theorem flatFirst_second (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) (fF : f ∈ F) (i : Fin w.1.n) : ∃ d, d ≠ i ∧ d ≠ f ∧ Fo r α c d ∧ (rk (palette w.1.col) (w.1.col d) : ℝ) = 2 := by
  obtain ⟨d, hd⟩ : ∃ d, d ∉ insert i (insert l (insert l' F)) := by
    by_contra hno
    push Not at hno
    have h1 : (Finset.univ : Finset (Fin w.1.n)).card ≤ (insert i (insert l (insert l' F))).card := Finset.card_le_card fun j _ => hno j
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_insert_le i (insert l (insert l' F))
    have h3 := Finset.card_insert_le l (insert l' F)
    have h4 := Finset.card_insert_le l' F
    have := C.few
    omega
  simp only [Finset.mem_insert, not_or] at hd
  obtain ⟨d1, d2, d3, d4⟩ := hd
  have fd := (flatDeep_kinds D d).resolve_right fun h => h.elim d2 d3
  exact ⟨d, d1, fun h => d4 (h ▸ fF), fd, C.out d d4 fd⟩

/-- Besides any two robots each half has a follower, `n ≥ 8`. -/
theorem flatFirst_third (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hβ : Base w.1.n β) (i j : Fin w.1.n) : ∃ k, k ≠ i ∧ k ≠ j ∧ Fo r α c k ∧ Own β (plc r α c 0 k).1 := by
  by_contra hno
  push Not at hno
  have h1 : (Finset.univ.filter fun k => Fo r α c k ∧ Own β (plc r α c 0 k).1) ⊆ {i, j} := fun k hk => by
    obtain ⟨-, k1, k2⟩ := Finset.mem_filter.1 hk
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    rw [not_or] at h
    exact hno k h.1 h.2 k1 k2
  have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
  have h3 := flatLow_three D n8 hβ
  omega

/-- A follower belongs to one half. -/
theorem flatFirst_half (D : Duo r α c e b b' l l') {β β' : ℝ} (h1 : Base w.1.n β) (h2 : Base w.1.n β') (hj : Fo r α c j) (o : Own β (plc r α c 0 j).1) (o' : Own β' (plc r α c 0 j).1) : β = β' := by
  have key : ∀ {γ}, Base w.1.n γ → γ = b ∨ γ = b' := fun {γ} h => by
    have h1 := (base_even D.even).1 h
    have h2 := (base_even D.even).1 (D.lead 0).1
    have h3 := (base_even D.even).1 (D.lead' 0).1
    have h4 := D.ne
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [h1, h2, h3] <;> first | exact .inl rfl | exact .inr rfl | exact absurd (h2.trans h3.symm) h4
  rcases key h1 with rfl | rfl <;> rcases key h2 with rfl | rfl
  · rfl
  · exact (flatStill_side D hj o o').elim
  · exact (flatStill_side D hj o' o).elim
  · rfl

/-- **All followers but `f` rest on `Z`**, `f` is on `Z` or at most `5/2` lower, and no leader is above `Z`, place and target. -/
structure FlatFirstBase (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' f : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → j ≠ f → (plc r α c t j).2 = Z ∧ tgt r α c t j = plc r α c t j
  one : Fo r α c f ∧ Z - 5 / 2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ Z
  lead : ((plc r α c t l).2 ≤ Z ∧ (tgt r α c t l).2 ≤ Z) ∧ (plc r α c t l').2 ≤ Z ∧ (tgt r α c t l').2 ≤ Z

theorem FlatFirstBase.low (G : FlatFirstBase r α c l l' f Z t) (D : Duo r α c e b b' l l') : ∀ γ p, Leads (plc r α c t) γ p → (plc r α c t p).2 ≤ Z := fun γ p hp => by
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact G.lead.1.1
  · exact G.lead.2.1

theorem FlatFirstBase.top (G : FlatFirstBase r α c l l' f Z t) (hj : Fo r α c j) : (plc r α c t j).2 ≤ Z := by
  by_cases h : j = f
  · rw [h]; exact G.one.2.2
  · exact (G.foll j hj h).1.le

/-- **Nobody reads a final phase.** -/
theorem FlatFirstBase.no_pat (G : FlatFirstBase r α c l l' f Z t) (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) (fF : f ∈ F) {d : Fin w.1.n → Fin w.1.m} {X : ℝ} {U : Fin w.1.n → Prop}
    (hU : ∀ j, j ≠ i → Foll w.1.n (plc r α c t j).1 → U j) : ¬ Pat w.1.col (plc r α c t) U d X := fun P => by
  obtain ⟨a, a1, a2, a3⟩ := C.one i
  obtain ⟨q, q1, q2, q3, q4⟩ := flatFirst_second D C fF i
  have fa := (D.inner t a2).foll
  have fq := (D.inner t q3).foll
  linarith [flatStill_pat P (hU a a1 fa) fa a3 (hU q q1 fq) fq q4, G.top a2, (G.foll q q3 q2).1]

/-- Two followers other than `i` that do not fit to one final phase. -/
theorem FlatFirstBase.apart (G : FlatFirstBase r α c l l' f Z t) (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) (fF : f ∈ F) (i : Fin w.1.n) :
    ∃ j k, j ≠ i ∧ k ≠ i ∧ Fo r α c j ∧ Fo r α c k ∧ 1 / 2 < |gap w.1.col (plc r α c t) Z j - gap w.1.col (plc r α c t) Z k| := by
  obtain ⟨a, a1, a2, a3⟩ := C.one i
  obtain ⟨q, q1, q2, q3, q4⟩ := flatFirst_second D C fF i
  refine ⟨a, q, a1, q1, a2, q3, lt_abs.2 (.inr ?_)⟩
  unfold gap
  rw [row_val, row_val, a3, q4]
  linarith [G.top a2, (G.foll q q3 q2).1]

/-- **The follower `i` is called** by the look at `t`: its leader is exactly at a signal point of `i` under `Z`, for some rank `q`, all nearer followers of its half are exactly on their rows, and its new target is not above its place and not below the row of rank `q`. -/
def FlatFirstCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (i : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ β p q, (Leads (plc r α c t) β p ∧ Own β (plc r α c 0 i).1) ∧ (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ plc r α c t p = sig w.1.n (palette w.1.col).card β Z (plc r α c t i).1 q ∧
    (∀ g, Fo r α c g → Own β (plc r α c 0 g).1 → |(plc r α c 0 g).1 - β| < |(plc r α c 0 i).1 - β| → (plc r α c t g).2 = rowOf w.1.col Z g) ∧
    row Z q ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2

/-- The robot `i` reads a service on `Z`, with the right colours for the other followers. -/
def FlatFirstView (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (i : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ (d : Fin w.1.n → Fin w.1.m) (v X : ℝ), (∀ j, j ≠ i → Foll w.1.n (plc r α c t j).1 → d j = w.1.col j) ∧ X + v = Z ∧ InService w.1.n (palette w.1.col) (Shown (plc r α c t) d v) X

/-- **One look of a follower**: it stays, or it is called. -/
theorem FlatFirstBase.look (G : FlatFirstBase r α c l l' f Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (hi : r.Looks t i) (fi : Fo r α c i) : tgt r α c (t + 1) i = plc r α c t i ∨ (FlatFirstCall r α c Z i t ∧ FlatFirstView r α c Z i t) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hi
  have ii := D.inner t fi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  rcases gate tm (O.no_wait ht) hH ii.foll hT with h | ⟨d, hc, hd, X, hI | hF⟩
  · exact .inl h
  swap
  · exact (G.no_pat D C fF (i := i) (fun _ h h' => ⟨h, h'⟩) (pat_of_final (V := fun j => j ≠ i ∧ Foll w.1.n (plc r α c t j).1) hF fun j hj => hd j hj.1 hj.2)).elim
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH ii.foll hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, hs, good, -, h2, h3⟩
  · exact .inl h
  · rcases look_pat tm D.even ii.foll hT home with h | ⟨a, X, -, P, -⟩
    · exact .inl h
    · exact (G.no_pat D C fF (i := i) (fun _ h _ => h) P).elim
  obtain ⟨j, ji, jf, j1, j2⟩ := flatFirst_third D n8 hp.1 i f
  have fj := (D.inner t j1).foll
  have oj : Own β (plc r α c t j).1 := by rwa [D.column t j1]
  obtain ⟨e1, near⟩ := flatLow_call tm D.even hc hd (flatPending_nz D hp) hp ii.foll o q1 q2 hs good ji fj oj hI
  have zj := (G.foll j j1 jf).1
  have e2 : Ξ = Z := by
    have h4 := flatRank_sig tm hp.1 ii.foll o q1 q2 hs
    have h5 := G.low D β p hp
    rcases good j fj oj ji with h | h
    · rw [← h, zj]
    · have h6 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
      rw [row_val, zj] at h
      linarith
  subst e2
  refine .inr ⟨⟨β, p, q, ⟨hp, by rwa [D.column t fi] at o⟩, ⟨q1, q2⟩, hs, fun g g1 g2 g3 => ?_, h2, h3⟩, d, _, X, hd, e1.symm, hI⟩
  rw [near g (D.inner t g1).foll (by rwa [D.column t g1]) (fun h => lt_irrefl _ (h ▸ g3)) (by rw [D.column t g1, D.column t fi]; exact g3.le), ← e1]

/-- **Where `f` can be when another follower is called**: on the level, exactly on its own row, or between the two with its leader exactly at its true signal point. -/
def FlatFirstSpot (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t f).2 = Z ∨ (plc r α c t f).2 = rowOf w.1.col Z f ∨
    ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c 0 f).1 ∧ plc r α c t p = signalFor w.1.col (plc r α c t) β Z f ∧ rowOf w.1.col Z f < (plc r α c t f).2 ∧ (plc r α c t f).2 < Z

theorem flatFirst_spot (D : Duo r α c e b b' l l') (V : FlatFirstView r α c Z k t) (kf : k ≠ f) (hf : Fo r α c f) : FlatFirstSpot r α c Z f t := by
  obtain ⟨d, v, X, hd, rfl, hI⟩ := V
  have ff := (D.inner t hf).foll
  rcases svc_foll (hd f kf.symm ff) ff hI with h | h | ⟨β, p, h1, h2, h3, h4, h5⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨β, p, h1, by rwa [D.column t hf] at h2, h3, h4, h5⟩)

/-- **The first call of a follower `k` other than `f`**, a condition on the state at `t` and the look of `k`: the state is a `FlatFirstBase`, `k` reads a service on `Z`, is called and gets a new target, and `f` is at a `FlatFirstSpot`. -/
structure FlatFirstCalled (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' f k : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  base : FlatFirstBase r α c l l' f Z t
  foll : Fo r α c k ∧ k ≠ f
  look : r.Looks t k ∧ tgt r α c (t + 1) k ≠ plc r α c t k
  call : FlatFirstCall r α c Z k t
  spot : FlatFirstSpot r α c Z f t
  view : FlatFirstView r α c Z k t

/-! ## 3. `f` has left the home line -/

/-- **`f` is below `Z`**, with its target not above its place; the rest is as in `FlatFirstBase`. -/
structure FlatFirstOff (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' f : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  base : FlatFirstBase r α c l l' f Z t
  below : (plc r α c t f).2 < Z
  aim : Z - 5 / 2 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2

theorem FlatFirstOff.no_home (G : FlatFirstOff r α c l l' f Z t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, h, -⟩
  obtain ⟨k, -, kf, k1, -⟩ := flatFirst_third D n8 (D.lead 0).1 f f
  linarith [h k (D.inner t k1), h f (D.inner t G.base.one.1), (G.base.foll k k1 kf).1, G.below]

/-- **A good view of a leader is a service on `Z`**: it goes along a ray to a signal point. -/
theorem FlatFirstOff.good (G : FlatFirstOff r α c l l' f Z t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p)
    (hS : Snd w.1.col (plc r α c t) p) : |(tgt r α c (t + 1) p).1 - β| < 1 / 3 ∧ (tgt r α c (t + 1) p).2 ≤ Z ∧ Z - 1 / 3 ≤ (tgt r α c (t + 1) p).2 := by
  have tm := SevenLastMono.team_in D (not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 p hS) (not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' p hS)
  obtain ⟨k₀, -, n0, h0, o0⟩ := flatFirst_third D n8 (D.lead 0).1 f f
  obtain ⟨k₁, ne, n1, h1, o1⟩ := flatFirst_third D n8 (D.lead 0).1 k₀ f
  obtain ⟨i, j, -, -, hi, hj, ap⟩ := G.base.apart D C fF l
  have z0 := (G.base.foll k₀ h0 n0).1
  have I := good_service tm hp (G.base.low D β p hp) (D.lead 0).1 (D.inner t h0).foll (D.inner t h1).foll (by rwa [D.column t h0]) (by rwa [D.column t h1]) ne.symm z0
    (G.base.foll k₁ h1 n1).1 (D.inner t hi).foll (D.inner t hj).foll ap hS
  obtain ⟨q, hq, u, u', -, u0', -, e2, -, -, u1', -⟩ := good_ray D.n5 (D.cells t) tm hp I (D.inner t h0).foll z0 (D.look hl).2.2
  obtain ⟨i1, i2, -⟩ := of_half D.n5 (D.cells t) hq
  have w1 := tm.way_facts (col := w.1.col) (Ξ := Z) hp.1 i1.foll i2 u0' u1'
  rw [sg_eq D.n5 (D.cells t) hq.1] at w1
  rw [e2]
  exact ⟨w1.1, w1.2.2.1, w1.2.2.2.1.le⟩

/-- One event keeps the leaders under `Z`. -/
theorem FlatFirstOff.led (G : FlatFirstOff r α c l l' f Z t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) {γ γ' : ℝ} {p p' : Fin w.1.n} (D' : Duo r α c e γ γ' p p')
    (h : (plc r α c t p').2 ≤ Z ∧ (tgt r α c t p').2 ≤ Z) : (plc r α c (t + 1) p').2 ≤ Z ∧ (tgt r α c (t + 1) p').2 ≤ Z := by
  rcases D'.one t p' with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, -, eP, -⟩
  · rw [h2, h1]; exact ⟨mix_le g0 g1 h.1 h.2, h.2⟩
  · rw [eP]
    refine ⟨h.1, ?_⟩
    by_cases hS : Snd w.1.col (plc r α c t) p'
    · exact (G.good D n8 C fF (D'.lead' t) hl hS).2.1
    · exact (D'.bad_mono hl ⟨G.no_home D n8, hS⟩).2.trans h.1

/-- The row of a rank in two colours is at most `5/2` below the level. -/
theorem flatFirst_row (C : FlatCrew r α c b b' F) {q : ℕ} (h : q ≤ (palette w.1.col).card) : Z - 5 / 2 ≤ row Z q := by
  rw [C.card] at h
  have : (q : ℝ) ≤ 2 := by exact_mod_cast h
  unfold row; linarith

/-- **One event**: `f` stays below `Z`, or another follower is called.  If `f` itself does not look, its target stays; if it looks, it stays or is called. -/
theorem FlatFirstOff.next (G : FlatFirstOff r α c l l' f Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) :
    FlatFirstOff r α c l l' f Z (t + 1) ∨ ∃ k, FlatFirstCalled r α c l l' f k Z t := by
  have D := O.duo
  have hH := G.no_home D n8
  by_cases hc : ∃ k, (Fo r α c k ∧ k ≠ f) ∧ r.Looks t k ∧ tgt r α c (t + 1) k ≠ plc r α c t k
  · obtain ⟨k, k1, k2, k3⟩ := hc
    obtain ⟨h1, h2⟩ := (G.base.look O ht n8 C fF hH k2 k1.1).resolve_left k3
    exact .inr ⟨k, G.base, k1, ⟨k2, k3⟩, h1, flatFirst_spot D h2 k1.2 G.base.one.1, h2⟩
  push Not at hc
  left
  have a := G.aim
  have key : (Z - 5 / 2 ≤ (plc r α c (t + 1) f).2 ∧ (plc r α c (t + 1) f).2 < Z) ∧ Z - 5 / 2 ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ (plc r α c (t + 1) f).2 := by
    rcases D.one t f with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, -, eP, -⟩
    · have hh : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [h1]; rfl
      rw [h2, hh]
      refine ⟨⟨mix_ge g0 g1 G.base.one.2.1 a.1, (mix_le g0 g1 le_rfl a.2).trans_lt G.below⟩, a.1, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a.2)]
    · rw [eP]
      refine ⟨⟨G.base.one.2.1, G.below⟩, ?_⟩
      rcases G.base.look O ht n8 C fF hH hl G.base.one.1 with h | ⟨⟨-, -, q, -, q1, -, -, h2, h3⟩, -⟩
      · rw [h]; exact ⟨G.base.one.2.1, le_rfl⟩
      · exact ⟨(flatFirst_row C q1.2).trans h2, h3⟩
  refine ⟨⟨fun j hj jf => ?_, ⟨G.base.one.1, key.1.1, key.1.2.le⟩, G.led D n8 C fF D.symm G.base.lead.1, G.led D n8 C fF D G.base.lead.2⟩, key.1.2, key.2⟩
  obtain ⟨j1, j2⟩ := G.base.foll j hj jf
  rcases D.one t j with ⟨γ, -, -, h1, h2⟩ | ⟨hl, -, eP, -⟩
  · rw [h2, h1, j2, mix_self]; exact ⟨j1, rfl⟩
  · rw [eP]; exact ⟨j1, hc j ⟨hj, jf⟩ hl⟩

/-- **Up to the first call** the state is kept. -/
theorem FlatFirstOff.until (G : FlatFirstOff r α c l l' f Z s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) (sT : s ≤ T') (hT : T' ≤ T) :
    (∀ t, s ≤ t → t ≤ T' → FlatFirstOff r α c l l' f Z t) ∨ ∃ τ k, (s ≤ τ ∧ τ < T') ∧ FlatFirstCalled r α c l l' f k Z τ ∧ ∀ t, s ≤ t → t ≤ τ → FlatFirstOff r α c l l' f Z t := by
  induction T', sT using Nat.le_induction with
  | base => exact .inl fun t h1 h2 => by obtain rfl := le_antisymm h2 h1; exact G
  | succ q hq ih =>
    rcases ih (by omega) with h | ⟨τ, k, ⟨h1, h2⟩, h3, h4⟩
    · rcases (h q hq le_rfl).next O (by omega) n8 C fF with h' | ⟨k, h'⟩
      · left
        intro t h1 h2
        rcases Nat.lt_or_ge q t with h3 | h3
        · obtain rfl : t = q + 1 := by omega
          exact h'
        · exact h t h1 h3
      · exact .inr ⟨q, k, ⟨hq, by omega⟩, h', h⟩
    · exact .inr ⟨τ, k, ⟨h1, by omega⟩, h3, h4⟩

/-! ## 4. The run is not open for long without a call -/

/-- **A stretch without a call**: `f` is off the home line, and no leader is outside. -/
structure FlatFirstRun (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (Z : ℝ) (s T : ℕ) : Prop where
  off : ∀ t, s ≤ t → t ≤ T → FlatFirstOff r α c l l' f Z t
  inl : ∀ t, s ≤ t → t ≤ T → offs b (plc r α c t l).1 ≤ 0
  inr : ∀ t, s ≤ t → t ≤ T → offs b' (plc r α c t l').1 ≤ 0

namespace FlatFirstRun

variable (W : FlatFirstRun r α c b b' l l' f Z s T) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F)

theorem symm (W : FlatFirstRun r α c b b' l l' f Z s T) : FlatFirstRun r α c b' b l' l f Z s T :=
  ⟨fun t h1 h2 => ⟨⟨(W.off t h1 h2).base.foll, (W.off t h1 h2).base.one, (W.off t h1 h2).base.lead.symm⟩, (W.off t h1 h2).below, (W.off t h1 h2).aim⟩, W.inr, W.inl⟩

theorem mono (W : FlatFirstRun r α c b b' l l' f Z s T) (h : s ≤ u) (h' : T' ≤ T) : FlatFirstRun r α c b b' l l' f Z u T' :=
  ⟨fun t h1 h2 => W.off t (h.trans h1) (h2.trans h'), fun t h1 h2 => W.inl t (h.trans h1) (h2.trans h'), fun t h1 h2 => W.inr t (h.trans h1) (h2.trans h')⟩

include W O n8 C fF

/-- The stretch is `Held` (7577) for the leader `l'`. -/
theorem held : ∃ k₀ k₁, Held r α c b b' b l l' k₀ k₁ Z s T := by
  have D := O.duo
  obtain ⟨k₀, -, n0, h0, o0⟩ := flatFirst_third D n8 (D.lead 0).1 f f
  obtain ⟨k₁, ne, n1, h1, o1⟩ := flatFirst_third D n8 (D.lead 0).1 k₀ f
  refine ⟨k₀, k₁, W.inl, W.inr, (D.lead 0).1, fun t => D.inner t h0, fun t => D.inner t h1, fun t => by rwa [D.column t h0], fun t => by rwa [D.column t h1], ne.symm,
    fun t a a' => ((W.off t a a').base.foll k₀ h0 n0).1, fun t a a' => ((W.off t a a').base.foll k₁ h1 n1).1, fun t a a' => ?_, fun t a a' i hi _ hl => .inl ?_⟩
  · obtain ⟨j, k, -, -, hj, hk, ap⟩ := (W.off t a a').base.apart D C fF l
    exact ⟨j, k, D.inner t hj, D.inner t hk, ap⟩
  · obtain ⟨j, k, ji, ki, hj, hk, ap⟩ := (W.off t a a').base.apart D C fF i
    exact fall_of O a' (W.inl t a a') (W.inr t a a') hi hl ji ki (D.inner t hj) (D.inner t hk) ap

omit n8 C fF in
theorem falls (h1 : s ≤ t) (h2 : t ≤ T) : Falls r α c b' e l' Z t := by
  have D := O.duo
  have G := W.off t h1 h2
  refine ⟨G.base.lead.2, fun g hg => .inl ?_⟩
  have g1 : Fo r α c g := D.inner 0 (of_half D.n5 (D.cells t) hg).1
  by_cases h : g = f
  · rw [h]; exact G.aim.2
  · rw [(G.base.foll g g1 h).2]

/-- **In every 26 epochs a leader has a bad look.**  Otherwise all is a service without last signals, which ends in 25 epochs. -/
theorem bad_in (hE : r.EpochsBetween (1 + 25) s T) : ∃ q p, s ≤ q ∧ q ≤ T ∧ (p = l ∨ p = l') ∧ BadAt r α c p q := by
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
        ((W.off q a a').good D n8 C fF (flatPending_at D hp q) hq (snd q a a' p pl hq)).1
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
    refine ⟨D, by omega, fun t h1 h2 β p hp => ?_, fun t h1 h2 => ⟨O.no_wait h2, (W.off t (su.trans h1) h2).no_home D n8⟩, fun t h1 h2 β p hp hl => ?_, fun t h1 h2 i => ?_⟩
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
      obtain ⟨i, j, -, -, hi, hj, ap⟩ := (W.off t (su.trans h1) h2.le).base.apart D C fF l
      have no := no_final tm hp (D.inner t hi).foll (D.inner t hj).foll ap
      refine ⟨?_, no⟩
      obtain ⟨a, ha, -, Ξ, hI | hF⟩ := snd t (su.trans h1) h2.le p ((D.third hp).imp And.right And.right) hl
      · exact ⟨a, Ξ, hI⟩
      · exact absurd ⟨a, ha, Ξ, hF⟩ no
    · rintro ⟨hi, ⟨hl, hne⟩, home⟩
      have tm := SevenLastMono.team_in D (W.inl t (su.trans h1) h2.le) (W.inr t (su.trans h1) h2.le)
      rcases look_pat tm D.even hi (D.look hl).2.2 home with h | ⟨a, X, -, P, -⟩
      · exact hne h
      · exact (W.off t (su.trans h1) h2.le).base.no_pat D C fF (i := i) (fun _ h _ => h) P
  obtain ⟨t, h1, h2⟩ := Bs.clean le_rfl hE
  exact O.opn t h1 (.inl h2)

/-- **No leader gets more than `17/2` below `Z`.** -/
theorem floor (h0 : Z - 17 / 2 ≤ (plc r α c s l').2 ∧ Z - 17 / 2 ≤ (tgt r α c s l').2) (h1 : s ≤ t) (h2 : t ≤ T) : Z - 17 / 2 ≤ (plc r α c t l').2 ∧ Z - 17 / 2 ≤ (tgt r α c t l').2 := by
  have D := O.duo
  induction t, h1 using Nat.le_induction with
  | base => exact h0
  | succ q hq ih =>
    have ih := ih (by omega)
    have G := W.off q hq (by omega)
    rcases D.one q l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, eP, -⟩
    · rw [e2, e1]; exact ⟨mix_ge g0 g1 ih.1 ih.2, ih.2⟩
    · rw [eP]
      refine ⟨ih.1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c q) l'
      · linarith [(G.good D n8 C fF (D.lead' q) hl hS).2.2]
      · refine (low_bad O (R := Z) (by exact_mod_cast C.card) (fun g hg => ?_) (W.inl q hq (by omega)) (W.inr q hq (by omega)) (by omega) ⟨hl, hS⟩ ih.1).2.2.2
        have g1 : Fo r α c g := D.inner 0 ((fol_iff D.n5 (D.cells q)).1 hg)
        refine ⟨?_, G.base.top g1⟩
        by_cases h : g = f
        · rw [h]; exact G.base.one.2.1
        · rw [(G.base.foll g g1 h).1]; linarith

/-- **A stretch without a call ends in time**: every `2 N + 29` epochs a leader has a good and then a bad look, and each leader has fewer than `n / 2` such pairs (`chain_lt`, 7577). -/
theorem ends (h0 : Z - 17 / 2 ≤ (plc r α c s l).2 ∧ Z - 17 / 2 ≤ (tgt r α c s l).2) (h0' : Z - 17 / 2 ≤ (plc r α c s l').2 ∧ Z - 17 / 2 ≤ (tgt r α c s l').2)
    (hN : 20 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (w.1.n * ((N + (N + 2) + 1) + (1 + 25))) s T) : False := by
  have D := O.duo
  have κ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast C.card
  have band : ∀ t, s ≤ t → t ≤ T → (∀ g, Fol e g → Z - 5 / 2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ Z - 5 / 2 + (palette w.1.col).card + 1) ∧ ∀ i, |(plc r α c t i).2 - (Z - 5 / 2)| ≤ 6 := by
    intro t h1 h2
    have G := W.off t h1 h2
    have fo : ∀ g, Fo r α c g → Z - 5 / 2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ Z := fun g g1 => by
      refine ⟨?_, G.base.top g1⟩
      by_cases h : g = f
      · rw [h]; exact G.base.one.2.1
      · rw [(G.base.foll g g1 h).1]; linarith
    refine ⟨fun g hg => ?_, fun i => ?_⟩
    · have := fo g (D.inner 0 ((fol_iff D.n5 (D.cells t)).1 hg))
      rw [κ]; constructor <;> linarith
    · rw [abs_le]
      rcases flatDeep_kinds D i with h | rfl | rfl
      · have := fo i h
        constructor <;> linarith
      · have := (W.symm.floor O.symm n8 C.symm fF h0 h1 h2).1
        have := G.base.lead.1.1
        constructor <;> linarith
      · have := (W.floor O n8 C fF h0' h1 h2).1
        have := G.base.lead.2.1
        constructor <;> linarith
  have good : ∀ u u' β p, s ≤ u → u' ≤ T → Leads (plc r α c u) β p → r.EpochsBetween (N + (N + 2) + 1) u u' → ∃ t, u ≤ t ∧ t < u' ∧ GoodAt r α c p t := by
    intro u u' β p h1 h2 hp hE
    have Dv : SevenCalls.Even r α c e := ⟨D.pos, D.adm, D.n5, D.two, D.even, D.stay⟩
    have hg : ∃ g, Fol e g := ⟨f, (fol_iff D.n5 (D.cells 0)).2 (W.off s le_rfl (epochs_le ‹r.EpochsBetween (w.1.n * _) s T›)).base.one.1⟩
    rcases SevenRowsReach.look_or_over Dv O.frame hg (fun t a a' => (band t (h1.trans a) (a'.trans h2)).1) (fun t a a' => (band t (h1.trans a) (a'.trans h2)).2) (by rw [κ]; linarith) hE hp with
      ⟨t, a, h⟩ | ⟨t, a, a', h⟩ | ⟨t, a, a', h3, h4⟩
    · exact (O.opn t (a.trans h2) h).elim
    · exact ((W.off t (h1.trans a) (a'.trans h2)).no_home D n8 h).elim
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
      obtain ⟨q, p, q1, q2, hp, hbad⟩ := (W.mono (by omega : s ≤ u') ht).bad_in (opn_mono O ht) n8 C fF E₃
      rcases hp with hp | hp
      · rw [hp] at hbad
        obtain ⟨v, v1, v2, hG⟩ := good u u' b l l1 (by omega) (D.lead u) E₂
        exact ⟨m + 1, m', by omega, h.snoc l1 v1 hG (by omega) q2 hbad, h'.mono (by omega)⟩
      · rw [hp] at hbad
        obtain ⟨v, v1, v2, hG⟩ := good u u' b' l' l1 (by omega) (D.lead' u) E₂
        exact ⟨m, m' + 1, by omega, h.mono (by omega), h'.snoc l1 v1 hG (by omega) q2 hbad⟩
  obtain ⟨m, m', hm, h, h'⟩ := key _ T hE le_rfl
  have sT := epochs_le hE
  obtain ⟨k₀, k₁, V⟩ := W.held O n8 C fF
  obtain ⟨k₂, k₃, V'⟩ := W.symm.held O.symm n8 C.symm fF
  have a1 := chain_lt h (W.symm.falls O.symm le_rfl sT) V' O.symm (by omega)
  have a2 := chain_lt h' (W.falls O le_rfl sT) V O (by omega)
  omega

end FlatFirstRun

/-- Epochs in which another follower is called once `f` is off the home line. -/
def flatFirstOffEpochs (n N : ℕ) : ℕ := n * ((N + (N + 2) + 1) + (1 + 25)) + (N + 2)

/-- **Once `f` is off the home line another follower is called in time**, or the start is over. -/
theorem flatFirst_off (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (flatFirstOffEpochs w.1.n N) s T) (G : FlatFirstOff r α c l l' f Z s) (z : offs b (plc r α c s l).1 ≤ 0) (z' : offs b' (plc r α c s l').1 ≤ 0)
    (h0 : Z - 17 / 2 ≤ (plc r α c s l).2 ∧ Z - 17 / 2 ≤ (tgt r α c s l).2) (h0' : Z - 17 / 2 ≤ (plc r α c s l').2 ∧ Z - 17 / 2 ≤ (tgt r α c s l').2) :
    ∃ τ k, (s ≤ τ ∧ τ < T) ∧ FlatFirstCalled r α c l l' f k Z τ ∧ ∀ t, s ≤ t → t ≤ τ → FlatFirstOff r α c l l' f Z t := by
  have D := O.duo
  refine (G.until O n8 C fF (epochs_le hE) le_rfl).resolve_left fun W => ?_
  obtain ⟨u, E₁, E₂⟩ := epochs_add _ hE
  have l2 := epochs_le E₂
  obtain ⟨k, -, kf, k1, -⟩ := flatFirst_third D n8 (D.lead 0).1 f f
  have rest : ∀ t, s ≤ t → t ≤ u → (plc r α c t k).2 = Z ∧ (tgt r α c t k).2 = Z := fun t h1 h2 => by
    obtain ⟨a1, a2⟩ := (W t h1 (h2.trans l2)).base.foll k k1 kf
    exact ⟨a1, by rw [a2]; exact a1⟩
  have lo : ∀ t, s ≤ t → t ≤ u → (plc r α c t f).2 < Z ∧ (tgt r α c t f).2 < Z := fun t h1 h2 => by
    have G := W t h1 (h2.trans l2)
    exact ⟨G.below, G.aim.2.trans_lt G.below⟩
  have R : FlatFirstRun r α c b b' l l' f Z s u := ⟨fun t h1 h2 => W t h1 (h2.trans l2),
    no_outside O.symm hB.symm hN (fun t => D.inner t k1) (fun t => D.inner t G.base.one.1) z rest lo E₂,
    no_outside O hB hN (fun t => D.inner t k1) (fun t => D.inner t G.base.one.1) z' rest lo E₂⟩
  refine R.ends (opn_mono O l2) n8 C fF h0 h0' (N := N) ?_ E₁
  rw [C.card] at hN
  have := hB.1
  push_cast at hN
  linarith

/-- **The wrong rank**: if `f`, off the home line, has a target strictly below its own row, then within one epoch another follower is called, or `f` is sunk and the start is over in time (`flatRank_sunk`, 8122). -/
theorem flatFirst_wrong (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (E : r.Epoch s u) (hE : r.EpochsBetween (darkEpochs J N) u T) (G : FlatFirstOff r α c l l' f Z s) (wrong : (tgt r α c s f).2 < rowOf w.1.col Z f) :
    ∃ τ k, (s ≤ τ ∧ τ < u) ∧ FlatFirstCalled r α c l l' f k Z τ ∧ ∀ t, s ≤ t → t ≤ τ → FlatFirstOff r α c l l' f Z t := by
  have D := O.duo
  have uT := epochs_le hE
  refine (G.until O n8 C fF E.1 uT).resolve_left fun W => ?_
  obtain ⟨v, v1, v2, hl⟩ := SevenSeenService.Sys.look_in E f
  have key : ∀ t, s ≤ t → t ≤ v → (tgt r α c t f).2 < rowOf w.1.col Z f := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => wrong
    | succ q hq ih =>
      intro h
      have ih := ih (by omega)
      have Gq := W q hq (by omega)
      rcases D.one q f with ⟨-, -, -, -, h2⟩ | ⟨hl', idle, -, -⟩
      · rw [h2]; exact ih
      · rcases Gq.base.look O (by omega) n8 C fF (Gq.no_home D n8) hl' Gq.base.one.1 with h3 | ⟨⟨-, -, -, -, -, -, -, -, h3⟩, -⟩
        · rw [h3, ← idle]; exact ih
        · rw [idle] at ih; exact h3.trans_lt ih
  have Gv := W v v1 v2.le
  have a1 := key v v1 le_rfl
  obtain ⟨k, -, kf, k1, -⟩ := flatFirst_third D n8 (D.lead 0).1 f f
  obtain ⟨k2, k3⟩ := Gv.base.foll k k1 kf
  refine flatRank_sunk (k := k) (f := f) (Y := Z) ⟨⟨k1, k2, k3⟩, ⟨Gv.base.one.1, by rw [← (D.look hl).1]; exact a1, a1⟩, fun j hj => ?_⟩ O C hB hN hJ (epochs_earlier v2.le hE)
    ⟨by linarith [Gv.base.lead.2.1], by linarith [Gv.base.lead.2.2]⟩
  by_cases h : j = f
  · rw [h]; exact ⟨by linarith [Gv.base.one.2.1], by linarith [Gv.aim.1]⟩
  · obtain ⟨j1, j2⟩ := Gv.base.foll j hj h
    rw [j2, j1]; constructor <;> linarith

/-! ## 5. `f` is still on the home line -/

/-- **`f` has not left**: all followers are on `Z`, only `f` is pending, less than `1/2` downwards, and with the place of `f` for its target all is in order under `Z`. -/
structure FlatFirstWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (f : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → (plc r α c t j).2 = Z ∧ (j ≠ f → tgt r α c t j = plc r α c t j)
  one : Fo r α c f ∧ Z - 1 / 2 < (tgt r α c t f).2 ∧ (tgt r α c t f).2 < Z
  tm : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) f (plc r α c t f)) Z

theorem FlatFirstWait.lane (G : FlatFirstWait r α c e f Z t) (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) (hp : Leads (plc r α c t) β p) :
    (offs β (plc r α c t p).1 ≤ 0 ∧ offs β (tgt r α c t p).1 ≤ 0) ∧ (Z - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ Z) ∧ Z - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ Z := by
  obtain ⟨a, -, a1, a2⟩ := C.one l
  have fa := (D.inner t a1).foll
  have h := flatFirst_lane G.tm G.order fa (G.foll a a1).1 a2 hp (flatPending_nz D hp)
  have pf : p ≠ f := fun h => D.inner t G.one.1 β hp.1 (h ▸ hp.2)
  rwa [Function.update_of_ne pf] at h

theorem FlatFirstWait.base (G : FlatFirstWait r α c e f Z t) (D : Duo r α c e b b' l l') (C : FlatCrew r α c b b' F) : FlatFirstBase r α c l l' f Z t := by
  have z := (G.foll f G.one.1).1
  have h := G.lane D C (D.lead t)
  have h' := G.lane D C (D.lead' t)
  exact ⟨fun j hj jf => ⟨(G.foll j hj).1, (G.foll j hj).2 jf⟩, ⟨G.one.1, by rw [z]; linarith, z.le⟩, ⟨h.2.1.2, h.2.2.2⟩, h'.2.1.2, h'.2.2.2⟩

/-- **One event**: `f` stays, or it leaves with the leaders in their lanes, or another follower is called. -/
theorem FlatFirstWait.next (G : FlatFirstWait r α c e f Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) :
    FlatFirstWait r α c e f Z (t + 1) ∨ (∃ k, FlatFirstCalled r α c l l' f k Z t) ∨ FlatFirstOff r α c l l' f Z (t + 1) ∧ Z - 1 / 2 < (tgt r α c (t + 1) f).2 ∧
      ∀ β p, Leads (plc r α c (t + 1)) β p → offs β (plc r α c (t + 1) p).1 ≤ 0 ∧ Z - 1 / 3 ≤ (plc r α c (t + 1) p).2 ∧ Z - 1 / 3 ≤ (tgt r α c (t + 1) p).2 := by
  have D := O.duo
  obtain ⟨f1, f2, f3⟩ := G.one
  have zf := (G.foll f f1).1
  have hne : tgt r α c t f ≠ plc r α c t f := fun h => by rw [h, zf] at f3; exact lt_irrefl _ f3
  have hH : ¬ ∃ X, HomeX (plc r α c t) X := SevenLastMono.no_home_in D (G.lane D C (D.lead t)).1.1 (G.lane D C (D.lead' t)).1.1
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have hif : i ≠ f := by rintro rfl; exact hne idle
    by_cases hc : Fo r α c i ∧ tgt r α c (t + 1) i ≠ plc r α c t i
    · obtain ⟨h1, h2⟩ := ((G.base D C).look O ht n8 C fF hH hi hc.1).resolve_left hc.2
      exact .inr (.inl ⟨i, G.base D C, ⟨hc.1, hif⟩, ⟨hi, hc.2⟩, h1, flatFirst_spot D h2 hif f1, h2⟩)
    left
    refine ⟨fun j hj => ?_, by rw [tgt_keep D hi hif.symm]; exact G.one, by rw [eP]; exact G.tm, ?_⟩
    · rw [eP]
      refine ⟨(G.foll j hj).1, fun jf => ?_⟩
      by_cases ji : j = i
      · subst ji; exact not_not.1 fun h => hc ⟨hj, h⟩
      · rw [tgt_keep D hi ji]; exact (G.foll j hj).2 jf
    · have h1 := order_look G.tm G.order (i := i) (by rw [Function.update_of_ne hif]; exact idle) hT
      rw [eP]
      convert h1 using 1
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_of_ne hif]
      · rw [Function.update_of_ne hj]
        by_cases hf : j = f
        · subst hf; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hf, Function.update_of_ne hf, tgt_keep D hi hj]
  obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
  obtain ⟨tm, or⟩ := Service.inOrder_stop G.tm G.order hγ
  obtain ⟨x, hx⟩ : ∃ x, x = fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) f (plc r α c t f) j) (γ j) := ⟨_, rfl⟩
  rw [← hx] at tm or
  have xf : x f = plc r α c t f := by rw [hx]; simp only; rw [Function.update_self, mix_self]
  have xj : ∀ j, j ≠ f → x j = plc r α c (t + 1) j := fun j hj => by rw [hx, h1 j]; simp only; rw [Function.update_of_ne hj]
  have yj : ∀ j, j ≠ f → Function.update (tgt r α c t) f (plc r α c t f) j = tgt r α c (t + 1) j := fun j hj => by rw [Function.update_of_ne hj, h2 j]
  have rest : ∀ j, Fo r α c j → j ≠ f → plc r α c (t + 1) j = plc r α c t j := fun j hj jf => by rw [h1 j, (G.foll j hj).2 jf, mix_self]
  by_cases hs : plc r α c (t + 1) f = plc r α c t f
  · left
    have ex : x = plc r α c (t + 1) := by
      funext j
      by_cases hj : j = f
      · subst hj; rw [xf, hs]
      · exact xj j hj
    rw [ex] at tm or
    have ey : Function.update (tgt r α c (t + 1)) f (plc r α c (t + 1) f) = Function.update (tgt r α c t) f (plc r α c t f) := by
      rw [hs, funext h2]
    refine ⟨fun j hj => ?_, by rw [h2 f]; exact G.one, tm, by rw [ey]; exact or⟩
    by_cases jf : j = f
    · subst jf; rw [hs]; exact ⟨zf, fun h => absurd rfl h⟩
    · rw [rest j hj jf, h2 j]; exact G.foll j hj
  refine .inr (.inr ?_)
  have hh : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + γ f * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [h1 f]; rfl
  have g0 : 0 < γ f := lt_of_le_of_ne (hγ f).1 fun h => hs (by rw [h1 f, ← h]; unfold partWay; simp)
  have lane : ∀ β p, Leads (plc r α c (t + 1)) β p → (offs β (plc r α c (t + 1) p).1 ≤ 0 ∧ offs β (tgt r α c (t + 1) p).1 ≤ 0) ∧
      (Z - 1 / 3 ≤ (plc r α c (t + 1) p).2 ∧ (plc r α c (t + 1) p).2 ≤ Z) ∧ Z - 1 / 3 ≤ (tgt r α c (t + 1) p).2 ∧ (tgt r α c (t + 1) p).2 ≤ Z := fun β p hp => by
    have pf : p ≠ f := fun h => D.inner (t + 1) f1 β hp.1 (h ▸ hp.2)
    obtain ⟨a, af, a1, a2⟩ := C.one f
    have xa : x a = plc r α c t a := (xj a af).trans (rest a a1 af)
    have fa : Foll w.1.n (x a).1 := by rw [xa]; exact (D.inner t a1).foll
    have za : (x a).2 = Z := by rw [xa]; exact (G.foll a a1).1
    have h := flatFirst_lane tm or fa za a2 (p := p) (β := β) ⟨hp.1, by rw [xj p pf]; exact hp.2⟩ (flatPending_nz D hp)
    rwa [xj p pf, yj p pf] at h
  have L := lane b l (D.lead _)
  have L' := lane b' l' (D.lead' _)
  have m1 : (tgt r α c t f).2 ≤ (plc r α c (t + 1) f).2 := by rw [hh, zf]; nlinarith [mul_nonneg (sub_nonneg.2 (hγ f).2) (sub_nonneg.2 f3.le)]
  have m2 : (plc r α c (t + 1) f).2 < Z := by rw [hh, zf]; nlinarith [mul_pos g0 (sub_pos.2 f3)]
  refine ⟨⟨⟨fun j hj jf => ?_, ⟨f1, by linarith, m2.le⟩, ⟨L.2.1.2, L.2.2.2⟩, L'.2.1.2, L'.2.2.2⟩, m2, by rw [h2 f]; exact ⟨by linarith, m1⟩⟩, by rw [h2 f]; exact f2, fun β p hp => ?_⟩
  · rw [rest j hj jf, h2 j]; exact ⟨(G.foll j hj).1, (G.foll j hj).2 jf⟩
  · have h := lane β p hp
    exact ⟨h.1.1, h.2.1.1, h.2.2.1⟩

/-- **Within one epoch `f` leaves, or another follower is called** while `f` is on `Z`. -/
theorem FlatFirstWait.leaves (G : FlatFirstWait r α c e f Z s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) (E : r.Epoch s u) (uT : u ≤ T) :
    (∃ τ k, (s ≤ τ ∧ τ < u) ∧ FlatFirstCalled r α c l l' f k Z τ ∧ ∀ t, s ≤ t → t ≤ τ → FlatFirstWait r α c e f Z t) ∨
      ∃ t, ((s ≤ t ∧ t ≤ u) ∧ ∀ v, s ≤ v → v < t → FlatFirstWait r α c e f Z v) ∧ FlatFirstOff r α c l l' f Z t ∧ Z - 1 / 2 < (tgt r α c t f).2 ∧
      ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 ∧ Z - 1 / 3 ≤ (plc r α c t p).2 ∧ Z - 1 / 3 ≤ (tgt r α c t p).2 := by
  have D := O.duo
  by_contra hno
  rw [not_or] at hno
  have key : ∀ t, s ≤ t → t ≤ u → ∀ v, s ≤ v → v ≤ t → FlatFirstWait r α c e f Z v := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ v h1 h2 => by obtain rfl := le_antisymm h2 h1; exact G
    | succ q hq ih =>
      intro h
      have ih := ih (by omega)
      rcases (ih q hq le_rfl).next O (by omega) n8 C fF with h' | ⟨k, h'⟩ | h'
      · intro v h1 h2
        rcases Nat.lt_or_ge q v with h3 | h3
        · obtain rfl : v = q + 1 := by omega
          exact h'
        · exact ih v h1 h3
      · exact absurd ⟨q, k, ⟨hq, by omega⟩, h', ih⟩ hno.1
      · exact absurd ⟨q + 1, ⟨⟨by omega, h⟩, fun v h1 h2 => ih v h1 (by omega)⟩, h'⟩ hno.2
  obtain ⟨v, v1, v2, hl⟩ := SevenSeenService.Sys.look_in E f
  have Gv := key v v1 v2.le v v1 le_rfl
  have h := Gv.one.2.2
  rw [(D.look hl).1, (Gv.foll f Gv.one.1).1] at h
  exact lt_irrefl _ h

/-! ## 6. Item (1): only `f` is pending -/

/-- **The state of item (1)**, a condition on the state at `u`, with both leaders at rest on their bases: all followers are on `Z`, only `f` is not at its target, and this is less than `1/2` below `Z`. -/
structure FlatFirstStart (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (Z : ℝ) (u : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → (plc r α c u j).2 = Z ∧ (j ≠ f → tgt r α c u j = plc r α c u j)
  one : Fo r α c f ∧ Z - 1 / 2 < (tgt r α c u f).2 ∧ (tgt r α c u f).2 < Z
  lead : plc r α c u l = (b, Z) ∧ tgt r α c u l = plc r α c u l
  lead' : plc r α c u l' = (b', Z) ∧ tgt r α c u l' = plc r α c u l'

theorem FlatFirstStart.wait (G : FlatFirstStart r α c b b' l l' f Z u) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) : FlatFirstWait r α c e f Z u := by
  have E : ∀ β p, Leads (plc r α c u) β p → plc r α c u p = (β, Z) := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact G.lead.1
    · exact G.lead'.1
  have tm : Team (plc r α c u) w.1.col e := SevenLastMono.team_in D (by rw [G.lead.1]; exact (offs_base D.b0).le) (by rw [G.lead'.1]; exact (offs_base D.b0').le)
  refine ⟨G.foll, G.one, tm, ?_⟩
  have ey : Function.update (tgt r α c u) f (plc r α c u f) = plc r α c u := by
    funext j
    by_cases h : j = f
    · subst h; rw [Function.update_self]
    rw [Function.update_of_ne h]
    rcases flatDeep_kinds D j with h1 | rfl | rfl
    · exact (G.foll j h1).2 h
    · exact G.lead.2
    · exact G.lead'.2
  rw [ey]
  refine flatDeep_start tm D.even n8 (fun j hj => (G.foll j (D.inner 0 (inner_of tm hj))).1) E ?_
  obtain ⟨a, -, a1, a2⟩ := C.one l
  obtain ⟨d, -, d1, d2⟩ := C.two l
  exact ⟨a, d, (D.inner u a1).foll, (D.inner u d1).foll, fun h => by rw [h, d2] at a2; norm_num at a2⟩

/-- Epochs in which another follower is called from a `FlatFirstStart`. -/
def flatFirstEpochs (n N : ℕ) : ℕ := 1 + flatFirstOffEpochs n N

/-- **Item (1), the first steps**: from a `FlatFirstStart` the start is over in time, or another follower than `f` is called; up to then all followers but `f` rest on `Z`, and at the call `f` is on `Z`, exactly on its own row, or between them with its leader exactly at its signal point.
Either `f` has been on `Z` all the time, or `f` has left it with its target still more than `Z - 1/2`, at a time from which on it is off `Z` up to the call. -/
theorem flatFirst_called (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (flatFirstEpochs w.1.n N) u T) (G : FlatFirstStart r α c b b' l l' f Z u) :
    ∃ τ k, (u ≤ τ ∧ τ < T) ∧ FlatFirstCalled r α c l l' f k Z τ ∧ (∀ t, u ≤ t → t ≤ τ → FlatFirstBase r α c l l' f Z t) ∧
      ((∀ t, u ≤ t → t ≤ τ → (plc r α c t f).2 = Z) ∨ ∃ s, (u ≤ s ∧ s ≤ τ) ∧ Z - 1 / 2 < (tgt r α c s f).2 ∧ ∀ t, s ≤ t → t ≤ τ → FlatFirstOff r α c l l' f Z t) := by
  have D := O.duo
  obtain ⟨v, ⟨v', E, hv⟩, hE⟩ := epochs_add 1 hE
  have E : r.Epoch u v' := E
  have hv : v' ≤ v := hv
  have vT := epochs_le hE
  rcases (G.wait D n8 C).leaves O n8 C fF E (hv.trans vT) with ⟨τ, k, ⟨h1, h2⟩, h3, h4⟩ | ⟨s, ⟨⟨h1, h2⟩, h0⟩, h3, h4, h5⟩
  · exact ⟨τ, k, ⟨h1, by omega⟩, h3, fun t a a' => (h4 t a a').base D C, .inl fun t a a' => ((h4 t a a').foll f G.one.1).1⟩
  · obtain ⟨a1, a2, a3⟩ := h5 b l (D.lead s)
    obtain ⟨b1, b2, b3⟩ := h5 b' l' (D.lead' s)
    obtain ⟨τ, k, ⟨h6, h7⟩, h8, h9⟩ := flatFirst_off O n8 C fF hB hN (epochs_earlier (h2.trans hv) hE) h3 a1 b1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    exact ⟨τ, k, ⟨h1.trans h6, h7⟩, h8, fun t a a' => (Nat.lt_or_ge t s).elim (fun h => (h0 t a h).base D C) fun h => (h9 t h a').base, .inr ⟨s, ⟨h1, h6⟩, h4, h9⟩⟩

/-- **With a nearer follower in front of it `f` is never called off the home line**, and no other follower is: so from a `FlatFirstStart` in which `f` is not the nearest follower of its half, the start is over in time or another follower is called **while `f` is still on `Z`**. -/
theorem flatFirst_far (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (fF : f ∈ F) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (flatFirstEpochs w.1.n N) u T) (G : FlatFirstStart r α c b b' l l' f Z u) (hβ : Base w.1.n β) (of : Own β (plc r α c 0 f).1) (g1 : Fo r α c g) (g2 : Own β (plc r α c 0 g).1)
    (lt : |(plc r α c 0 g).1 - β| < |(plc r α c 0 f).1 - β|) : ∃ τ k, (u ≤ τ ∧ τ < T) ∧ FlatFirstCalled r α c l l' f k Z τ ∧ ∀ t, u ≤ t → t ≤ τ → FlatFirstBase r α c l l' f Z t ∧ (plc r α c t f).2 = Z := by
  have D := O.duo
  obtain ⟨τ, k, ⟨h1, h2⟩, h3, h10, h4 | ⟨s, ⟨h4, h5⟩, h6, h7⟩⟩ := flatFirst_called O n8 C fF hB hN hE G
  · exact ⟨τ, k, ⟨h1, h2⟩, h3, fun t a a' => ⟨h10 t a a', h4 t a a'⟩⟩
  exfalso
  have gf : g ≠ f := fun h => lt_irrefl _ (h ▸ lt)
  have off : ∀ t, s ≤ t → t ≤ τ → (plc r α c t g).2 ≠ rowOf w.1.col Z g := fun t a a' h => by
    have h8 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    rw [((h7 t a a').base.foll g g1 gf).1, row_val] at h
    linarith
  have key : ∀ t, s ≤ t → t ≤ τ → Z - 1 / 2 < (tgt r α c t f).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h6
    | succ q hq ih =>
      intro h
      have ih := ih (by omega)
      have Gq := h7 q hq (by omega)
      rcases D.one q f with ⟨-, -, -, -, e2⟩ | ⟨hl, idle, -, -⟩
      · rw [e2]; exact ih
      · rcases Gq.base.look O (by omega) n8 C fF (Gq.no_home D n8) hl Gq.base.one.1 with h8 | ⟨⟨β', p, q', ⟨hp, o⟩, -, -, near, -⟩, -⟩
        · rw [h8, ← idle]; exact ih
        · obtain rfl := flatFirst_half D hp.1 hβ Gq.base.one.1 o of
          exact absurd (near g g1 g2 lt) (off q hq (by omega))
  have Gt := h7 τ h5 le_rfl
  have hi := (key τ h5 le_rfl).trans_le Gt.aim.2
  have ff := (D.inner τ Gt.base.one.1).foll
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  rcases h3.spot with h8 | h8 | ⟨β₁, p, hp, o, hs, -⟩
  · exact Gt.below.ne h8
  · rw [row_val] at h8; linarith
  obtain rfl := flatFirst_half D hp.1 hβ Gt.base.one.1 o of
  obtain ⟨⟨k1, kf⟩, ⟨k2, k3⟩, ⟨β₂, p₂, q, ⟨hp₂, o₂⟩, ⟨q1, q2⟩, hs₂, -⟩⟩ := (⟨h3.foll, h3.look, h3.call⟩ : _ ∧ _ ∧ _)
  have hT := (D.look k2).2.2
  have tm : Team (plc r α c τ) w.1.col e := SevenLastMono.team_in D (not_lt.1 fun z => k3 (SevenLastMono.out_stay O h2.le (D.inner τ k1) hT (D.lead τ) z))
    (not_lt.1 fun z => k3 (SevenLastMono.out_stay O h2.le (D.inner τ k1) hT (D.lead' τ) z))
  have fk := (D.inner τ k1).foll
  have other : ¬ Own β₁ (plc r α c 0 k).1 := fun h => by
    obtain rfl := flatFirst_half D hp₂.1 hβ k1 o₂ h
    obtain rfl := tm.lead_one hp hp₂
    refine kf (tm.foll_inj fk ff (SevenLowWide.sig_tells hβ (tm.onCol fk) (by rwa [D.column τ k1]) fk q1 q2 (tm.onCol ff) (by rwa [D.column τ Gt.base.one.1]) ff (rk_pos (mem_palette _ f)) (rk_le _ _)
      (congrArg Prod.fst (hs₂.symm.trans hs))).1)
  obtain ⟨d, v, X, hd, e1, hI⟩ := h3.view
  subst e1
  refine off τ h5 le_rfl (flatFirst_reach tm hp (fun j fj oj => hd j (fun h => other ?_) fj) ff (by rwa [D.column τ Gt.base.one.1]) hs (D.inner τ g1).foll (by rwa [D.column τ g1])
    (by rw [D.column τ g1, D.column τ Gt.base.one.1]; exact lt) hI)
  rw [← h, ← D.column τ (D.inner 0 (inner_of tm fj))]; exact oj

/-! ## 7. The residual -/

/-- **What makes a `FlatRankLeft` state a state of item (1)**: only `f` is pending, its target is below the level, and both leaders are at rest on their bases. -/
structure FlatFirstOnly (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (Z : ℝ) (u : ℕ) : Prop where
  rest : ∀ j, j ≠ f → tgt r α c u j = plc r α c u j
  aim : (tgt r α c u f).2 < Z
  home : (plc r α c u l).1 = b
  home' : (plc r α c u l').1 = b'

theorem flatFirst_start (D : Duo r α c e b b' l l') (h : FlatRankLeft r α c e b b' l l' F H f u) (h' : FlatFirstOnly r α c b b' l l' f (H - 5 / 2) u) : f ∈ F ∧ FlatFirstStart r α c b b' l l' f (H - 5 / 2) u := by
  have L := h.still.still.low
  obtain ⟨fF, f1⟩ : f ∈ F ∧ Fo r α c f := by
    obtain ⟨M, S | S⟩ := L.slid
    · exact ⟨S.fF, D.inner 0 S.ff⟩
    · exact ⟨S.fF, D.inner 0 S.ff⟩
  have ne := flatDeep_ne D f1
  exact ⟨fF, fun j hj => ⟨L.line.1 j (D.inner u hj), h'.rest j⟩, ⟨f1, (L.band f f1).1, h'.aim⟩, ⟨flatDeep_end D.b0 L.line.2.1 h'.home, h'.rest l ne.1.symm⟩,
    flatDeep_end D.b0' L.line.2.2 h'.home', h'.rest l' ne.2.symm⟩

/-- **What is left of `FlatRankLeft`**: the same state, and if it is one of item (1), another follower is called up to `T`, as in `flatFirst_called`.  This last part speaks of a later state. -/
structure FlatFirstLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) (H : ℝ) (f : Fin w.1.n) (u T : ℕ) : Prop where
  rank : FlatRankLeft r α c e b b' l l' F H f u
  called : FlatFirstOnly r α c b b' l l' f (H - 5 / 2) u → ∃ τ k, (u ≤ τ ∧ τ < T) ∧ FlatFirstCalled r α c l l' f k (H - 5 / 2) τ

/-- **What `FlatFirstLeft` takes out of `FlatRankLeft` is over in time.** -/
theorem flatFirst_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (flatFirstEpochs w.1.n N) u T)
    (h : FlatRankLeft r α c e b b' l l' F H f u) : FlatFirstLeft r α c e b b' l l' F H f u T := by
  refine ⟨h, fun h' => ?_⟩
  obtain ⟨fF, S⟩ := flatFirst_start O.duo h h'
  obtain ⟨τ, k, h1, h2, -⟩ := flatFirst_called O n8 h.still.still.low.crew fF hB hN hE S
  exact ⟨τ, k, h1, h2⟩

/-- **A `Strayed` state at a `HalfAway`**, even `n ≥ 8`, two colours: over in time, or `FlatFirstLeft` at some later state. -/
theorem over_or_flatFirstLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (A : HalfAway r α c b b' l l' H s) (L : Strayed r α c e b b' l l' F H s) (hE : r.EpochsBetween (flatRankEpochs J N + flatFirstEpochs w.1.n N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ u f, s ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c s g) ∧ FlatFirstLeft r α c e b b' l l' F H f u T := by
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have l2 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u h h' => hO ⟨u, h, h'⟩⟩
  obtain ⟨u, f, h1, h2, h3, h4, h5⟩ := (over_or_flatRankLeft D hκ hF hB hN hJ A L hE₁).resolve_left fun ⟨u, h1, h2⟩ => hO ⟨u, h1.trans l2, h2⟩
  exact .inr ⟨u, f, h1, h2.trans l2, h3, h4, flatFirst_left O n8 hB hN (epochs_earlier h2 hE₂) h5⟩

end time

end SevenLastHomeOutFlatFirst

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
