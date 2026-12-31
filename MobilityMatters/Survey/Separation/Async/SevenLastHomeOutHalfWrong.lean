module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfAway

@[expose] public section

/-!
# Even teams, case B with both leaders home: one wrong old target on a follower's own row, two colours

Hub task 7940, after 7923 (`SevenLastHomeOutHalfAway.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

**The question.**  `SevenLastHomeOutHalfAway.lean` leaves the residual `HalfWrong`: the other leader `l'` looks from its end `(b', H)`, the places are those of a service on `H`, and some old target is wrong.  Its run `away_reached` reaches such a state,
and it was open whether the start is over in time from there.  In that run a follower rests on its own row and has an old target one unit lower, given by an earlier wrong signal.

**The answer for this kind of state is yes**, with two colours.  `LoneWrong` is the class: exactly one follower `f` has a wrong old target; `f` is on its own row, its target is at least `1/2` and less than `3/2` lower; some other follower has the colour of `f`,
and the leader `l` of the half of `f` has not; everything else is orderly.  Then the start is over within `1 + darkEpochs J N` epochs (`over_of_lone`).  So **every admitted run through the state of `away_reached` is over in time** (`met_over`).

**Why.**  *Phase 1* (`LoneWrong.next`): as long as `f` has not left its row, all other robots see the places of an orderly state, so they behave as if the wrong target were not there (`Service.inOrder_look`, `Service.inOrder_stop`).  *Phase 2*: just after `f`
has left, the state is `Fallen`: of the other followers at most two are under way, so for `n ≥ 8` at least three rest on `H` or on their rows, the *marks*.  They forbid every service view, and they fix the level of every final phase at `H`.  In a final phase under
`H` the follower `f` is below its row, so it calls the leader of its own half, and that leader must have the colour of `f`.  Hence `l'` never has a good view (`Fallen.blind`), a good view of `l` keeps it on its base column (`Fallen.good`), no other follower moves
again (`Fallen.still`), and `f` keeps its band (`Fallen.falls`).  So `Fallen` is kept for ever, and a leader without good views ends the start in time (`SevenLastAloneAfter.dark_over`).

The hand analysis of the task said that all marks on `H` may be lost while `f` sleeps.  This does not matter here: a follower at rest on its own row under `H` is as good a mark as one on `H`.

## The smaller residual

`HalfWrongLeft` is `HalfWrong` without `LoneWrong` for either half, a condition on one state.  It is contained in `HalfWrong` (its field `wrong`), and it is strictly smaller: `left_smaller` gives an admitted run from rest with `HalfWrong` at a time `σ`, not over up to `σ`,
and not `HalfWrongLeft` at `σ`.  So the states taken out are not only states that are already over.  `HomeHalfLeft` is the residual of case B with both leaders home that results.

## Status

The names of hypotheses.  *Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, `Duo` and not over up to `T`; with *`ht`*, `t ≤ T`.  *Eight*: `n8`, `n ≥ 8`.  *Two*: `hκ`, exactly two colours.
*Frame*: `hF`.  *Low*: `hB`.  *Sizes*: `hN`, `hJ`.  *Team*: `h : Team` for the places.  *Even*: `ho`.  *Fallen*: `S : Fallen` for places and targets.  *No wait*: `hW`, no complete break.  *Lone*: `L : LoneWrong` at the time in question.  *Met*: `h : AwayMet r σ`.

| Statement | Hypotheses | Status |
|---|---|---|
| `sig_inside`, `sig_level`, `reach_le` | Team; a base; followers of its half; ranks from `1` to the number of colours (for `reach_le` the colours of the view are in the palette) | PROVED |
| `pat_of_final` | a final phase of `Shown`; the followers in `V` shown right | PROVED |
| `look_pat` | Team, Even; one look of a follower; both leaders on their base columns | PROVED |
| `row_val`, `mix_ge`, `Lane.mix`, `pick`; `two_ranks` | none, or the bounds in the statement (`Lane.mix`: the base is not `0`); Two, a colour of the palette | PROVED: helpers |
| `Fallen.lane_of`, `l_ne`, `high`, `sent`, `one_down`; `Fallen.triple`, `couple` | Fallen, Team (Even for `lane_of`, `high`, `sent`), and the leaders, followers and signals named in the statement; Fallen | PROVED: helpers |
| `look_one`, `tgt_keep`, `move_all` | one look at the time in question; the second also Duo; the last Duo and no look | PROVED: helpers, one event |
| `Fallen.low`; `Fallen.no_home` | Fallen; the second also Two | PROVED |
| `Fallen.svc`; `Fallen.no_service` | Fallen, Team, Even; a service view, `f` and the mark shown right; the second Two, and all followers shown right | PROVED |
| `Fallen.rows`, `top_of`, `not_below`, `not_above`, `calls` | Fallen, a `Pat`; Team, Even where stated; `f`, or the marks named, in `V`; `top : Z < H + 5 / 4` | PROVED |
| `Fallen.on_base`; `Fallen.final` | Fallen, a final phase, `f` and one mark shown right; the second Team, Even, all followers shown right | PROVED |
| `Fallen.blind` | Fallen, Team, Even, Two | PROVED: `l'` has no good view |
| `Fallen.good` | Fallen, Team, Even, Two, No wait; a good look of `l` | PROVED |
| `Fallen.still`; `Fallen.falls` | Fallen, Team, Even, Two, No wait; one look of a follower that is not `f`; of `f`, idle | PROVED |
| `bad_high` | `n ≥ 5`; a leader strictly inside, at most `1/3` below `H`, one look with a bad view; no home line, No wait; a follower more than `3/2` below `H` | PROVED |
| `lane_of_order`, `floor_of_order`, `rest_of_order`, `marks_of_order`, `order_look` | an orderly state; Team (not `floor_of_order`); Even for the third and fourth, Eight and the two leaders for the fourth; one look of an idle robot for the last | PROVED |
| `LoneWrong.next` | Lone, Duo, Eight | PROVED, one event |
| `bad_lane`; `Fallen.next` | Open, `ht`; a bad look of `l'` in its lane, no home line, a follower more than `3/2` below `H`; Fallen, Two | PROVED, one event |
| `Fallen.dark` | Fallen at `s`, Open, Two, a mark | PROVED, over time |
| **`over_of_lone`** | Duo, Eight, Two, Frame, Low, Sizes, Lone at `s`; `halfWrongEpochs J N` epochs from `s` to `T` | PROVED: over by `T` |
| **`over_or_left`** | Duo, Eight, Two, Frame, Low, Sizes; `HalfWrong` at `t`; `halfWrongEpochs J N` epochs from `t` to `T` | PROVED: over by `T`, or `HalfWrongLeft` at `t` |
| `lone_of_rest` | `HalfAway` at `t`, Duo; the fields of `LoneWrong` on `f`, `g` and `l`; `rest`: every robot but `f` is at its target | PROVED |
| `LeftStep.wrongStep` | `LeftStep` | PROVED: containment |
| `over_or_homeHalfLeft` | the hypotheses of `SevenLastHomeOutHalfAway.over_or_homeHalfWrong`: Duo, Eight, Frame, Low, Sizes, `K` (`RestRooted` at `s`), `st`, `first`, `St` (first last step at `t`), `home`, `home'`, `off`, `hE₁`, `hE₂`; and Two, `hE₃` (`halfWrongEpochs J N` epochs from `T` to `T'`) | PROVED: over by `T'`, or `HomeHalfLeft` for one of the leaders |
| `met_lone`, `origin_low` | Met | PROVED |
| **`met_over`** | Met; `24 + 2 δ ≤ N δ`, `29 ≤ J δ`; `halfWrongEpochs J N` epochs from `σ` to `T` | PROVED: over by `T` |
| **`left_smaller`** | `0 < δ ≤ 1/50` | PROVED: the residual is strictly smaller |
| `Lane`, `Fallen`, `Pat`, `LoneWrong`, `HalfWrongLeft`, `LeftStep`, `HomeHalfLeft`, `halfWrongEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.

**Not covered here.**

* **`HalfWrong` with two colours in full** (item (1) of the task).  Open in `HalfWrongLeft`, neither proved nor refuted:
  * the wrong follower is not on its own row: it is on `H`, or between `H` and its row, or below its row;
  * it is on its row, but its target is higher than its place, or less than `1/2` below it, or `3/2` or more below it;
  * the leader of its half has its colour, so that this leader may read a final phase with a last signal of `f`;
  * no other follower has its colour;
  * two or more followers with wrong old targets;
  * the leader `l` with a way that is no `RightLead`, for example straight up from its end.
* **Which of these cases occur**: neither a run is given nor a proof that there is none.
* **Whether `HalfAway` occurs after a first last step of case B** with both leaders home and the target of `l'` outside (item (2)).  The run used here starts from rest, and nothing is stated about last steps in it.
* **Three or more colours** (item (3)): `over_of_lone` and all that follows from it need exactly two.
* `met_over` is for the runs through the state of `away_reached`: `n = 8`, the colours in the order there, and `δ ≤ 1/50` for their existence.
* **`HalfStuck`**, the other alternative of `LeftStep`: taken over.
* Everything else that `SevenLastHomeOutHalfAway.lean` and `SevenLastHomeOutHalfServed.lean` list as not covered: the rest of `StuckOld` and `SoonOld`; `Reunion`; `Apart` leaders with one of them inside; `Dip`; `Meets` in the cases named there; `Back`; `Ended`; `OldLead`;
  `Falsely`; `InLess`; a leader off its base column at the last step; case C; `n = 6`, odd teams, case A2.1.  So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutHalfWrong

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
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (fullEpochs)
open SevenLastHomeOutHalf (halfEpochs steepMoves)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutHalfAway

/-! ## 1. Places and targets after the wrong follower has left its row -/

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β H Z v X ρ : ℝ} {i j k k' p l l' f g : Fin n} {a : Fin m} {z : ℝ × ℝ}
  {c d : Fin n → Fin m} {M : Finset (Fin n)} {V : Fin n → Prop}

theorem row_val (col : Fin n → Fin m) (H : ℝ) (j : Fin n) : rowOf col H j = H - ((rk (palette col) (col j) : ℝ) + 1 / 2) := rfl

/-- With two colours the ranks are `1` and `2`. -/
theorem two_ranks (hκ : (palette col).card = 2) (ha : a ∈ palette col) : (rk (palette col) a : ℝ) = 1 ∨ (rk (palette col) a : ℝ) = 2 := by
  have h1 := rk_pos ha
  have h2 := rk_le (palette col) a
  have : rk (palette col) a = 1 ∨ rk (palette col) a = 2 := by omega
  rcases this with h | h <;> rw [h] <;> norm_num

/-- A leader at a signal point is strictly inside and not above the level. -/
theorem sig_inside (hb0 : β ≠ 0) (hb : Base n β) (h : Team x col e) (hf : Foll n (x i).1) (ho : Own β (x i).1) {q : ℕ} (k1 : 1 ≤ q) (k2 : q ≤ (palette col).card)
    (hs : x p = sig n (palette col).card β Z (x i).1 q) : offs β (x p).1 < 0 ∧ (x p).2 ≤ Z := by
  obtain ⟨s, a, d, hs2, ha, hd, -, hs1, he⟩ := sig_form hb (h.onCol hf) ho hf k1 k2
  rw [hs, he Z]
  refine ⟨?_, by simp only; linarith⟩
  unfold offs
  rw [ite_eq_right hb0, hs1 hb0]
  simp only
  rcases hs2 with rfl | rfl <;> nlinarith

/-- A signal point for one follower and one rank fixes its level, whatever follower and rank it is for. -/
theorem sig_level (hb : Base n β) (h : Team x col e) (hf : Foll n (x i).1) (ho : Own β (x i).1) {q q' : ℕ} (k1 : 1 ≤ q) (k2 : q ≤ (palette col).card)
    (hf' : Foll n (x k).1) (ho' : Own β (x k).1) (k1' : 1 ≤ q') (k2' : q' ≤ (palette col).card)
    (hs : sig n (palette col).card β X (x i).1 q = sig n (palette col).card β Z (x k).1 q') : X = Z := by
  obtain ⟨s, a, d, hs2, ha, hd, had, -, he⟩ := sig_form hb (h.onCol hf) ho hf k1 k2
  obtain ⟨s', a', d', hs2', ha', hd', had', -, he'⟩ := sig_form hb (h.onCol hf') ho' hf' k1' k2'
  rw [he X, he' Z] at hs
  have e1 : β + s * a = β + s' * a' := congrArg Prod.fst hs
  have e2 : X - d = Z - d' := congrArg Prod.snd hs
  have ea : a = a' := by
    rcases hs2 with rfl | rfl <;> rcases hs2' with rfl | rfl <;> linarith
  have ed : d ^ 2 = d' ^ 2 := by rw [ea] at had; linarith
  have : d = d' := (pow_left_inj₀ hd.le hd'.le two_ne_zero).1 ed
  linarith

/-- A leader that reaches its place in a service is not above the level. -/
theorem reach_le (h : Team x col e) (hc : ∀ j, c j ∈ palette col) (hb : Base n β) {q : ℝ × ℝ} (hR : Reach n (palette col) (Shown x c v) β X q) : q.2 ≤ X := by
  rcases hR with rfl | ⟨q', hq, hf, ho, ⟨s, s0, s1, -, h2⟩, -⟩
  · exact le_rfl
  · obtain ⟨j, rfl⟩ := SevenLastBadInside.Shown.ex hq
    obtain ⟨σ, a, d, _, _, hd, _, _, he⟩ := sig_form hb (h.onCol hf) ho hf (rk_pos (hc j)) (rk_le (palette col) (c j))
    have h3 : (sigOf n (palette col) β X (((x j).1, (x j).2 - v), c j)).2 = X - d := congrArg Prod.snd (he X)
    rw [h3] at h2
    nlinarith

/-- **Where a leader is**, place and target: at most `1/3` below `H`, or not inside; and not above `H`. -/
def Lane (β H : ℝ) (u z : ℝ × ℝ) : Prop := ((H - 1 / 3 ≤ u.2 ∧ H - 1 / 3 ≤ z.2) ∨ (0 ≤ offs β u.1 ∧ 0 ≤ offs β z.1)) ∧ u.2 ≤ H ∧ z.2 ≤ H

/-- **The state after the wrong follower `f` has left its row downwards**: places `x` and targets `y`.  `f` belongs to the half of `b`, `g` has its colour and the leader `l` of its half has not; `f` is less than `3/2` below its row, and its
target is so too and at least `1/2` below.  At least three other followers, the *marks* `M`, rest on `H` or on their rows.  No follower but `f` is more than `1/4` below its row, and the leaders are in their lanes. -/
structure Fallen (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (b b' : ℝ) (l l' f g : Fin n) (M : Finset (Fin n)) (H : ℝ) : Prop where
  ld : Leads x b l
  ld' : Leads x b' l'
  ne : b ≠ b'
  b0 : b ≠ 0
  b0' : b' ≠ 0
  ff : Inner n (x f).1
  own : Own b (x f).1
  fg : Inner n (x g).1
  gf : g ≠ f
  mate : col g = col f
  lead : col l ≠ col f
  three : 3 ≤ M.card
  mark : ∀ k ∈ M, k ≠ f ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k)
  floor : ∀ j, j ≠ f → Inner n (x j).1 → rowOf col H j - 1 / 4 ≤ (x j).2 ∧ rowOf col H j - 1 / 4 ≤ (y j).2
  place : rowOf col H f - 3 / 2 < (x f).2 ∧ (x f).2 < rowOf col H f
  aim : rowOf col H f - 3 / 2 < (y f).2 ∧ (y f).2 ≤ rowOf col H f - 1 / 2
  lane : Lane b H (x l) (y l)
  lane' : Lane b' H (x l') (y l')

/-- **A final phase** read under `Z` from the followers in `V`, when the robots have the colours `d`: every follower is within `1/4` of its row; one that is off calls a leader of its colour as the closest of its colour; those that are off
have one colour. -/
structure Pat (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (V : Fin n → Prop) (d : Fin n → Fin m) (Z : ℝ) : Prop where
  near : ∀ j, V j → Foll n (x j).1 → |gap col x Z j| ≤ 1 / 4
  call : ∀ j, V j → Foll n (x j).1 → gap col x Z j ≠ 0 → ∃ β p, Leads x β p ∧ d p = col j ∧ Towards x β j (gap col x Z j) ∧
    ∀ k, V k → Foll n (x k).1 → col k = col j → |(x j).1 - β| ≤ |(x k).1 - β|
  one : ∀ j k, V j → V k → Foll n (x j).1 → Foll n (x k).1 → gap col x Z j ≠ 0 → gap col x Z k ≠ 0 → col j = col k

theorem pat_of_final (hF : InFinal n (palette col) (Shown x c v) X) (hc : ∀ j, V j → c j = col j) : Pat col x V c (X + v) := by
  have offs : ∀ j, V j → off (palette col) X (((x j).1, (x j).2 - v), c j) = gap col x (X + v) j := fun j hj => by
    unfold off gap rowOf row; rw [hc j hj]; ring
  refine ⟨fun j hj hf => ?_, fun j hj hf h0 => ?_, fun j k hj hk hf hf' h0 h0' => ?_⟩
  · rw [← offs j hj]; exact (hF.1 _ (SevenLastBadInside.Shown.mem j) hf).1
  · obtain ⟨-, ⟨β, q, hq, hw, h1, hb, h2, h3⟩, -⟩ := (hF.1 _ (SevenLastBadInside.Shown.mem j) hf).2 (by rw [offs j hj]; exact h0)
    obtain ⟨p, rfl⟩ := SevenLastBadInside.Shown.ex hq
    rw [offs j hj] at h3
    exact ⟨β, p, ⟨hb, hw⟩, h1.trans (hc j hj), h3, fun k hk hkf hkc => h2 _ (SevenLastBadInside.Shown.mem k) hkf (by show c k = c j; rw [hc k hk, hc j hj, hkc])⟩
  · have := ((hF.1 _ (SevenLastBadInside.Shown.mem k) hf').2 (by rw [offs k hk]; exact h0')).1 _ (SevenLastBadInside.Shown.mem j) hf (by rw [offs j hj]; exact h0)
    have this : c j = c k := this
    rwa [hc j hj, hc k hk] at this

/-- **One look of a follower while the leaders are on their base columns**: it stays, or it takes a colour `a` for its own, reads a final phase from the other followers, is itself within `1/4` of the row of `a`, and goes towards a height
within `1/4` of this row.  `SevenLastFalls.look_read` with the clause `Pat.one` added. -/
theorem look_pat (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, a ∈ palette col ∧ Pat col x (· ≠ i) col X ∧ |(x i).2 - row X (rk (palette col) a)| ≤ 1 / 4 ∧
      ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧ |s| ≤ 1 / 4 := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, hL⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have P : Pat col x (· ≠ i) col (X + (x i).2) := by
    refine ⟨fun f hfi hf => ?_, fun f hfi hf h0 => ?_, fun f k hfi hki hf hk h0 h0' => ?_⟩
    · rw [← offs f]; exact (hP _ (mem hfi) hf).1
    · have h1 := hP _ (mem hfi) hf
      rw [offs f] at h1
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have h2 := hC.2.2
      rw [offs f] at h2
      exact ⟨β, p, hp, hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp), h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc⟩
    · exact hL _ (mem hfi) _ (mem hki) hf hk (by rw [offs f]; exact h0) (by rw [offs k]; exact h0')
  have near : |(x i).2 - row (X + (x i).2) (rk (palette col) a)| ≤ 1 / 4 := by rw [← offi]; exact (hP _ own hi).1
  rcases hS with ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · exact .inr ⟨a, _, ha, P, near, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), by norm_num [abs_of_pos]⟩
  · exact .inr ⟨a, _, ha, P, near, β, 1 / 4, b0, b1, aim _ (by rw [ht]), by norm_num [abs_of_pos]⟩
  · exact .inl (stay ht)
  · exact .inr ⟨a, _, ha, P, near, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), by norm_num⟩

namespace Fallen

variable (S : Fallen col x y b b' l l' f g M H)

include S

theorem low : (x f).2 < H - 3 / 2 := by
  have h1 := S.place.2
  have h2 := rowOf_le col H f
  linarith

/-- The two leaders are the only ones, and each is in its lane. -/
theorem lane_of (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) : β ≠ 0 ∧ Lane β H (x p) (y p) ∧ ((β = b ∧ p = l) ∨ (β = b' ∧ p = l')) := by
  rcases SevenColumnReturns.two_bases ho S.ld.1 S.ld'.1 S.ne.symm hp.1 with rfl | rfl
  · obtain rfl := h.lead_one hp S.ld; exact ⟨S.b0, S.lane, .inl ⟨rfl, rfl⟩⟩
  · obtain rfl := h.lead_one hp S.ld'; exact ⟨S.b0', S.lane', .inr ⟨rfl, rfl⟩⟩

theorem l_ne (h : Team x col e) : l ≠ l' := fun e' => S.ne (h.lead_base S.ld (e' ▸ S.ld'))

/-- A leader strictly inside is at most `1/3` below `H`. -/
theorem high (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hs : offs β (x p).1 < 0) : H - 1 / 3 ≤ (x p).2 :=
  (S.lane_of h ho hp).2.1.1.elim (fun h => h.1) fun h => absurd h.1 (not_le.2 hs)

/-- So a signal is given from a level that is at most `1/3` below `H`. -/
theorem sent (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hf : Foll n (x j).1) (hj : Own β (x j).1) (hs : x p = signalFor col x β Z j) : H - 1 / 3 ≤ Z := by
  obtain ⟨h1, h2⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h hf hj (rk_pos (mem_palette col j)) (rk_le _ _) hs
  linarith [S.high h ho hp h1]

theorem no_home (hκ : (palette col).card = 2) : ¬ ∃ Z, HomeX x Z := by
  rintro ⟨Z, hZ, -⟩
  obtain ⟨k, hk⟩ : M.Nonempty := Finset.card_pos.1 (by have := S.three; omega)
  obtain ⟨-, k1, -, k2⟩ := S.mark k hk
  have e1 := (hZ k k1).trans (hZ f S.ff).symm
  have e2 := (hZ g S.fg).trans (hZ f S.ff).symm
  have h1 := S.low
  have h2 := (S.floor g S.gf S.fg).1
  have h3 := S.place.2
  rw [row_val, S.mate] at h2
  rw [row_val] at h3
  rcases k2 with k2 | k2
  · linarith
  · rw [row_val] at k2
    rcases two_ranks hκ (mem_palette col k) with r | r <;> rcases two_ranks hκ (mem_palette col f) with r' | r' <;> rw [r] at k2 <;> rw [r'] at h2 h3 <;> linarith

/-- **What a service view says of a mark.**  The level is below `H`; the mark is on it, and then the level is low; or its leader holds a signal for it, and then the level is high. -/
theorem svc (h : Team x col e) (ho : ¬ Odd n) (hI : InService n (palette col) (Shown x c v) X) (cf : c f = col f) (hk : k ∈ M) (ck : c k = col k) :
    X + v < H ∧ (((x k).2 = X + v ∧ X + v ≤ H - 3 / 2) ∨ ∃ β p, Leads x β p ∧ Own β (x k).1 ∧ x p = signalFor col x β (X + v) k ∧
      rowOf col (X + v) k < (x k).2 ∧ (x k).2 < X + v ∧ H - 1 / 3 ≤ X + v) := by
  have hr := rank_ge col f
  have h3 := S.place.2
  have lt : X + v < H := by
    rcases svc_foll cf S.ff.foll hI with h1 | h1 | ⟨-, -, -, -, -, h1, -⟩ <;> rw [row_val] at * <;> linarith
  refine ⟨lt, ?_⟩
  obtain ⟨-, k1, -, k2⟩ := S.mark k hk
  have hr' := rank_ge col k
  have k3 : (x k).2 = H ∨ (x k).2 = H - ((rk (palette col) (col k) : ℝ) + 1 / 2) := k2
  rcases svc_foll ck k1.foll hI with h1 | h1 | ⟨β, p, hp, hb, hs, h1, h2⟩
  · rcases k3 with k3 | k3
    · linarith
    · exact .inl ⟨h1, by linarith⟩
  · rw [row_val] at h1
    rcases k3 with k3 | k3 <;> linarith
  · exact .inr ⟨β, p, hp, hb, hs, h1, h2, S.sent h ho hp k1.foll hb hs⟩

/-- Two marks cannot both be on the way down in one half. -/
theorem one_down (h : Team x col e) (hk : k ∈ M) (hk' : k' ∈ M) (hne : k ≠ k') (hp : Leads x β p) (o : Own β (x k).1) (o' : Own β (x k').1)
    (hs : x p = signalFor col x β Z k) (hp' : Leads x β j) (hs' : x j = signalFor col x β Z k') : False := by
  obtain rfl := h.lead_one hp hp'
  exact hne (h.signal_inj (Ξ := Z) hp.1 (S.mark k hk).2.1.foll o (S.mark k' hk').2.1.foll o' zero_le_one le_rfl (by rw [onWay_one, ← hs, hs'])).2

/-- Three marks. -/
theorem triple : ∃ k₁ ∈ M, ∃ k₂ ∈ M, ∃ k₃ ∈ M, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ :=
  Finset.two_lt_card.1 (show 2 < M.card from S.three)

/-- Two marks that are not `i`. -/
theorem couple (i : Fin n) : ∃ k₁ ∈ M, ∃ k₂ ∈ M, k₁ ≠ k₂ ∧ k₁ ≠ i ∧ k₂ ≠ i := by
  have h2 : 1 < (M.erase i).card := by
    have := Finset.pred_card_le_card_erase (s := M) (a := i); have := S.three; omega
  obtain ⟨f, hf, f', hf', ne⟩ := Finset.one_lt_card.1 h2
  obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hf
  obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hf'
  exact ⟨f, h5, f', h7, ne, h4, h6⟩

/-- **No service is read** if all followers are shown right. -/
theorem no_service (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hc : ∀ j, Foll n (x j).1 → c j = col j) :
    ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have cf := hc f S.ff.foll
  have key := fun k (hk : k ∈ M) => (S.svc h ho hI cf hk (hc k (S.mark k hk).2.1.foll)).2
  by_cases hq : ∃ k ∈ M, (x k).2 = X + v ∧ X + v ≤ H - 3 / 2
  · obtain ⟨k, hk, h1, h2⟩ := hq
    have h3 := S.place
    have h4 := (S.floor g S.gf S.fg).1
    rw [row_val] at h3 h4
    rw [S.mate] at h4
    have k2 : (x k).2 = H ∨ (x k).2 = H - ((rk (palette col) (col k) : ℝ) + 1 / 2) := (S.mark k hk).2.2.2
    have hf : (x f).2 = X + v := by
      rcases svc_foll cf S.ff.foll hI with h5 | h5 | ⟨β, p, hp, hb, hs, -⟩
      · exact h5
      · rw [row_val] at h5; linarith
      · linarith [S.sent h ho hp S.ff.foll hb hs]
    rcases svc_foll (hc g S.fg.foll) S.fg.foll hI with h5 | h5 | ⟨β, p, hp, hb, hs, -⟩
    · rcases k2 with k2 | k2
      · linarith
      · rcases two_ranks hκ (mem_palette col k) with r | r <;> rcases two_ranks hκ (mem_palette col f) with r' | r' <;> rw [r] at k2 <;> rw [r'] at h3 h4 <;> linarith
    · rw [row_val, S.mate] at h5
      linarith [rank_ge col f]
    · linarith [S.sent h ho hp S.fg.foll hb hs]
  · push Not at hq
    have key := fun k (hk : k ∈ M) => (key k hk).resolve_left fun h => absurd h.2 (not_le.2 (hq k hk h.1))
    obtain ⟨k₁, h1, k₂, h2, k₃, h3, n1, n2, n3⟩ := S.triple
    obtain ⟨β₁, p₁, l1, o1, s1, -⟩ := key k₁ h1
    obtain ⟨β₂, p₂, l2, o2, s2, -⟩ := key k₂ h2
    obtain ⟨β₃, p₃, l3, o3, s3, -⟩ := key k₃ h3
    have d1 : β₁ ≠ β₂ := by rintro rfl; exact S.one_down h h1 h2 n1 l1 o1 o2 s1 l2 s2
    have d2 : β₁ ≠ β₃ := by rintro rfl; exact S.one_down h h1 h3 n2 l1 o1 o3 s1 l3 s3
    have d3 : β₂ ≠ β₃ := by rintro rfl; exact S.one_down h h2 h3 n3 l2 o2 o3 s2 l3 s3
    exact (SevenColumnReturns.two_bases ho l1.1 l2.1 d1.symm l3.1).elim (fun h => d2 h.symm) fun h => d3 h.symm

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
  have h2 := S.place.2
  unfold gap at h1; rw [row_val] at h1 h2; linarith

/-- **The level is not below `H`**: two marks above their rows would call across, both as the closest one. -/
theorem not_below (h : Team x col e) (ho : ¬ Odd n) (P : Pat col x V d Z) (top : Z < H + 5 / 4) (hk : k ∈ M) (vk : V k) (hk' : k' ∈ M) (vk' : V k') (hne : k ≠ k') : H ≤ Z := by
  by_contra lt
  have lt := not_le.1 lt
  have g1 := (S.rows P top hk vk).2
  have g2 := (S.rows P top hk' vk').2
  have f1 := (S.mark k hk).2.1.foll
  have f2 := (S.mark k' hk').2.1.foll
  have n1 : gap col x Z k ≠ 0 := by rw [g1]; linarith
  have n2 : gap col x Z k' ≠ 0 := by rw [g2]; linarith
  have hc := P.one k k' vk vk' f1 f2 n1 n2
  obtain ⟨β, p, hp, -, t1, c1⟩ := P.call k vk f1 n1
  obtain ⟨β', p', hp', -, t2, c2⟩ := P.call k' vk' f2 n2
  have t1 : ¬ Own β (x k).1 := t1.elim (fun h => by linarith [h.1]) fun h => h.2
  have t2 : ¬ Own β' (x k').1 := t2.elim (fun h => by linarith [h.1]) fun h => h.2
  have c1 := c1 k' vk' f2 hc.symm
  have c2 := c2 k vk f1 hc
  by_cases hb : β = β'
  · subst hb
    exact hne (h.foll_inj f1 f2 (dist_one ho hp.1 (h.onCol f1) (h.onCol f2) (le_antisymm c1 c2)))
  · have o : Own β' (x k).1 := by_contra fun o => hb (not_own_one hp.1 hp'.1 t1 o)
    exact absurd (own_closer hp'.1 (h.onCol f1) o t2) (not_lt.2 c2)

/-- **The level is not above `H`** if three marks are seen: they would call in their own halves, and two of them have one half. -/
theorem not_above (h : Team x col e) (ho : ¬ Odd n) (P : Pat col x V d Z) (top : Z < H + 5 / 4) (all : ∀ k ∈ M, V k) : Z ≤ H := by
  by_contra lt
  have lt := not_le.1 lt
  have key : ∀ k ∈ M, ∃ β, Base n β ∧ ∀ k' ∈ M, |(x k).1 - β| ≤ |(x k').1 - β| ∧ Own β (x k).1 := fun k hk => by
    have f1 := (S.mark k hk).2.1.foll
    have n1 : gap col x Z k ≠ 0 := by rw [(S.rows P top hk (all k hk)).2]; linarith
    obtain ⟨β, p, hp, -, t1, c1⟩ := P.call k (all k hk) f1 n1
    refine ⟨β, hp.1, fun k' hk' => ?_⟩
    have f2 := (S.mark k' hk').2.1.foll
    have g1 := (S.rows P top hk (all k hk)).2
    refine ⟨c1 k' (all k' hk') f2 (P.one k' k (all k' hk') (all k hk) f2 f1 (by rw [(S.rows P top hk' (all k' hk')).2]; linarith) n1), t1.elim (fun h => h.2) fun h => by linarith [h.1]⟩
  have two : ∀ {k k' β}, k ∈ M → k' ∈ M → k ≠ k' → Base n β → |(x k).1 - β| ≤ |(x k').1 - β| → |(x k').1 - β| ≤ |(x k).1 - β| → False := fun {k k' β} hk hk' hne hb c1 c2 => by
    have f1 := (S.mark k hk).2.1.foll
    have f2 := (S.mark k' hk').2.1.foll
    exact hne (h.foll_inj f1 f2 (dist_one ho hb (h.onCol f1) (h.onCol f2) (le_antisymm c1 c2)))
  obtain ⟨k₁, h1, k₂, h2, k₃, h3, n1, n2, n3⟩ := S.triple
  obtain ⟨β₁, l1, o1⟩ := key k₁ h1
  obtain ⟨β₂, l2, o2⟩ := key k₂ h2
  obtain ⟨β₃, l3, o3⟩ := key k₃ h3
  have d1 : β₁ ≠ β₂ := by rintro rfl; exact two h1 h2 n1 l1 (o1 _ h2).1 (o2 _ h1).1
  have d2 : β₁ ≠ β₃ := by rintro rfl; exact two h1 h3 n2 l1 (o1 _ h3).1 (o3 _ h1).1
  have d3 : β₂ ≠ β₃ := by rintro rfl; exact two h2 h3 n3 l2 (o2 _ h3).1 (o3 _ h2).1
  exact (SevenColumnReturns.two_bases ho l1 l2 d1.symm l3).elim (fun h => d2 h.symm) fun h => d3 h.symm

/-- **From the level `H` or higher `f` calls the leader of its half**, so this leader has the colour of `f` in the view. -/
theorem calls (h : Team x col e) (P : Pat col x V d Z) (vf : V f) (le : H ≤ Z) : d l = col f := by
  have h2 := S.place.2
  have g1 : gap col x Z f < 0 := by unfold gap; rw [row_val] at h2 ⊢; linarith
  obtain ⟨β, p, hp, hd, t1, -⟩ := P.call f vf S.ff.foll g1.ne
  have o : Own β (x f).1 := t1.elim (fun h => h.2) fun h => by linarith [h.1]
  obtain rfl := own_unique hp.1 S.ld.1 (h.onCol S.ff.foll) o S.own
  rwa [h.lead_one hp S.ld] at hd

/-- **A final phase that shows `f` and a mark right has all leaders on their base columns**, since `f` is off its row or the mark is. -/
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
    have h2 := S.place.2
    rw [cf] at e1; rw [ck] at e2; rw [row_val] at h2
    have := rank_ge col k
    rcases k3 with k3 | k3 <;> linarith

/-- **A final phase that shows all followers right** is read under `H`, and `l` has the colour of `f` in it. -/
theorem final (h : Team x col e) (ho : ¬ Odd n) (hF : InFinal n (palette col) (Shown x c v) X) (hc : ∀ j, Foll n (x j).1 → c j = col j) : X + v = H ∧ c l = col f := by
  have P : Pat col x (fun j => Foll n (x j).1) c (X + v) := pat_of_final hF hc
  have top := S.top_of P S.ff.foll
  have mk := fun k hk => (S.mark k hk).2.1.foll
  obtain ⟨k₁, h1, k₂, h2, -, -, n1, -⟩ := S.triple
  have le := S.not_below h ho P (by linarith) h1 (mk _ h1) h2 (mk _ h2) n1
  exact ⟨le_antisymm (S.not_above h ho P (by linarith) mk) le, S.calls h P S.ff.foll le⟩

/-- **The other leader never has a good view.** -/
theorem blind (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) : ¬ Snd col x l' := by
  intro hS
  obtain ⟨c, hc, X, hI | hF⟩ := snd_shown hS
  · exact S.no_service h ho hκ (fun j hj => hc j fun e' => h.not_foll S.ld' (e' ▸ hj)) hI
  · have h1 := (S.final h ho hF fun j hj => hc j fun e' => h.not_foll S.ld' (e' ▸ hj)).2
    rw [hc l (S.l_ne h)] at h1
    exact S.lead h1

/-- **A good view of the leader `l`** is a final phase under `H`; `l` is on its base column, and it stays there, not above `H`. -/
theorem good (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) (hT : Turn col x l ρ z) :
    (x l).1 = b ∧ z.1 = b ∧ z.2 ≤ H := by
  obtain ⟨a, ha, hin, X, hX⟩ := hS
  have eS : Shown x (fun j => if j = l then a else col j) 0 = seenBy col x l a := by unfold Shown; simp only [sub_zero]
  have hc : ∀ j, Foll n (x j).1 → (fun j => if j = l then a else col j) j = col j := fun j hj => by
    show (if j = l then a else col j) = col j
    exact ite_eq_right fun e' : j = l => h.not_foll S.ld (e' ▸ hj)
  rcases hX with hI | hF
  · exact absurd (by rw [eS]; exact hI) (S.no_service (v := 0) (X := X) h ho hκ hc)
  have hF' : InFinal n (palette col) (Shown x (fun j => if j = l then a else col j) 0) X := by rw [eS]; exact hF
  obtain ⟨k, hk, -⟩ := S.triple
  have mk := (S.mark k hk).2.1.foll
  obtain rfl : X = H := by linarith [(S.final h ho hF' hc).1]
  have hb := S.on_base hF' (hc f S.ff.foll) hk (hc k mk) S.ld
  have P : Pat col x (fun j => Foll n (x j).1) _ (X + 0) := pat_of_final hF' hc
  have g1 := (S.rows P (by linarith) hk mk).2
  obtain ⟨zt, γ, g0, g2, hz, -, hzt⟩ := SevenSeenOver.lead_go h ho S.ld hT (S.no_home hκ) hW
    (fun β p hp => (hin β hp.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)) hp.2).2) ha hF ⟨k, mk, by rw [add_zero] at g1; rw [g1]; ring⟩
  have le := S.lane.2.1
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

/-- **Every follower but `f` stays.** -/
theorem still (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hW : ¬ ∃ H, WaitX x H) (hi : Foll n (x i).1) (hif : i ≠ f) (hT : Turn col x i ρ z) : z = x i := by
  obtain ⟨k₁, h1, k₂, h2, n1, n2, n3⟩ := S.couple i
  rcases SevenSeenService.foll_look h hW (S.no_home hκ) hi hT with h3 | home | ⟨β, p, hp, hob, Ξ, q, q1, q2, hs, hg, -⟩
  · exact h3
  · rcases look_pat h ho hi hT home with h3 | ⟨a, X, -, P, -⟩
    · exact h3
    · have top := S.top_of P hif.symm
      exact absurd (S.calls h P hif.symm (S.not_below h ho P (by linarith) h1 n2 h2 n3 n1)) S.lead
  rcases gate h hW (S.no_home hκ) hi hT with h3 | ⟨c, hc, ht, X, hI | hF⟩
  · exact h3
  · exfalso
    have cf := ht f hif.symm S.ff.foll
    have mk := fun k hk => (S.mark k hk).2.1.foll
    obtain ⟨p0, p1⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h hi hob q1 q2 hs
    have hi' := S.high h ho hp p0
    have le : (x p).2 - (x i).2 ≤ X := reach_le h hc hp.1 (hI.2.2 β hp.1 _ (SevenLastBadInside.Shown.mem p) hp.2)
    have key : ∀ k ∈ M, k ≠ i → _ := fun k hk hki => (S.svc h ho hI cf hk (ht k hki (mk k hk))).2.resolve_left fun h => by linarith [h.2]
    have fin : ∀ k ∈ M, k ≠ i → ∀ β' j, β = β' → Leads x β' j → Own β' (x k).1 → x j = signalFor col x β' (X + (x i).2) k → rowOf col (X + (x i).2) k < (x k).2 →
        (x k).2 < X + (x i).2 → False := by
      rintro k hk hki β' j rfl hj ok sk r1 r2
      obtain rfl := h.lead_one hj hp
      have eL : Ξ = X + (x i).2 := sig_level hp.1 h hi hob q1 q2 (mk k hk) ok (rk_pos (mem_palette col k)) (rk_le _ _) (hs.symm.trans sk)
      rw [← eL] at r1 r2
      rcases hg k (mk k hk) ok hki with h4 | h4 <;> linarith
    obtain ⟨β₁, p₁, l1, o1, s1, r1, r2, -⟩ := key k₁ h1 n2
    obtain ⟨β₂, p₂, l2, o2, s2, r3, r4, -⟩ := key k₂ h2 n3
    have d1 : β₁ ≠ β₂ := by rintro rfl; exact S.one_down h h1 h2 n1 l1 o1 o2 s1 l2 s2
    rcases SevenColumnReturns.two_bases ho l1.1 l2.1 d1.symm hp.1 with h3 | h3
    · exact fin k₁ h1 n2 β₁ p₁ h3 l1 o1 s1 r1 r2
    · exact fin k₂ h2 n3 β₂ p₂ h3 l2 o2 s2 r3 r4
  · exfalso
    obtain ⟨p0, -⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h hi hob q1 q2 hs
    rw [S.on_base hF (ht f hif.symm S.ff.foll) h1 (ht k₁ n2 (S.mark k₁ h1).2.1.foll) hp, offs_base (S.lane_of h ho hp).1] at p0
    exact lt_irrefl _ p0

/-- **The follower `f` keeps its band** when it looks. -/
theorem falls (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hW : ¬ ∃ H, WaitX x H) (idle : y f = x f) (hT : Turn col x f ρ z) :
    rowOf col H f - 3 / 2 < z.2 ∧ z.2 ≤ rowOf col H f - 1 / 2 := by
  have A := S.aim
  rw [idle] at A
  rcases SevenSeenService.foll_look h hW (S.no_home hκ) S.ff.foll hT with h3 | home | ⟨β, p, hp, hob, Ξ, q, q1, q2, hs, -, -, z1, z2⟩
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
      have all : ∀ k ∈ M, k ≠ f := fun k hk => (S.mark k hk).1
      obtain ⟨k₁, h1, k₂, h2, -, -, n1, -⟩ := S.triple
      obtain rfl : X = H := le_antisymm (S.not_above h ho P top all) (S.not_below h ho P top h1 (all _ h1) h2 (all _ h2) n1)
      obtain ⟨A1, A2⟩ := A
      rcases ra with ra | ra <;> rcases rf with rf | rf <;> rw [ra] at m1 m2 hz <;> rw [rf] at A1 A2 ⊢
      · linarith
      · linarith
      · rw [hz]; constructor <;> nlinarith
      · linarith
  · obtain ⟨p0, p1⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h S.ff.foll hob q1 q2 hs
    have hi := S.high h ho hp p0
    have q3 : (q : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ q2
    have z1 : Ξ - ((q : ℝ) + 1 / 2) ≤ z.2 := z1
    refine ⟨?_, z2.trans A.2⟩
    rw [row_val]
    linarith [rank_ge col f]

end Fallen

/-- **A leader inside with a bad view stays at its height** if it is at most `1/3` below `H` and some follower is `3/2` below `H`. -/
theorem bad_high (hn : 5 ≤ n) (hp : Leads x β p) (hb : β ≠ 0) (hT : Turn col x p ρ z) (hs : offs β (x p).1 < 0) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x p)
    (hi : H - 1 / 3 ≤ (x p).2) (hf : Inner n (x f).1) (low : (x f).2 < H - 3 / 2) : H - 1 / 3 ≤ z.2 := by
  obtain ⟨W, ⟨-, h1⟩, h2⟩ := SevenLooseHalves.break_in hn hp hb hT (by linarith) hH hW hS
  have h1 := h1 f hf
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases h2 with h2 | ⟨h2, -⟩ | ⟨-, -, h2⟩
  · linarith
  · rw [h2]; exact hi
  · linarith

/-! ## 2. Places and targets of an orderly state -/

/-- **An orderly state holds each leader in its lane.** -/
theorem lane_of_order (h : Team x col e) (hC : Service.InOrder col x y H) (hp : Leads x β p) (hb : β ≠ 0) : Lane β H (x p) (y p) := by
  have ray : ∀ {q : Fin n} {s : ℝ} {u : ℝ × ℝ}, Foll n (x q).1 → Own β (x q).1 → 0 ≤ s → s ≤ 1 → u = onWay β H (signalFor col x β H q) s → H - 1 / 3 ≤ u.2 ∧ u.2 ≤ H := by
    rintro q s u hq oq s0 s1 rfl
    obtain ⟨-, -, h1, h2, -⟩ := h.way_facts (col := col) (Ξ := H) hp.1 hq oq s0 s1
    exact ⟨h2.le, h1⟩
  have ob := offs_base hb
  rcases hC.1 with ⟨hS, -⟩ | hF
  · obtain ⟨q, hq, oq, s, s', s0, s1, s0', s1', ex, ey, -⟩ := hS.lead β p hp
    have h1 := ray hq oq s0 s1 ex
    have h2 := ray hq oq s0' s1' ey
    exact ⟨.inl ⟨h1.1, h2.1⟩, h1.2, h2.2⟩
  · rcases hF.lead β p hp with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5, -⟩ | ⟨-, ⟨q, hq, oq, s, s', s0, s1, s2, ex, ey⟩ | ⟨-, h1, h2, h3, h4⟩⟩
    · have := rowOf_le col H p
      rw [h2, h1]
      exact ⟨.inr ⟨ob.ge, ob.ge⟩, by simp only; linarith, by simp only; linarith⟩
    · rw [h2, h1]
      exact ⟨.inr ⟨ob.ge, ob.ge⟩, le_rfl, le_rfl⟩
    · exact ⟨.inr ⟨by rw [h1]; exact ob.ge, by rw [h2]; exact ob.ge⟩, h5, h4.trans h5⟩
    · have h1 := ray hq oq (s0.trans s1) s2 ex
      have h2 := ray hq oq s0 (s1.trans s2) ey
      exact ⟨.inl ⟨h1.1, h2.1⟩, h1.2, h2.2⟩
    · exact ⟨.inr ⟨by rw [h1]; exact ob.ge, by rw [h2]; exact ob.ge⟩, h3.trans h4, h4⟩

/-- **In an orderly state no follower is more than `1/4` below its row.** -/
theorem floor_of_order (hC : Service.InOrder col x y H) (hj : Foll n (x j).1) : rowOf col H j - 1 / 4 ≤ (x j).2 ∧ rowOf col H j - 1 / 4 ≤ (y j).2 := by
  have := rowOf_le col H j
  rcases hC.1 with ⟨hS, -⟩ | hF
  · rcases (hS.foll j hj).2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2, -⟩
    · rw [h1, h2]; constructor <;> linarith
    · rw [h1, h2]; constructor <;> linarith
    · constructor <;> linarith
  · obtain ⟨-, h1, h2⟩ := hF.foll j hj
    have h1 := (abs_le.1 h1).1
    have h2 := (abs_le.1 h2).1
    unfold gap at h1 h2
    constructor <;> linarith

/-- At most one robot has a property that no two robots have. -/
theorem pick (i : Fin n) {R : Fin n → Prop} (h : ∀ j k, R j → R k → j = k) : ∃ d, ∀ j, R j → j = d := by
  by_cases hR : ∃ d, R d
  · obtain ⟨d, hd⟩ := hR; exact ⟨d, fun j hj => h j d hj hd⟩
  · exact ⟨i, fun j hj => absurd ⟨j, hj⟩ hR⟩

/-- **In an orderly state all followers but at most two rest on `H` or on their rows.** -/
theorem rest_of_order (h : Team x col e) (ho : ¬ Odd n) (hC : Service.InOrder col x y H) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (i : Fin n) :
    ∃ d d', ∀ j, Foll n (x j).1 → (y j = x j ∧ ((x j).2 = H ∨ (x j).2 = rowOf col H j)) ∨ j = d ∨ j = d' := by
  obtain ⟨R, uniq, all⟩ : ∃ R : ℝ → Fin n → Prop, (∀ β j k, R β j → R β k → j = k) ∧
      ∀ j, Foll n (x j).1 → (y j = x j ∧ ((x j).2 = H ∨ (x j).2 = rowOf col H j)) ∨ ∃ β, Base n β ∧ R β j := by
    rcases hC.1 with ⟨hS, -⟩ | hF
    · refine ⟨fun β j => Foll n (x j).1 ∧ Own β (x j).1 ∧ ∃ p, Leads x β p ∧ x p = signalFor col x β H j, ?_, fun j hj => ?_⟩
      · rintro β j k ⟨h1, h2, p, h3, h4⟩ ⟨h1', h2', p', h3', h4'⟩
        obtain rfl := h.lead_one h3 h3'
        exact (h.signal_inj (Ξ := H) h3.1 h1 h2 h1' h2' zero_le_one le_rfl (by rw [onWay_one, ← h4, h4'])).2
      · rcases (hS.foll j hj).2 with h1 | ⟨-, -, -, β, p, h1, h2, h3, -⟩
        · exact .inl h1
        · exact .inr ⟨β, h1.1, hj, h2, p, h1, h3⟩
    · refine ⟨fun β j => ∃ p, Leads x β p ∧ Caller col x β p j, ?_, fun j hj => ?_⟩
      · rintro β j k ⟨p, h1, h2, h3, h4⟩ ⟨p', h1', h2', h3', h4'⟩
        obtain rfl := h.lead_one h1 h1'
        exact h.foll_inj h2 h2' (dist_one ho h1.1 (h.onCol h2) (h.onCol h2') (le_antisymm (h4 k h2' h3') (h4' j h2 h3)))
      · by_cases g1 : gap col x H j = 0
        · by_cases g2 : gap col y H j = 0
          · unfold gap at g1 g2
            exact .inl ⟨Prod.ext (hF.foll j hj).1 (by linarith), .inr (by linarith)⟩
          · obtain ⟨β, p, h1, h2, -⟩ := hF.out j hj g2
            exact .inr ⟨β, h1.1, p, h1, h2⟩
        · obtain ⟨β, p, h1, h2, -⟩ := hF.back j hj g1
          exact .inr ⟨β, h1.1, p, h1, h2⟩
  obtain ⟨d, hd⟩ := pick i (uniq b)
  obtain ⟨d', hd'⟩ := pick i (uniq b')
  refine ⟨d, d', fun j hj => (all j hj).imp id ?_⟩
  rintro ⟨β, hβ, hR⟩
  rcases SevenColumnReturns.two_bases ho hb hb' ne.symm hβ with rfl | rfl
  · exact .inl (hd j hR)
  · exact .inr (hd' j hR)

/-- **Three marks**: in an orderly state of `n ≥ 8` robots at least three followers besides `f` rest on `H` or on their rows. -/
theorem marks_of_order (h : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hC : Service.InOrder col x y H) (hl : Leads x b l) (hl' : Leads x b' l') (ne : b ≠ b') (f : Fin n) :
    ∃ M : Finset (Fin n), 3 ≤ M.card ∧ ∀ k ∈ M, k ≠ f ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k) := by
  obtain ⟨d, d', hd⟩ := rest_of_order h ho hC hl.1 hl'.1 ne f
  refine ⟨Finset.univ.filter fun k => k ≠ f ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k), ?_, fun k hk => (Finset.mem_filter.1 hk).2⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.filter fun k => k ≠ f ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k) := ⟨_, rfl⟩
  rw [← hM]
  have sub : (Finset.univ : Finset (Fin n)) ⊆ M ∪ {f, l, l', d, d'} := by
    intro j _
    rw [Finset.mem_union]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hj : Inner n (x j).1
    · rcases hd j hj.foll with h1 | h1 | h1
      · by_cases hf : j = f
        · exact .inr (.inl hf)
        · exact .inl (by rw [hM]; exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hf, hj, h1⟩)
      · exact .inr (.inr (.inr (.inr (.inl h1))))
      · exact .inr (.inr (.inr (.inr (.inr h1))))
    · unfold Inner at hj
      push Not at hj
      obtain ⟨β, h1, h2⟩ := hj
      rcases SevenColumnReturns.two_bases ho hl.1 hl'.1 ne.symm h1 with rfl | rfl
      · exact .inr (.inr (.inl (h.lead_one ⟨h1, h2⟩ hl)))
      · exact .inr (.inr (.inr (.inl (h.lead_one ⟨h1, h2⟩ hl'))))
  have c1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at c1
  have c2 : ({f, l, l', d, d'} : Finset (Fin n)).card ≤ 5 := Finset.card_le_five
  omega

/-- **One look in an orderly state** of a robot that is idle: the state stays orderly. -/
theorem order_look (h : Team x col e) (hC : Service.InOrder col x y H) (idle : y i = x i) (hT : Turn col x i ρ z) : Service.InOrder col x (Function.update y i z) H := by
  obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hTl := Service.team_shift h (x i).2
  have hv0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hs := (look_six hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs
  have hlook := Service.inOrder_look (y' := lower (x i).2 (Function.update y i z)) (β := β) hTl
    (Service.inOrder_shift _ hC) hQ hv0 hs (by unfold lower; rw [idle]) b0 b1 (by
      unfold lower partWay
      rw [Function.update_self, hz]
      unfold partWay
      refine Prod.ext rfl ?_
      simp only; ring) (fun j hj => by unfold lower; rw [Function.update_of_ne hj])
  have := Service.inOrder_shift (-(x i).2) hlook
  rwa [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at this

end static

/-! ## 3. The class, and the first phase: the wrong follower has not left -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i p : Fin w.1.n}
  {s t σ T T' T₁ N J : ℕ} {H B β : ℝ} {M : Finset (Fin w.1.n)} {q : ℝ × ℝ}

/-- **One wrong old target, on a follower's own row**, a condition on one state: the follower `f` of the half of `b` is on its row under `H`, with an old target at least `1/2` and less than `3/2` below it; some other follower `g` has the colour
of `f`, and the leader `l` of its half has not; the places are those of a team (so no leader is outside); and with the place of `f` for its target the state is orderly under `H`. -/
structure LoneWrong (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b : ℝ) (l f g : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  ff : Fo r α c f
  own : Own b (plc r α c 0 f).1
  fg : Fo r α c g
  gf : g ≠ f
  mate : w.1.col g = w.1.col f
  lead : w.1.col l ≠ w.1.col f
  row : (plc r α c t f).2 = rowOf w.1.col H f
  aim : rowOf w.1.col H f - 3 / 2 < (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col H f - 1 / 2
  tm : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) f (plc r α c t f)) H

/-- One robot at a time looks. -/
theorem look_one {j : Fin w.1.n} (hi : r.Looks t i) (hj : r.Looks t j) : j = i := by
  have h1 := hj.1.symm.trans hi.1
  injection h1

/-- Every robot but the one that looks keeps its target. -/
theorem tgt_keep (D : Duo r α c e b b' l l') (hi : r.Looks t i) {j : Fin w.1.n} (hj : j ≠ i) : tgt r α c (t + 1) j = tgt r α c t j := by
  rcases D.one t j with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd (look_one hi h) hj

/-- If nobody looks, every robot goes a part of its way. -/
theorem move_all (D : Duo r α c e b b' l l') (hn : ¬ ∃ i, r.Looks t i) : ∃ γ : Fin w.1.n → ℝ, (∀ i, 0 ≤ γ i ∧ γ i ≤ 1) ∧
    (∀ i, plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) (γ i)) ∧ ∀ i, tgt r α c (t + 1) i = tgt r α c t i := by
  have key : ∀ i, ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) γ ∧ tgt r α c (t + 1) i = tgt r α c t i := fun i =>
    (D.one t i).resolve_right fun h => hn ⟨i, h.1⟩
  choose γ h0 h1 h2 h3 using key
  exact ⟨γ, fun i => ⟨h0 i, h1 i⟩, h2, h3⟩

/-- **The first event at which `f` leaves**, or none: `LoneWrong` holds on with the same place and target of `f`, or the state is `Fallen`. -/
theorem LoneWrong.next (L : LoneWrong r α c e b l f g H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) :
    (LoneWrong r α c e b l f g H (t + 1) ∧ plc r α c (t + 1) f = plc r α c t f) ∨
      ∃ M, Fallen w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) b b' l l' f g M H := by
  have hne : tgt r α c t f ≠ plc r α c t f := fun h => by
    have h1 := L.aim.2; rw [h, L.row] at h1; linarith
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have hif : i ≠ f := by rintro rfl; exact hne idle
    have ef : tgt r α c (t + 1) f = tgt r α c t f := tgt_keep D hi hif.symm
    refine .inl ⟨⟨L.ff, L.own, L.fg, L.gf, L.mate, L.lead, by rw [eP]; exact L.row, by rw [ef]; exact L.aim, by rw [eP]; exact L.tm, ?_⟩, by rw [eP]⟩
    have h1 := order_look L.tm L.order (i := i) (by rw [Function.update_of_ne hif]; exact idle) hT
    rw [eP]
    convert h1 using 1
    funext j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, Function.update_of_ne hif]
    · rw [Function.update_of_ne hj]
      by_cases hf : j = f
      · subst hf; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hf, Function.update_of_ne hf, tgt_keep D hi hj]
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    obtain ⟨tm, or⟩ := Service.inOrder_stop L.tm L.order hγ
    obtain ⟨x, hx⟩ : ∃ x, x = fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) f (plc r α c t f) j) (γ j) := ⟨_, rfl⟩
    rw [← hx] at tm or
    have xf : x f = plc r α c t f := by rw [hx]; simp only; rw [Function.update_self, mix_self]
    have xj : ∀ j, j ≠ f → x j = plc r α c (t + 1) j := fun j hj => by rw [hx, h1 j]; simp only; rw [Function.update_of_ne hj]
    have yj : ∀ j, j ≠ f → Function.update (tgt r α c t) f (plc r α c t f) j = tgt r α c (t + 1) j := fun j hj => by rw [Function.update_of_ne hj, h2 j]
    by_cases hs : plc r α c (t + 1) f = plc r α c t f
    · have ex : x = plc r α c (t + 1) := by
        funext j
        by_cases hj : j = f
        · subst hj; rw [xf, hs]
        · exact xj j hj
      rw [ex] at tm or
      have ey : Function.update (tgt r α c (t + 1)) f (plc r α c (t + 1) f) = Function.update (tgt r α c t) f (plc r α c t f) := by
        rw [hs, funext h2]
      exact .inl ⟨⟨L.ff, L.own, L.fg, L.gf, L.mate, L.lead, by rw [hs]; exact L.row, by rw [h2 f]; exact L.aim, tm, by rw [ey]; exact or⟩, hs⟩
    · right
      have fl : ∀ {β p}, Leads (plc r α c (t + 1)) β p → p ≠ f := fun hp e' => D.inner (t + 1) L.ff _ hp.1 (e' ▸ hp.2)
      have ll := D.lead (t + 1)
      have ll' := D.lead' (t + 1)
      have lx : Leads x b l := ⟨ll.1, by rw [xj l (fl ll)]; exact ll.2⟩
      have lx' : Leads x b' l' := ⟨ll'.1, by rw [xj l' (fl ll')]; exact ll'.2⟩
      obtain ⟨M, m3, hM⟩ := marks_of_order tm D.even n8 or lx lx' D.ne f
      have g0 : 0 < γ f := lt_of_le_of_ne (hγ f).1 fun h0 => hs (by rw [h1 f, ← h0]; unfold partWay; simp)
      have g1 := (hγ f).2
      have a1 := L.aim
      have e2 : (plc r α c (t + 1) f).2 = rowOf w.1.col H f + γ f * ((tgt r α c t f).2 - rowOf w.1.col H f) := by rw [h1 f, ← L.row]; rfl
      have la := lane_of_order tm or lx D.b0
      have la' := lane_of_order tm or lx' D.b0'
      rw [xj l (fl ll), yj l (fl ll)] at la
      rw [xj l' (fl ll'), yj l' (fl ll')] at la'
      refine ⟨M, ll, ll', D.ne, D.b0, D.b0', D.inner _ L.ff, by rw [D.column (t + 1) L.ff]; exact L.own, D.inner _ L.fg, L.gf, L.mate, L.lead, m3, fun k hk => ?_, fun j hj hij => ?_, ?_, by rw [h2 f]; exact a1, la, la'⟩
      · obtain ⟨k1, k2, k3, k4⟩ := hM k hk
        rw [xj k k1] at k2 k3 k4
        rw [yj k k1] at k3
        exact ⟨k1, k2, k3, k4⟩
      · have := floor_of_order or (j := j) (by rw [xj j hj]; exact hij.foll)
        rwa [xj j hj, yj j hj] at this
      · rw [e2]; constructor <;> nlinarith [a1.1, a1.2]

/-! ## 4. The second phase: the other leader has no good view any more -/

theorem mix_ge {u v γ L : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hu : L ≤ u) (hv : L ≤ v) : L ≤ u + γ * (v - u) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hv), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hu)]

theorem Lane.mix {u z : ℝ × ℝ} {γ : ℝ} (hb : β ≠ 0) (h : Lane β H u z) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : Lane β H (partWay u z γ) z := by
  obtain ⟨h2, h3, h4⟩ := h
  refine ⟨h2.imp (fun h => ⟨mix_ge h0 h1 h.1 h.2, h.2⟩) fun h => ⟨?_, h.2⟩, SevenLastInside.mix_le h0 h1 h3 h4, h4⟩
  show 0 ≤ offs β (u.1 + γ * (z.1 - u.1))
  rw [offs_mix hb]
  exact mix_ge h0 h1 h.1 h.2

/-- **A bad look keeps a leader in its lane** while some follower is `3/2` below `H` and there is no home line. -/
theorem bad_lane (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (L : Lane b' H (plc r α c t l') (tgt r α c t l')) (hf : Inner w.1.n (plc r α c t f).1) (low : (plc r α c t f).2 < H - 3 / 2) :
    Lane b' H (plc r α c t l') (tgt r α c (t + 1) l') := by
  have D := O.duo
  obtain ⟨h1, h2⟩ := D.bad_mono hl ⟨hH, hS⟩
  refine ⟨?_, L.2.1, h2.trans L.2.1⟩
  rcases le_or_gt 0 (offs b' (plc r α c t l').1) with h3 | h3
  · exact .inr ⟨h3, (le_min (by norm_num) h3).trans h1⟩
  · have h4 : H - 1 / 3 ≤ (plc r α c t l').2 := L.1.elim (fun h => h.1) fun h => absurd h.1 (not_le.2 h3)
    exact .inl ⟨h4, bad_high D.n5 (D.lead' t) D.b0' (D.look hl).2.2 h3 hH (O.no_wait ht) hS h4 hf low⟩

/-- **One event from a `Fallen` state**: the state stays `Fallen` with the same marks, and the marks do not move. -/
theorem Fallen.next (S : Fallen w.1.col (plc r α c t) (tgt r α c t) b b' l l' f g M H) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hκ : (palette w.1.col).card = 2) :
    Fallen w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) b b' l l' f g M H ∧ ∀ k ∈ M, plc r α c (t + 1) k = plc r α c t k := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home hκ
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
      exact S.still (team z z') D.even hκ hW hin.foll hj hT
    rw [eP]
    refine ⟨⟨S.ld, S.ld', S.ne, S.b0, S.b0', S.ff, S.own, S.fg, S.gf, S.mate, S.lead, S.three, fun k hk => ?_, fun j hj hin => ?_, S.place, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
    · obtain ⟨k1, k2, k3, k4⟩ := S.mark k hk
      refine ⟨k1, k2, ?_, k4⟩
      by_cases h : k = i
      · exact stay k k1 k2 h
      · rw [tgt_keep D hi h]; exact k3
    · refine ⟨(S.floor j hj hin).1, ?_⟩
      by_cases h : j = i
      · rw [stay j hj hin h]; exact (S.floor j hj hin).1
      · rw [tgt_keep D hi h]; exact (S.floor j hj hin).2
    · by_cases h : f = i
      · subst h
        have A := S.aim
        rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
        · rw [SevenLastMono.out_stay O ht S.ff hT (D.lead t) z, ← idle]; exact A
        rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
        · rw [SevenLastMono.out_stay O ht S.ff hT (D.lead' t) z', ← idle]; exact A
        exact S.falls (team z z') D.even hκ hW idle hT
      · rw [tgt_keep D hi h]; exact S.aim
    · by_cases h : l = i
      · subst h
        by_cases hS : Snd w.1.col (plc r α c t) l
        · have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l hS
          have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l hS
          obtain ⟨h1, h2, h3⟩ := S.good (team z z') D.even hκ hW hS hT
          exact ⟨.inr ⟨by rw [h1]; exact (offs_base D.b0).ge, by rw [h2]; exact (offs_base D.b0).ge⟩, S.lane.2.1, h3⟩
        · exact bad_lane O.symm ht hi hH hS S.lane S.ff S.low
      · rw [tgt_keep D hi h]; exact S.lane
    · by_cases h : l' = i
      · subst h
        refine bad_lane O ht hi hH (fun hS => ?_) S.lane' S.ff S.low
        have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l' hS
        have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l' hS
        exact S.blind (team z z') D.even hκ hS
      · rw [tgt_keep D hi h]; exact S.lane'
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    have mk : ∀ k ∈ M, plc r α c (t + 1) k = plc r α c t k := fun k hk => by rw [h1 k, (S.mark k hk).2.2.1, mix_self]
    have h2' : tgt r α c (t + 1) = tgt r α c t := funext h2
    rw [h2']
    refine ⟨⟨D.lead _, D.lead' _, S.ne, S.b0, S.b0', D.inner _ S.ff, by rw [D.column (t + 1) S.ff]; exact S.own, D.inner _ S.fg, S.gf, S.mate, S.lead, S.three, fun k hk => ?_, fun j hj hin => ?_, ?_, S.aim, ?_, ?_⟩, mk⟩
    · rw [mk k hk]; exact S.mark k hk
    · have A := S.floor j hj (D.inner t hin)
      refine ⟨?_, A.2⟩
      rw [h1 j]; exact mix_ge (hγ j).1 (hγ j).2 A.1 A.2
    · have A := S.place
      have A' := S.aim
      obtain ⟨g0, g1⟩ := hγ f
      have e2 : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + γ f * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [h1 f]; rfl
      have lt : (tgt r α c t f).2 < rowOf w.1.col H f := by linarith [A'.2]
      rw [e2]
      constructor
      · by_contra hc
        have m1 : min (plc r α c t f).2 (tgt r α c t f).2 ≤ (plc r α c t f).2 + γ f * ((tgt r α c t f).2 - (plc r α c t f).2) := mix_ge g0 g1 (min_le_left _ _) (min_le_right _ _)
        exact hc ((lt_min A.1 A'.1).trans_le m1)
      · exact (SevenLastInside.mix_le g0 g1 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt A.2 lt)
    · rw [h1 l]; exact S.lane.mix S.b0 (hγ l).1 (hγ l).2
    · rw [h1 l']; exact S.lane'.mix S.b0' (hγ l').1 (hγ l').2

/-- **From a `Fallen` state the leader `l'` is dark**: no good view, no home line, and a mark rests. -/
theorem Fallen.dark (S : Fallen w.1.col (plc r α c s) (tgt r α c s) b b' l l' f g M H) (O : Opn r α c e b b' l l' T) (hκ : (palette w.1.col).card = 2) {k : Fin w.1.n} (hk : k ∈ M) :
    Dark r α c l' (H - 4) (plc r α c s k).2 k s T := by
  have D := O.duo
  have key : ∀ τ, s ≤ τ → τ ≤ T → Fallen w.1.col (plc r α c τ) (tgt r α c τ) b b' l l' f g M H ∧ plc r α c τ k = plc r α c s k := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, rfl⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨S', h1⟩ := ih (by omega)
      obtain ⟨S'', h2⟩ := S'.next O (by omega) hκ
      exact ⟨S'', (h2 k hk).trans h1⟩
  refine ⟨fun τ h1 h2 => (key τ h1 h2).1.no_home hκ, fun τ h1 h2 hS => ?_, fun τ h1 h2 i hi => ?_, fun τ h1 h2 => ?_⟩
  · have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead τ) z D.b0 l' hS
    have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' τ) z D.b0' l' hS
    exact (key τ h1 h2).1.blind (SevenLastMono.team_in D z z') D.even hκ hS
  · have S' := (key τ h1 h2).1
    by_cases hif : i = f
    · subst hif
      have h3 := S'.place.1
      rw [row_val] at h3
      rcases two_ranks hκ (mem_palette w.1.col i) with h4 | h4 <;> rw [h4] at h3 <;> linarith
    · have h3 := (S'.floor i hif hi).1
      rw [row_val] at h3
      rcases two_ranks hκ (mem_palette w.1.col i) with h4 | h4 <;> rw [h4] at h3 <;> linarith
  · obtain ⟨S', h3⟩ := key τ h1 h2
    exact ⟨by rw [h3], by rw [(S'.mark k hk).2.2.1, h3]⟩

/-! ## 5. The class is over in time -/

/-- The epochs of `over_of_lone`: one in which `f` leaves its row, and those of `SevenLastAloneAfter.dark_over`. -/
def halfWrongEpochs (J N : ℕ) : ℕ := 1 + darkEpochs J N

/-- **A state with one wrong old target on a follower's own row ends the start in time**, two colours, even `n ≥ 8`. -/
theorem over_of_lone (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (L : LoneWrong r α c e b l f g H s) (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ u := h1
  have h2 := epochs_le E₂
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E f
  have key : ∀ τ, s ≤ τ → τ ≤ T → (LoneWrong r α c e b l f g H τ ∧ plc r α c τ f = plc r α c s f) ∨ ∃ M, Fallen w.1.col (plc r α c τ) (tgt r α c τ) b b' l l' f g M H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl ⟨L, rfl⟩
    | succ τ hτ ih =>
      intro h
      rcases ih (by omega) with ⟨L', h3⟩ | ⟨M, S⟩
      · exact (L'.next D n8).imp (fun h => ⟨h.1, h.2.trans h3⟩) id
      · exact .inr ⟨M, (S.next O (by omega) hκ).1⟩
  rcases key v v1 (by omega) with ⟨-, h3⟩ | ⟨M, S⟩
  · have h4 := L.aim.2
    rw [← v4, h3, L.row] at h4
    linarith
  obtain ⟨k, hk, -⟩ := S.triple
  obtain ⟨u', hu, h3⟩ := dark_over (F := H - 4) D hF hB hN hJ (D.inner 0 (S.mark k hk).2.1) (S.dark O hκ hk) (by
    rw [hκ]
    have h5 := S.lane'.2
    have h6 := hB.1
    push_cast
    constructor <;> linarith [h5.1, h5.2]) (epochs_earlier (by omega) E₂)
  exact hO u' hu h3

/-! ## 6. A smaller residual -/

/-- **`HalfWrong` without the class**, a condition on one state: `HalfWrong`, and in neither half is there exactly one wrong old target of the kind `LoneWrong`. -/
structure HalfWrongLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  wrong : HalfWrong r α c b b' l l' H t
  left : ¬ ∃ f g, LoneWrong r α c e b l f g H t
  left' : ¬ ∃ f g, LoneWrong r α c e b' l' f g H t

/-- **`HalfWrong` with two colours**: over in time, or `HalfWrongLeft` at the same state. -/
theorem over_or_left (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfWrong r α c b b' l l' H t) (hE : r.EpochsBetween (halfWrongEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ HalfWrongLeft r α c e b b' l l' H t := by
  by_cases h1 : ∃ f g, LoneWrong r α c e b l f g H t
  · obtain ⟨f, g, L⟩ := h1
    exact .inl (over_of_lone D n8 hκ hF hB hN hJ L hE)
  by_cases h2 : ∃ f g, LoneWrong r α c e b' l' f g H t
  · obtain ⟨f, g, L⟩ := h2
    exact .inl (over_of_lone D.symm n8 hκ hF hB.symm hN hJ L hE)
  exact .inr ⟨h, h1, h2⟩

/-- **`HalfAway` with one robot under way** gives `LoneWrong`, if this robot is a follower of the half of `l` on its row with a target from `1/2` to less than `3/2` below, another follower has its colour and `l` has not. -/
theorem lone_of_rest (h : HalfAway r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hf : Fo r α c f) (own : Own b (plc r α c 0 f).1) (hg : Fo r α c g) (gf : g ≠ f)
    (mate : w.1.col g = w.1.col f) (lead : w.1.col l ≠ w.1.col f) (row : (plc r α c t f).2 = rowOf w.1.col H f)
    (aim : rowOf w.1.col H f - 3 / 2 < (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col H f - 1 / 2) (rest : ∀ j, j ≠ f → tgt r α c t j = plc r α c t j) :
    LoneWrong r α c e b l f g H t := by
  obtain ⟨tm, od⟩ := away_ord h D
  have ey : Function.update (tgt r α c t) f (plc r α c t f) = plc r α c t := by
    funext j
    by_cases hj : j = f
    · subst hj; rw [Function.update_self]
    · rw [Function.update_of_ne hj, rest j hj]
  exact ⟨hf, own, hg, gf, mate, lead, row, aim, tm, by rw [ey]; exact ⟨.inl ⟨h.serve, od⟩, SevenSeenService.serve_notLow tm h.serve⟩⟩

/-- `WrongStep` with `HalfWrongLeft` in place of `HalfWrong`. -/
def LeftStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (HalfWrongLeft r α c e b b' l l' H σ ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

/-- **`LeftStep` is contained in `WrongStep`.** -/
theorem LeftStep.wrongStep (h : LeftStep r α c e b b' l l' s T) : WrongStep r α c b b' l l' s T := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp HalfWrongLeft.wrong id⟩

/-- **The residual of case B with both leaders home, two colours**: `HomeHalfWrong`, with `LeftStep` for both leaders at every state up to `T₁`. -/
structure HomeHalfLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeHalfWrong r α c b b' l l' t T₁ T
  left : ∀ s ≤ T₁, LeftStep r α c e b b' l l' s T ∧ LeftStep r α c e b' b l' l s T

/-- **Case B with both leaders home**, even `n ≥ 8`, two colours: over in time, or `HomeHalfLeft` for one of the leaders.  `SevenLastHomeOutHalfAway.over_or_homeHalfWrong` with the smaller residual, for `halfWrongEpochs J N` more epochs. -/
theorem over_or_homeHalfLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE₃ : r.EpochsBetween (halfWrongEpochs J N) T T') :
    (∃ v ≤ T', Over r α c v) ∨ HomeHalfLeft r α c e b b' l l' t T₁ T ∨ HomeHalfLeft r α c e b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T', Over r α c v
  · exact .inl hO
  have le := epochs_le hE₃
  have step : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {s : ℕ}, Duo r α c e b b' l l' → Low r α c B l l' → WrongStep r α c b b' l l' s T → LeftStep r α c e b b' l l' s T := fun D hB h H S A => by
    obtain ⟨σ, h1, h2, h3⟩ := h H S A
    exact ⟨σ, h1, h2, h3.imp (fun h => (over_or_left D n8 hκ hF hB hN hJ h (epochs_earlier h1 hE₃)).resolve_left hO) id⟩
  rcases over_or_homeHalfWrong D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ with ⟨v, h1, h2⟩ | h | h
  · exact .inl ⟨v, h1.trans le, h2⟩
  · exact .inr (.inl ⟨h, fun s hs => ⟨step D hB (h.wrong s hs).1, step D.symm hB.symm (h.wrong s hs).2⟩⟩)
  · exact .inr (.inr ⟨h, fun s hs => ⟨step D.symm hB.symm (h.wrong s hs).1, step D hB (h.wrong s hs).2⟩⟩)

end time

/-! ## 7. The run of `away_reached` -/

section run

open SevenLooseRun (Run)
open SevenNotRich (team)
open SevenLastHomeOld (five8)
open SevenLastManyRoot (hue twice card8 sideR rowOf₀)
open SevenLastHomeOutStuck (origin_cells)

variable {δ : ℝ} {r : Run five8 twice δ SevenLastHomeOutStuck.origin origin_cells} {σ T T' N J : ℕ}

/-- **The state reached by `away_reached` is in the class**: the wrong follower is `6`, and `5` has its colour. -/
theorem met_lone (h : AwayMet r σ) : LoneWrong r 1 0 (Equiv.refl _) (7 / 2) 7 6 5 0 σ := by
  have h1 : rowOf hue 0 6 = -(3 / 2) := (rowOf₀ sideR).1
  have hr : rowOf (team five8 hue twice SevenLastHomeOutStuck.origin origin_cells).1.col 0 6 = -(3 / 2) := h1
  refine lone_of_rest h.away h.duo (h.foll.2 (by decide)) ?_ (h.foll.2 (by decide)) (by decide) (show hue 5 = hue 6 by decide) (show hue 7 ≠ hue 6 by decide) ?_ ?_
    fun j hj => by_contra fun hne => hj ((h.only j).1 hne)
  · rw [h.idle.1]
    show (0 : ℝ) ≤ 5 / 2 * (7 / 2)
    norm_num
  · rw [hr, h.places]; rfl
  · rw [hr, h.targets]
    show -(3 / 2) - 3 / 2 < -(5 / 2 : ℝ) ∧ -(5 / 2 : ℝ) ≤ -(3 / 2) - 1 / 2
    norm_num

theorem origin_low (h : AwayMet r σ) : Low r 1 0 3 7 0 := by
  refine ⟨by norm_num, fun g => ?_⟩
  rw [h.idle.1]
  obtain ⟨⟨c0, c1⟩, -⟩ := SevenLastHomeOld.nums
  have k0 : ((SevenLastHomeOutStuck.origin 0).2 : ℝ) = 0 := rfl
  have k7 : (SevenLastHomeOutStuck.origin 7).2 ≤ 0 := by show -SevenLastHomeOld.s₁ ≤ 0; linarith
  have k8 : -(1 : ℝ) ≤ (SevenLastHomeOutStuck.origin 7).2 := by show -(1 : ℝ) ≤ -SevenLastHomeOld.s₁; linarith
  have kg : -(3 : ℝ) ≤ (SevenLastHomeOutStuck.origin g).2 := by
    have key : ∀ j : Fin 8, j = 0 ∨ j = 7 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
    rcases key g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [k0]; norm_num
    · linarith
    · show -(3 : ℝ) ≤ 0; norm_num
    · show -(3 : ℝ) ≤ 0; norm_num
    · show -(3 : ℝ) ≤ 0; norm_num
    · show -(3 : ℝ) ≤ 0; norm_num
    · show -(3 : ℝ) ≤ -(3 / 2); norm_num
    · show -(3 : ℝ) ≤ 0; norm_num
  constructor <;> linarith

/-- **Every admitted run through the state of `away_reached` is over in time after it**: `n = 8`, two colours, `HalfWrong` there, and not over up to there. -/
theorem met_over (h : AwayMet r σ) (hN : 24 + 2 * δ ≤ N * δ) (hJ : 29 ≤ J * δ) (hE : r.EpochsBetween (halfWrongEpochs J N) σ T) : ∃ u ≤ T, Over r 1 0 u := by
  have c8 : (palette (team five8 hue twice SevenLastHomeOutStuck.origin origin_cells).1.col).card = 2 := card8
  refine over_of_lone (B := 3) h.duo (le_refl 8) c8 h.frame (origin_low h) ?_ ?_ (met_lone h) hE
  · rw [c8, div_one]; push_cast; linarith
  · rw [c8, div_one]; push_cast; linarith

/-- **`HalfWrongLeft` is strictly smaller than `HalfWrong`**, and the difference is not only states that are over: there is an admitted run from rest with `HalfWrong` at `σ`, not over up to `σ`, and not `HalfWrongLeft` at `σ`; it is over in time after `σ`. -/
theorem left_smaller (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ SevenLastHomeOutStuck.origin origin_cells) (σ : ℕ), AwayMet r σ ∧ (∀ s ≤ σ, ¬ Over r 1 0 s) ∧
    HalfWrong r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ ∧ ¬ HalfWrongLeft r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 σ ∧
    ∀ (N J T : ℕ), 24 + 2 * δ ≤ N * δ → 29 ≤ J * δ → r.EpochsBetween (halfWrongEpochs J N) σ T → ∃ u ≤ T, Over r 1 0 u := by
  obtain ⟨r, σ, h⟩ := awayMet_ex hδ hδ'
  exact ⟨r, σ, h, h.opn, wrong_of ⟨h.duo, h.frame, h.opn⟩ le_rfl h.away, fun k => k.left ⟨6, 5, met_lone h⟩, fun N J T hN hJ hE => met_over h hN hJ hE⟩

end run

end SevenLastHomeOutHalfWrong

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
